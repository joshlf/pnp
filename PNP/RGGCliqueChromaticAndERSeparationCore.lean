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
open SimpleGraph (Adj)
open Real (log exp sqrt cos sin arccos exp_add exp_sub exp_neg exp_log exp_pos exp_nonneg exp_zero exp_nat_mul log_pos
    log_nonneg log_le_log log_mul log_div log_pow add_one_le_exp sq_sqrt sqrt_pos sqrt_nonneg sqrt_mul sqrt_le_sqrt
    pi_pos pi_gt_three pi_lt_four volume_Icc volume_Ioc volume_Ioo volume_Ico tendsto_exp_atBot tendsto_log_atTop
    rpow_pos_of_pos hasDerivAt_sin continuous_sin exp_one_gt_d9 rpow_natCast rpow_mul rpow_nonneg norm_eq_abs sqrt_sq
    sin_zero log_le_sub_one_of_pos one_le_exp sqrt_eq_rpow zero_rpow rpow_neg cos_two_mul sin_nonneg_of_nonneg_of_le_pi
    cos_arccos strictAntiOn_cos cos_abs le_log_iff_exp_le exp_one_lt_d9 tendsto_pow_log_div_mul_add_atTop log_inv
    rpow_def_of_pos sin_pi_div_two rpow_add)
open ENNReal (ofReal_le_ofReal_iff ofReal_mul ofReal_add ofReal_sub ofReal_pow ofReal_natCast ofReal_sum_of_nonneg
    ofReal_toReal ofReal_ne_top toReal_ofReal toReal_mono toReal_nonneg toReal_add toReal_one one_ne_top
    toReal_sub_of_le ofReal_zero ofReal_lt_top add_ne_top ofReal_one ofReal_prod_of_nonneg)
open Metric (closedBall ball mem_closedBall mem_ball isClosed_closedBall ball_subset_closedBall sphere
    ball_union_sphere)
open AddCircle (equivIoc measurePreserving_equivIoc)
open Fintype (card_prod)
open Measure (pi_pi map_map volume_eq_prod map_apply restrict_congr_set pi_eq dirac)
open Nat (cast_sub cast_one cast_add cast_mul cast_pow cast_le succ_pos lt_floor_add_one sInf_le cast_ofNat)
private lemma mml {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma mmr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
private lemma dvr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := div_le_div_of_nonneg_right h hc
private lemma plp {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha h n
private lemma npos {n : ℕ} (h : 0 < n) : (0 : ℝ) < n := Nat.cast_pos.mpr h
private lemma nnn (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
local notation "πR" => Real.pi
local notation "ofR" => ENNReal.ofReal
local notation "AC1" => AddCircle (1 : ℝ)
local notation "evfa" => Eventually.of_forall
local notation "upi" => Set.univ.pi
private lemma m2_pos : (0 : ℝ) < 2 := two_pos
private lemma m2_nn : (0 : ℝ) ≤ 2 := zero_le_two
private lemma m3p : (0 : ℝ) < 3 := by norm_num
private lemma m4p : (0 : ℝ) < 4 := by norm_num
private lemma m4n : (0 : ℝ) ≤ 4 := m4p.le
private lemma hf_p : (0 : ℝ) < 1 / 2 := by norm_num
private lemma qt_p : (0 : ℝ) < 1 / 4 := by norm_num
private lemma pi_n : 0 ≤ πR := pi_pos.le
private lemma pi4p : 0 < πR / 4 := div_pos pi_pos m4p
private lemma sq3p : 0 < sqrt 3 := sqrt_pos.mpr m3p
private lemma s32n : 0 ≤ sqrt 3 / 2 := div_nonneg sq3p.le m2_nn
private lemma sq3sq : sqrt 3 ^ 2 = 3 := sq_sqrt m3p.le
private lemma sl0 {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ h ha two_ne_zero
private lemma cfin (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n
private lemma ldi {a b c : ℝ} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := le_div_iff₀ hc
private lemma dli {a b c : ℝ} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := div_le_iff₀ hc
private lemma rde (a b : ℝ) : dist a b = |a - b| := Real.dist_eq a b
private lemma sq3_ge1 : (1 : ℝ) ≤ sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
private lemma sq3_lt2 : sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
private lemma sq3_gt85 : (8 / 5 : ℝ) < sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
private lemma lsq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2
private lemma pi4_r2_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : (πR / 4) * r ^ 2 ≤ 1 / 2 :=
  (mul_le_mul ((div_le_one m4p).mpr pi_lt_four.le) (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg r) zero_le_one).trans
      (by norm_num)
private lemma mul_add1_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ a * (1 + b) :=
    le_mul_of_one_le_right ha (by linarith only [hb])
private lemma sub_eps_sq (ε : ℝ) : 1 - ε ≤ (1 - ε / 2) ^ 2 := by rw [sub_sq]; linarith only [sq_nonneg ε]
local macro "bp" : term => `(by positivity)
local macro "bl" : term => `(by linarith)
local macro "bo" : term => `(by omega)
local macro "br" : term => `(by ring)
local macro "lO" "[" ts:term,* "]" : tactic => `(tactic| linarith only [$ts,*])
local macro "bO" "[" ts:term,* "]" : term => `(by linarith only [$ts,*])
local macro "sO" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$ts,*])
local macro "dO" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| dsimp only [$ts,*])
private abbrev Fu {α : Type*} [Fintype α] : Finset α := Finset.univ
local notation "nF" => Nat.floor
local notation "cB" => Metric.closedBall
local notation "mPi" => Measure.pi
local notation "MS" => MeasurableSet
local notation "ofL" => ENNReal.ofReal_le_ofReal
local notation "tRl" => ENNReal.toReal_le_of_le_ofReal
local notation "tRn" => ENNReal.toReal_nonneg
local notation "fMu" => Finset.mem_univ
local notation "sMu" => Set.mem_univ
local notation "bNh" => Metric.ball_mem_nhds
local notation "fMp" => Finset.mem_filter.mp
local notation "fMpr" => Finset.mem_filter.mpr
local notation "eLe" => Real.exp_le_exp.mpr
local notation "sqn" => sq_nonneg
local notation "mnn" => mul_nonneg
local notation "mpos" => mul_pos
local notation "dnn" => div_nonneg
local notation "dpos" => div_pos
local notation "pwn" => pow_nonneg
local notation "odn" => one_div_nonneg.mpr
local notation "odp" => one_div_pos.mpr
local notation "sbn" => sub_nonneg.mpr
local notation "mBiI" => MeasurableSet.biInter (countable_toSet _)
local notation "mPiU" => MeasurableSet.univ_pi
local notation "sq3" => Real.sqrt 3
local notation "AC2π" => AddCircle (2 * Real.pi)
local notation "eI0" => AddCircle.equivIoc (1 : ℝ) 0
local notation "I01" => Ioc (0 : ℝ) 1
local notation "Ih1" => Ioc (-(1 / 2 : ℝ)) (1 / 2)
private abbrev F2 (a b : ℕ) := Fin a → Fin b → ℝ
local notation "Ic01" => Icc (0 : ℝ) 1
local notation "eIh" => equivIoc (1 : ℝ) (-(1 / 2 : ℝ))
local notation "en_" => exp_nonneg _
local notation "nnn_" => Nat.cast_nonneg _
local macro "TdTop " f:term:max : term => `(Tendsto $f atTop atTop)
local notation "zR" => (0 : ℝ)
local notation "oR" => (1 : ℝ)
local notation "tR" => (2 : ℝ)
private abbrev n1R (n : ℕ) : ℝ := ((n - 1 : ℕ) : ℝ)
local notation "π4" => (πR / 4)
local notation "π2" => (2 * πR)
local notation "s32" => (sq3 / 2)
local notation "hfR" => (1 / 2 : ℝ)
local notation "qtR" => (1 / 4 : ℝ)
local notation "mNT" => measure_ne_top _ _
local notation "mPr" => Set.mem_preimage
local notation "rAp" => Measure.restrict_apply
local notation "fSu" => Finset.subset_univ
local notation "sUv" => Set.univ
local notation "nCla" => Nat.ceil_lt_add_one
/-! ## Section 1: Shared Threshold Graphs, Flat Torus `𝕋^2`, & Measure Factorization -/
open Classical in
/-- Metric threshold graph `G(Ψ; r)` connecting distinct vertices at distance `≤ r`. -/
def threshGraph {V X : Type*} [PseudoMetricSpace X] (Ψ : V → X) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ dist (Ψ u) (Ψ v) ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
scoped instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
/-- Unit flat `2`-torus `𝕋^2 = PiLp 2 (Fin 2 → AddCircle 1)` with its `L^2` product metric. -/
abbrev Torus2 : Type := PiLp 2 (fun _ : Fin 2 => AddCircle oR)
private abbrev FnT (a : ℕ) := Fin a → Torus2
/-- Euclidean `2`-plane `EuclideanSpace ℝ (Fin 2)` used as the covering chart of `Torus2`. -/
abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Uniform Haar probability measure on `Torus2`. -/
noncomputable def torusMeas2 : Measure Torus2 := (mPi (fun _ : Fin 2 => (volume : Measure AC1))).map (WithLp.toLp 2)
scoped instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by simp [AddCircle.measure_univ]⟩
/-- `torusMeas2` is a probability measure on `Torus2`. -/
instance torusMeas2_isProbabilityMeasure : IsProbabilityMeasure torusMeas2 :=
  ⟨by unfold torusMeas2; rw [map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
/-- `n`-fold i.i.d. uniform point process measure on `Fin n → Torus2`. -/
noncomputable def rggMeasure (n : ℕ) : Measure (Fin n → Torus2) := mPi (fun _ : Fin n => torusMeas2)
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
    (volume : Measure AC1)) (mPi fun _ : Fin 2 => (volume : Measure AC1)) := measurePreserving_pi _ _ (fun i =>
    measurePreserving_add_left volume (a.ofLp i))
  have h_eq : (a + ·) ∘ (WithLp.toLp 2 : (Fin 2 → AC1) → Torus2) = WithLp.toLp 2 ∘ (fun x i => a.ofLp i + x i) :=
    funext fun _ => rfl
  refine ⟨(continuous_const_add a).measurable, ?_⟩; unfold torusMeas2
  rw [map_map (continuous_const_add a).measurable (WithLp.measurable_toLp 2 _), h_eq,
    ← map_map (WithLp.measurable_toLp 2 _) hpi.measurable, hpi.map_eq]
/-- Fundamental centered unit square `(-1/2, 1/2]^2 ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def centeredSq2 : Set Plane2 := {v | v 0 ∈ Ih1 ∧ v 1 ∈ Ih1}
/-- Measurability of `centeredSq2`. -/
theorem measurableSet_centeredSq2 : MS centeredSq2 := ((EuclideanSpace.proj 0).continuous.measurable
    measurableSet_Ioc).inter ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioc)
/-- Quotient covering map `Plane2 → Torus2` projecting each coordinate modulo `1`. -/
def toTorus2 (v : Plane2) : Torus2 := WithLp.toLp 2 (fun i => (v.ofLp i : AddCircle oR))
/-- `toTorus2` is continuous. -/
theorem continuous_toTorus2 : Continuous toTorus2 := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 =>
    AC1)).continuous.comp (continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj i).continuous)
/-- `toTorus2` is measurable. -/
@[fun_prop] theorem measurable_toTorus2 : Measurable toTorus2 := continuous_toTorus2.measurable
private lemma pi_restrict_Ioc_eq : ((mPi fun _ : Fin 2 => (volume : Measure ℝ)).restrict (upi fun _ : Fin 2 =>
    Ih1)) = mPi fun _ : Fin 2 => (volume.restrict Ih1) := by
  refine (pi_eq (μ := fun _ : Fin 2 => volume.restrict Ih1) fun s hs => ?_).symm
  have hinter : upi s ∩ upi (fun _ : Fin 2 => Ih1) = upi fun i => s i ∩ Ih1 := by
    ext x; sO [mem_inter_iff, Set.mem_pi, sMu, forall_const]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [rAp (mPiU hs), hinter, pi_pi]; exact prod_congr rfl fun i _ => by rw [rAp (hs i)]
/-- Restricting Lebesgue measure on `Plane2` to `centeredSq2` makes `toTorus2` measure-preserving into `torusMeas2`. -/
theorem measurePreserving_toTorus2 : MeasurePreserving toTorus2 (volume.restrict centeredSq2) torusMeas2 := by
  let I : Set ℝ := Ih1; let boxPi : Set (Fin 2 → ℝ) := upi fun _ => I
  have he1 : MeasurePreserving (WithLp.ofLp : Plane2 → Fin 2 → ℝ)
      (volume.restrict centeredSq2) (volume.restrict boxPi) := by
    let e := (MeasurableEquiv.toLp (2 : ℝ≥0∞) (Fin 2 → ℝ)).symm; refine ⟨WithLp.measurable_ofLp 2 _, ?_⟩; ext s hs
    rw [map_apply (WithLp.measurable_ofLp 2 _) hs, rAp ((WithLp.measurable_ofLp 2 _) hs), rAp hs]
    have hpre : (WithLp.ofLp ⁻¹' s) ∩ centeredSq2 = e ⁻¹' (s ∩ boxPi) := by
      ext v; sO [mem_inter_iff, mPr, centeredSq2, boxPi, I, mem_ofPred_eq, Set.mem_pi, sMu,
        forall_const, e, MeasurableEquiv.toLp_symm_apply]
      exact ⟨fun ⟨hv, h0, h1⟩ => ⟨hv, fun i => by fin_cases i <;> assumption⟩, fun ⟨hv, hw⟩ => ⟨hv, hw 0, hw 1⟩⟩
    have he_vol : MeasurePreserving e volume volume := (PiLp.volume_preserving_toLp (Fin 2)).symm
    rw [hpre, ← he_vol.measure_preimage (hs.inter (mPiU fun _ => measurableSet_Ioc)).nullMeasurableSet]
  have hq : MeasurePreserving (fun x : Fin 2 → ℝ => fun i => (x i : AC1))
      (volume.restrict boxPi) (mPi fun _ : Fin 2 => (volume : Measure AC1)) := by
    rw [show (volume.restrict boxPi : Measure (Fin 2 → ℝ)) =
        mPi fun _ : Fin 2 => volume.restrict I by simpa [volume_pi, boxPi, I] using pi_restrict_Ioc_eq]
    refine measurePreserving_pi _ _ fun _ => ?_; have hmk := AddCircle.measurePreserving_mk oR (-hfR)
    rwa [show (-hfR + 1) = 1 / 2 by ring] at hmk
  exact (⟨WithLp.measurable_toLp 2 _, rfl⟩ : MeasurePreserving (WithLp.toLp 2) _ torusMeas2).comp (hq.comp he1)
/-- For `v ∈ centeredSq2`, `‖toTorus2 v‖ = ‖v‖`. -/
theorem norm_toTorus2_eq_of_mem {v : Plane2} (hv : v ∈ centeredSq2) : ‖toTorus2 v‖ = ‖v‖ := by
  have hcoord : ∀ i : Fin 2, ‖(v i : AC1)‖ = ‖v i‖ := fun i => by
    have hi : v i ∈ Ih1 := by fin_cases i; exact hv.1; exact hv.2
    simpa [norm_eq_abs] using (AddCircle.norm_coe_eq_abs_iff oR one_ne_zero).mpr
      (by rw [abs_of_pos zero_lt_one]; exact abs_le.mpr ⟨hi.1.le, hi.2⟩)
  sO [toTorus2, PiLp.norm_eq_of_L2, hcoord]
/-- Preimage of `closedBall 0 r` inside `centeredSq2` equals its Euclidean counterpart. -/
theorem toTorus2_preimage_closedBall_zero (r : ℝ) :
    toTorus2 ⁻¹' cB (0 : Torus2) r ∩ centeredSq2 = cB (0 : Plane2) r ∩ centeredSq2 := by
  ext v; sO [mem_inter_iff, mPr, mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(norm_toTorus2_eq_of_mem h2) ▸ h1, h2⟩, fun ⟨h1, h2⟩ =>
    ⟨(norm_toTorus2_eq_of_mem h2).symm ▸ h1, h2⟩⟩
/-- Whenever `r < 1 / 2`, `closedBall 0 r ⊆ centeredSq2`. -/
theorem closedBall_zero_subset_centeredSq2 {r : ℝ} (hr : r < 1 / 2) : cB (0 : Plane2) r ⊆ centeredSq2 := fun v hv => by
  simp only [mem_closedBall, dist_zero_right] at hv
  have h0 := abs_lt.mp (((PiLp.norm_apply_le v 0).trans hv).trans_lt hr)
  have h1 := abs_lt.mp (((PiLp.norm_apply_le v 1).trans hv).trans_lt hr); exact ⟨⟨h0.1, h0.2.le⟩, ⟨h1.1, h1.2.le⟩⟩
/-- Exact torus disk measure `torusMeas2 (closedBall x r) = .ofReal (π * r^2)` for `0 ≤ r < 1/2`. -/
theorem torusMeas2_closedBall_eq (x : Torus2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    tM (cB x r) = ofR (πR * r ^ 2) := by
  have htrans : (x + ·) ⁻¹' cB x r = cB (0 : Torus2) r := by ext y; simp [mem_closedBall, dist_eq_norm]
  rw [← (torusMeas2_measurePreserving_add_left x).measure_preimage measurableSet_closedBall.nullMeasurableSet, htrans,
    ← measurePreserving_toTorus2.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    rAp (measurable_toTorus2 measurableSet_closedBall), toTorus2_preimage_closedBall_zero,
    inter_eq_left.mpr (closedBall_zero_subset_centeredSq2 hr), EuclideanSpace.volume_closedBall_fin_two,
    ← ofReal_pow hr0, ← ofReal_mul (sqn r), mul_comm]
/-- Canonical measurable inverse `liftPlane2 : Torus2 → Plane2` into `centeredSq2`. -/
noncomputable def liftPlane2 (y : Torus2) : Plane2 := WithLp.toLp 2 (fun i => ((eIh (y i) : _).1))
/-- Every lifted point `liftPlane2 y` lies in `centeredSq2`. -/
theorem liftPlane2_mem_centeredSq2 (y : Torus2) : liftPlane2 y ∈ centeredSq2 := by
  have h0 := (eIh (y 0)).2; have h1 := (eIh (y 1)).2
  exact ⟨⟨h0.1, by dsimp [liftPlane2]; linarith [h0.2]⟩, ⟨h1.1, by dsimp [liftPlane2]; linarith [h1.2]⟩⟩
/-- `toTorus2 ∘ liftPlane2 = id` identically on `Torus2`. -/
@[simp] theorem toTorus2_liftPlane2 (y : Torus2) : toTorus2 (liftPlane2 y) = y := by
  ext i; exact (eIh).symm_apply_apply (y i)
/-- `liftPlane2` is measurable. -/
@[fun_prop] theorem measurable_liftPlane2 : Measurable liftPlane2 := (WithLp.measurable_toLp 2 (Fin 2 →
    ℝ)).comp (measurable_pi_iff.mpr fun i => (measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc oR (-(1 /
    2 : ℝ))).measurable)).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => AC1) i).measurable))
/-- `liftPlane2` preserves `torusMeas2` into `volume.restrict centeredSq2`. -/
theorem measurePreserving_liftPlane2 : MeasurePreserving liftPlane2 torusMeas2 (volume.restrict centeredSq2) := by
  refine ⟨measurable_liftPlane2, ?_⟩; let e0 : Torus2 ≃ᵐ (Fin 2 → AC1) := (MeasurableEquiv.toLp 2 (Fin 2 → AC1)).symm
  have he0 : MeasurePreserving e0 tM (mPi fun _ : Fin 2 => (volume : Measure AC1)) :=
    ⟨e0.measurable, by unfold torusMeas2; rw [map_map e0.measurable (WithLp.measurable_toLp 2 _),
      show (e0 ∘ WithLp.toLp 2) = id from rfl, Measure.map_id]⟩
  let q1 : (Fin 2 → AC1) → (Fin 2 → ℝ) := fun x i => ((eIh (x i) : _).1)
  have hq1 : MeasurePreserving q1 (mPi fun _ : Fin 2 => (volume : Measure AC1))
      (mPi fun _ : Fin 2 => volume.restrict Ih1) := by
    refine measurePreserving_pi _ _ fun _ => ?_; have hm1 := measurePreserving_equivIoc oR (a := -hfR)
    have hm2 := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := -hfR) (b :=
      -hfR + 1))
    exact ⟨hm2.measurable.comp hm1.measurable, by
      rw [← show Ioc (-hfR) (-hfR + 1) = Ih1 by congr 1; ring]; exact (hm2.comp hm1).map_eq⟩
  let e2 : (Fin 2 → ℝ) ≃ᵐ Plane2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ); let boxPi : Set (Fin 2 → ℝ) := upi fun _ => Ih1
  have he2 : MeasurePreserving e2 (volume.restrict boxPi) (volume.restrict centeredSq2) := by
    refine ⟨e2.measurable, ?_⟩; ext s hs; rw [map_apply e2.measurable hs, rAp (e2.measurable hs), rAp hs]
    have hpre : e2 ⁻¹' s ∩ boxPi = e2 ⁻¹' (s ∩ centeredSq2) := by
      ext w; sO [mem_inter_iff, mPr, centeredSq2, boxPi, mem_ofPred_eq, Set.mem_pi, sMu, forall_const]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, h 0, h 1⟩, fun ⟨hw, h0, h1⟩ => ⟨hw, fun i => by fin_cases i <;> assumption⟩⟩
    rw [hpre, ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage (hs.inter
      measurableSet_centeredSq2).nullMeasurableSet]; rfl
  rw [show (mPi fun _ : Fin 2 => volume.restrict Ih1) = volume.restrict boxPi by
    simpa [volume_pi, boxPi] using pi_restrict_Ioc_eq.symm] at hq1
  exact (he2.comp (hq1.comp he0)).map_eq
/-- Any measurable `A ⊆ centeredSq2` whose `toTorus2`-image lies in `B` has `volume A ≤ torusMeas2 B`. -/
theorem volume_le_torusMeas2_of_toTorus2_mapsTo {A : Set Plane2} {B : Set Torus2} (hA_sub : A ⊆ centeredSq2) (hA_meas :
    MS A) (hmap : ∀ z ∈ A, toTorus2 z ∈ B) : volume A ≤ tM B := by
  calc volume A = (volume.restrict centeredSq2) A := by rw [rAp hA_meas, inter_eq_left.mpr hA_sub]
    _ = tM (liftPlane2 ⁻¹' A) := (measurePreserving_liftPlane2.measure_preimage hA_meas.nullMeasurableSet).symm
    _ ≤ tM B := measure_mono fun y hy => by simpa using hmap (liftPlane2 y) hy
/-- `toTorus2` is `1`-Lipschitz on `Plane2`. -/
theorem dist_toTorus2_le (z w : Plane2) : dist (toTorus2 z) (toTorus2 w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  have hsub : ((toTorus2 z - toTorus2 w) i) = ((z i - w i : ℝ) : AC1) := by simp [toTorus2, PiLp.sub_apply]
  have hle : ‖((z i - w i : ℝ) : AC1)‖ ≤ ‖(z - w) i‖ := by
    rw [AddCircle.norm_eq, norm_eq_abs]; sO [inv_one, one_mul, mul_one, PiLp.sub_apply]
    simpa only [Int.cast_zero, sub_zero] using round_le (z i - w i) 0
  rw [hsub]; exact sq_le_sq' (by linarith [norm_nonneg ((z i - w i : ℝ) : AC1)]) hle
/-- Upper bound `(1 - a)^m ≤ exp (-m * a)` for `0 ≤ a ≤ 1`. -/
theorem one_sub_pow_le_exp {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) : (1 - a) ^ m ≤ exp (-(↑m * a)) :=
    (plp bl (by linarith [add_one_le_exp (-a)] : 1 - a ≤ exp (-a)) m).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
/-- Lower bound `exp (-m * a - 2 * m * a^2) ≤ (1 - a)^m` for `0 ≤ a ≤ 1 / 2`. -/
theorem exp_le_one_sub_pow {a : ℝ} (_ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2) (m : ℕ) :
    exp (-(↑m * a) - 2 * ↑m * a ^ 2) ≤ (1 - a) ^ m := by
  have hpos : 0 < 1 - a := bl; have hrecip : (1 - a)⁻¹ ≤ exp (a / (1 - a)) := by
    rw [show (1 - a)⁻¹ = a / (1 - a) + 1 by field_simp; ring]; exact add_one_le_exp _
  have h1 : exp (-(a / (1 - a))) ≤ 1 - a := by
    rw [exp_neg]; exact (inv_anti₀ (inv_pos.mpr hpos) hrecip).trans_eq (inv_inv _)
  have hquad : a / (1 - a) ≤ a + 2 * a ^ 2 := (dli hpos).mpr (by
    rw [show (a + 2 * a ^ 2) * (1 - a) = a + a ^ 2 * (1 - 2 * a) by ring]
    exact le_add_of_nonneg_right (mnn (sqn a) (bl)))
  have hstep : exp (-a - 2 * a ^ 2) ≤ 1 - a := (eLe bl).trans h1
  exact (show exp (-(↑m * a) - 2 * ↑m * a ^ 2) = (exp (-a - 2 * a ^ 2)) ^ m by
    rw [← exp_nat_mul]; congr 1; ring).trans_le (plp en_ hstep m)
/-- Fractional negative power decay `(n : ℝ) ^ (-c) → 0` for `c > 0`. -/
lemma nat_rpow_neg_tendsto_zero {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := exists_nat_ge (1 / c)
  have hp1 : 1 ≤ p := by by_contra h; have : p = 0 := bo; subst this; simp at hp; linarith
  have hpc : 1 ≤ (p : ℝ) * c := by have := mmr hp hc.le; rwa [one_div_mul_cancel hc.ne'] at this
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (ε ^ p)⁻¹; refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 := le_trans (le_max_right N₀ 1) hn; have hn_pos := npos hn1
  have hpow_le : ((n : ℝ) ^ (-c)) ^ p ≤ (n : ℝ)⁻¹ := by
    rw [← rpow_natCast ((n : ℝ) ^ (-c)) p, ← rpow_mul hn_pos.le]
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith : -c * p ≤ -1)
  have hinv_lt : (n : ℝ)⁻¹ < ε ^ p := (inv_lt_comm₀ (pow_pos hε p) hn_pos).mp (lt_of_lt_of_le hN₀
    (cast_le (α := ℝ).mpr (le_trans (le_max_left N₀ 1) hn)))
  rw [rde, sub_zero, abs_of_nonneg (rpow_nonneg hn_pos.le _)]
  by_contra hle; push Not at hle; exact (plp hε.le hle p).not_gt (hpow_le.trans_lt hinv_lt)
/-- Polylogarithmic vs fractional-power decay `(log n)^k / n^c → 0` for any `k : ℕ`, `c > 0`. -/
theorem tendsto_log_pow_div_rpow_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (log ↑n) ^ k / (n : ℝ) ^ c) atTop (𝓝 0) := by
  by_cases hk0 : k = 0
  · subst hk0; sO [pow_zero, one_div]; exact (nat_rpow_neg_tendsto_zero hc).congr fun n => by
      by_cases hn0 : n = 0; · subst hn0; simp [zero_rpow hc.ne', zero_rpow (neg_ne_zero.mpr hc.ne')]
      · rw [rpow_neg (nnn n)]
  · let δ : ℝ := c / (2 * ↑k); have hδ : 0 < δ := dpos hc bp
    have hpow : Tendsto (fun n : ℕ => (1 / δ) ^ k * (n : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (nat_rpow_neg_tendsto_zero (by linarith : zR < c / 2))
    rw [Metric.tendsto_atTop] at hpow ⊢; intro ε hε; obtain ⟨N₀, hN₀⟩ := hpow ε hε
    refine ⟨max N₀ 1, fun n hn => ?_⟩; have hn1_n := le_trans (le_max_right N₀ 1) hn
    have hn1 : oR ≤ ↑n := by exact_mod_cast hn1_n
    have hn_pos := npos hn1_n; have hlog_le : log ↑n ≤ (1 / δ) * (n : ℝ) ^ δ := by
      have h1 : δ * log ↑n ≤ (n : ℝ) ^ δ := by
        rw [← Real.log_rpow hn_pos δ]; linarith [log_le_sub_one_of_pos (rpow_pos_of_pos hn_pos δ)]
      calc log ↑n = (1 / δ) * (δ * log ↑n) := by field_simp
        _ ≤ (1 / δ) * (n : ℝ) ^ δ := by gcongr
    have hkd : ↑k * δ = c / 2 := by dsimp [δ]; have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0; field_simp
    have hnum : (log ↑n) ^ k ≤ (1 / δ) ^ k * (n : ℝ) ^ (c / 2) := by
      rw [← show ((n : ℝ) ^ δ) ^ k = (n : ℝ) ^ (c / 2) by
        rw [← rpow_natCast ((n : ℝ) ^ δ) k, ← rpow_mul hn_pos.le, mul_comm, hkd], ← mul_pow]
      exact plp (log_nonneg hn1) hlog_le k
    have hfrac : (log ↑n) ^ k / (n : ℝ) ^ c ≤ (1 / δ) ^ k * (n : ℝ) ^ (-(c / 2)) :=
      (dvr hnum (rpow_pos_of_pos hn_pos c).le).trans_eq (by
        rw [div_eq_mul_inv, mul_assoc, ← rpow_neg hn_pos.le, ← rpow_add hn_pos, show c / 2 + -c = -(c / 2) by ring])
    have hm := hN₀ n (le_trans (le_max_left N₀ 1) hn)
    rw [rde, sub_zero, abs_of_nonneg (mnn (pwn (odn hδ.le) k) (rpow_nonneg hn_pos.le _))] at hm
    rw [rde, sub_zero, abs_of_nonneg (dnn (pwn (log_nonneg hn1) k) (rpow_pos_of_pos hn_pos c).le)]
    exact hfrac.trans_lt hm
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
  let Z : Ω → ℝ := fun ω => ∑ u : ι, (A u).indicator (1 : Ω → ℝ) ω; let I : Ω → ℝ := E0ᶜ.indicator (1 : Ω → ℝ)
  have hint_ind : ∀ (S : Set Ω), MS S → Integrable (S.indicator (1 : Ω → ℝ)) μ := fun S hS =>
    (integrable_const oR).indicator hS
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
    rw [h1, sum_congr rfl fun u _ => by rw [← add_sum_erase _ _ (fMu u), Set.inter_self], sum_add_distrib]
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
    · have ha_pos : 0 < a := lt_of_le_of_ne tRn (Ne.symm ha0)
      rw [show a ^ 2 * ∫ ω, Z ω ^ 2 ∂μ - 2 * a * b * b + b ^ 2 * a = a * (a * ∫ ω, Z ω ^ 2 ∂μ - b ^ 2) by ring] at hquad
      lO [(mul_nonneg_iff_of_pos_left ha_pos).mp hquad]
  have hcompl : (μ E0).toReal = 1 - a := by
    have h2 := congrArg ENNReal.toReal ((measure_add_measure_compl hmE0).trans measure_univ : μ E0 + μ E0ᶜ = 1)
    rw [toReal_add mNT mNT, toReal_one] at h2; linarith
  have ha1 : a ≤ 1 := tRl zero_le_one (by simpa using measure_mono (μ := μ) (Set.subset_univ E0ᶜ))
  have hZ2_0 : 0 ≤ ∫ ω, Z ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg (Z ω)
  have h1 := mul_le_mul_of_nonneg_left hcs (bl : 0 ≤ 2 - a)
  have h2 : (2 - a) * (a * ∫ ω, Z ω ^ 2 ∂μ) = ∫ ω, Z ω ^ 2 ∂μ - (1 - a) ^ 2 * ∫ ω, Z ω ^ 2 ∂μ := br
  have h3 : 0 ≤ (1 - a) ^ 2 * ∫ ω, Z ω ^ 2 ∂μ := mnn (sqn _) hZ2_0
  rw [hcompl, ldi (sq_pos_of_pos hsum_pos), ← hZ2_int]; linarith
/-- Any property of `threshGraph X (r X)` with measurable radius `r` is measurable. -/
lemma measurableSet_threshGraph_fun_pred {n : ℕ} {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace (Fin n → α)] {r : (Fin n → α) → ℝ} (hr : Measurable r)
    (P : SimpleGraph (Fin n) → Prop) : MS {X : Fin n → α | P (tG X (r X))} := by
  classical
  rw [show {X : Fin n → α | P (threshGraph X (r X))} =
      ⋃ G ∈ (Fu : Finset (SimpleGraph (Fin n))).filter P, {X : Fin n → α | threshGraph X (r X) = G} by
        ext X; simp]
  refine MeasurableSet.biUnion (countable_toSet _) fun G _ => ?_
  rw [show {X : Fin n → α | threshGraph X (r X) = G} = ⋂ u : Fin n, ⋂ v ∈ Finset.univ.erase u,
        if G.Adj u v then {X : Fin n → α | dist (X u) (X v) ≤ r X} else {X : Fin n → α | r X < dist (X u) (X v)} by
    ext X; sO [mem_ofPred_eq, mem_iInter, mem_erase, fMu, and_true]; exact ⟨fun hEq u v hvu =>
        by subst hEq; split_ifs with h; exact h.2; exact lt_of_not_ge fun hle => h ⟨hvu.symm, hle⟩, fun hall =>
          by ext u v; exact ⟨fun ⟨huv, hd⟩ => by_contra fun hna => by have hlt := hall u v huv.symm; simp [hna] at hlt;
                                                                       exact hlt.not_ge hd, fun hadj =>
          by have hle := hall u v (G.ne_of_adj hadj).symm; simp [hadj] at hle; exact ⟨G.ne_of_adj hadj, hle⟩⟩⟩]
  refine MeasurableSet.iInter fun u => mBiI fun v _ => ?_
  have hm : Measurable fun X : Fin n → α => dist (X u) (X v) := ((continuous_apply u).dist (continuous_apply
    v)).measurable
  split_ifs
  · exact measurableSet_le hm hr
  · exact measurableSet_lt hr hm
/-- Any property of a threshold graph `threshGraph X r` is measurable on `Fin n → α`. -/
lemma measurableSet_threshGraph_pred {n : ℕ} {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace
    (Fin n → α)] (r : ℝ) (P : SimpleGraph (Fin n) → Prop) : MS {X : Fin n → α | P (tG X r)} :=
    measurableSet_threshGraph_fun_pred measurable_const P
private lemma plane2_norm_sq (z : Plane2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, sq_sqrt (add_nonneg (sqn _) (sqn _))]; sO [norm_eq_abs, sq_abs]
private lemma prob_tendsto_one_of_compl {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n,
    IsProbabilityMeasure (μ n)] {E : ∀ n, Set (Ω n)} (hm : ∀ n, MS (E n)) (h0 : Tendsto (fun n =>
    (μ n (E n)ᶜ).toReal) atTop (𝓝 0)) : Tendsto (fun n => (μ n (E n)).toReal) atTop (𝓝 1) := by
  have hEq : ∀ n, (μ n (E n)).toReal = 1 - (μ n (E n)ᶜ).toReal := fun n => by
    have h1 := congrArg ENNReal.toReal ((measure_compl (hm n) (measure_ne_top (μ n) _)).trans (by rw [measure_univ]))
    rw [toReal_sub_of_le prob_le_one one_ne_top, toReal_one] at h1; linarith
  simp_rw [hEq]; simpa using tendsto_const_nhds.sub h0
private lemma lt_of_mem_ball_zero {x a : ℝ} (hx : 0 < x) (h : x ∈ ball zR a) : x < a := by
  simpa [rde, abs_of_pos hx] using h
/-- Binomial probability mass `C(m, k) p^k (1 - p)^{m - k}`. -/
def binomProb (m : ℕ) (p : ℝ) (k : ℕ) : ℝ := (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)
/-- Nonnegativity of `binomProb m p k` for `p ∈ [0, 1]`. -/
lemma binomProb_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ binomProb m p k := by
  unfold binomProb; exact mnn bp bp
/-- Exact binomial moment generating function identity. -/
lemma binom_mgf_eq (m : ℕ) (p t : ℝ) :
    ∑ k ∈ range (m + 1), binomProb m p k * exp (t * ↑k) = (p * exp t + (1 - p)) ^ m := by
  rw [add_pow]; refine sum_congr rfl fun k _ => ?_; rw [binomProb, mul_pow, ← exp_nat_mul, mul_comm ↑k t]; ring
private lemma binom_chernoff_exp_core (m : ℕ) {p t a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ℕ → Prop)
    (hP : ∀ k ∈ (range (m + 1)).filter P, 0 ≤ t * (↑k - a)) :
    ∑ k ∈ (range (m + 1)).filter P, binomProb m p k ≤ exp (-t * a + ↑m * p * (exp t - 1)) := by
  have h1 : ∀ k ∈ (range (m + 1)).filter P, binomProb m p k ≤ binomProb m p k * exp (t * (↑k - a)) :=
    fun k hk => le_mul_of_one_le_right (binomProb_nonneg m hp0 hp1 k) (one_le_exp (hP k hk))
  have h2 : ∑ k ∈ (range (m + 1)).filter P, binomProb m p k ≤ exp (-t * a) * (p * exp t + (1 - p)) ^ m := calc
    _ ≤ ∑ k ∈ (range (m + 1)).filter P, binomProb m p k * exp (t * (↑k - a)) := sum_le_sum h1
    _ ≤ ∑ k ∈ range (m + 1), binomProb m p k * exp (t * (↑k - a)) :=
          sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => mnn (binomProb_nonneg m hp0 hp1 k) en_
    _ = exp (-t * a) * ∑ k ∈ range (m + 1), binomProb m p k * exp (t * ↑k) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
          rw [show t * (↑k - a) = -t * a + t * ↑k by ring, exp_add]; ring
    _ = exp (-t * a) * (p * exp t + (1 - p)) ^ m := by rw [binom_mgf_eq]
  have h3 : p * exp t + (1 - p) ≤ exp (p * (exp t - 1)) := by linarith [add_one_le_exp (p * (exp t - 1))]
  have h3nn : 0 ≤ p * exp t + (1 - p) := add_nonneg bp (sbn hp1)
  calc _ ≤ exp (-t * a) * (exp (p * (exp t - 1))) ^ m := h2.trans (mml (plp h3nn h3 m) en_)
    _ = exp (-t * a + ↑m * p * (exp t - 1)) := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
/-- Exponential Markov/Chernoff upper tail for the binomial distribution. -/
lemma binom_chernoff_upper_exp (m : ℕ) {p t a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) : ∑ k ∈ (range (m +
    1)).filter (fun k : ℕ => a ≤ ↑k), binomProb m p k ≤ exp (-t * a + ↑m * p * (exp t - 1)) :=
    binom_chernoff_exp_core m hp0 hp1 _ fun _ hk => mnn ht (sbn (fMp hk).2)
private lemma exp_le_quad_small {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) : exp t ≤ 1 + t + (3 / 2 : ℝ) * t ^ 2 := by
  have hpos : 0 < 1 - t := bl; have hinv : exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (exp_pos t) hpos, ← exp_neg]; linarith [add_one_le_exp (-t)]
  exact hinv.trans ((inv_le_iff_one_le_mul₀' hpos).mpr (by
    rw [show (1 - t) * (1 + t + (3 / 2 : ℝ) * t ^ 2) = 1 + t ^ 2 / 2 * (1 - 3 * t) by ring]
    exact le_add_of_nonneg_right (mnn bp (bl))))
private lemma chernoff_q_u {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    -(δ / 3) * (1 + δ) + (exp (δ / 3) - 1) ≤ -(δ ^ 2 / 6) := by
  have hexp := exp_le_quad_small (dnn hδ0 m3p.le) bO[hδ1]; rw [div_pow] at hexp; rw [mul_add]; linarith
/-- Multiplicative binomial Chernoff upper tail for `δ ∈ [0, 1]`. -/
lemma binom_chernoff_upper (m : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (1 + δ) * (↑m * p) ≤ ↑k),
        binomProb m p k ≤ exp (-(δ ^ 2 * (↑m * p) / 6)) := by
  refine (binom_chernoff_upper_exp m hp0 hp1 (dnn hδ0 m3p.le)).trans (eLe ?_)
  have h2 := mmr (chernoff_q_u hδ0 hδ1) (mnn (nnn m) hp0)
  lO [h2, show -(δ / 3) * ((1 + δ) * (↑m * p)) + ↑m * p * (exp (δ / 3) - 1) =
    (-(δ / 3) * (1 + δ) + (exp (δ / 3) - 1)) * (↑m * p) by ring,
    show -(δ ^ 2 * (↑m * p) / 6) = -(δ ^ 2 / 6) * (↑m * p) by ring]
/-- Multiplicative binomial Chernoff lower tail for `δ ∈ [0, 1]`. -/
lemma binom_chernoff_lower (m : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => ↑k ≤ (1 - δ) * (↑m * p)),
        binomProb m p k ≤ exp (-(δ ^ 2 * (↑m * p) / 4)) := by
  set t := δ / 2; set a := (1 - δ) * (↑m * p); have ht : 0 ≤ t := dnn hδ0 m2_nn
  have hcore := binom_chernoff_exp_core (t := -t) (a := a) m hp0 hp1 (fun k => ↑k ≤ a)
    fun k hk => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) (sub_nonpos.mpr (fMp hk).2)
  refine hcore.trans (eLe ?_); have hexp_neg : exp (-t) ≤ 1 - t + t ^ 2 := by
    have hinv : exp (-t) ≤ (1 + t)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (bl) (bO[add_one_le_exp t])
    exact hinv.trans ((inv_le_iff_one_le_mul₀' (bl)).mpr (by
      rw [show (1 + t) * (1 - t + t ^ 2) = 1 + t ^ 3 by ring]; exact le_add_of_nonneg_right bp))
  have hmp := mnn (nnn m) hp0; have hq : t * (1 - δ) + (exp (-t) - 1) ≤ -(δ ^ 2 / 4) := by
    have h1 : (1 - t + t ^ 2) - 1 + t * (1 - δ) = -(δ ^ 2 / 4) := (by dsimp [t]; ring); linarith
  have h2 := mul_le_mul_of_nonneg_right hq hmp
  dsimp [a]; lO [h2, show - -t * ((1 - δ) * (↑m * p)) + ↑m * p * (exp (-t) - 1) =
    (t * (1 - δ) + (exp (-t) - 1)) * (↑m * p) by ring, show -(δ ^ 2 * (↑m * p) / 4) = -(δ ^ 2 / 4) * (↑m * p) by ring]
/-- Exact binomial distribution of a hit count under an `m`-fold i.i.d. product probability measure. -/
lemma pi_count_prob_eq_binom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) {A : Set
    Ω} (hmA : MS A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμA : μ A = ofR p) (P : ℕ → Prop) : (mPi fun _ =>
    μ) {X : Fin m → Ω | P #(Fu.filter fun i => X i ∈ A)} = ofR (∑ k ∈ (range (m + 1)).filter P, binomProb m p k) := by
  let cell (S : Finset (Fin m)) : Set (Fin m → Ω) := upi fun i => if i ∈ S then A else Aᶜ
  have hmcell : ∀ S, MS (cell S) := fun S => mPiU fun i => by split_ifs; exact hmA; exact hmA.compl
  have hpart : {X : Fin m → Ω | P #(Fu.filter fun i => X i ∈ A)} =
      ⋃ S ∈ (Fu : Finset (Finset (Fin m))).filter (fun S => P #S), cell S := by
    ext X; sO [mem_ofPred_eq, mem_iUnion, mem_filter, fMu, true_and, cell, Set.mem_pi, sMu, forall_true_left]
    refine ⟨fun hP => ⟨Fu.filter fun i => X i ∈ A, hP, fun i => by
      split_ifs with hi
      · exact (fMp hi).2
      · exact fun h => hi (fMpr ⟨fMu _, h⟩)⟩, fun ⟨S, hPS, hX⟩ => ?_⟩
    have hEq : (Fu.filter fun i => X i ∈ A) = S := by
      ext i; sO [mem_filter, fMu, true_and]; have hi := hX i; split_ifs at hi with h
      · exact ⟨fun _ => h, fun _ => hi⟩
      · exact ⟨fun hA => absurd hA hi, fun hS => absurd hS h⟩
    rwa [hEq]
  have hdisj : ((Fu.filter fun S : Finset (Fin m) => P #S : Finset (Finset (Fin m))) :
      Set (Finset (Fin m))).PairwiseDisjoint cell := fun S _ T _ hST => disjoint_left.mpr fun X hXS hXT => hST <| by
      ext i; have h1 := hXS i (sMu i); have h2 := hXT i (sMu i); dsimp only at h1 h2
      split_ifs at h1 h2 with hS hT hT
      · exact ⟨fun _ => hT, fun _ => hS⟩
      · exact absurd h1 h2
      · exact absurd h2 h1
      · exact ⟨fun h => absurd h hS, fun h => absurd h hT⟩
  have hmc : μ Aᶜ = ofR (1 - p) := by
    rw [measure_compl hmA (measure_ne_top μ _), measure_univ, hμA, ofReal_one.symm, ← ofReal_sub _ hp0]
  have hmeas_cell : ∀ S : Finset (Fin m), (mPi fun _ => μ) (cell S) = ofR (p ^ #S * (1 - p) ^ (m - #S)) := fun S => by
    rw [pi_pi, ← prod_filter_mul_prod_filter_not Fu (· ∈ S)]
    have h1 : ∏ i ∈ Fu.filter (· ∈ S), μ (if i ∈ S then A else Aᶜ) = ofR (p ^ #S) := by
      rw [show Fu.filter (· ∈ S) = S by ext; simp]
      have hf : ∀ i ∈ S, μ (if i ∈ S then A else Aᶜ) = ofR p := fun i hi => by simp [hi, hμA]
      rw [prod_congr rfl hf, prod_const, ofReal_pow hp0]
    have h2 : ∏ i ∈ Fu.filter (· ∉ S), μ (if i ∈ S then A else Aᶜ) = ofR ((1 - p) ^ (m - #S)) := by
      have hc : #(Fu.filter (· ∉ S)) = m - #S := by
        rw [show Fu.filter (· ∉ S) = Fu \ S by ext; simp, card_sdiff_of_subset (fSu _), card_univ, cfin]
      have hf : ∀ i ∈ Fu.filter (· ∉ S), μ (if i ∈ S then A else Aᶜ) = ofR (1 - p) :=
        fun i hi => by simp [(mem_filter.mp hi).2, hmc]
      rw [prod_congr rfl hf, prod_const, hc, ofReal_pow (sbn hp1)]
    rw [h1, h2, ← ofReal_mul (pwn hp0 _)]
  rw [hpart, measure_biUnion_finset hdisj fun S _ => hmcell S]; simp_rw [hmeas_cell]
  rw [← ofReal_sum_of_nonneg fun S _ => mnn (pwn hp0 _) (pwn (sbn hp1) _)]; congr 1
  rw [show (Fu.filter fun S : Finset (Fin m) => P #S) =
      ((range (m + 1)).filter P).biUnion (fun k => (Fu : Finset (Fin m)).powersetCard k) by
    ext S; sO [mem_filter, fMu, true_and, Finset.mem_biUnion, Finset.mem_range, mem_powersetCard, fSu]
    exact ⟨fun h => ⟨#S, ⟨Nat.lt_succ_of_le ((card_le_univ S).trans_eq (cfin m)), h⟩, rfl⟩,
      fun ⟨_, ⟨_, hk⟩, hSc⟩ => hSc ▸ hk⟩, Finset.sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], sum_const,
      card_powersetCard, card_univ, cfin, nsmul_eq_mul, binomProb]; ring
  · intro a _ b _ hab; exact Finset.disjoint_left.mpr fun S ha hb =>
      hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
/-- Product-measure Chernoff upper tail for `δ ∈ [0, 1]`. -/
lemma pi_count_upper_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) {A : Set Ω}
    (hmA : MS A) {p q δ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμA : μ A =
    ofR p) : (mPi fun _ => μ) {X : Fin m → Ω | (1 + δ) * (↑m * q) ≤ (#(Fu.filter fun i =>
    X i ∈ A) : ℝ)} ≤ ofR (exp (-(δ ^ 2 * (↑m * q) / 6))) := by
  rw [pi_count_prob_eq_binom μ m hmA hp0 (hpq.trans hq1) hμA (fun k : ℕ => (1 + δ) * (↑m * q) ≤ ↑k)]
  refine ofL ?_; have ht := dnn hδ0 m3p.le; refine (binom_chernoff_upper_exp m hp0 (hpq.trans hq1) ht).trans (eLe ?_)
  have hmp_le : ↑m * p * (exp (δ / 3) - 1) ≤ ↑m * q * (exp (δ / 3) - 1) := mmr (mml hpq (nnn m)) (sbn (one_le_exp ht))
  have h2 := mmr (chernoff_q_u hδ0 hδ1) (mnn (nnn m) (hp0.trans hpq))
  lO [h2, hmp_le, show -(δ / 3) * ((1 + δ) * (↑m * q)) + ↑m * q * (exp (δ / 3) - 1) =
    (-(δ / 3) * (1 + δ) + (exp (δ / 3) - 1)) * (↑m * q) by ring,
    show -(δ ^ 2 * (↑m * q) / 6) = -(δ ^ 2 / 6) * (↑m * q) by ring]
/-- Product-measure Chernoff lower tail for `δ ∈ [0, 1]`. -/
lemma pi_count_lower_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) {A : Set Ω}
    (hmA : MS A) {p q δ : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμA : μ A =
    ofR p) : (mPi fun _ => μ) {X : Fin m → Ω | (#(Fu.filter fun i => X i ∈ A) : ℝ) ≤ (1 - δ) * ((m : ℝ) *
    q)} ≤ ofR (exp (-(δ ^ 2 * (↑m * q) / 4))) := by
  have hp0 : 0 ≤ p := hq0.trans hqp
  rw [pi_count_prob_eq_binom μ m hmA hp0 hp1 hμA (fun k : ℕ => ↑k ≤ (1 - δ) * (↑m * q))]; refine ofL ?_
  have hsub : (range (m + 1)).filter (fun k : ℕ => ↑k ≤ (1 - δ) * (↑m * q)) ⊆ (range (m +
    1)).filter (fun k : ℕ => ↑k ≤ (1 - δ) * (↑m * p)) := fun k hk => fMpr ⟨(fMp hk).1,
    (fMp hk).2.trans (mml (mml hqp (nnn m)) (sbn hδ1))⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => binomProb_nonneg m hp0 hp1 k).trans ?_
  refine (binom_chernoff_lower m hp0 hp1 hδ0 hδ1).trans (eLe ?_)
  exact neg_le_neg (dvr (mml (mml hqp (nnn m)) (sqn δ)) m4n)
/-- Uniform probability measure on the `d`-dimensional unit cube `[0, 1]^d` with `ℓ_∞` metric. -/
noncomputable def unitCubeMeas (d : ℕ) : Measure (Fin d → ℝ) := mPi fun _ => (volume : Measure ℝ).restrict Ic01
/-- `unitCubeMeas d` is a probability measure on `Fin d → ℝ`. -/
instance unitCubeMeas_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (unitCubeMeas d) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict Ic01) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Icc]; norm_num⟩
  unfold unitCubeMeas; infer_instance
/-- Joint i.i.d. uniform measure of `n` points in `[0, 1]^d` (`ℓ_∞` metric). -/
noncomputable def cubeMeasure (n d : ℕ) : Measure (Fin n → Fin d → ℝ) := mPi fun _ => unitCubeMeas d
/-- `cubeMeasure n d` is a probability measure. -/
instance cubeMeasure_isProbabilityMeasure (n d : ℕ) : IsProbabilityMeasure (cubeMeasure n d) := by
  unfold cubeMeasure; infer_instance
/-- `ℓ_∞` random geometric graph on `Fin n` embedded in `[0, 1]^d` at threshold `r`. -/
def linfGraph {n d : ℕ} (X : Fin n → Fin d → ℝ) (r : ℝ) : SimpleGraph (Fin n) := threshGraph X r
/-- Minimum vertex degree of a finite simple graph on `Fin n` (`0` if `n = 0`). -/
noncomputable def minDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
    if h : 0 < n then Finset.inf' Fu (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun u => #(Fu.filter fun v =>
    G.Adj u v)) else 0
/-- Maximum vertex degree of a finite simple graph on `Fin n` (`0` if `n = 0`). -/
noncomputable def maxDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := sup Fu (fun u => #(Fu.filter fun v => G.Adj u v))
private noncomputable abbrev linfDeg {n d : ℕ} (X : F2 n d) (r : ℝ) (u : Fin n) : ℕ := #(Fu.filter fun v =>
    (linfGraph X r).Adj u v)
/-- Unit cube `[0, 1]^d` as a subset of `Fin d → ℝ`. -/
def unitBox (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Ic01
private lemma measurableSet_unitBox (d : ℕ) : MS (unitBox d) := mPiU fun _ => measurableSet_Icc
local notation "uM" => unitCubeMeas
local notation "cM" => cubeMeasure
local notation "lG" => linfGraph
local notation "mTG" => measurableSet_threshGraph_pred
private lemma unitCubeMeas_pi_Icc {d : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    uM d (upi fun _ => Icc a b) = ofR ((b - a) ^ d) := by
  rw [unitCubeMeas, pi_pi]
  have h1 : ∀ _ : Fin d, ((volume : Measure ℝ).restrict Ic01) (Icc a b) = ofR (b - a) := fun _ => by
    rw [rAp measurableSet_Icc, Icc_inter_Icc, max_eq_left ha0, min_eq_left hb1, volume_Icc]
  rw [prod_congr rfl fun i _ => h1 i, prod_const, card_univ, cfin, ofReal_pow (sbn hab)]
private lemma unitCubeMeas_unitBox (d : ℕ) : unitCubeMeas d (unitBox d) = 1 := by
  simpa [unitBox] using unitCubeMeas_pi_Icc (d := d) (a := 0) (b := 1) le_rfl zero_le_one le_rfl
/-- Exact volume of the `[0, 1]^d` intersection of an `ℓ_∞`-ball `Metric.closedBall x r`. -/
lemma unitCubeMeas_closedBall_eq {d : ℕ} (x : Fin d → ℝ) {r : ℝ} (hr0 : 0 ≤ r) : uM d (cB x r) = ofR (∏ i : Fin d,
    max 0 (min 1 (x i + r) - max 0 (x i - r))) := by
  have hpi : cB x r = upi (fun i : Fin d => Icc (x i - r) (x i + r)) := by
    ext y; sO [mem_closedBall, dist_pi_le_iff hr0, Set.mem_pi, sMu, true_implies, rde, abs_sub_le_iff, Set.mem_Icc]
    exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨bl, bl⟩, fun ⟨h1, h2⟩ => ⟨bl, bl⟩⟩
  rw [hpi, unitCubeMeas, pi_pi]
  have h1d : ∀ i : Fin d, ((volume : Measure ℝ).restrict Ic01) (Icc (x i - r) (x i + r)) =
      ofR (max 0 (min 1 (x i + r) - max 0 (x i - r))) := fun i => by
    rw [rAp measurableSet_Icc, Icc_inter_Icc, volume_Icc, max_comm (x i - r) 0, min_comm (x i + r) 1]
    by_cases h : max 0 (x i - r) ≤ min 1 (x i + r)
    · rw [max_eq_right (sbn h)]
    · push Not at h
      rw [max_eq_left (sub_nonpos.mpr h.le), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h.le), ofReal_zero]
  simp_rw [h1d]; rw [ofReal_prod_of_nonneg fun i _ => le_max_left 0 _]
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
    obtain ⟨h1, h2⟩ := hx i; rw [min_eq_right (by linarith : x i + r ≤ 1), max_eq_right (by linarith : 0 ≤ x i - r),
      show x i + r - (x i - r) = 2 * r by ring]; exact max_eq_right bl
  simp_rw [h1]; simp
private lemma unitCubeMeas_closedBall_corner_le {d : ℕ} {x : Fin d → ℝ} {r δ : ℝ} (hr0 : 0 ≤ r) (hδ0 : 0 ≤
    δ) (hx : ∀ i : Fin d, x i ∈ Icc 0 (δ * r)) : uM d (cB x r) ≤ ofR (((1 + δ) * r) ^ d) := by
  rw [unitCubeMeas_closedBall_eq x hr0]; refine ofL ?_
  have h1 : ∀ i : Fin d, max 0 (min 1 (x i + r) - max 0 (x i - r)) ≤ (1 + δ) * r := fun i =>
    max_le (mnn bO[hδ0] hr0) (by linarith [(hx i).2, min_le_right 1 (x i + r), le_max_left 0 (x i - r)])
  calc _ ≤ ∏ _i : Fin d, ((1 + δ) * r) := by gcongr with i _; exact h1 i
    _ = ((1 + δ) * r) ^ d := by simp
private def cubeSwap {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin ((n - 1) + 1) ≃ Fin n := (Equiv.swap (0 : Fin ((n - 1) +
    1)) ((finCongr bo).symm u)).trans (finCongr bo)
private lemma cubeSwap_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : cubeSwap hn u 0 = u := by simp [cubeSwap]
private noncomputable def cubeSwapEquiv {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) : (F2 n d) ≃ᵐ (Fin d →
    ℝ) × (Fin (n - 1) → Fin d → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ : Fin n =>
    Fin d → ℝ) (cubeSwap hn u)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 1) + 1) => Fin d → ℝ) 0)
private lemma cubeSwapEquiv_mp {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) : MeasurePreserving (cubeSwapEquiv (d :=
    d) hn u) (cM n d) ((uM d).prod (mPi fun _ : Fin (n - 1) => uM d)) := (measurePreserving_piFinSuccAbove
    (fun _ : Fin ((n - 1) + 1) => uM d) 0).comp (measurePreserving_piCongrLeft (fun _ : Fin n =>
    uM d) (cubeSwap hn u)).symm
private lemma cubeMeasure_deg_tail_le {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) {S : Set (Fin d → ℝ)} (hmS : MS S) (r : ℝ) (P :
    ℕ → Prop) (bound : ℝ≥0∞) (hsec_le : ∀ x ∈ S, (mPi fun _ : Fin (n - 1) => uM d) {Y : Fin (n - 1) → Fin d →
    ℝ | P #(Fu.filter fun i => Y i ∈ cB x r)} ≤ bound) : (cM n d) {X : F2 n d | X u ∈ S ∧
    P (linfDeg X r u)} ≤ uM d S * bound := by
  let eSwap := cubeSwap hn u; have he0 := cubeSwap_zero hn u
  let eqv := cubeSwapEquiv (d := d) hn u; have hmp := cubeSwapEquiv_mp (d := d) hn u; have hdeg_eq : ∀ X : F2 n d,
      linfDeg X r u = #(Fu.filter fun i : Fin (n - 1) => (eqv X).2 i ∈ cB (eqv X).1 r) := fun X => by
    refine (card_bij (fun i _ => eSwap i.succ) (fun i hi => ?_) (fun _ _ _ _ hab =>
      Fin.succ_injective _ (eSwap.injective hab)) (fun v hv => ?_)).symm
    · have hi' : dist (X (eSwap i.succ)) (X (eSwap 0)) ≤ r := (fMp hi).2; rw [he0, dist_comm] at hi'
      exact fMpr ⟨fMu _, by rw [← he0]; exact fun h => Fin.succ_ne_zero i (eSwap.injective h).symm, hi'⟩
    · obtain ⟨_, hne, hd⟩ := fMp hv; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (show eSwap.symm v ≠ 0 from fun h =>
        hne (by rw [← he0, ← h, Equiv.apply_symm_apply]))
      refine ⟨i, fMpr ⟨fMu _, ?_⟩, by rw [hi, Equiv.apply_symm_apply]⟩
      change dist (X (eSwap i.succ)) (X (eSwap 0)) ≤ r; rw [he0, hi, Equiv.apply_symm_apply, dist_comm]; exact hd
  let Q := {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) |
    p.1 ∈ S ∧ P #(Fu.filter fun i : Fin (n - 1) => p.2 i ∈ cB p.1 r)}
  have hmQ : MS Q := by
    rw [show Q = (S ×ˢ sUv) ∩ ⋃ T ∈ (Fu : Finset (Finset (Fin (n - 1)))).filter (fun T => P #T),
        ((⋂ i ∈ T, {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) | dist (p.2 i) p.1 ≤ r}) ∩
         (⋂ i ∈ Fu \ T, {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) | r < dist (p.2 i) p.1})) by
      ext ⟨x, Y⟩; sO [Q, mem_ofPred_eq, mem_inter_iff, Set.mem_prod, sMu, and_true, mem_iUnion,
        mem_filter, mem_iInter, Finset.mem_sdiff, mem_closedBall]
      refine and_congr_right fun _ => ⟨fun hP => ⟨Fu.filter fun i => dist (Y i) x ≤ r, ⟨fMu _, hP⟩,
        fun i hi => (mem_filter.mp hi).2, fun i hi => lt_of_not_ge fun hle => hi.2 (mem_filter.mpr ⟨fMu _,
        hle⟩)⟩, fun ⟨T, hPT, hin, hout⟩ => ?_⟩
      have hEq : (Fu.filter fun i => dist (Y i) x ≤ r) = T := by
        apply Finset.ext; intro i; rw [mem_filter]
        exact ⟨fun ⟨_, hd⟩ => by_contra fun hi => (hout i ⟨fMu _, hi⟩).not_ge hd, fun hi => ⟨fMu _, hin i hi⟩⟩
      rw [hEq]; exact hPT.2]
    exact (hmS.prod MeasurableSet.univ).inter <| MeasurableSet.biUnion (countable_toSet _) fun T _ =>
      (mBiI fun i _ => measurableSet_le (((measurable_pi_apply i).comp measurable_snd).dist
      measurable_fst) measurable_const).inter (mBiI fun i _ =>
      measurableSet_lt measurable_const (((measurable_pi_apply i).comp measurable_snd).dist measurable_fst))
  have hpre : {X : F2 n d | X u ∈ S ∧ P (linfDeg X r u)} = eqv ⁻¹' Q := by
    ext X; sO [mem_ofPred_eq, mPr, Q, hdeg_eq X]
    exact and_congr_left fun _ => by change X u ∈ S ↔ X (eSwap 0) ∈ S; rw [he0]
  rw [hpre, hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
  calc ∫⁻ x, (mPi fun _ : Fin (n - 1) => uM d) (Prod.mk x ⁻¹' Q) ∂uM d
      ≤ ∫⁻ x, S.indicator (fun _ => bound) x ∂uM d := by
        refine lintegral_mono fun x => ?_; by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' Q = {Y | P #(Fu.filter fun i =>
            Y i ∈ closedBall x r)} by ext Y; simp [Q, hx]]
          exact hsec_le x hx
        · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' Q = ∅ by ext Y; simp [Q, hx], measure_empty]
    _ = uM d S * bound := by rw [lintegral_indicator hmS, setLIntegral_const, mul_comm]
private lemma cubeMeasure_deg_union_tail {n d : ℕ} (hn : 1 ≤ n) {S : Set (Fin d → ℝ)} (hmS : MS S) (r : ℝ)
    (P : ℕ → Prop) {b : ℝ} (hsec : ∀ x ∈ S, (mPi fun _ : Fin (n - 1) => uM d) {Y : Fin (n - 1) → Fin d →
    ℝ | P #(Fu.filter fun i => Y i ∈ cB x r)} ≤ ofR b) : cM n d (⋃ u : Fin n, {X | X u ∈ S ∧ P (linfDeg X r u)}) ≤
    ofR (↑n * b) := by
  refine (measure_iUnion_fintype_le _ _).trans <| (sum_le_sum fun u _ => (cubeMeasure_deg_tail_le hn u hmS r P (ofR b)
    hsec).trans (by simpa using mul_le_mul_left (prob_le_one (μ := uM d) (s := S)) _)).trans_eq ?_
  rw [sum_const, card_univ, cfin, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_]
private lemma cubeMeasure_deg_union_upper {n d : ℕ} (hn : 1 ≤ n) {S : Set (Fin d → ℝ)} (hmS : MS S) {r q δ :
    ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hle : ∀ x ∈ S, uM d (cB x r) ≤ ofR q) : cM n d (⋃ u :
    Fin n, {X | X u ∈ S ∧ (1 + δ) * (↑(n - 1 : ℕ) * q) ≤ (linfDeg X r u : ℝ)}) ≤ ofR (↑n * exp (-(δ ^ 2 *
    (↑(n - 1 : ℕ) * q) / 6))) := cubeMeasure_deg_union_tail hn hmS r (fun k : ℕ => (1 + δ) * (n1R n *
    q) ≤ (k : ℝ)) fun x hx => pi_count_upper_le (uM d) (n - 1) measurableSet_closedBall tRn (tRl hq0 (hle x hx)) hq1 hδ0
    hδ1 (ofReal_toReal mNT).symm
private lemma cubeMeasure_deg_union_lower {n d : ℕ} (hn : 1 ≤ n) {S : Set (Fin d → ℝ)} (hmS : MS S) {r q δ :
    ℝ} (hq0 : 0 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hge : ∀ x ∈ S, ofR q ≤ uM d (cB x r)) : cM n d (⋃ u : Fin n,
    {X | X u ∈ S ∧ (linfDeg X r u : ℝ) ≤ (1 - δ) * (↑(n - 1 : ℕ) * q)}) ≤ ofR (↑n * exp (-(δ ^ 2 *
    (↑(n - 1 : ℕ) * q) / 4))) := cubeMeasure_deg_union_tail hn hmS r (fun k : ℕ => ↑k ≤ (1 - δ) *
    (n1R n * q)) fun x hx => pi_count_lower_le (uM d) (n - 1) measurableSet_closedBall hq0 ((toReal_ofReal
    hq0) ▸ toReal_mono mNT (hge x hx))
    (by simpa using toReal_mono one_ne_top (prob_le_one (μ := uM d) (s := cB x r))) hδ0 hδ1 (ofReal_toReal
    mNT).symm
private lemma tendsto_nat_mul_exp_neg_zero {f : ℕ → ℝ} (hf : TdTop (fun n : ℕ => f n / log ↑n)) {c :
    ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => ↑n * exp (-c * f n)) atTop (𝓝 0) := by
  refine squeeze_zero' (evfa fun n => mnn (nnn n) en_) ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hf.eventually_ge_atTop (2 / c)] with n hn hfn
  have hn1 : oR < n := (by exact_mod_cast (by omega : 1 < n)); have hL := log_pos hn1
  have hcf : 2 * log ↑n ≤ c * f n := by
    have h2 := mml ((ldi hL).mp hfn) hc.le; rw [show c * (2 / c * log ↑n) = 2 * log ↑n by field_simp] at h2; linarith
  calc ↑n * exp (-c * f n) ≤ ↑n * exp (-(2 * log ↑n)) := mml (eLe bl) (nnn n)
    _ = (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
        rw [exp_neg, show tR * log ↑n = ((2 : ℕ) : ℝ) * log ↑n from by rw [cast_ofNat],
          exp_nat_mul, exp_log (by linarith : zR < n)]
    _ = (n : ℝ)⁻¹ := by have hne : (n : ℝ) ≠ 0 := bl; rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
private lemma cubeMeasure_not_all_unitBox (n d : ℕ) : cM n d {X | ∃ u : Fin n, X u ∉ unitBox d} = 0 := by
  have hm : MS (upi (fun _ : Fin n => unitBox d)) := mPiU fun _ => measurableSet_unitBox d
  have hall : cM n d (upi (fun _ : Fin n => unitBox d)) = 1 := by
    rw [cubeMeasure, pi_pi]; exact Finset.prod_eq_one fun _ _ => unitCubeMeas_unitBox d
  have heq : {X : F2 n d | ∃ u : Fin n, X u ∉ unitBox d} = (upi (fun _ : Fin n => unitBox d))ᶜ := by ext X; simp
  rw [heq, measure_compl hm mNT, measure_univ, hall, tsub_self]
private lemma cubeMeasure_avoid_box_eq {n d : ℕ} {S : Set (Fin d → ℝ)} (hmS : MS S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hS : uM d S = ofR p) :
    cM n d {X | ∀ u, X u ∉ S} = ofR ((1 - p) ^ n) := by
  have hmc : uM d Sᶜ = ofR (1 - p) := by
    rw [measure_compl hmS mNT, measure_univ, hS, ofReal_one.symm, ← ofReal_sub _ hp0]
  rw [show {X : F2 n d | ∀ u, X u ∉ S} = upi (fun _ : Fin n => Sᶜ) by ext X; simp,
    cubeMeasure, pi_pi, prod_const, card_univ, cfin, hmc, ofReal_pow (sbn hp1)]
private lemma tendsto_sub_one_div_nat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - oR / ↑n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at h1; exact h1.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bo
    rw [cast_sub bo, cast_one]; field_simp)
private lemma tendsto_super_m1 {d : ℕ} {r : ℕ → ℝ} (hr_super : Tendsto (fun n => ↑n * r n ^ d /
    log ↑n) atTop atTop) : Tendsto (fun n => ↑(n - 1 : ℕ) * r n ^ d / log ↑n) atTop atTop :=
  (Tendsto.pos_mul_atTop zero_lt_one tendsto_sub_one_div_nat hr_super).congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bo; field_simp)
private lemma abs_div_sub_one_le {v M ε' ε : ℝ} (hM : 0 < M) (hε : ε' ≤ ε)
    (hlo : (1 - ε') * M ≤ v) (hhi : v ≤ (1 + ε') * M) : |v / M - 1| ≤ ε := by
  rw [abs_sub_le_iff]; constructor
  · rw [sub_le_iff_le_add, dli hM]; lO [hhi, mmr (bO[hε] : 1 + ε' ≤ 1 + ε) hM.le]
  · rw [sub_le_comm, ldi hM]; lO [hlo, mmr (bO[hε] : 1 - ε ≤ 1 - ε') hM.le]
private lemma cubeMeasure_union4_le {n d : ℕ} {A E1 E2 E3 : Set (F2 n d)} {b1 b2 b3 : ℝ} (hb1 : 0 ≤
    b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hsub : A ⊆ {X | ∃ u : Fin n, X u ∉ unitBox d} ∪ E1 ∪ E2 ∪ E3) (h1 : cM n d E1 ≤
    ofR b1) (h2 : cM n d E2 ≤ ofR b2) (h3 : cM n d E3 ≤ ofR b3) : (cM n d A).toReal ≤ b1 + b2 + b3 := by
  refine tRl bp <| (measure_mono hsub).trans <| ((measure_union_le _ _).trans <|
    add_le_add_left ((measure_union_le _ _).trans <| add_le_add_left (measure_union_le _ _) _) _).trans ?_
  rw [cubeMeasure_not_all_unitBox, zero_add]; exact (add_le_add (add_le_add h1 h2) h3).trans_eq
      (by rw [(ofReal_add hb1 hb2).symm, (ofReal_add (add_nonneg hb1 hb2) hb3).symm])
private lemma one_sub_eps_mul_le {n : ℕ} {ε' : ℝ} (hn0 : 0 < (n : ℝ)) (hε'12 : ε' ≤ 1 / 2)
    (hrat : 1 - ε' / 2 < ((n - 1 : ℕ) : ℝ) / n) : (1 - ε') * n ≤ (1 - ε' / 2) * ↑(n - 1 : ℕ) :=
  ((mmr (sub_eps_sq ε') hn0.le).trans_eq (by rw [sq, mul_assoc])).trans (mml ((lt_div_iff₀ hn0).mp hrat).le bO[hε'12])
private lemma appelRusso97_02_minDeg_conc {d : ℕ} (_hd : 1 ≤ d) {r : ℕ → ℝ} (hr_pos : ∀ᶠ n : ℕ in atTop,
    0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_super : Tendsto (fun n => ↑n * r n ^ d /
    log ↑n) atTop atTop) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => ((cM n d) {X : Fin n → Fin d →
    ℝ | |(minDeg (lG X (r n)) : ℝ) / (↑n * r n ^ d) - 1| ≤ ε}).toReal) atTop (𝓝 1) := by
  set ε' := min ε (1 / 2); have hε'0 : 0 < ε' := lt_min hε hf_p
  have hε'12 : ε' ≤ 1 / 2 := min_le_right _ _; have hε'le : ε' ≤ ε := min_le_left _ _
  set η  := min (1 / 2) (ε' / (4 * ↑(d + 1 : ℕ)))
  have hη0 : 0 < η := lt_min hf_p (dpos hε'0 (mpos m4p (npos (succ_pos d)))); have hη12 : η ≤ 1 / 2 := min_le_left _ _
  have hη_pow : (1 + η) * (1 + η) ^ d ≤ 1 + ε' / 2 := by
    have h1 : (1 + η) ^ (d + 1) ≤ exp (↑(d + 1) * η) := by
      rw [exp_nat_mul]; exact plp bl (by linarith [add_one_le_exp η]) (d + 1)
    have hd1 := npos (succ_pos d); have h3 : ↑(d + 1) * η ≤ ε' / 4 := by
      have hmul := mml (min_le_right (1 / 2) (ε' / (4 * ↑(d + 1 : ℕ)))) hd1.le
      rwa [show ↑(d + 1 : ℕ) * (ε' / (4 * ↑(d + 1 : ℕ))) = ε' / 4 by field_simp] at hmul
    have h2 := exp_le_quad_small (t := ↑(d + 1) * η) (mnn hd1.le hη0.le) bO[h3, hε'12]
    have hsq : (↑(d + 1) * η) ^ 2 ≤ (1 / 8) * (ε' / 4) := by
      rw [sq]; exact mul_le_mul bO[h3, hε'12] h3 (mnn hd1.le hη0.le) (by norm_num : zR < 1 / 8).le
    have h12 : (1 + η) * (1 + η) ^ d ≤ 1 + ↑(d + 1) * η + (3 / 2 : ℝ) * (↑(d + 1) * η) ^ 2 := by
      rw [← pow_succ']; exact h1.trans h2
    lO [h12, h3, hsq, hε'0]
  have hsuper_m1 := tendsto_super_m1 hr_super; have hnr_atTop : TdTop (fun n => ↑n * r n ^ d) := by
    have hL : TdTop (fun n : ℕ => log ↑n) := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (Tendsto.atTop_mul_atTop₀ hr_super hL).congr' (by
      filter_upwards [hL.eventually_gt_atTop 0] with n hLn; exact div_mul_cancel₀ _ hLn.ne')
  refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => mTG (r n) (fun G => |(minDeg G : ℝ) / ((n : ℝ) *
    r n ^ d) - 1| ≤ ε)) ?_
  let B (n : ℕ) : ℝ := ↑n * exp (-((ε' / 2) ^ 2 / 4) * (n1R n * r n ^ d)) + exp (-(η ^ d) * (↑n * r n ^ d)) +
    ↑n * exp (-(η ^ 2 / 6) * (n1R n * r n ^ d))
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => exp (-(η ^ d) * (↑n * r n ^ d))) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (show 0 < η ^ d
          by positivity) hnr_atTop))).congr
        fun n => by dsimp; rw [neg_mul]
    simpa [B] using ((tendsto_nat_mul_exp_neg_zero hsuper_m1 (dpos (sq_pos_of_pos (dpos hε'0 m2_pos)) m4p)).add h2).add
      (tendsto_nat_mul_exp_neg_zero hsuper_m1 (dpos (sq_pos_of_pos hη0) (by norm_num)))
  refine squeeze_zero' (evfa fun _ => tRn) ?_ hB0
  filter_upwards [eventually_ge_atTop 2, hr_pos, hr_zero.eventually (gt_mem_nhds qt_p),
    tendsto_sub_one_div_nat.eventually (lt_mem_nhds (show 1 - ε' / 2 < 1 by linarith))] with n hn hr0 hr14 hrat
  have hn0 : zR < n := (by exact_mod_cast (by omega : 0 < n)); have hnrd := mpos hn0 (pow_pos hr0 d)
  let Sc : Set (Fin d → ℝ) := upi fun _ => Icc zR (η * r n); have hmSc : MS Sc := mPiU fun _ => measurableSet_Icc
  have hr_eta : (1 + η) * r n ≤ 1 :=
      (mul_le_mul (bO[hη12] : 1 + η ≤ 3 / 2) hr14.le hr0.le (dnn m3p.le m2_nn)).trans (by norm_num)
  have hηr_le : η * r n ≤ 1 := bO[hr0, hr_eta]; have hSc_vol : uM d Sc = ofR ((η * r n) ^ d) := by
    simpa [Sc] using unitCubeMeas_pi_Icc (d := d) (a := 0) (b := η * r n) le_rfl bp hηr_le
  let Ebox : Set (F2 n d) := {X | ∃ u : Fin n, X u ∉ unitBox d}
  let Elo : Set (F2 n d) := ⋃ u : Fin n, {X | X u ∈ unitBox d ∧
    (linfDeg X (r n) u : ℝ) ≤ (1 - ε' / 2) * (n1R n * r n ^ d)}
  let EnoC : Set (F2 n d) := {X | ∀ u, X u ∉ Sc}; let EhiC : Set (F2 n d) := ⋃ u : Fin n, {X | X u ∈ Sc ∧
    (1 + η) * (n1R n * ((1 + η) * r n) ^ d) ≤ (linfDeg X (r n) u : ℝ)}
  have hsub : {X : F2 n d | |(minDeg (lG X (r n)) : ℝ) / (↑n * r n ^ d) - 1| ≤ ε}ᶜ ⊆ Ebox ∪ Elo ∪ EnoC ∪ EhiC := by
    intro X hX; by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨⟨⟨hnb, hnlo⟩, hnnoC⟩, hnhiC⟩ := hnot
    have hall_box : ∀ u, X u ∈ unitBox d := by by_contra h; push Not at h; exact hnb h
    have hdeg_lo : ∀ u : Fin n, (1 - ε') * (↑n * r n ^ d) ≤ (linfDeg X (r n) u : ℝ) := fun u => by
      have hgt : (1 - ε' / 2) * (n1R n * r n ^ d) < (linfDeg X (r n) u : ℝ) := by
        by_contra hle; push Not at hle; exact hnlo (mem_iUnion.mpr ⟨u, hall_box u, hle⟩)
      have hstep := one_sub_eps_mul_le hn0 hε'12 hrat; linarith [mmr hstep (pwn hr0.le d)]
    obtain ⟨u₀, hu₀C⟩ : ∃ u₀ : Fin n, X u₀ ∈ Sc := by by_contra h; push Not at h; exact hnnoC h
    have hdeg_hi : (linfDeg X (r n) u₀ : ℝ) ≤ (1 + ε') * (↑n * r n ^ d) := by
      have hlt : (linfDeg X (r n) u₀ : ℝ) < (1 + η) * (n1R n * ((1 + η) * r n) ^ d) := by
        by_contra hge; push Not at hge; exact hnhiC (mem_iUnion.mpr ⟨u₀, hu₀C, hge⟩)
      have hnm1 : n1R n ≤ ↑n := by exact_mod_cast Nat.sub_le n 1
      have hbd : (1 + η) * (n1R n * ((1 + η) * r n) ^ d) ≤ (1 + ε') * (↑n * r n ^ d) := by
        rw [mul_pow]; calc _ = ((1 + η) * (1 + η) ^ d) * (n1R n * r n ^ d) := br
          _ ≤ (1 + ε' / 2) * (↑n * r n ^ d) := by gcongr
          _ ≤ _ := mmr (bO[hε'0]) hnrd.le
      linarith
    have hpos : 0 < n := bo; have hmin_ge : (1 - ε') * (↑n * r n ^ d) ≤ (minDeg (lG X (r n)) : ℝ) := by
      sO [minDeg, hpos, ↓reduceDIte]
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) (linfDeg X (r n))
      rw [hu]; exact hdeg_lo u
    have hmin_le : (minDeg (lG X (r n)) : ℝ) ≤ (1 + ε') * (↑n * r n ^ d) := by
      sO [minDeg, hpos, ↓reduceDIte]
      exact le_trans (by exact_mod_cast Finset.inf'_le (f := linfDeg X (r n)) (fMu u₀)) hdeg_hi
    exact hX (abs_div_sub_one_le hnrd hε'le hmin_ge hmin_le)
  have hElo : cM n d Elo ≤ ofR (↑n * exp (-((ε' / 2) ^ 2 / 4) * (n1R n * r n ^ d))) := by
    simpa [show ((ε' / 2) ^ 2 * (n1R n * r n ^ d) / 4) = ((ε' / 2) ^ 2 / 4) * (n1R n *
      r n ^ d) by ring] using cubeMeasure_deg_union_lower (n := n) bo (measurableSet_unitBox d) (r := r n) (q :=
      r n ^ d) (δ := ε' / 2) bp bp bO[hε'12] fun x hx => (unitCubeMeas_closedBall_bounds hx hr0.le bO[hr14]).1
  have hEnoC : cM n d EnoC ≤ ofR (exp (-(η ^ d) * (↑n * r n ^ d))) := by
    rw [cubeMeasure_avoid_box_eq hmSc (pwn (mnn hη0.le hr0.le) d) (pow_le_one₀ (mnn hη0.le hr0.le) hηr_le) hSc_vol]
    refine ofL <| (one_sub_pow_le_exp (pwn (mnn hη0.le hr0.le) d) (pow_le_one₀ (mnn hη0.le hr0.le) hηr_le) n).trans ?_
    exact eLe (by rw [mul_pow]; lO [show -(↑n * (η ^ d * r n ^ d)) = -(η ^ d) * (↑n * r n ^ d) by ring])
  have hEhiC : cM n d EhiC ≤ ofR (↑n * exp (-(η ^ 2 / 6) * (n1R n * r n ^ d))) :=
    (cubeMeasure_deg_union_upper bo hmSc (pwn (mnn bO[hη0] hr0.le) d) (pow_le_one₀ (mnn bO[hη0] hr0.le) hr_eta) hη0.le
        bO[hη12] fun x hx => unitCubeMeas_closedBall_corner_le hr0.le hη0.le fun i => hx i (sMu i)).trans <|
    ofL <| mml (eLe (by
      have hpow : r n ^ d ≤ ((1 + η) * r n) ^ d := plp hr0.le ((mul_add1_le hr0.le hη0.le).trans_eq (mul_comm _ _)) d
      have hmul := mml (mml hpow (nnn (n - 1))) (dnn (sqn η) (by norm_num : zR ≤ 6))
      lO [hmul, show -(η ^ 2 * (n1R n * ((1 + η) * r n) ^ d) / 6) =
        -(η ^ 2 / 6 * (n1R n * ((1 + η) * r n) ^ d)) by ring, show -(η ^ 2 / 6) * (n1R n * r n ^ d) =
        -(η ^ 2 / 6 * (n1R n * r n ^ d)) by ring])) (nnn n)
  exact cubeMeasure_union4_le bp en_ bp hsub hElo hEnoC hEhiC
private lemma appelRusso97_02_maxDeg_conc {d : ℕ} (_hd : 1 ≤ d) {r : ℕ → ℝ} (hr_pos : ∀ᶠ n : ℕ in atTop,
    0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_super : Tendsto (fun n => ↑n * r n ^ d /
    log ↑n) atTop atTop) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => ((cM n d) {X : Fin n → Fin d →
    ℝ | |(maxDeg (lG X (r n)) : ℝ) / (↑n * (2 * r n) ^ d) - 1| ≤ ε}).toReal) atTop (𝓝 1) := by
  set ε' := min ε (1 / 2); have hε'0 : 0 < ε' := lt_min hε hf_p
  have hε'12 : ε' ≤ 1 / 2 := min_le_right _ _; have hε'le : ε' ≤ ε := min_le_left _ _
  have hsuper_m1 := tendsto_super_m1 hr_super
  refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => mTG (r n) (fun G => |(maxDeg G : ℝ) / ((n : ℝ) * (2 *
    r n) ^ d) - 1| ≤ ε)) ?_
  let B (n : ℕ) : ℝ := ↑n * exp (-(ε' ^ 2 / 6) * (n1R n * r n ^ d)) + exp (-(hfR ^ d) * ↑n) +
    ↑n * exp (-((ε' / 2) ^ 2 / 4) * (n1R n * r n ^ d))
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => exp (-(hfR ^ d) * ↑n)) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (pow_pos hf_p d) tendsto_natCast_atTop_atTop))).congr fun n => by dsimp; rw [neg_mul]
    simpa [B] using ((tendsto_nat_mul_exp_neg_zero hsuper_m1 (dpos (sq_pos_of_pos hε'0) (by norm_num))).add h2).add
      (tendsto_nat_mul_exp_neg_zero hsuper_m1 (dpos (sq_pos_of_pos (dpos hε'0 m2_pos)) m4p))
  refine squeeze_zero' (evfa fun _ => tRn) ?_ hB0
  filter_upwards [eventually_ge_atTop 2, hr_pos, hr_zero.eventually (gt_mem_nhds qt_p),
    tendsto_sub_one_div_nat.eventually (lt_mem_nhds (show 1 - ε' / 2 < 1 by linarith))] with n hn hr0 hr14 hrat
  have hn0 : zR < n := (by exact_mod_cast (by omega : 0 < n)); have hn2rd : 0 < ↑n * (2 * r n) ^ d :=
      mpos hn0 (pow_pos bp d)
  let Si : Set (Fin d → ℝ) := upi fun _ => Icc (r n) (1 - r n); have hmSi : MS Si := mPiU fun _ => measurableSet_Icc
  have hSi_vol : uM d Si = ofR ((1 - 2 * r n) ^ d) := by
    simpa [Si, sub_sub, ← two_mul] using unitCubeMeas_pi_Icc (d := d) (a := r n) (b := 1 - r n) hr0.le bl bl
  let Ebox : Set (F2 n d) := {X | ∃ u : Fin n, X u ∉ unitBox d}
  let Ehi : Set (F2 n d) := ⋃ u : Fin n, {X | X u ∈ unitBox d ∧
    (1 + ε') * (n1R n * (2 * r n) ^ d) ≤ (linfDeg X (r n) u : ℝ)}
  let EnoI : Set (F2 n d) := {X | ∀ u, X u ∉ Si}; let EloI : Set (F2 n d) := ⋃ u : Fin n, {X | X u ∈ Si ∧
    (linfDeg X (r n) u : ℝ) ≤ (1 - ε' / 2) * (n1R n * (2 * r n) ^ d)}
  have hsub : {X : F2 n d | |(maxDeg (lG X (r n)) : ℝ) / (↑n * (2 * r n) ^ d) - 1| ≤ ε}ᶜ ⊆
      Ebox ∪ Ehi ∪ EnoI ∪ EloI := by
    intro X hX; by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨⟨⟨hnb, hnhi⟩, hnnoI⟩, hnloI⟩ := hnot
    have hall_box : ∀ u, X u ∈ unitBox d := by by_contra h; push Not at h; exact hnb h
    have hdeg_hi : ∀ u : Fin n, (linfDeg X (r n) u : ℝ) ≤ (1 + ε') * (↑n * (2 * r n) ^ d) := fun u => by
      have hlt : (linfDeg X (r n) u : ℝ) < (1 + ε') * (n1R n * (2 * r n) ^ d) := by
        by_contra hge; push Not at hge; exact hnhi (mem_iUnion.mpr ⟨u, hall_box u, hge⟩)
      have hnm1 : n1R n ≤ ↑n := by exact_mod_cast Nat.sub_le n 1
      have : (1 + ε') * (n1R n * (2 * r n) ^ d) ≤ (1 + ε') * (↑n * (2 * r n) ^ d) := (by gcongr); linarith
    obtain ⟨u₀, hu₀I⟩ : ∃ u₀ : Fin n, X u₀ ∈ Si := by by_contra h; push Not at h; exact hnnoI h
    have hdeg_lo : (1 - ε') * (↑n * (2 * r n) ^ d) ≤ (linfDeg X (r n) u₀ : ℝ) := by
      have hgt : (1 - ε' / 2) * (n1R n * (2 * r n) ^ d) < (linfDeg X (r n) u₀ : ℝ) := by
        by_contra hle; push Not at hle; exact hnloI (mem_iUnion.mpr ⟨u₀, hu₀I, hle⟩)
      have hstep := one_sub_eps_mul_le hn0 hε'12 hrat; linarith [mmr hstep (pwn (mnn m2_nn hr0.le) d)]
    have hmax_le : (maxDeg (lG X (r n)) : ℝ) ≤ (1 + ε') * (↑n * (2 * r n) ^ d) := by
      obtain ⟨u, _, hu⟩ := exists_mem_eq_sup Fu (⟨⟨0, by omega⟩, fMu _⟩) (linfDeg X (r n))
      unfold maxDeg; rw [hu]; exact hdeg_hi u
    have hmax_ge : (1 - ε') * (↑n * (2 * r n) ^ d) ≤ (maxDeg (lG X (r n)) : ℝ) := hdeg_lo.trans
      (by exact_mod_cast le_sup (f := linfDeg X (r n)) (fMu u₀))
    exact hX (abs_div_sub_one_le hn2rd hε'le hmax_ge hmax_le)
  have hr_le_2r : r n ^ d ≤ (2 * r n) ^ d := plp hr0.le bl d
  have hEhi : cM n d Ehi ≤ ofR (↑n * exp (-(ε' ^ 2 / 6) * (n1R n * r n ^ d))) :=
    (cubeMeasure_deg_union_upper bo (measurableSet_unitBox d) bp (pow_le_one₀ bp bO[hr14]) hε'0.le
      (bO[hε'12]) fun x hx => (unitCubeMeas_closedBall_bounds hx hr0.le (bO[hr14])).2).trans <| ofL <| mml
      (eLe (by have h := mml (mml hr_le_2r (nnn (n - 1))) (dnn (sqn ε') (by norm_num : zR ≤ 6)); lO [h,
        show -(ε' ^ 2 * (n1R n * (2 * r n) ^ d) / 6) = -(ε' ^ 2 / 6 * (n1R n * (2 * r n) ^ d)) by ring,
        show -(ε' ^ 2 / 6) * (n1R n * r n ^ d) = -(ε' ^ 2 / 6 * (n1R n * r n ^ d)) by ring])) (nnn n)
  have hEnoI : cM n d EnoI ≤ ofR (exp (-(hfR ^ d) * ↑n)) := by
    have h12r0 : 0 ≤ 1 - 2 * r n := bO[hr14]
    rw [cubeMeasure_avoid_box_eq hmSi (pwn h12r0 d) (pow_le_one₀ h12r0 (bO[hr0])) hSi_vol]
    exact ofL <| (one_sub_pow_le_exp (pwn h12r0 d) (pow_le_one₀ h12r0 (bO[hr0])) n).trans <| eLe
      (by have h := mmr (plp hf_p.le (bO[hr14] : 1 / 2 ≤ 1 - 2 * r n) d) (nnn n); lO [h])
  have hEloI : cM n d EloI ≤ ofR (↑n * exp (-((ε' / 2) ^ 2 / 4) * (n1R n * r n ^ d))) :=
    (cubeMeasure_deg_union_lower bo hmSi bp bp bO[hε'12] fun x hx =>
      (unitCubeMeas_closedBall_interior_eq hr0.le fun i => hx i (sMu i)).ge).trans <| ofL <| mml (eLe (by
        have h := mml (mml hr_le_2r (nnn (n - 1))) (dnn (sqn (ε' / 2)) m4n); lO [h,
          show -((ε' / 2) ^ 2 * (n1R n * (2 * r n) ^ d) / 4) = -((ε' / 2) ^ 2 / 4 * (n1R n * (2 * r n) ^ d)) by ring,
          show -((ε' / 2) ^ 2 / 4) * (n1R n * r n ^ d) = -((ε' / 2) ^ 2 / 4 * (n1R n * r n ^ d)) by ring])) (nnn n)
  exact cubeMeasure_union4_le bp en_ bp hsub hEhi hEnoI hEloI
/-- **Appel–Russo '97/'02 `ℓ_∞` Minimum and Maximum Degree Concentration** in `[0, 1]^d` (`d ≥ 1`): whenever `r_n → 0`
and `n r_n^d / log n → ∞`, `δ_n / (n r_n^d) → 1` and `Δ_n / (n (2 r_n)^d) → 1` in probability under `cubeMeasure n d`.
-/
theorem appelRusso97_02_linf_degree_concentration {d : ℕ} (hd : 1 ≤ d) {r : ℕ → ℝ} (hr_pos : ∀ᶠ n : ℕ in atTop,
    0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_super : Tendsto (fun n => ↑n * r n ^ d /
    log ↑n) atTop atTop) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => ((cM n d) {X : Fin n → Fin d →
    ℝ | |(minDeg (lG X (r n)) : ℝ) / (↑n * r n ^ d) - 1| ≤ ε}).toReal) atTop (𝓝 1) ∧ Tendsto (fun n : ℕ =>
    ((cM n d) {X : Fin n → Fin d → ℝ | |(maxDeg (lG X (r n)) : ℝ) / (↑n * (2 * r n) ^ d) - 1| ≤ ε}).toReal) atTop
    (𝓝 1) := ⟨appelRusso97_02_minDeg_conc hd hr_pos hr_zero hr_super hε, appelRusso97_02_maxDeg_conc hd hr_pos hr_zero
    hr_super hε⟩
private lemma cubeMeasure_iso_prob {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) {r : ℝ} (hr0 : 0 ≤ r) (hr12 : r ≤ 1 / 2) :
    let Si : Set (Fin d → ℝ) := upi fun _ => Icc r (1 - r)
    cM n d {X | X u ∈ Si ∧ ∀ v, v ≠ u → r < dist (X u) (X v)} =
      ofR ((1 - 2 * r) ^ d * (1 - (2 * r) ^ d) ^ (n - 1)) := by
  intro Si; have hmSi : MS Si := mPiU fun _ => measurableSet_Icc; have hSi_vol : uM d Si = ofR ((1 - 2 * r) ^ d) := by
    simpa [Si, sub_sub, ← two_mul] using unitCubeMeas_pi_Icc (d := d) hr0 (by linarith : r ≤ 1 - r)
      (by linarith : 1 - r ≤ 1)
  let eSwap := cubeSwap hn u; have he0 := cubeSwap_zero hn u
  let eqv := cubeSwapEquiv (d := d) hn u; have hmp := cubeSwapEquiv_mp (d := d) hn u
  let Q : Set ((Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ)) := {p | p.1 ∈ Si ∧ ∀ i : Fin (n - 1), p.2 i ∉ cB p.1 r}
  have hmQ : MS Q := by
    rw [show Q = (Si ×ˢ sUv) ∩ ⋂ i : Fin (n - 1), {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) | r <
        dist (p.2 i) p.1} by
      ext ⟨x, Y⟩; simp [Q, mem_closedBall]]
    exact (hmSi.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (((measurable_pi_apply i).comp measurable_snd).dist measurable_fst))
  have hpre : {X : F2 n d | X u ∈ Si ∧ ∀ v, v ≠ u → r < dist (X u) (X v)} = eqv ⁻¹' Q := by
    ext X; sO [mem_ofPred_eq, mPr, Q, mem_closedBall, not_le]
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
        measure_compl measurableSet_closedBall mNT, measure_univ,
        unitCubeMeas_closedBall_interior_eq hr0 (fun i => hx i (sMu i)), ofReal_one.symm, ← ofReal_sub _ bp,
        ofReal_pow (sbn (pow_le_one₀ bp bl))]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' Q = ∅ by ext Y; simp [Q, hx], measure_empty]
  simp_rw [hsec]; rw [lintegral_indicator hmSi, setLIntegral_const, hSi_vol,
    ← ofReal_mul (pwn (sbn (pow_le_one₀ (mnn m2_nn hr0) bl)) _), mul_comm]
private lemma unitCubeMeas_ball_union_ge_half {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → ℝ} {r : ℝ} (hr0 : 0 < r) (_hr12 : r ≤
    1 / 2) (hx : ∀ i : Fin d, x i ∈ Icc r (1 - r)) (hy : ∀ i : Fin d, y i ∈ Icc r (1 - r)) (hdist : r <
    dist x y) : ofR ((3 / 2 : ℝ) * (2 * r) ^ d) ≤ uM d (cB x r ∪ cB y r) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, r < |x i₀ - y i₀| := by
    by_contra h; push Not at h; exact hdist.not_ge ((dist_pi_le_iff hr0.le).mpr fun i => by rw [rde]; exact h i)
  have hinter : uM d (cB x r ∩ cB y r) ≤ ofR (hfR * (2 * r) ^ d) := by
    have hpi : cB x r ∩ cB y r = upi (fun i : Fin d => Icc (max (x i - r) (y i - r)) (min (x i + r) (y i + r))) := by
      ext z; sO [mem_inter_iff, mem_closedBall, dist_pi_le_iff hr0.le, rde, abs_sub_le_iff, Set.mem_pi,
        sMu, true_implies, Set.mem_Icc, max_le_iff, le_min_iff]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨⟨by linarith [(h1 i).2], by linarith [(h2 i).2]⟩,
        ⟨by linarith [(h1 i).1], by linarith [(h2 i).1]⟩⟩, fun h => ⟨fun i => ⟨by linarith [(h i).2.1], by
        linarith [(h i).1.1]⟩, fun i => ⟨by linarith [(h i).2.2], by linarith [(h i).1.2]⟩⟩⟩
    rw [hpi, unitCubeMeas, pi_pi]; have hcoord : ∀ i : Fin d, ((volume : Measure ℝ).restrict Ic01)
        (Icc (max (x i - r) (y i - r)) (min (x i + r) (y i + r))) ≤ ofR (if i = i₀ then r else 2 * r) := fun i => by
      refine (Measure.restrict_apply_le _ _).trans ?_; rw [volume_Icc]; refine ofL ?_; split_ifs with hi
      · subst hi; rcases le_or_gt (x i) (y i) with hxy | hyx
        · rw [abs_sub_comm, abs_of_nonneg bl] at hi₀
          linarith [min_le_left (x i + r) (y i + r), le_max_right (x i - r) (y i - r)]
        · rw [abs_of_nonneg bl] at hi₀; linarith [min_le_right (x i + r) (y i + r), le_max_left (x i - r) (y i - r)]
      · linarith [min_le_left (x i + r) (y i + r), le_max_left (x i - r) (y i - r)]
    calc ∏ i : Fin d, _ ≤ ∏ i : Fin d, ofR (if i = i₀ then r else 2 * r) := Finset.prod_le_prod fun i _ => hcoord i
      _ = ofR (∏ i : Fin d, if i = i₀ then r else 2 * r) :=
          (ofReal_prod_of_nonneg fun i _ => by split_ifs; exact hr0.le; exact mnn m2_nn hr0.le).symm
      _ = ofR (hfR * (2 * r) ^ d) := by
          congr 1; have hrest : ∀ i ∈ Fu.erase i₀, (if i = i₀ then r else 2 * r) = 2 * r := fun i hi =>
            by simp [(mem_erase.mp hi).1]
          rw [← Finset.mul_prod_erase Fu _ (fMu i₀),
            show (if i₀ = i₀ then r else 2 * r) = r by simp, prod_congr rfl hrest, prod_const,
            card_erase_of_mem (fMu i₀), card_univ, cfin,
            show (2 * r) ^ d = (2 * r) * (2 * r) ^ (d - 1) by rw [← pow_succ']; congr 1; omega]; ring
  have hun : uM d (cB x r ∪ cB y r) + uM d (cB x r ∩ cB y r) = ofR ((2 * r) ^ d) + ofR ((2 * r) ^ d) := by
    rw [measure_union_add_inter _ measurableSet_closedBall, unitCubeMeas_closedBall_interior_eq hr0.le hx,
      unitCubeMeas_closedBall_interior_eq hr0.le hy]
  have htr := congrArg ENNReal.toReal hun; rw [toReal_add mNT mNT, toReal_add ofReal_ne_top ofReal_ne_top,
    toReal_ofReal (pwn (mnn m2_nn hr0.le) d)] at htr
  rw [← ofReal_toReal (measure_ne_top (unitCubeMeas d) _)];
      exact ofL (by linarith [tRl (mnn hf_p.le (pwn (mnn m2_nn hr0.le) d)) hinter])
private lemma cubeMeasure_two_iso_prob_le {n d : ℕ} (hd : 1 ≤ d) (_hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v)
    {r : ℝ} (hr0 : 0 < r) (hr14 : r ≤ 1 / 4) (h2p : 2 * (2 * r) ^ d ≤ 1) :
    let Si : Set (Fin d → ℝ) := upi fun _ => Icc r (1 - r)
    cM n d {X | (X u ∈ Si ∧ ∀ w, w ≠ u → r < dist (X u) (X w)) ∧ (X v ∈ Si ∧ ∀ w, w ≠ v → r < dist (X v) (X w))} ≤
      ofR ((1 - 2 * r) ^ (2 * d) * (1 - 2 * (2 * r) ^ d) ^ (n - 2) +
        tR ^ d * (2 * r) ^ d * (1 - (3 / 2 : ℝ) * (2 * r) ^ d) ^ (n - 2)) := by
  intro Si; set p := (2 * r) ^ d; have hp0 : 0 ≤ p := pwn bp d; have hmSi : MS Si := mPiU fun _ => measurableSet_Icc
  have hSi_vol : uM d Si = ofR ((1 - 2 * r) ^ d) := by
    simpa [Si, sub_sub, ← two_mul] using unitCubeMeas_pi_Icc (d := d) hr0.le (by linarith : r ≤ 1 - r)
      (by linarith : 1 - r ≤ 1)
  let S2 : Finset (Fin n) := {u, v}; have hS2c : #S2 = 2 := Finset.card_pair huv
  let e2 : Fin 2 ≃ S2 := Equiv.ofBijective (fun i => if i = 0 then ⟨u, by simp [S2]⟩ else ⟨v, by simp [S2]⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (Subtype.mk.inj h) huv |
          exact absurd (Subtype.mk.inj h).symm huv, by
      simp [hS2c]⟩)
  let eRest : Fin (n - 2) ≃ (Fu \ S2 : Finset (Fin n)) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_sdiff_of_subset (fSu _), card_univ, cfin, hS2c])).symm
  let eAll : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := (Equiv.sumCongr e2 (eRest.trans (Equiv.subtypeEquivRight fun x =>
      by simp))).trans (Equiv.Set.sumCompl (S2 : Set (Fin n)))
  let eqv := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Fin d → ℝ) eAll).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (n - 2) => Fin d → ℝ))
  have hmp : MeasurePreserving eqv (cM n d) ((mPi fun _ : Fin 2 => uM d).prod (mPi fun _ : Fin (n - 2) => uM d)) :=
    (measurePreserving_sumPiEquivProdPi _).comp (measurePreserving_piCongrLeft _ eAll).symm
  let Q : Set ((F2 2 d) × (Fin (n - 2) → Fin d → ℝ)) :=
    {q | q.1 0 ∈ Si ∧ q.1 1 ∈ Si ∧ r < dist (q.1 0) (q.1 1) ∧ ∀ i : Fin (n - 2), q.2 i ∉ cB (q.1 0) r ∪ cB (q.1 1) r}
  have hmQ : MS Q := by
    let f0 : (F2 2 d) × (Fin (n - 2) → Fin d → ℝ) → Fin d → ℝ := fun q => q.1 0
    let f1 : (F2 2 d) × (Fin (n - 2) → Fin d → ℝ) → Fin d → ℝ := fun q => q.1 1
    have hf0 : Measurable f0 := (measurable_pi_apply 0).comp measurable_fst;
        have hf1 : Measurable f1 := (measurable_pi_apply 1).comp measurable_fst
    rw [show Q = ({q | f0 q ∈ Si} ∩ {q | f1 q ∈ Si} ∩ {q | r < dist (f0 q) (f1 q)}) ∩
        ⋂ i : Fin (n - 2), ({q | r < dist (q.2 i) (f0 q)} ∩ {q | r < dist (q.2 i) (f1 q)}) by
          ext ⟨Y, Z⟩; simp [Q, f0, f1, mem_closedBall, and_assoc]]
    exact (((hmSi.preimage hf0).inter (hmSi.preimage hf1)).inter (measurableSet_lt measurable_const (hf0.dist
        hf1))).inter
      (MeasurableSet.iInter fun i => let fi := (measurable_pi_apply i).comp measurable_snd
        (measurableSet_lt measurable_const (fi.dist hf0)).inter (measurableSet_lt measurable_const (fi.dist hf1)))
  have hsub : {X : F2 n d | (X u ∈ Si ∧ ∀ w, w ≠ u → r < dist (X u) (X w)) ∧
        (X v ∈ Si ∧ ∀ w, w ≠ v → r < dist (X v) (X w))} ⊆ eqv ⁻¹' Q := by
    rintro X ⟨⟨huSi, huI⟩, ⟨hvSi, hvI⟩⟩; have h0 : (eqv X).1 0 = X u := rfl; have h1 : (eqv X).1 1 = X v := rfl
    refine ⟨h0 ▸ huSi, h1 ▸ hvSi, h0 ▸ h1 ▸ huI v huv.symm, fun i hmem => ?_⟩
    have hwi : (eqv X).2 i = X (eAll (Sum.inr i)) := rfl
    have hneS : eAll (Sum.inr i) ∉ S2 := (Finset.mem_sdiff.mp (eRest i).2).2; rcases hmem with hbu | hbv
    · rw [hwi, h0, mem_closedBall, dist_comm] at hbu; exact (huI _ fun h => hneS (by simp [S2, h])).not_ge hbu
    · rw [hwi, h1, mem_closedBall, dist_comm] at hbv; exact (hvI _ fun h => hneS (by simp [S2, h])).not_ge hbv
  refine (measure_mono hsub).trans ?_; rw [hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
  let Efar : Set (F2 2 d) := {Y | Y 0 ∈ Si ∧ Y 1 ∈ Si ∧ 2 * r < dist (Y 0) (Y 1)}
  let Emid : Set (F2 2 d) := {Y | Y 0 ∈ Si ∧ Y 1 ∈ Si ∧ r < dist (Y 0) (Y 1) ∧ dist (Y 0) (Y 1) ≤ 2 * r}
  have hm01 : MS ({Y : F2 2 d | Y 0 ∈ Si} ∩ {Y | Y 1 ∈ Si}) :=
      (hmSi.preimage (measurable_pi_apply 0)).inter (hmSi.preimage
    (measurable_pi_apply 1))
  have hmd01 : Measurable fun Y : F2 2 d => dist (Y 0) (Y 1) := (measurable_pi_apply 0).dist (measurable_pi_apply 1)
  have hmEfar : MS Efar :=
    by convert hm01.inter (measurableSet_lt (f := fun _ =>
        2 * r) measurable_const hmd01) using 1; ext Y; simp [Efar, and_assoc]
  have hmEmid : MS Emid :=
    by convert (hm01.inter (measurableSet_lt (f := fun _ =>
        r) measurable_const hmd01)).inter (measurableSet_le hmd01 (g := fun _ =>
        2 * r) measurable_const) using 1; ext Y; simp [Emid, and_assoc]
  have hsec : ∀ Y : F2 2 d, (mPi fun _ : Fin (n - 2) => uM d) (Prod.mk Y ⁻¹' Q) ≤
      Efar.indicator (fun _ => ofR ((1 - 2 * p) ^ (n - 2))) Y +
      Emid.indicator (fun _ => ofR ((1 - (3 / 2 : ℝ) * p) ^ (n - 2))) Y := fun Y => by
    by_cases hY : Y 0 ∈ Si ∧ Y 1 ∈ Si ∧ r < dist (Y 0) (Y 1)
    · rw [show Prod.mk Y ⁻¹' Q = upi (fun _ : Fin (n - 2) => (closedBall (Y 0) r ∪ closedBall (Y 1) r)ᶜ)
        by ext Z; simp [Q, hY], pi_pi, prod_const, card_univ, cfin,
        measure_compl (measurableSet_closedBall.union measurableSet_closedBall) mNT, measure_univ]
      have hstep : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ofR c ≤ uM d (cB (Y 0) r ∪ cB (Y 1) r) →
          (1 - uM d (cB (Y 0) r ∪ cB (Y 1) r)) ^ (n - 2) ≤ ofR ((1 - c) ^ (n - 2)) := fun hc0 hc1 hle =>
          by rw [ofReal_pow (sbn hc1)]; refine pow_le_pow_left' ?_ _; rw [ofReal_one.symm, ofReal_sub _ hc0]; exact
              tsub_le_tsub_left hle _
      by_cases hfar : 2 * r < dist (Y 0) (Y 1)
      · refine le_trans ?_ (le_add_right le_rfl); rw [indicator_of_mem (show Y ∈ Efar from ⟨hY.1, hY.2.1, hfar⟩)]
        refine hstep bp h2p (le_of_eq ?_)
        have hdisj : Disjoint (cB (Y 0) r) (cB (Y 1) r) := disjoint_left.mpr fun z hz0 hz1 =>
          hfar.not_ge ((dist_triangle (Y 0) z (Y 1)).trans
            (by rw [dist_comm (Y 0) z]; linarith [mem_closedBall.mp hz0, mem_closedBall.mp hz1]))
        rw [measure_union hdisj measurableSet_closedBall, unitCubeMeas_closedBall_interior_eq hr0.le (fun i =>
            hY.1 i (sMu i)),
          unitCubeMeas_closedBall_interior_eq hr0.le (fun i => hY.2.1 i (sMu i)), ← ofReal_add hp0 hp0, two_mul]
      · refine le_trans ?_ (le_add_left le_rfl)
        rw [indicator_of_mem (show Y ∈ Emid from ⟨hY.1, hY.2.1, hY.2.2, not_lt.mp hfar⟩)]
        exact hstep bp bl (unitCubeMeas_ball_union_ge_half hd hr0 bl (fun i => hY.1 i (sMu i)) (fun i =>
          hY.2.1 i (sMu i)) hY.2.2)
    · rw [show Prod.mk Y ⁻¹' Q = ∅
        by ext Z; sO [mPr, Q, Set.mem_empty_iff_false, iff_false]; exact fun h => hY ⟨h.1, h.2.1,
            h.2.2.1⟩, measure_empty]; exact bot_le
  have hEfar_le : (mPi fun _ : Fin 2 => uM d) Efar ≤ ofR ((1 - 2 * r) ^ (2 * d)) :=
    (measure_mono (show Efar ⊆ upi fun _ : Fin 2 => Si from fun Y hY i _ =>
        by fin_cases i; exact hY.1; exact hY.2.1)).trans_eq <| by
      rw [pi_pi, prod_const, card_univ, cfin, hSi_vol, ← ofReal_pow (pwn bl d), ← pow_mul, mul_comm d 2]
  have hEmid_le : (mPi fun _ : Fin 2 => uM d) Emid ≤ ofR (tR ^ d * p) := by
    let M2 : Set ((Fin d → ℝ) × (F2 1 d)) := {q | q.1 ∈ unitBox d ∧ dist (q.2 0) q.1 ≤ 2 * r}; have hmM2 : MS M2 := by
      rw [show M2 = {q : (Fin d → ℝ) × (F2 1 d) | q.1 ∈ unitBox d} ∩ {q | dist (q.2 0) q.1 ≤ 2 * r} by ext q; rfl]
      exact ((measurableSet_unitBox d).preimage measurable_fst).inter (measurableSet_le (((measurable_pi_apply 0).comp
        measurable_snd).dist measurable_fst) measurable_const)
    have hsubM : Emid ⊆ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Fin d → ℝ) 0 ⁻¹' M2 := fun Y hY => ⟨fun i _ =>
          by change 0 ≤ Y 0 i ∧ Y 0 i ≤ 1; exact ⟨by linarith [(hY.1 i (sMu i)).1], by linarith [(hY.1 i (sMu i)).2]⟩,
        by change dist (Y 1) (Y 0) ≤ 2 * r; rw [dist_comm]; exact hY.2.2.2⟩
    refine (measure_mono hsubM).trans ?_
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin 2 => unitCubeMeas d) 0).measure_preimage
      hmM2.nullMeasurableSet, Measure.prod_apply hmM2]
    refine (lintegral_mono fun x => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    by_cases hx : x ∈ unitBox d
    · rw [show Prod.mk x ⁻¹' M2 = upi (fun _ : Fin 1 => closedBall x (2 * r))
        by ext z; simp [M2, hx, mem_closedBall, Fin.forall_fin_one], pi_pi, prod_const, card_univ, cfin, pow_one]
      exact (unitCubeMeas_closedBall_bounds hx bp (bl : 2 * r ≤ 1 / 2)).2.trans_eq (by dO [p]; rw [← mul_pow])
    · rw [show Prod.mk x ⁻¹' M2 = ∅ by ext z; simp [M2, hx], measure_empty]; exact bot_le
  refine (lintegral_mono hsec).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hmEfar), lintegral_indicator hmEfar, setLIntegral_const,
    lintegral_indicator hmEmid, setLIntegral_const]
  refine (add_le_add (mul_le_mul_right hEfar_le _) (mul_le_mul_right hEmid_le _)).trans_eq ?_
  have h12p : 0 ≤ (1 - 2 * p) ^ (n - 2) := pwn (sbn h2p) _; have h132p : 0 ≤ (1 - (3 / 2 : ℝ) * p) ^ (n - 2) := pwn bl _
  rw [← ofReal_mul h12p, ← ofReal_mul h132p,
      ← ofReal_add (mnn h12p (pwn (sbn bl) _)) (mnn h132p (mnn (pwn m2_nn d) hp0)),
    mul_comm ((1 - 2 * p) ^ (n - 2)), mul_comm ((1 - (3 / 2 : ℝ) * p) ^ (n - 2))]
private lemma linf_grid_witness_connected {n d m : ℕ} {G : SimpleGraph (Fin n)} (w : (Fin d → Fin m) → Fin n)
    (hadj : ∀ c c' : Fin d → Fin m, (∀ i, |(c i : ℝ) - (c' i : ℝ)| ≤ 1) → G.Reachable (w c) (w c')) :
    ∀ c c', G.Reachable (w c) (w c') := by
  have hup : ∀ (k : ℕ) (c : Fin d → Fin m) (i : Fin d) (t : Fin m),
      (c i : ℕ) ≤ (t : ℕ) → (t : ℕ) - (c i : ℕ) ≤ k → G.Reachable (w c) (w (Function.update c i t)) := by
    intro k; induction k with
    | zero => intro c i t _ _; rw [show t = c i from Fin.ext bo, Function.update_eq_self]
    | succ k ih =>
      intro c i t h1 h2; by_cases hEq : (c i : ℕ) = (t : ℕ)
      · rw [show t = c i from Fin.ext hEq.symm, Function.update_eq_self]
      · let t' : Fin m := ⟨(c i : ℕ) + 1, by omega⟩
        have hrest := ih (Function.update c i t') i t (by dO [t']; sO [Function.update_self]; omega)
          (by dO [t']; sO [Function.update_self]; omega)
        rw [Function.update_idem] at hrest; refine (hadj c (Function.update c i t') fun j => ?_).trans hrest
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; dO [t']; rw [cast_add, cast_one, abs_le]; constructor <;> lO []
        · rw [Function.update_of_ne hj, sub_self, abs_zero]; exact zero_le_one
  have hstep : ∀ c i t, G.Reachable (w c) (w (Function.update c i t)) := fun c i t =>
    (le_total (c i : ℕ) (t : ℕ)).elim (fun hle => hup m c i t hle bo) fun hge => by
      have h := hup m (Function.update c i t) i (c i) (by rw [Function.update_self]; exact hge)
        (by rw [Function.update_self]; omega)
      rw [Function.update_idem, Function.update_eq_self] at h; exact h.symm
  intro c c'; suffices ∀ k c, #(Fu.filter fun i : Fin d => c i ≠ c' i) ≤ k → G.Reachable (w c) (w c') from
    this d c ((card_filter_le _ _).trans_eq (by rw [card_univ, cfin]))
  intro k; induction k with
  | zero => intro c hc; rw [show c = c' from funext fun i => by_contra fun hne =>
      Nat.not_lt.mpr hc (card_pos.mpr ⟨i, fMpr ⟨fMu i, hne⟩⟩)]
  | succ k ih =>
    intro c hc; by_cases h0 : #(Fu.filter fun i : Fin d => c i ≠ c' i) = 0
    · exact ih c bo
    · obtain ⟨i₀, hi₀⟩ := card_pos.mp (Nat.pos_of_ne_zero h0); let c1 := Function.update c i₀ (c' i₀)
      have := (Finset.card_le_card (show (Fu.filter fun i => c1 i ≠ c' i) ⊆ (Fu.filter fun i =>
          c i ≠ c' i).erase i₀ from
        fun i hi => let hni := (fMp hi).2;
            let hii : i ≠ i₀ := fun h => hni (by rw [h]; dO [c1]; rw [Function.update_self])
          mem_erase.mpr ⟨hii, fMpr ⟨fMu _,
              by dsimp only [c1] at hni; rwa [Function.update_of_ne hii] at hni⟩⟩)).trans_eq
        (card_erase_of_mem hi₀)
      exact (hstep c i₀ (c' i₀)).trans (ih c1 bo)
private lemma appelRusso97_02_linf_connected {d : ℕ} (_hd : 1 ≤ d) {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop,
    0 < r n ∧ r n ≤ 1 / 2)
    (hsuper : Tendsto (fun n => ↑n * (r n / 3) ^ d - ↑d * log (3 / r n)) atTop atTop) :
    Tendsto (fun n => ((cM n d) {X : F2 n d | (lG X (r n)).Connected}).toReal) atTop (𝓝 1) := by
  refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => mTG (r n) (fun G => G.Connected)) ?_
  refine squeeze_zero' (evfa fun _ => tRn) ?_ (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsuper))
  filter_upwards [eventually_ge_atTop 1, hr] with n hn ⟨hr0, hr12⟩; let m : ℕ := Nat.ceil (2 / r n)
  have hm_ge : 4 ≤ m := by exact_mod_cast ((ldi hr0).mpr bO[hr12] : (4 : ℝ) ≤ 2 / r n).trans (Nat.le_ceil _)
  have hm0 : zR < m := npos bo; have hm_le : ↑m ≤ 3 / r n :=
    bO[nCla (dnn m2_nn hr0.le), ((ldi hr0).mpr bO[hr12] : oR ≤ 1 / r n), show 2 / r n + 1 / r n = 3 / r n by ring]
  have hinv_le : oR / m ≤ r n / 2 := by rw [div_le_div_iff₀ hm0 m2_pos]; lO [(dli hr0).mp (Nat.le_ceil (2 / r n))]
  have hinv_ge : r n / 3 ≤ oR / m := by rw [div_le_div_iff₀ m3p hm0]; lO [(ldi hr0).mp hm_le]
  let subcube (c : Fin d → Fin m) : Set (Fin d → ℝ) := upi fun i => Icc ((c i : ℝ) / m) (((c i : ℝ) + 1) / m)
  have hm_sc : ∀ c, MS (subcube c) := fun c => mPiU fun _ => measurableSet_Icc
  have hsc_vol : ∀ c, uM d (subcube c) = ofR ((1 / ↑m) ^ d) := fun c => by
    rw [unitCubeMeas, pi_pi]; have h1 : ∀ i : Fin d, ((volume : Measure ℝ).restrict Ic01)
        (Icc ((c i : ℝ) / m) (((c i : ℝ) + 1) / m)) = ofR (1 / ↑m) := fun i => by
      rw [rAp measurableSet_Icc, Icc_inter_Icc, max_eq_left (dnn nnn_ hm0.le),
        min_eq_left ((div_le_one hm0).mpr (by exact_mod_cast (c i).2)), volume_Icc]; congr 1; ring
    simp_rw [h1]; rw [prod_const, card_univ, cfin, ofReal_pow (odn hm0.le)]
  let Ebox : Set (F2 n d) := {X | ∃ u : Fin n, X u ∉ unitBox d}
  let Eempty : Set (F2 n d) := ⋃ c : Fin d → Fin m, {X | ∀ u, X u ∉ subcube c}
  have hsub : {X : F2 n d | (lG X (r n)).Connected}ᶜ ⊆ Ebox ∪ Eempty := by
    intro X hX; by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨hnb, hne⟩ := hnot
    have hall_box : ∀ u, X u ∈ unitBox d := by by_contra h; push Not at h; exact hnb h
    choose w hw using fun c : Fin d → Fin m => by
      show ∃ u : Fin n, X u ∈ subcube c; by_contra h; push Not at h; exact hne (mem_iUnion.mpr ⟨c, h⟩)
    have hadj_sc : ∀ c c' : Fin d → Fin m, (∀ i, |(c i : ℝ) - (c' i : ℝ)| ≤ 1) →
        (lG X (r n)).Reachable (w c) (w c') := fun c c' hcc => by
      by_cases hEq : w c = w c'
      · rw [hEq]
      · refine ⟨.cons ⟨hEq, (dist_pi_le_iff hr0.le).mpr fun i => ?_⟩ .nil⟩; rw [rde, abs_sub_le_iff]
        have h1 := hw c i (sMu i); have h2 := hw c' i (sMu i); have h3 := abs_sub_le_iff.mp (hcc i)
        have h12 : ∀ a b : Fin d → Fin m, X (w a) i ∈ Icc ((a i : ℝ) / m) (((a i : ℝ) + 1) / m) →
            X (w b) i ∈ Icc ((b i : ℝ) / m) (((b i : ℝ) +
                1) / m) → (a i : ℝ) - (b i : ℝ) ≤ 1 → X (w a) i - X (w b) i ≤ r n := fun a b ha hb hab =>
              bO[ha.2, hb.1, show ((a i : ℝ) + 1) / m - (b i : ℝ) / m = ((a i : ℝ) - (b i : ℝ) + 1) / m by ring,
            dvr (bO[hab] : (a i : ℝ) - (b i : ℝ) + 1 ≤ 2) hm0.le, div_eq_mul_one_div tR m, hinv_le]
        exact ⟨h12 c c' h1 h2 h3.1, h12 c' c h2 h1 h3.2⟩
    have hreach_all := linf_grid_witness_connected w hadj_sc
    have hto_cell : ∀ u : Fin n, ∃ c : Fin d → Fin m, (lG X (r n)).Reachable u (w c) := fun u => by
      let c : Fin d → Fin m := fun i => ⟨min (m - 1) ⌊↑m * X u i⌋₊, by omega⟩
      refine ⟨c, ?_⟩; have huc : X u ∈ subcube c := fun i _ => by
        obtain ⟨h0, h1⟩ := hall_box u i (sMu i); dO [subcube]; by_cases hlt : ⌊↑m * X u i⌋₊ < m
        · rw [show (c i : ℕ) = ⌊↑m * X u i⌋₊ from Nat.min_eq_right bo]
          exact ⟨(dli hm0).mpr (by rw [mul_comm (X u i) ↑m]; exact Nat.floor_le (mnn hm0.le h0)),
            (ldi hm0).mpr (by rw [mul_comm (X u i) ↑m]; exact (lt_floor_add_one _).le)⟩
        · rw [show (c i : ℕ) = m - 1 from Nat.min_eq_left bo, cast_sub (by omega : 1 ≤ m)]
          exact ⟨(dli hm0).mpr bO[(Nat.le_floor_iff (mnn hm0.le h0)).mp (not_lt.mp hlt)],
            by rw [show ((m : ℝ) - (1 : ℕ) + 1) = m by push_cast; ring, div_self hm0.ne']; exact h1⟩
      by_cases hEq : u = w c; · rw [hEq]
      · refine ⟨.cons ⟨hEq, (dist_pi_le_iff hr0.le).mpr fun i => ?_⟩ .nil⟩
        rw [rde, abs_sub_le_iff]; have h1 := huc i (sMu i); have h2 := hw c i (sMu i)
        have hdiff : (((c i : ℝ) + 1) / m) - ((c i : ℝ) / m) = 1 / m := br
        exact ⟨bO[h1.2, h2.1, hdiff, hinv_le, hr0], bO[h2.2, h1.1, hdiff, hinv_le, hr0]⟩
    apply hX; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => let ⟨cu, hru⟩ := hto_cell u; let ⟨cv, hrv⟩ := hto_cell v;
        hru.trans ((hreach_all cu cv).trans hrv.symm)⟩
  have hm1_nn : 0 ≤ (1 / (m : ℝ)) ^ d := pwn (odn hm0.le) d; have h1m1 : (1 / (m : ℝ)) ^ d ≤ 1 :=
      pow_le_one₀ (odn hm0.le) ((div_le_one hm0).mpr (by exact_mod_cast (by omega : 1 ≤ m)))
  have hEempty : cM n d Eempty ≤ ofR (exp (-(↑n * (r n / 3) ^ d - ↑d * log (3 / r n)))) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    simp_rw [show ∀ c : Fin d → Fin m, cubeMeasure n d {X | ∀ u, X u ∉ subcube c} = ofR ((1 - (1 /
      (m : ℝ)) ^ d) ^ n) from fun c => cubeMeasure_avoid_box_eq (hm_sc c) hm1_nn h1m1 (hsc_vol c)]
    rw [sum_const, card_univ, Fintype.card_fun, cfin, cfin, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_]
    refine ofL ?_; have hmd : ((m ^ d : ℕ) : ℝ) = exp (↑d * log ↑m) := by rw [cast_pow, exp_nat_mul, exp_log hm0]
    exact (mml (one_sub_pow_le_exp hm1_nn h1m1 n) nnn_).trans <|
      (by rw [hmd, ← exp_add, sub_eq_add_neg] : _ = exp (↑d * log ↑m - ↑n * (1 / (m : ℝ)) ^
           d)).trans_le <| eLe bO[mml (log_le_log hm0 hm_le) (nnn d), mml (plp (dnn hr0.le m3p.le) hinv_ge d) (nnn n)]
  exact tRl en_ (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (by rw [cubeMeasure_not_all_unitBox, zero_add]; exact hEempty))
private lemma appelRusso97_02_linf_disconnected {d : ℕ} (hd : 1 ≤ d) {r c : ℕ → ℝ} (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hr_zero : Tendsto r atTop (𝓝 0)) (hc : TdTop c)
    (hsub_c : ∀ᶠ n in atTop, ↑n * (2 * r n) ^ d ≤ log ↑n - c n) :
    Tendsto (fun n => ((cM n d) {X : F2 n d | ¬ (lG X (r n)).Connected}).toReal) atTop (𝓝 1) := by
  refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => (mTG (r n) _).compl) ?_
  have h2r : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by simpa using hr_zero.const_mul 2
  have hpow_zero : Tendsto (fun n => (2 * r n) ^ d) atTop (𝓝 0) :=
    by simpa [zero_pow (by omega : d ≠ 0)] using h2r.pow d
  have h1_2r : Tendsto (fun n => (1 - 2 * r n) ^ d) atTop (𝓝 1) :=
    by simpa using (show Tendsto (fun n => 1 - 2 * r n) atTop (𝓝 1) by simpa using tendsto_const_nhds.sub h2r).pow d
  have hinv_zero : Tendsto (fun n => (1 - (2 * r n) ^ d)⁻¹ ^ 2 - 1) atTop (𝓝 0) := by
    simpa using (((show Tendsto (fun n => 1 - (2 * r n) ^ d) atTop (𝓝 1)
      by simpa using tendsto_const_nhds.sub hpow_zero).inv₀ one_ne_zero).pow 2).sub (tendsto_const_nhds (x := oR))
  have hlog_sqrt : Tendsto (fun n : ℕ => log ↑n / sqrt ↑n) atTop (𝓝 0) := (tendsto_log_pow_div_rpow_zero 1
    hf_p).congr' (by filter_upwards [eventually_ge_atTop 1] with n _; rw [pow_one, sqrt_eq_rpow])
  let B (n : ℕ) : ℝ := 4 * exp (-c n) + ((1 - (2 * r n) ^ d)⁻¹ ^ 2 - 1) + 32 * tR ^ d * (log ↑n / sqrt ↑n)
  have hB0 : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hc)).const_mul 4).add hinv_zero).add
      (hlog_sqrt.const_mul (32 * tR ^ d))
  refine squeeze_zero' (evfa fun _ => tRn) ?_ hB0
  filter_upwards [eventually_ge_atTop 4, hr_pos, hr_zero.eventually (gt_mem_nhds qt_p),
    hpow_zero.eventually (gt_mem_nhds (by norm_num : zR < 1 / 8)), h1_2r.eventually (lt_mem_nhds
        (by norm_num : hfR < 1)),
    hc.eventually_ge_atTop 0, hsub_c, (tendsto_log_pow_div_rpow_zero 2 zero_lt_one).eventually (gt_mem_nhds
        (by norm_num : zR < 1 / 16))] with
    n hn hr0 hr14 hp18 h12r hc0 hnpc hlog2n
  have hn0 : zR < n := npos bo; set p := (2 * r n) ^ d; have hp0 : 0 < p := pow_pos bp d
  have h12r_n : 0 ≤ 1 - 2 * r n := sbn bO[hr14]; have hp1_n : 0 ≤ 1 - p := sbn bO[hp18]
  let Si : Set (Fin d → ℝ) := upi fun _ => Icc (r n) (1 - r n); have hmSi : MS Si := mPiU fun _ => measurableSet_Icc
  let A : Fin n → Set (F2 n d) := fun u => {X | X u ∈ Si ∧ ∀ v, v ≠ u → r n < dist (X u) (X v)}
  have hmA : ∀ u : Fin n, MS (A u) := fun u => by
    rw [show A u = {X | X u ∈ Si} ∩ ⋂ v ∈ Finset.univ.erase u, {X | r n < dist (X u) (X v)}
      by ext X; sO [A, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase, fMu, true_and, and_true, ne_comm,
        Set.mem_ofPred_eq]]
    exact (hmSi.preimage (measurable_pi_apply u)).inter (mBiI fun v _ =>
        measurableSet_lt measurable_const ((measurable_pi_apply u).dist (measurable_pi_apply v)))
  have hsub0 : {X : F2 n d | ¬ (lG X (r n)).Connected}ᶜ ⊆ {X | ∀ u : Fin n, X ∉ A u} := by
    intro X hX u hXu; have hconn : (lG X (r n)).Connected := not_not.mp hX
    obtain ⟨v, hvu⟩ : ∃ v : Fin n, v ≠ u := if hu0 : u = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, fun h =>
      by rw [hu0] at h; exact absurd (Fin.mk.inj h) bo⟩ else ⟨⟨0, by omega⟩, Ne.symm hu0⟩
    obtain ⟨w⟩ := hconn.preconnected u v
    cases w with | nil => exact hvu rfl | @cons _ z _ huz _ => exact (hXu.2 z huz.1.symm).not_ge huz.2
  have hprobA : ∀ u : Fin n, ((cM n d) (A u)).toReal = (1 - 2 * r n) ^ d * (1 - p) ^ (n - 1) := fun u => by
    rw [cubeMeasure_iso_prob bo u hr0.le bO[hr14], toReal_ofReal (mnn (pwn h12r_n _) (pwn hp1_n _))]
  set μ := ∑ u : Fin n, ((cM n d) (A u)).toReal; have hμ_eq : μ = ↑n * ((1 - 2 * r n) ^ d * (1 - p) ^ (n - 1)) := by
    dO [μ]; rw [sum_congr rfl fun u _ => hprobA u, sum_const, card_univ, cfin, nsmul_eq_mul]
  have hnp_le : ↑n * p ≤ log ↑n := bO[hnpc, hc0]; have hnp2 : 2 * ↑n * p ^ 2 ≤ 1 / 8 := by
    have h1 : (log ↑n) ^ 2 / ↑n < 1 / 16 := by simpa [Real.rpow_one] using hlog2n
    rw [show 2 * ↑n * p ^ 2 = 2 * ((↑n * p) ^ 2 / ↑n) by field_simp]
    lO [dvr (plp (mnn hn0.le hp0.le) hnp_le 2) hn0.le, h1]
  have hpow_ge : hfR * exp (-↑n * p) ≤ (1 - p) ^ (n - 1) := by
    have hnm1 : n1R n ≤ ↑n := by exact_mod_cast Nat.sub_le n 1
    calc hfR * exp (-↑n * p) ≤ exp (-(1 / 8 : ℝ)) * exp (-↑n * p) := mmr bO[add_one_le_exp (-(1 / 8 : ℝ))] en_
      _ = exp (-↑n * p - 1 / 8) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (-(n1R n * p) - 2 * n1R n * p ^ 2) := eLe bO[mmr hnm1 hp0.le, mmr (mmr hnm1 m2_nn) (sqn p), hnp2]
      _ ≤ (1 - p) ^ (n - 1) := exp_le_one_sub_pow hp0.le bO[hp18] (n - 1)
  have hμ_ge_exp : qtR * ↑n * exp (-↑n * p) ≤ μ := by
    rw [hμ_eq]; exact (show qtR * ↑n * exp (-↑n * p) = ↑n * (hfR * (hfR * exp (-↑n * p))) by ring).trans_le (by gcongr)
  have hμ_ge_c : qtR * exp (c n) ≤ μ := by
    have hne : exp (c n) ≤ ↑n * exp (-↑n * p) := by
      rw [show ↑n * exp (-↑n * p) = exp (log ↑n - ↑n * p)
        by rw [sub_eq_add_neg, exp_add, exp_log hn0, neg_mul]]; exact eLe bO[hnpc]
    lO [mml hne qt_p.le, hμ_ge_exp]
  have hμ_pos : 0 < μ := lt_of_lt_of_le bp hμ_ge_c
  have hPZ := (toReal_mono mNT (measure_mono hsub0)).trans (prob_zero_sum_le (cM n d) A hmA hμ_pos)
  set Ffar := (1 - 2 * r n) ^ (2 * d) * (1 - 2 * p) ^ (n - 2); set Fmid := tR ^ d * p * (1 - (3 / 2 : ℝ) * p) ^ (n - 2)
  have h12p_n : 0 ≤ 1 - 2 * p := sbn bO[hp18]; have h132p_n : 0 ≤ 1 - (3 / 2 : ℝ) * p := sbn bO[hp18]
  have hFnn : 0 ≤ Ffar + Fmid := add_nonneg bp bp
  have hpair_sum : ∑ u : Fin n, ∑ v ∈ Fu.erase u, ((cM n d) (A u ∩ A v)).toReal ≤ ↑n ^ 2 * (Ffar + Fmid) := calc
    _ ≤ ∑ _u : Fin n, ∑ _v ∈ Fu.erase _u, (Ffar + Fmid) := sum_le_sum fun u _ => sum_le_sum fun v hv =>
        tRl hFnn (cubeMeasure_two_iso_prob_le hd bo (mem_erase.mp hv).1.symm hr0 hr14.le bO[hp18])
    _ = ↑n * n1R n * (Ffar + Fmid) := by
        rw [sum_congr rfl fun _ _ => by rw [sum_const, card_erase_of_mem (fMu _), nsmul_eq_mul], sum_const,
          card_univ, cfin, nsmul_eq_mul]; ring
    _ ≤ ↑n ^ 2 * (Ffar + Fmid) := by rw [sq]; exact mmr (mml (cast_le.mpr (Nat.sub_le n 1)) hn0.le) hFnn
  have h1μ : 1 / μ ≤ 4 * exp (-c n) := (dli hμ_pos).mpr <|
    (by rw [mul_mul_mul_comm, ← exp_add, neg_add_cancel, exp_zero]; norm_num :
      oR = 4 * exp (-c n) * (qtR * exp (c n))).trans_le (mml hμ_ge_c bp)
  have hfar_bd : ↑n ^ 2 * Ffar / μ ^ 2 ≤ (1 - p)⁻¹ ^ 2 := by
    have h1 : (1 - 2 * p) ^ (n - 2) ≤ (1 - p) ^ (2 * (n - 2)) := by
        rw [pow_mul]; exact plp h12p_n (by rw [sub_sq]; linarith only [sqn p]) _
    have hμsq : μ ^ 2 = ↑n ^ 2 * (1 - 2 * r n) ^ (2 * d) * (1 - p) ^ (2 * (n - 1)) :=
      by rw [hμ_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, mul_comm (n - 1) 2]; ring
    have hfac : (1 - p) ^ (2 * (n - 1)) = (1 - p) ^ 2 * (1 - p) ^ (2 * (n - 2)) := by rw [← pow_add]; congr 1; omega
    have h1p0 : 0 < 1 - p := sub_pos.mpr bO[hp18];
        have h12r0 : 0 < (1 - 2 * r n) ^ (2 * d) := pow_pos (sub_pos.mpr bO[hr14]) _
    rw [hμsq, hfac, dli (mpos (mpos (sq_pos_of_pos hn0) h12r0) (mpos (sq_pos_of_pos h1p0) (pow_pos h1p0 _)))]
    exact (show ↑n ^ 2 * Ffar ≤ ↑n ^ 2 * ((1 - 2 * r n) ^ (2 * d) * (1 - p) ^ (2 * (n - 2)))
      by dsimp [Ffar]; gcongr).trans_eq (by field_simp)
  have hmid_bd : ↑n ^ 2 * Fmid / μ ^ 2 ≤ 32 * tR ^ d * (log ↑n / sqrt ↑n) := by
    have h3p : exp (3 * p) ≤ 2 := by
      have h13p : 0 < 1 - 3 * p := sub_pos.mpr bO[hp18]; have h3 : exp (3 * p) ≤ (1 - 3 * p)⁻¹ :=
        by rw [le_inv_comm₀ (exp_pos _) h13p, ← exp_neg]; lO [add_one_le_exp (-(3 * p))]
      exact h3.trans (by rw [inv_le_iff_one_le_mul₀' h13p]; lO [hp18])
    have hhalf_exp : exp (hfR * (↑n * p)) ≤ sqrt ↑n :=
      by rw [sqrt_eq_rpow, rpow_def_of_pos hn0, mul_comm (log ↑n)]; exact eLe (mml hnp_le hf_p.le)
    have hstep : (1 - (3 / 2 : ℝ) * p) ^ (n - 2) ≤ 2 * sqrt ↑n * exp (-2 * (↑n * p)) :=
      (one_sub_pow_le_exp (mnn (by norm_num : zR ≤ 3 / 2) hp0.le) bO[hp18] (n - 2)).trans <|
        (by rw [← exp_add, ← exp_add, cast_sub (by omega : 2 ≤ n)]; congr 1; ring :
          exp (-(((n - 2 : ℕ) : ℝ) * ((3 / 2 : ℝ) * p))) = exp (3 * p) * exp (hfR * (↑n * p)) * exp (-2 *
            (↑n * p))).trans_le (mmr (mul_le_mul h3p hhalf_exp en_ m2_nn) en_)
    have hp_le_log : p ≤ log ↑n / ↑n := (ldi hn0).mpr ((mul_comm p _).trans_le hnp_le)
    have hnum : ↑n ^ 2 * Fmid ≤ ↑n ^ 2 * (tR ^ d * (log ↑n / ↑n) * (2 * sqrt ↑n *
        exp (-2 * (↑n * p)))) := by dsimp [Fmid]; gcongr
    have hden : (1 / 16 : ℝ) * ↑n ^ 2 * exp (-2 * (↑n * p)) ≤ μ ^ 2 :=
      le_trans (by rw [mul_pow, mul_pow, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * (-↑n * p) = -2 * (↑n * p) by ring,
        show qtR ^ 2 = 1 / 16 by norm_num]) (plp (mnn (mnn qt_p.le hn0.le) en_) hμ_ge_exp 2)
    rw [dli (sq_pos_of_pos hμ_pos)]
    exact hnum.trans ((show _ = 32 * tR ^ d * (log ↑n / sqrt ↑n) * ((1 / 16 : ℝ) * ↑n ^ 2 * exp (-2 * (↑n * p))) by
      have hsr0 := (sqrt_pos.mpr hn0).ne'; field_simp [hsr0, hn0.ne']
      rw [show sqrt ↑n ^ 2 = n from sq_sqrt hn0.le]; ring).trans_le
      (mml hden (mnn (mnn (by norm_num : zR ≤ 32) (pwn m2_nn d)) (dnn (log_nonneg (by exact_mod_cast
          (by omega : 1 ≤ n))) (sqrt_nonneg _)))))
  have hsplit : (μ + ↑n ^ 2 * (Ffar + Fmid) - μ ^ 2) / μ ^ 2 = 1 / μ + (↑n ^ 2 * Ffar / μ ^ 2 - 1) +
    ↑n ^ 2 * Fmid / μ ^ 2 := by have : μ ≠ 0 := hμ_pos.ne'; field_simp; ring
  have h0 := dvr (sub_le_sub_right (add_le_add (le_refl μ) hpair_sum) (μ ^ 2)) (sqn μ)
  rw [hsplit] at h0; exact hPZ.trans (h0.trans bO[h1μ, hfar_bd, hmid_bd])
/-- **Appel–Russo '97/'02 `ℓ_∞` Connectivity Threshold Bounds** in `[0, 1]^d` (`d ≥ 1`):
- **Upper bound:** if `n (r_n / 3)^d - d log(3 / r_n) → ∞`, then `linfGraph X r_n` is connected w.h.p.
- **Lower bound:** if `r_n → 0` and `n (2 r_n)^d ≤ log n - c_n` (`c_n → ∞`), then `linfGraph X r_n` is
  disconnected w.h.p. (via interior isolated vertices and second-moment Paley–Zygmund). -/
theorem appelRusso97_02_linf_connectivity_bounds {d : ℕ} (hd : 1 ≤ d) : (∀ r : ℕ → ℝ, (∀ᶠ n : ℕ in atTop,
    0 < r n ∧ r n ≤ 1 / 2) → Tendsto (fun n => ↑n * (r n / 3) ^ d - ↑d * log (3 / r n)) atTop atTop →
    Tendsto (fun n => ((cM n d) {X : Fin n → Fin d → ℝ | (lG X (r n)).Connected}).toReal) atTop (𝓝 1)) ∧
    (∀ r c : ℕ → ℝ, (∀ᶠ n in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) → Tendsto c atTop atTop → (∀ᶠ n : ℕ in atTop,
    ↑n * (2 * r n) ^ d ≤ log ↑n - c n) → Tendsto (fun n => ((cM n d) {X : Fin n → Fin d →
    ℝ | ¬ (lG X (r n)).Connected}).toReal) atTop (𝓝 1)) :=
  ⟨fun _ hr hs => appelRusso97_02_linf_connected hd hr hs, fun _ _ hp hz hc hs =>
      appelRusso97_02_linf_disconnected hd hp hz hc hs⟩
/-! ### Part 3A: Finite Graph Invariants (`ω`, `α`, `χ`) and Deterministic Bounds -/
/-- Clique number `ω(G)` of a finite simple graph on `Fin n`. -/
noncomputable def cliqueNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := sup (Fu.filter fun S : Finset (Fin n) =>
    G.IsClique (S : Set (Fin n))) Finset.card
/-- Independence number `α(G)` of a finite simple graph on `Fin n`. -/
noncomputable def independenceNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := sup (Fu.filter fun S : Finset (Fin
    n) => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) Finset.card
/-- Chromatic number `χ(G)` of a finite simple graph on `Fin n`. -/
noncomputable def chromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := sInf {k : ℕ | Nonempty (G.Coloring (Fin k))}
/-- Every `n`-vertex graph admits a proper `n`-coloring (the identity coloring). -/
lemma chromaticNumber_le_card {n : ℕ} (G : SimpleGraph (Fin n)) : chromaticNumber G ≤ n :=
    sInf_le ⟨SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h⟩
/-- Any proper `k`-coloring certifies `χ(G) ≤ k`. -/
lemma chromaticNumber_le_of_coloring {n k : ℕ} {G : SimpleGraph (Fin n)} (c : G.Coloring (Fin k)) : chromaticNumber G ≤
    k := sInf_le ⟨c⟩
/-- `χ(G)` is attained by an optimal proper `χ(G)`-coloring. -/
lemma exists_optimal_coloring {n : ℕ} (G : SimpleGraph (Fin n)) : Nonempty (G.Coloring (Fin (chromaticNumber G))) :=
    Nat.sInf_mem (s := {k : ℕ | Nonempty (G.Coloring (Fin k))}) ⟨n, ⟨SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h⟩⟩
/-- Any clique `S` certifies `|S| ≤ ω(G)`. -/
lemma card_le_cliqueNumber {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : G.IsClique (S : Set (Fin n))) :
    #S ≤ cliqueNumber G := le_sup (f := Finset.card) (fMpr ⟨fMu S, hS⟩)
/-- Any independent set `S` certifies `|S| ≤ α(G)`. -/
lemma card_le_independenceNumber {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : ∀ u ∈ S, ∀ v ∈ S,
    ¬ G.Adj u v) : #S ≤ independenceNumber G := le_sup (f := Finset.card) (fMpr ⟨fMu S, hS⟩)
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
      ∑ i : Fin (χG G), #(Fu.filter fun v : Fin n => c v = i) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun v h1 h2 => hij ((fMp h1).2.symm.trans (fMp h2).2)
  calc n = ∑ i : Fin (χG G), #(Fu.filter fun v : Fin n => c v = i) := by simpa using hpart
    _ ≤ ∑ _i : Fin (χG G), αG G := sum_le_sum fun i _ =>
        card_le_independenceNumber fun u hu v hv hadj => c.valid hadj ((fMp hu).2.trans (fMp hv).2.symm)
    _ = αG G * χG G := by simp [mul_comm]
/-- Greedy coloring upper bound: `χ(G) ≤ Δ(G) + 1` for every finite simple graph `G` on `Fin n`. -/
theorem chromaticNumber_le_maxDeg_add_one {n : ℕ} (G : SimpleGraph (Fin n)) : χG G ≤ (sup Fu fun u : Fin n =>
    #(Fu.filter fun v => G.Adj u v)) + 1 := by
  set D := sup Fu fun u : Fin n => #(Fu.filter fun v => G.Adj u v)
  suffices hpart : ∀ m : ℕ, m ≤ n → ∃ f : Fin n → Fin (D + 1),
      ∀ u v : Fin n, u.1 < m → v.1 < m → G.Adj u v → f u ≠ f v by
    obtain ⟨f, hf⟩ := hpart n le_rfl
    exact chromaticNumber_le_of_coloring (SimpleGraph.Coloring.mk f fun {u v} h => hf u v u.2 v.2 h)
  intro m; induction m with
  | zero => intro _; exact ⟨fun _ => ⟨0, succ_pos _⟩, fun u _ hu => by omega⟩
  | succ m ih =>
    intro hm; obtain ⟨f, hf⟩ := ih bo; let u₀ : Fin n := ⟨m, hm⟩
    let used : Finset (Fin (D + 1)) := (Fu.filter fun v : Fin n => G.Adj u₀ v).image f
    have hcard : #used < (Fu : Finset (Fin (D + 1))).card := by
      have h1 : #used ≤ #(Fu.filter fun v : Fin n => G.Adj u₀ v) := Finset.card_image_le
      have h2 : #(Fu.filter fun v : Fin n => G.Adj u₀ v) ≤ D := le_sup (f := fun u : Fin n => #(Fu.filter fun v =>
        G.Adj u v)) (fMu u₀)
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
    PiLp.sub_apply, norm_eq_abs]
private lemma integral_sqrt_sq_sub_sq {R : ℝ} (hR : 0 ≤ R) : ∫ t in zR..R, sqrt (R ^ 2 - t ^ 2) = π4 * R ^ 2 := by
  by_cases hR0 : R = 0
  · subst hR0; simp
  have hsub : ∫ u in zR..(πR / 2), sqrt (R ^ 2 - (R * sin u) ^ 2) * (R * cos u) = ∫ t in (R * sin 0)..(R *
    sin (πR / 2)), sqrt (R ^ 2 - t ^ 2) := intervalIntegral.integral_comp_mul_deriv (fun u _ =>
    (hasDerivAt_sin u).const_mul R) ((Real.continuous_cos.const_mul R).continuousOn)
    (by fun_prop : Continuous fun t : ℝ => sqrt (R ^ 2 - t ^ 2))
  rw [sin_zero, mul_zero, sin_pi_div_two, mul_one] at hsub; rw [← hsub]; have hcongr : ∀ u ∈ uIcc zR (πR / 2),
      sqrt (R ^ 2 - (R * sin u) ^ 2) * (R * cos u) = R ^ 2 * ((1 + cos (2 * u)) / 2) := fun u hu => by
    rw [Set.uIcc_of_le bp] at hu; have hcos : 0 ≤ cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], hu.2⟩
    rw [mul_pow, ← mul_one_sub, ← Real.cos_sq', ← mul_pow, sqrt_sq (mnn hR hcos), cos_two_mul]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ u ∈ uIcc zR (πR / 2),
      HasDerivAt (fun x : ℝ => (x + sin (2 * x) / 2) / 2) ((1 + cos (2 * u)) / 2) u := fun u _ => by
    have hsin := (hasDerivAt_sin (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)
    exact (((hasDerivAt_id u).add (hsin.div_const 2)).div_const 2).congr_deriv br
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _),
    show 2 * (πR / 2) = πR by ring, Real.sin_pi, mul_zero, sin_zero]; ring
/-- **2D Isodiametric Inequality (compact sets):** any compact `S ⊆ ℝ × ℝ` of Euclidean diameter `≤ D` has Lebesgue area
at most `(π / 4) * D^2`. -/
theorem plane2_isodiametric_ineq {S : Set (ℝ × ℝ)} (hS : IsCompact S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ p ∈ S, ∀ q ∈ S,
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2) : volume S ≤ ofR ((πR / 4) * D ^ 2) := by
  by_cases hne : S.Nonempty
  · have hproj : IsCompact (Prod.fst '' S) := hS.image continuous_fst
    obtain ⟨xmin, ⟨pmin, hpminS, hpmin⟩, hxmin_le⟩ := hproj.exists_isMinOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨xmax, ⟨pmax, hpmaxS, hpmax⟩, hxmax_ge⟩ := hproj.exists_isMaxOn (hne.image Prod.fst) continuousOn_id
    set x0 := (xmin + xmax) / 2; set L := (xmax - xmin) / 2
    have hL0 : 0 ≤ L := by have : xmin ≤ xmax := hxmin_le ⟨pmax, hpmaxS, hpmax⟩; dsimp [L]; linarith
    have h2L_le : 2 * L ≤ D := by
      have h1 := hdiam pmax hpmaxS pmin hpminS; rw [hpmax, hpmin] at h1
      exact lsq hD (by rw [show (2 * L) ^ 2 = (xmax - xmin) ^ 2 by dsimp [L]; ring]; lO
          [h1, sq_nonneg (pmax.2 - pmin.2)])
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
        exact hv.trans (ofL (lsq hD (by simpa using hdiam (x, b) hb (x, a) ha)))
      · rw [not_nonempty_iff_eq_empty.mp hx, measure_empty]; exact bot_le
    have hpair : ∀ x₁ x₂ : ℝ, (slice x₁).Nonempty → (slice x₂).Nonempty →
        h x₁ + h x₂ ≤ 2 * sqrt (D ^ 2 - (x₁ - x₂) ^ 2) := fun x₁ x₂ h1 h2 => by
      obtain ⟨a₁, b₁, ha₁, hb₁, hv₁, hab₁⟩ := hspan x₁ h1; obtain ⟨a₂, b₂, ha₂, hb₂, hv₂, hab₂⟩ := hspan x₂ h2
      have hh₁ : h x₁ ≤ b₁ - a₁ := tRl bl hv₁; have hh₂ : h x₂ ≤ b₂ - a₂ := tRl bl hv₂
      have hnn : 0 ≤ h x₁ + h x₂ := add_nonneg tRn tRn; have hsq : ((h x₁ + h x₂) / 2) ^ 2 ≤ D ^ 2 - (x₁ - x₂) ^ 2 := by
        have hsq1 := plp (bl) (bO[hh₁, hh₂] : (h x₁ + h x₂) / 2 ≤ ((b₁ - a₂) + (b₂ - a₁)) / 2) 2
        have hid : ((b₁ - a₂ + (b₂ - a₁)) / 2) ^ 2 =
          ((b₁ - a₂) ^ 2 + (b₂ - a₁) ^ 2) / 2 - ((b₁ - a₂) - (b₂ - a₁)) ^ 2 / 4 := br
        lO [hsq1, hid, hdiam (x₁, b₁) hb₁ (x₂, a₂) ha₂, hdiam (x₂, b₂) hb₂ (x₁, a₁) ha₁,
          sq_nonneg ((b₁ - a₂) - (b₂ - a₁))]
      have hrt := sqrt_le_sqrt hsq; rw [sqrt_sq bl] at hrt; linarith
    have hsym : ∀ t ∈ Icc zR L, h (x0 + t) + h (x0 - t) ≤ 4 * sqrt ((D / 2) ^ 2 - t ^ 2) := fun t ht => by
      have hrad : 2 * sqrt (D ^ 2 - (2 * t) ^ 2) = 4 * sqrt ((D / 2) ^ 2 - t ^ 2) := by
        rw [show D ^ 2 - (2 * t) ^ 2 = 2 ^ 2 * ((D / 2) ^ 2 - t ^ 2) by ring, sqrt_mul (sqn 2), sqrt_sq m2_nn]; ring
      have hone : ∀ a b : ℝ, (slice a).Nonempty → (slice b).Nonempty → (2 * t) ^ 2 ≤ (a - b) ^ 2 → h a + h b ≤ 4 *
        sqrt ((D / 2) ^ 2 - t ^ 2) := fun a b ha hb hsq => ((hpair a b ha hb).trans (by gcongr)).trans_eq hrad
      by_cases h1 : (slice (x0 + t)).Nonempty
      · by_cases h2 : (slice (x0 - t)).Nonempty
        · exact hone _ _ h1 h2 (le_of_eq (by ring))
        · have h0 : h (x0 - t) = 0 := (by simp [h, not_nonempty_iff_eq_empty.mp h2]); exact
              (by rw [h0]; linarith [toReal_nonneg (a := volume (slice xmin))] : h (x0 + t) + h (x0 - t) ≤ h (x0 + t) +
                   h xmin).trans
            (hone _ _ h1 ⟨pmin.2, by dsimp [slice]; rwa [← hpmin]⟩ (plp (by linarith [ht.1])
              (by dsimp [x0, L] at ht ⊢; linarith [ht.2]) 2))
      · by_cases h2 : (slice (x0 - t)).Nonempty
        · have h0 : h (x0 + t) = 0 := (by simp [h, not_nonempty_iff_eq_empty.mp h1]); exact
              (by rw [h0]; linarith [toReal_nonneg (a := volume (slice xmax))] : h (x0 + t) + h (x0 - t) ≤ h xmax + h
                   (x0 - t)).trans
            (hone _ _ ⟨pmax.2, by dsimp [slice]; rwa [← hpmax]⟩ h2 (plp (by linarith [ht.1])
              (by dsimp [x0, L] at ht ⊢; linarith [ht.2]) 2))
        · rw [show h (x0 + t) = 0 by simp [h, not_nonempty_iff_eq_empty.mp h1],
            show h (x0 - t) = 0 by simp [h, not_nonempty_iff_eq_empty.mp h2], add_zero]; exact mnn m4n (sqrt_nonneg _)
    have hvol_eq : volume S = ∫⁻ x in Icc (x0 - L) (x0 + L), volume (slice x) ∂volume := by
      rw [volume_eq_prod, Measure.prod_apply hS.measurableSet]
      have hout : ∀ x ∉ Icc (x0 - L) (x0 + L), volume (Prod.mk x ⁻¹' S) = 0 := fun x hx => by
        have hemp : Prod.mk x ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by
          have hlo : xmin ≤ x := hxmin_le ⟨(x, y), hy, rfl⟩; have hhi : x ≤ xmax := hxmax_ge ⟨(x, y), hy, rfl⟩
          exact hx ⟨by dsimp [x0, L]; linarith, by dsimp [x0, L]; linarith⟩
        rw [hemp, measure_empty]
      rw [← setLIntegral_eq_of_support_subset (fun x hx => by_contra fun hnot => hx (hout x hnot))]; rfl
    have hsplit : ∫⁻ x in Icc (x0 - L) (x0 + L), volume (slice x) ∂volume ≤
        ∫⁻ t in Icc zR L, (volume (slice (x0 + t)) + volume (slice (x0 - t))) ∂volume := by
      have hpos : ∫⁻ x in Icc x0 (x0 + L), volume (slice x) ∂volume = ∫⁻ t in Icc zR L,
          volume (slice (x0 + t)) ∂volume := by
        have h1 := (measurePreserving_add_left (volume : Measure ℝ) x0).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addLeft x0) (fun x => volume (slice x)) (Icc x0 (x0 + L))
        rw [show (fun t : ℝ => x0 + t) ⁻¹' Icc x0 (x0 + L) = Icc 0 L by ext t; simp [Set.mem_Icc]] at h1; exact h1.symm
      have hneg : ∫⁻ x in Icc (x0 - L) x0, volume (slice x) ∂volume = ∫⁻ t in Icc zR L,
          volume (slice (x0 - t)) ∂volume := by
        have hmp : MeasurePreserving (fun t : ℝ => x0 - t) volume volume := by
          convert (measurePreserving_add_left (volume : Measure ℝ) x0).comp (Measure.measurePreserving_neg (volume :
            Measure ℝ)) using 1
          ext t; simp [sub_eq_add_neg]
        have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft x0) (fun x =>
          volume (slice x)) (Icc (x0 - L) x0)
        rw [show (fun t : ℝ => x0 - t) ⁻¹' Icc (x0 - L) x0 = Icc 0 L by
          ext t; sO [mPr, Set.mem_Icc]
          exact ⟨fun ⟨a, b⟩ => ⟨bl, bl⟩, fun ⟨a, b⟩ => ⟨bl, bl⟩⟩] at h1
        exact h1.symm
      have hmeas_sl : Measurable (fun x : ℝ => volume (slice x)) := by
        have heq : (fun x : ℝ => volume (slice x)) = fun x => ∫⁻ y : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x,
            y) ∂volume := funext fun x => by
          rw [show (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) = (slice x).indicator (fun _ => (1 : ℝ≥0∞)) by
            ext y; by_cases hy : (x, y) ∈ S <;> simp [slice, hy], lintegral_indicator (hslice_cmp x).measurableSet,
              setLIntegral_const, one_mul]
        rw [heq]; exact (measurable_const.indicator hS.measurableSet).lintegral_prod_right'
      calc _ ≤ ∫⁻ x in Icc (x0 - L) x0 ∪ Icc x0 (x0 + L), volume (slice x) ∂volume :=
            lintegral_mono_set fun x hx => (le_total x x0).elim (fun hle => Or.inl ⟨hx.1, hle⟩) (fun hge => Or.inr ⟨hge,
              hx.2⟩)
        _ ≤ (∫⁻ x in Icc (x0 - L) x0, volume (slice x) ∂volume) + (∫⁻ x in Icc x0 (x0 + L), volume (slice x) ∂volume) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ t in Icc zR L, (volume (slice (x0 + t)) + volume (slice (x0 - t))) ∂volume := by
            have hm1 : Measurable (fun t : ℝ => volume (slice (x0 + t))) :=
              hmeas_sl.comp (measurable_const.add measurable_id)
            rw [hneg, hpos, add_comm, ← lintegral_add_left hm1]
    calc volume S = ∫⁻ x in Icc (x0 - L) (x0 + L), volume (slice x) ∂volume := hvol_eq
      _ ≤ ∫⁻ t in Icc zR L, (volume (slice (x0 + t)) + volume (slice (x0 - t))) ∂volume := hsplit
      _ ≤ ∫⁻ t in Icc zR L, ofR (4 * sqrt ((D / 2) ^ 2 - t ^ 2)) ∂volume := by
          refine setLIntegral_mono_ae (by fun_prop) (evfa fun t ht => ?_)
          rw [← ofReal_toReal ((hslice_le (x0 + t)).trans_lt ofReal_lt_top).ne,
            ← ofReal_toReal ((hslice_le (x0 - t)).trans_lt ofReal_lt_top).ne, ← ofReal_add toReal_nonneg toReal_nonneg]
          exact ofL (hsym t ht)
      _ ≤ ∫⁻ t in Icc zR (D / 2), ofR (4 * sqrt ((D / 2) ^ 2 - t ^ 2)) ∂volume :=
          lintegral_mono_set (Set.Icc_subset_Icc_right bl)
      _ = ofR (∫ t in zR..(D / 2), 4 * sqrt ((D / 2) ^ 2 - t ^ 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop)) (evfa fun _ =>
              mnn m4n (sqrt_nonneg _)), restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le bl]
      _ = ofR (π4 * D ^ 2) := by rw [intervalIntegral.integral_const_mul, integral_sqrt_sq_sub_sq bl]; congr 1; ring
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
private lemma cap_integral_eq {R α : ℝ} (hR : 0 ≤ R) (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    ∫ s in (R * cos α)..R, 2 * sqrt (R ^ 2 - s ^ 2) = R ^ 2 * (α - sin (2 * α) / 2) := by
  have hsub : ∫ u in zR..α, 2 * sqrt (R ^ 2 - (R * cos u) ^ 2) * (-(R * sin u)) = ∫ s in (R * cos 0)..(R * cos α),
    2 * sqrt (R ^ 2 - s ^ 2) := intervalIntegral.integral_comp_mul_deriv (fun u _ =>
    by simpa [mul_neg] using (Real.hasDerivAt_cos u).const_mul R) ((continuous_sin.const_mul R).neg.continuousOn)
    (by fun_prop : Continuous fun s : ℝ => 2 * sqrt (R ^ 2 - s ^ 2))
  rw [Real.cos_zero, mul_one, intervalIntegral.integral_symm (R * cos α) R] at hsub
  have hneg : ∫ s in (R * cos α)..R, 2 * sqrt (R ^ 2 - s ^ 2) =
      ∫ u in zR..α, 2 * sqrt (R ^ 2 - (R * cos u) ^ 2) * (R * sin u) := by
    have h1 := congrArg Neg.neg hsub; simp only [neg_neg, ← intervalIntegral.integral_neg] at h1
    rw [← h1]; exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hneg]; have hcongr : ∀ u ∈ uIcc zR α,
      2 * sqrt (R ^ 2 - (R * cos u) ^ 2) * (R * sin u) = R ^ 2 * (1 - cos (2 * u)) := fun u hu => by
    rw [Set.uIcc_of_le hα0] at hu
    have hsin : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (by linarith [pi_pos]))
    rw [mul_pow, ← mul_one_sub, ← Real.sin_sq, ← mul_pow, sqrt_sq (mnn hR hsin), cos_two_mul u, Real.cos_sq']; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ u ∈ uIcc zR α, HasDerivAt (fun x : ℝ => x - sin (2 * x) / 2) (1 - cos (2 * u)) u :=
    fun u _ => ((hasDerivAt_id u).sub (((hasDerivAt_sin (2 * u)).comp u
    (by simpa using (hasDerivAt_id u).const_mul 2)).div_const 2)).congr_deriv br
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero,
    sin_zero]; ring
private lemma sin_ge_secant_pi_div_three {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 3) :
    (3 * sq3 / π2) * u ≤ sin u := by
  have hpi : 0 < πR := pi_pos; have hc : ConcaveOn ℝ (Icc 0 (πR / 3)) sin :=
    concaveOn_of_deriv2_nonpos (convex_Icc _ _) continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
      (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn) fun x hx => by
        sO [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, Real.deriv_sin,
          Real.deriv_cos, Left.neg_nonpos_iff]
        exact sin_nonneg_of_nonneg_of_le_pi (interior_subset hx).1 ((interior_subset hx).2.trans bl)
  set t := u / (πR / 3); have hπ3 : 0 < πR / 3 := dpos pi_pos m3p
  have hcomb := hc.2 (Set.left_mem_Icc.mpr hπ3.le) (Set.right_mem_Icc.mpr hπ3.le) (sbn ((div_le_one hπ3).mpr hu1))
    (dnn hu0 hπ3.le) br
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, Real.sin_pi_div_three] at hcomb
  rw [div_mul_cancel₀ u hπ3.ne'] at hcomb
  exact le_trans (by rw [show (3 * sqrt 3 / π2) * u = u / (πR / 3) * (sqrt 3 / 2) by field_simp]) hcomb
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
        ext z; sO [mPr, Set.mem_image, S']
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
      ext z; sO [mPr, mem_inter_iff, P, toTorus2_liftPlane2, mem_closedBall, dist_zero_right]
      refine ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
      have h2 := norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 z); rw [toTorus2_liftPlane2] at h2
      simpa [mem_closedBall, dist_zero_right, h2] using hS'_ball hz
    have hvol_eq : tM S' = volume P := by
      rw [← hP_eq, measurePreserving_liftPlane2.measure_preimage hP_cmp.measurableSet.nullMeasurableSet,
        rAp hP_cmp.measurableSet, inter_eq_left.mpr fun z hz => closedBall_zero_subset_centeredSq2 (by linarith) hz.2]
    let Q : Set (ℝ × ℝ) := (fun z : Plane2 => (z 0, z 1)) '' P
    have hQ_cmp : IsCompact Q := hP_cmp.image ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))
    have hQ_vol : volume P = volume Q := by
      have hpre : (fun z : Plane2 => (z 0, z 1)) ⁻¹' Q = P := by
        ext z; sO [mPr, Set.mem_image, Q]; exact ⟨fun ⟨w, hw, heq⟩ =>
            (by ext i; fin_cases i; exact congrArg Prod.fst heq; exact congrArg Prod.snd heq : w = z) ▸ hw,
          fun hz => ⟨z, hz, rfl⟩⟩
      rw [← hpre, plane2_to_prod_mp.measure_preimage hQ_cmp.measurableSet.nullMeasurableSet]
    have hQ_diam : ∀ p ∈ Q, ∀ q ∈ Q, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2 := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩; have hzw_tor : dist (toTorus2 z) (toTorus2 w) ≤ D := by
        obtain ⟨a, ha, hza⟩ := hz.1; obtain ⟨b, hb, hwb⟩ := hw.1
        rw [← hza, ← hwb, dist_eq_norm, show (-x0 + a) - (-x0 + b) = a - b by abel, ← dist_eq_norm]
        exact hdiam a ha b hb
      have hsub_lt : ∀ i : Fin 2, |z i - w i| < 1 / 2 := fun i => (abs_sub (z i) (w i)).trans_lt (by
          have h1 : |z i| ≤ D := (PiLp.norm_apply_le z i).trans (by simpa [mem_closedBall, dist_zero_right] using hz.2)
          have h2 : |w i| ≤ D := (PiLp.norm_apply_le w i).trans (by simpa [mem_closedBall, dist_zero_right] using hw.2)
          linarith)
      rw [dist_toTorus2_eq_of_coord_lt hsub_lt, PiLp.norm_eq_of_L2, Fin.sum_univ_two] at hzw_tor
      have := plp (sqrt_nonneg _) hzw_tor 2
      simpa [norm_eq_abs, sq_abs, sq_sqrt (add_nonneg (sqn _) (sqn _))] using this
    rw [hS'_meas, hvol_eq, hQ_vol]; exact plane2_isodiametric_ineq hQ_cmp hD0 hQ_diam
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
private lemma plane2_cap_volume_eq {R : ℝ} (hR : 0 < R) (v : Plane2) (hv0 : 0 < ‖v‖) (hd_le : ‖v‖ / 2 ≤ R) :
    volume {u : Plane2 | ‖u‖ < R ∧ ‖v‖ ^ 2 / 2 ≤ inn2 u v} =
      ofR (R ^ 2 * (arccos (‖v‖ / (2 * R)) - sin (2 * arccos (‖v‖ / (2 * R))) / 2)) := by
  set L := ‖v‖; set d := L / 2; set c := v 0 / L; set s := v 1 / L; have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hLsq : v 0 ^ 2 + v 1 ^ 2 = L ^ 2 := (plane2_norm_sq v).symm; dsimp [c, s]; field_simp; exact hLsq
  let rotFun (u : Plane2) : Plane2 := WithLp.toLp 2 ![c * u 0 - s * u 1, s * u 0 + c * u 1]
  let rotInv (u : Plane2) : Plane2 := WithLp.toLp 2 ![c * u 0 + s * u 1, -s * u 0 + c * u 1]
  let U : Plane2 ≃ₗᵢ[ℝ] Plane2 :=
    { toFun := rotFun, invFun := rotInv
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotFun] <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp [rotFun] <;> ring
      left_inv := fun x => by
        ext i; fin_cases i <;> simp [rotFun, rotInv]
        · exact (by ring : _ = (c ^ 2 + s ^ 2) * x 0).trans (by rw [hcs, one_mul])
        · exact (by ring : _ = (c ^ 2 + s ^ 2) * x 1).trans (by rw [hcs, one_mul])
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [rotFun, rotInv]
        · exact (by ring : _ = (c ^ 2 + s ^ 2) * x 0).trans (by rw [hcs, one_mul])
        · exact (by ring : _ = (c ^ 2 + s ^ 2) * x 1).trans (by rw [hcs, one_mul])
      norm_map' := fun x => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        congr 1; sO [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotFun, Matrix.cons_val_zero,
          Matrix.cons_val_one, norm_eq_abs, sq_abs]
        rw [show (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 = (c ^ 2 + s ^ 2) * (x 0 ^ 2 + x 1 ^ 2)
          by ring, hcs, one_mul] }
  let S : Set Plane2 := {u : Plane2 | ‖u‖ < R ∧ L ^ 2 / 2 ≤ inn2 u v}
  have hmS : MS S := (measurableSet_lt continuous_norm.measurable measurable_const).inter (measurableSet_le
      measurable_const
    (by fun_prop : Measurable fun u : Plane2 => inn2 u v))
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ d ≤ p.1}; have hmT : MS T := (measurableSet_lt
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) measurable_const).inter
    (measurableSet_le measurable_const measurable_fst)
  have hpre : U ⁻¹' S = (fun z : Plane2 => (z 0, z 1)) ⁻¹' T := by
    ext u; sO [mPr, mem_ofPred_eq, S, T]; have hnorm : ‖U u‖ < R ↔ u 0 ^ 2 + u 1 ^ 2 < R ^ 2 := by
      rw [U.norm_map, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; sO [norm_eq_abs, sq_abs]
      exact ⟨fun h => by have :=
          pow_lt_pow_left₀ h (sqrt_nonneg _) two_ne_zero; rwa [sq_sqrt (add_nonneg (sqn _) (sqn _))] at this,
        fun h => by rwa [Real.sqrt_lt' hR]⟩
    have hinner : inn2 (U u) v = L * u 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      sO [RCLike.inner_apply, conj_trivial, U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show v 0 = c * L by dsimp [c]; field_simp, show v 1 = s * L by dsimp [s]; field_simp]
      rw [show c * L * (c * u 0 - s * u 1) + s * L * (s * u 0 + c * u 1) = (c ^ 2 + s ^ 2) * (L * u 0)
        by ring, hcs, one_mul]
    rw [hnorm, hinner]; exact and_congr_right fun _ => ⟨fun h => (dli m2_pos).mpr (le_of_mul_le_mul_left
        (bO[h, show L * (L / 2) = L ^ 2 / 2 by ring]) hv0),
       fun h => by have := mml h hv0.le; lO [this, show L * d = L ^ 2 / 2 by dsimp [d]; ring]⟩
  rw [show volume S = volume T by rw [← U.measurePreserving.measure_preimage hmS.nullMeasurableSet, hpre,
    plane2_to_prod_mp.measure_preimage hmT.nullMeasurableSet], volume_eq_prod, Measure.prod_apply hmT]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Icc d R).indicator (fun x => ofR (2 * sqrt (R ^ 2 - x ^ 2))) x := fun x => by
    by_cases hx : x ∈ Ico d R
    · have hxcc : x ∈ Icc d R := ⟨hx.1, hx.2.le⟩; rw [indicator_of_mem hxcc]
      have hsq : 0 < R ^ 2 - x ^ 2 := sub_pos.mpr (sl0 (le_trans (dnn (norm_nonneg _) m2_nn) hx.1) hx.2)
      have hpre_x : Prod.mk x ⁻¹' T = Ioo (-sqrt (R ^ 2 - x ^ 2)) (sqrt (R ^ 2 - x ^ 2)) := by
        ext y; sO [mPr, mem_ofPred_eq, T, Set.mem_Ioo, hx.1, and_true]
        refine ⟨fun hy => abs_lt.mp (sq_lt_sq.mp (by rw [sq_sqrt hsq.le]; linarith) |>.trans_eq (abs_of_pos
            (sqrt_pos.mpr
          hsq))), fun ⟨h1, h2⟩ => ?_⟩
        have h4 := sl0 (abs_nonneg y) (abs_lt.mpr ⟨h1, h2⟩); rw [sq_abs, sq_sqrt hsq.le] at h4; linarith
      rw [hpre_x, volume_Ioo]; congr 1; ring
    · by_cases hxR : x = R
      · have hemp : Prod.mk R ⁻¹' T = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => bO[hy.1, sq_nonneg y]
        rw [hxR, indicator_of_mem (Set.right_mem_Icc.mpr hd_le), sub_self, Real.sqrt_zero, mul_zero,
          ofReal_zero, hemp, measure_empty]
      · have hnot : x ∉ Icc d R := fun h => hx ⟨h.1, lt_of_le_of_ne h.2 hxR⟩
        have hemp : Prod.mk x ⁻¹' T = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hnot ⟨hy.2,
          lsq hR.le (bO[hy.1, sq_nonneg y])⟩
        rw [indicator_of_notMem hnot, hemp, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc
    (by fun_prop)) (evfa fun _ => mnn m2_nn (sqrt_nonneg _)), restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hd_le]
  set α := arccos (L / (2 * R)); have hcos : R * cos α = d := by
    rw [cos_arccos (bO[dnn (norm_nonneg v) (mpos m2_pos hR).le] : -1 ≤ L / (2 * R)) ((div_le_one (mpos m2_pos hR)).mpr
      (by dsimp [d] at hd_le; linarith))]; dsimp [d]; field_simp
  rw [← hcos, cap_integral_eq hR.le (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr bp)]
private lemma thue_cap_disj {r R0 : ℝ} (hr0 : 0 < r) (hR0 : 3 * R0 ^ 2 = r ^ 2) {u v1 v2 : Plane2}
    (hu : ‖u‖ < R0) (h1r : r < ‖v1‖) (h2r : r < ‖v2‖) (h12r : r < ‖v1 - v2‖)
    (hi1 : ‖v1‖ ^ 2 / 2 ≤ inn2 u v1) (hi2 : ‖v2‖ ^ 2 / 2 ≤ inn2 u v2) : False := by
  have hlt : ∀ w : Plane2, ‖w‖ ^ 2 / 2 ≤ inn2 u w → ‖u - w‖ < R0 := fun w hw => by
    have : ‖u - w‖ ^ 2 ≤ ‖u‖ ^ 2 := (by rw [norm_sub_sq_real]; linarith); exact (lsq (norm_nonneg u) this).trans_lt hu
  set a := u; set b := u - v1; set c := u - v2
  have hid : ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a + b + c‖ ^ 2 = 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    sO [plane2_norm_sq, PiLp.sub_apply, PiLp.add_apply]; ring
  have hab : r < ‖a - b‖ := by rw [show a - b = v1 by dO [a, b]; abel]; exact h1r
  have hca : r < ‖c - a‖ := by rw [show c - a = -v2 by dO [c, a]; abel, norm_neg]; exact h2r
  have hbc : r < ‖b - c‖ := by rw [show b - c = v2 - v1 by dO [b, c]; abel, norm_sub_rev]; exact h12r
  lO [hid, hR0, sl0 (norm_nonneg _) hu, sl0 (norm_nonneg _) (hlt v1 hi1), sl0 (norm_nonneg _) (hlt v2 hi2),
    sl0 hr0.le hab, sl0 hr0.le hbc, sl0 hr0.le hca, sqn ‖a + b + c‖]
private lemma thue_arc_sum_le {Nx : Finset Torus2} {r R0 : ℝ} (hr0 : 0 < r) (hR0 : 0 < R0) (v : Torus2 → Plane2)
    (hv_gt : ∀ y ∈ Nx, r < ‖v y‖) (hv_lt : ∀ y ∈ Nx, ‖v y‖ < 2 * R0)
    (hCap_disj : ∀ y ∈ Nx, ∀ z ∈ Nx, y ≠ z → Disjoint {u : Plane2 | ‖u‖ < R0 ∧ ‖v y‖ ^ 2 / 2 ≤ inn2 u (v y)}
      {u : Plane2 | ‖u‖ < R0 ∧ ‖v z‖ ^ 2 / 2 ≤ inn2 u (v z)})
    (α : Torus2 → ℝ) (hα_eq : ∀ y ∈ Nx, α y = arccos (‖v y‖ / (2 * R0))) (hα_bd : ∀ y ∈ Nx, 0 < α y ∧ α y ≤ πR / 6) :
    ∑ y ∈ Nx, α y ≤ πR := by
  have : Fact (0 < 2 * πR) := ⟨mpos m2_pos pi_pos⟩; let uDir (θ : ℝ) : Plane2 := WithLp.toLp 2 ![cos θ, sin θ]
  let Arc (y : Torus2) : Set AC2π := {t | ‖v y‖ / (2 * R0) < inn2 (uDir (equivIoc π2 0 t).1) (v y) / ‖v y‖}
  have hArc_disj : (Nx : Set Torus2).PairwiseDisjoint Arc := fun y hy z hz hyz => disjoint_left.mpr fun t hty htz => by
      set θ := (equivIoc π2 0 t).1
      have hlt_in : ∀ w ∈ Nx, θ ∈ {t : ℝ | ‖v w‖ / (2 * R0) < inn2 (uDir t) (v w) / ‖v w‖} →
          ‖v w‖ ^ 2 / 2 < R0 * inn2 (uDir θ) (v w) := fun w hw ht => by
        have := (div_lt_div_iff₀ (mpos m2_pos hR0) (hr0.trans (hv_gt w hw))).mp ht; rw [← sq] at this; lO [this]
      have hy' := hlt_in y hy hty; have hz' := hlt_in z hz htz
      have hiy_pos : 0 < R0 * inn2 (uDir θ) (v y) := lt_trans (dpos (sq_pos_of_pos (hr0.trans (hv_gt y hy))) m2_pos) hy'
      have hiz_pos : 0 < R0 * inn2 (uDir θ) (v z) := lt_trans (dpos (sq_pos_of_pos (hr0.trans (hv_gt z hz))) m2_pos) hz'
      set q := max ((‖v y‖ ^ 2 / 2) / (R0 * inn2 (uDir θ) (v y))) ((‖v z‖ ^ 2 / 2) / (R0 * inn2 (uDir θ) (v z)))
      have hq1 : q < 1 := max_lt ((div_lt_one hiy_pos).mpr hy') ((div_lt_one hiz_pos).mpr hz'); set s := (q + 1) / 2
      have hs0 : 0 < s := by
          have hq0 : 0 ≤ q := le_max_of_le_left (dnn (dnn (sqn _) m2_pos.le) hiy_pos.le); dO [s]; linarith
      set w : Plane2 := (s * R0) • uDir θ; have hw_norm : ‖w‖ < R0 := by
        have hu : ‖uDir θ‖ = 1 :=
          by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; sO [uDir, Matrix.cons_val_zero, Matrix.cons_val_one,
            norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [norm_smul, Real.norm_of_nonneg (mnn hs0.le hR0.le), hu, mul_one];
            exact mul_lt_of_lt_one_left hR0 (by dO [s]; linarith)
      exact disjoint_left.mp (hCap_disj y hy z hz hyz)
        ⟨hw_norm, by rw [real_inner_smul_left, mul_assoc]; exact (dli hiy_pos).mp ((le_max_left _ ((‖v z‖ ^ 2 / 2) /
          (R0 * inn2 (uDir θ) (v z)))).trans (by dO [s]; linarith))⟩
        ⟨hw_norm, by rw [real_inner_smul_left, mul_assoc]; exact (dli hiz_pos).mp ((le_max_right ((‖v y‖ ^ 2 / 2) /
          (R0 * inn2 (uDir θ) (v y))) _).trans (by dO [s]; linarith))⟩
  have hmArc : ∀ y ∈ Nx, MS (Arc y) := fun y _ => by
    have hm1 : Measurable fun t : AC2π => (equivIoc π2 0 t).1 :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc π2 0).measurable
    have hm2 : Measurable fun t : AC2π => uDir (equivIoc π2 0 t).1 :=
      (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i =>
        by fin_cases i; exact Real.continuous_cos.measurable.comp hm1; exact continuous_sin.measurable.comp hm1)
    exact measurableSet_lt measurable_const ((continuous_inner.comp (continuous_id.prodMk (continuous_const : Continuous
        fun _ : Plane2 => v y))).measurable.comp hm2 |>.div_const _)
  have hArc_vol : ∀ y ∈ Nx, volume (Arc y) = ofR (2 * α y) := fun y hy => by
    have hLy : 0 < ‖v y‖ := hr0.trans (hv_gt y hy); let zc : ℂ := ⟨v y 0 / ‖v y‖, v y 1 / ‖v y‖⟩
    have hzc_norm : ‖zc‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simpa [sq] using congrArg sqrt (show (v y 0 / ‖v y‖) ^ 2 + (v y 1 / ‖v y‖) ^ 2 = 1
        by field_simp; exact (plane2_norm_sq (v y)).symm)
    set θy := Complex.arg zc; have hinner_eq : ∀ θ : ℝ, inn2 (uDir θ) (v y) / ‖v y‖ = cos (θ - θy) := fun θ => by
      have hzc0 : zc ≠ 0 := fun h => by rw [h, norm_zero] at hzc_norm; exact zero_ne_one hzc_norm
      have hcos_y : cos θy = v y 0 / ‖v y‖ := by simpa [θy, zc, hzc_norm] using Complex.cos_arg hzc0
      have hsin_y : sin θy = v y 1 / ‖v y‖ := by simpa [θy, zc, hzc_norm] using Complex.sin_arg zc
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      sO [RCLike.inner_apply, conj_trivial, uDir, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sub, hcos_y, hsin_y]; field_simp
    let A0 : Set AC2π := (↑) '' Ioo (-(α y)) (α y)
    have hcoe_eq : ∀ (a : ℝ) (s : AC2π), (((equivIoc π2 a s).1 : ℝ) : AC2π) = s := fun a s =>
      (equivIoc π2 a).symm_apply_apply s
    have hα' := hα_bd y hy; have hA0_eq : ((θy : AC2π) + ·) ⁻¹' Arc y = A0 := by
      ext t; sO [mPr, mem_ofPred_eq, Arc, hinner_eq, A0, Set.mem_image, Set.mem_Ioo]
      have hcos_eq : cos ((equivIoc π2 0 ((θy : AC2π) + t)).1 - θy) = cos (equivIoc π2 (-πR) t).1 := by
        have hmod : ((((equivIoc π2 0 ((θy : AC2π) + t)).1 - θy : ℝ)) : AC2π) = t :=
          by rw [QuotientAddGroup.mk_sub, hcoe_eq]; abel
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (hmod.trans (hcoe_eq _ _).symm))
        simp only [zsmul_eq_mul] at hk
        rw [show (equivIoc π2 0 ((θy : AddCircle π2) + t)).1 - θy = (equivIoc π2 (-πR) t).1 +
          ((-k : ℤ) : ℝ) * π2 by push_cast; linarith, Real.cos_add_int_mul_two_pi]
      rw [hcos_eq]; set u := (equivIoc π2 (-πR) t).1; have hu_mem : u ∈ Ioc (-πR) πR :=
        by simpa [show -πR + 2 * πR = πR by ring] using (equivIoc π2 (-πR) t).2
      rw [← cos_arccos (bO[dnn (norm_nonneg (v y)) (mpos m2_pos hR0).le] : -1 ≤ ‖v y‖ / (2 * R0))
        ((div_le_one (mpos m2_pos hR0)).mpr (hv_lt y hy).le), ← hα_eq y hy]
      refine ⟨fun hlt => ⟨u, abs_lt.mp (by_contra fun hge => by
        push Not at hge; have hle := Real.strictAntiOn_cos.antitoneOn ⟨hα'.1.le, hα'.2.trans bO[pi_pos]⟩ ⟨abs_nonneg u,
          abs_le.mpr ⟨hu_mem.1.le, hu_mem.2⟩⟩ hge
        rw [cos_abs] at hle; linarith), hcoe_eq (-πR) t⟩, fun ⟨w, ⟨hw1, hw2⟩, hwt⟩ => by
        subst hwt; rw [show u = w by simpa [u] using congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * πR)
          (a := -πR) ⟨bO[hα'.2, pi_pos, hw1], bO[hα'.2, pi_pos, hw2]⟩), ← cos_abs w]
        exact strictAntiOn_cos ⟨abs_nonneg w, (abs_lt.mpr ⟨hw1, hw2⟩).le.trans (hα'.2.trans bO[pi_pos])⟩
          ⟨hα'.1.le, hα'.2.trans bO[pi_pos]⟩ (abs_lt.mpr ⟨hw1, hw2⟩)⟩
    have hvol_A0 : volume A0 = ofR (2 * α y) := by
      have hpre : (equivIoc π2 (-πR)) ⁻¹' (Subtype.val ⁻¹' Ioo (-(α y)) (α y)) = A0 := by
        ext t; sO [mPr, Set.mem_Ioo, A0, Set.mem_image]
        exact ⟨fun h => ⟨_, h, hcoe_eq (-πR) t⟩, fun ⟨w, ⟨hw1, hw2⟩, hwt⟩ => hwt ▸ by
          rw [congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * πR) (a := -πR) ⟨bO[hα'.2, pi_pos, hw1],
            bO[hα'.2, pi_pos, hw2]⟩)]; exact ⟨hw1, hw2⟩⟩
      rw [← hpre, (measurePreserving_equivIoc π2 (a := -πR)).measure_preimage (measurableSet_Ioo.preimage
          measurable_subtype_coe).nullMeasurableSet,
        (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := -πR) (b :=
          -πR + 2 * πR))).measure_preimage measurableSet_Ioo.nullMeasurableSet,
        rAp measurableSet_Ioo, inter_eq_left.mpr (show Ioo (-α y) (α y) ⊆ Ioc (-πR) (-πR + 2 *
          πR) from fun w hw => ⟨bO[hw.1, hα'.2, pi_pos], bO[hw.2, hα'.2, pi_pos]⟩), volume_Ioo]; congr 1; ring
    rw [← (measurePreserving_add_left (volume : Measure (AddCircle π2)) (θy : AddCircle (2 *
      πR))).measure_preimage (hmArc y hy).nullMeasurableSet, hA0_eq, hvol_A0]
  have hvol_univ : volume (sUv : Set AC2π) = ofR π2 := by
    rw [← Set.preimage_univ (f := equivIoc π2 0), (measurePreserving_equivIoc π2 (a :=
      0)).measure_preimage MeasurableSet.univ.nullMeasurableSet, ← Set.preimage_univ (f := Subtype.val),
      (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := zR) (b :=
      0 + 2 * πR))).measure_preimage MeasurableSet.univ.nullMeasurableSet,
      rAp MeasurableSet.univ, univ_inter, volume_Ioc, zero_add, sub_zero]
  have htot : ∑ y ∈ Nx, ofR (2 * α y) ≤ ofR π2 :=
    ((sum_congr rfl fun y hy => (hArc_vol y hy).symm).trans (measure_biUnion_finset hArc_disj hmArc).symm).trans_le
      ((measure_mono (Set.subset_univ _)).trans_eq hvol_univ)
  rw [← ofReal_sum_of_nonneg fun y hy => mnn m2_nn (hα_bd y hy).1.le, ofReal_le_ofReal_iff (mnn m2_nn pi_n), ← mul_sum]
      at htot
  linarith
private lemma thue_voronoi_cell_ge {I : Finset Torus2} {r : ℝ} (hr0 : 0 < r) (hr15 : r < 1 / 5)
    (hsep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → r < dist x y) {x : Torus2} (hx : x ∈ I) :
    ofR (s32 * r ^ 2) ≤ tM (ball x (r / sq3) ∩ ⋂ y ∈ I.erase x, {u : Torus2 | dist u x < dist u y}) := by
  set R0 := r / sq3; have hR0_pos : 0 < R0 := dpos hr0 sq3p
  have h2R0_lt : 2 * R0 < 1 / 4 := by dO [R0]; rw [mul_div_assoc', div_lt_iff₀ sq3p]; lO [hr15, sq3_gt85]
  let Wx : Set Torus2 := ball x R0 ∩ ⋂ y ∈ I.erase x, {u : Torus2 | dist u x < dist u y}
  have hmWx : MS Wx := measurableSet_ball.inter (mBiI fun y _ =>
    measurableSet_lt (continuous_id.dist continuous_const).measurable (continuous_id.dist continuous_const).measurable)
  let Nx : Finset Torus2 := (I.erase x).filter fun y => dist x y < 2 * R0
  let v (y : Torus2) : Plane2 := liftPlane2 (y - x); have hv_norm : ∀ y ∈ Nx, ‖v y‖ = dist x y := fun y _ => by
    have h := norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 (y - x))
    rw [toTorus2_liftPlane2] at h; rw [dist_eq_norm, norm_sub_rev]; exact h.symm
  have hv_gt : ∀ y ∈ Nx, r < ‖v y‖ := fun y hy => by
    rw [hv_norm y hy]; exact hsep x hx y (mem_of_mem_erase (fMp hy).1) (Finset.ne_of_mem_erase (fMp hy).1).symm
  have hv_lt : ∀ y ∈ Nx, ‖v y‖ < 2 * R0 := fun y hy => by rw [hv_norm y hy]; exact (fMp hy).2
  have hv_diff_gt : ∀ y ∈ Nx, ∀ z ∈ Nx, y ≠ z → r < ‖v y - v z‖ := fun y hy z hz hyz =>
    (hsep y (mem_of_mem_erase (fMp hy).1) z (mem_of_mem_erase (fMp hz).1) hyz).trans_le
      ((show dist y z = dist (toTorus2 (v y)) (toTorus2 (v z)) by
        sO [v, toTorus2_liftPlane2, dist_eq_norm, sub_sub_sub_cancel_right]).le.trans (dist_toTorus2_le _ _))
  have hRsq : 3 * R0 ^ 2 = r ^ 2 := by dO [R0]; rw [div_pow, sq3sq]; ring
  let Cap (y : Torus2) : Set Plane2 := {u : Plane2 | ‖u‖ < R0 ∧ ‖v y‖ ^ 2 / 2 ≤ inn2 u (v y)}
  have hCap_disj : ∀ y ∈ Nx, ∀ z ∈ Nx, y ≠ z → Disjoint (Cap y) (Cap z) := fun y hy z hz hyz =>
    disjoint_left.mpr fun u huy huz => thue_cap_disj hr0 hRsq huy.1 (hv_gt y hy) (hv_gt z hz)
      (hv_diff_gt y hy z hz hyz) huy.2 huz.2
  let α (y : Torus2) : ℝ := arccos (‖v y‖ / (2 * R0)); have hα_bd : ∀ y ∈ Nx, 0 < α y ∧ α y ≤ πR / 6 := fun y hy => by
    have h2 : sq3 / 2 ≤ ‖v y‖ / (2 * R0) := (ldi bp).mpr
      bO[hv_gt y hy, show sq3 / 2 * (2 * R0) = r by dO [R0]; field_simp]
    refine ⟨Real.arccos_pos.mpr ((div_lt_one bp).mpr (hv_lt y hy)), ?_⟩
    rw [show πR / 6 = arccos s32 by rw [← Real.cos_pi_div_six, Real.arccos_cos (dnn pi_n (by norm_num)) bO[pi_pos]]]
    exact Real.arccos_le_arccos h2
  have hsum_α := thue_arc_sum_le hr0 hR0_pos v hv_gt hv_lt hCap_disj α (fun _ _ => rfl) hα_bd
  let B0 : Set Plane2 := ball (0 : Plane2) R0; let A : Set Plane2 := B0 \ ⋃ y ∈ Nx, Cap y
  have hmCap : ∀ y ∈ Nx, MS (Cap y) := fun y _ => (measurableSet_lt continuous_norm.measurable
    measurable_const).inter (measurableSet_le measurable_const
        (by fun_prop : Measurable fun u : Plane2 => @inner ℝ Plane2 _ u (v y)))
  have hmA : MS A := measurableSet_ball.diff (MeasurableSet.biUnion (countable_toSet _) hmCap)
  have hA_sub : A ⊆ centeredSq2 := fun z hz => closedBall_zero_subset_centeredSq2 bl (ball_subset_closedBall hz.1)
  have hA_map : ∀ z ∈ A, toTorus2 z ∈ (x + ·) ⁻¹' Wx := fun z ⟨hzB, hzN⟩ => by
    have hzx : dist (x + toTorus2 z) x = ‖z‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_toTorus2_eq_of_mem (hA_sub ⟨hzB, hzN⟩)]
    refine ⟨by rw [mem_ball, hzx]; exact mem_ball_zero_iff.mp hzB, Set.mem_iInter₂.mpr fun y hy => ?_⟩
    rw [mem_ofPred_eq, hzx]; by_cases hyN : y ∈ Nx
    · have hlt_inner : @inner ℝ Plane2 _ z (v y) < ‖v y‖ ^ 2 / 2 :=
        by_contra fun hge => hzN (mem_biUnion hyN ⟨mem_ball_zero_iff.mp hzB, not_lt.mp hge⟩)
      have hnorm_lt : ‖z‖ < ‖z - v y‖ := (abs_lt_of_sq_lt_sq' (by rw [norm_sub_sq_real]; linarith) (norm_nonneg _)).2
      have hsub_lt : ∀ i : Fin 2, |z i - v y i| < 1 / 2 := fun i => (abs_sub (z i) (v y i)).trans_lt
        bO[(norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans_lt (mem_ball_zero_iff.mp hzB),
          (norm_eq_abs _ ▸ PiLp.norm_apply_le (v y) i).trans_lt (hv_lt y hyN), h2R0_lt, show R0 = (2 * R0) / 2 by ring]
      have hdist_eq : dist (x + toTorus2 z) y = ‖z - v y‖ := by
        rw [show dist (x + toTorus2 z) y = dist (toTorus2 z) (toTorus2 (v y)) by
          sO [dist_eq_norm, v, toTorus2_liftPlane2]; congr 1; abel]
        exact dist_toTorus2_eq_of_coord_lt hsub_lt
      rwa [hdist_eq]
    · have hge2 : 2 * R0 ≤ dist x y := by_contra fun hlt => hyN (mem_filter.mpr ⟨hy, not_le.mp hlt⟩)
      have htri := dist_triangle x (x + toTorus2 z) y; rw [dist_comm x (x + toTorus2 z), hzx] at htri
      linarith [mem_ball_zero_iff.mp hzB]
  have hvol_W : volume A ≤ tM Wx := by
    simpa [(torusMeas2_measurePreserving_add_left x).measure_preimage hmWx.nullMeasurableSet]
      using volume_le_torusMeas2_of_toTorus2_mapsTo hA_sub hmA hA_map
  have hvol_B0 : volume B0 = ofR (πR * R0 ^ 2) := by
    have hcb_le : volume (closedBall (0 : Plane2) R0) ≤ volume B0 := by
      have hcb : volume (closedBall (0 : Plane2) R0) ≤ volume B0 + volume (sphere (0 : Plane2) R0) :=
        (ball_union_sphere (x := (0 : Plane2)) (ε := R0)).symm ▸ measure_union_le B0 (sphere (0 : Plane2) R0)
      simpa [Measure.addHaar_sphere volume (0 : Plane2) R0] using hcb
    rw [le_antisymm (measure_mono ball_subset_closedBall) hcb_le, EuclideanSpace.volume_closedBall_fin_two,
      ← ofReal_pow hR0_pos.le, ← ofReal_mul (sqn R0), mul_comm]
  have hfac_nn : 0 ≤ 1 - 3 * sq3 / π2 := sbn ((div_le_one bp).mpr bO[sq3_lt2, pi_gt_three])
  have hvol_caps : volume (⋃ y ∈ Nx, Cap y) ≤ ofR (R0 ^ 2 * (πR - 3 * sq3 / 2)) := by
    have hcap_le : ∀ y ∈ Nx, volume (Cap y) ≤ ofR (R0 ^ 2 * (1 - 3 * sq3 / π2) * α y) := fun y hy => by
      rw [plane2_cap_volume_eq hR0_pos (v y) (hr0.trans (hv_gt y hy)) bO[hv_lt y hy]]
      refine ofL ?_; have hsin := sin_ge_secant_pi_div_three (u := 2 * α y) bO[(hα_bd y hy).1] bO[(hα_bd y hy).2]
      rw [mul_assoc]; exact mml bO[hsin, show (3 * sq3 / π2) * (2 * α y) / 2 = (3 * sq3 / π2) * α y by field_simp] (sqn
          R0)
    refine (measure_biUnion_finset_le Nx Cap).trans ((sum_le_sum hcap_le).trans ?_)
    rw [← ofReal_sum_of_nonneg fun y hy => mnn (mnn (sqn R0) hfac_nn) (hα_bd y hy).1.le, ← mul_sum]
    exact ofL ((mml hsum_α (mnn (sqn R0) hfac_nn)).trans_eq (by field_simp))
  have hfinB : volume B0 ≠ ⊤ := hvol_B0 ▸ ofReal_ne_top
  have hfinA : volume A ≠ ⊤ := ne_top_of_le_ne_top hfinB (measure_mono sdiff_subset)
  have hfinC : volume (⋃ y ∈ Nx, Cap y) ≠ ⊤ := ne_top_of_le_ne_top ofReal_ne_top hvol_caps
  have htr := toReal_mono (add_ne_top.mpr ⟨hfinA, hfinC⟩) ((measure_mono fun z hz =>
    by by_cases h : z ∈ ⋃ y ∈ Nx, Cap y; exact Or.inr h; exact Or.inl ⟨hz, h⟩).trans (measure_union_le _ _))
  rw [toReal_add hfinA hfinC, hvol_B0, toReal_ofReal (mnn pi_n (sqn R0))] at htr
  have hC_r := tRl (mnn (sqn R0) bO[sq3_lt2, pi_gt_three]) hvol_caps
  have hRsq2 : (3 * sq3 / 2) * R0 ^ 2 = s32 * r ^ 2 := by rw [← hRsq]; ring
  exact (by rw [← ofReal_toReal hfinA]; exact ofL bl : ofR (s32 * r ^ 2) ≤ volume A).trans hvol_W
/-- **Thue's Hexagon-Packing / Voronoi-Area Bound on the Flat Unit Torus:** any `r`-separated finite point set `I` on
`Torus2` (`0 < r < 1 / 5`) satisfies `|I| * (√3 / 2 * r^2) ≤ 1`. -/
theorem torus2_thue_packing_card_le {I : Finset Torus2} {r : ℝ} (hr0 : 0 < r) (hr15 : r < 1 / 5) (hsep : ∀ x ∈ I,
    ∀ y ∈ I, x ≠ y → r < dist x y) : (I.card : ℝ) * ((sq3 / 2) * r ^ 2) ≤ 1 := by
  let W (x : Torus2) : Set Torus2 := ball x (r / sq3) ∩ ⋂ y ∈ I.erase x, {u : Torus2 | dist u x < dist u y}
  have hmW : ∀ x ∈ I, MS (W x) := fun x _ => measurableSet_ball.inter (mBiI fun y _ =>
    measurableSet_lt (continuous_id.dist continuous_const).measurable (continuous_id.dist continuous_const).measurable)
  have hdisj : (I : Set Torus2).PairwiseDisjoint W := fun x hx y hy hxy => disjoint_left.mpr fun u hux huy => by
      have h1 : dist u x < dist u y := Set.mem_iInter₂.mp hux.2 y (mem_erase.mpr ⟨hxy.symm, hy⟩)
      have h2 : dist u y < dist u x := Set.mem_iInter₂.mp huy.2 x (mem_erase.mpr ⟨hxy, hx⟩); linarith
  have hsum_le : ∑ x ∈ I, ofR (s32 * r ^ 2) ≤ 1 := (sum_le_sum fun x hx => thue_voronoi_cell_ge hr0 hr15 hsep hx).trans
    ((measure_biUnion_finset hdisj hmW).symm.trans_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ))
  rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_, ofReal_one.symm, ofReal_le_ofReal_iff zero_le_one]
      at hsum_le
  exact hsum_le
private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun (z : ℤ) => by
    rw [show (Int.floor : ℝ → ℤ) ⁻¹' {z} = Ico (z : ℝ) ((z : ℝ) + 1) by
      ext x; sO [mPr, mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]]
    exact measurableSet_Ico
private lemma tendsto_Cn_exp_neg2log {C : ℝ} (hC : 0 < C) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hle : ∀ᶠ n : ℕ in atTop,
    f n ≤ (C * ↑n) * exp (-2 * log ↑n)) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero' (evfa hf0) ?_ (tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (log C)
    (Filter.tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))))
  filter_upwards [hle, eventually_ge_atTop 2] with n hfn hn2; have hnp : zR < n := npos bo
  refine hfn.trans_eq ?_; dO [Function.comp_apply]; rw [exp_add, exp_log hC, exp_neg, exp_log hnp,
    show -2 * log ↑n = -log ↑n + -log ↑n by ring, exp_add, exp_neg, exp_log hnp]; field_simp
/-! ### Section 3C: Dense McDiarmid '03 (`χ / ω → 2 √3 / π`) -/
private lemma dense_omega_lower_bound {n : ℕ} {r η : ℝ} (hr0 : 0 < r) (hr12 : r < 1 / 2) (hη0 : 0 < η) (hη1 : η ≤
    1) : rM n {X | (ωG (tG X r) : ℝ) ≤ (1 - η) * (↑n * (π4 * r ^ 2))} ≤ ofR (exp (-(η ^ 2 *
    (↑n * (π4 * r ^ 2)) / 4))) := by
  let D : Set Torus2 := cB (0 : Torus2) (r / 2); have hp : tM D = ofR (π4 * r ^ 2) := by
    rw [torusMeas2_closedBall_eq (0 : Torus2) bp bl]; congr 1; ring
  have hp1 : π4 * r ^ 2 ≤ 1 := (pi4_r2_le_half hr0.le hr12.le).trans bO[]
  have hsub : {X : FnT n | (ωG (tG X r) : ℝ) ≤ (1 - η) * (↑n * (π4 * r ^ 2))} ⊆
      {X : FnT n | (#(Fu.filter fun u => X u ∈ D) : ℝ) ≤ (1 - η) * (↑n * (π4 *
        r ^ 2))} := fun X hX => by
      have hcl : #(Fu.filter fun u => X u ∈ D) ≤ ωG (tG X r) :=
        le_sup (f := Finset.card) (fMpr ⟨fMu _, fun u hu v hv huv => ⟨huv, by
          have hu' : dist (X u) 0 ≤ r / 2 := mem_closedBall.mp (fMp hu).2
          have hv' : dist (X v) 0 ≤ r / 2 := mem_closedBall.mp (fMp hv).2
          have htri := dist_triangle (X u) 0 (X v); rw [dist_comm 0 (X v)] at htri; linarith⟩⟩)
      have hX' : (ωG (tG X r) : ℝ) ≤ (1 - η) * (↑n * (π4 * r ^ 2)) := hX; exact (cast_le.mpr hcl).trans hX'
  exact (measure_mono hsub).trans (pi_count_lower_le tM n isClosed_closedBall.measurableSet bp le_rfl hp1 hη0.le hη1 hp)
private def closedCell (K : ℕ) (a b : ℤ) : Set Torus2 := toTorus2 '' {z : Plane2 | z 0 ∈ Icc ((a : ℝ) / K) (((a +
    1 : ℤ) : ℝ) / K) ∧ z 1 ∈ Icc ((b : ℝ) / K) (((b + 1 : ℤ) : ℝ) / K)}
private lemma isCompact_closedCell (K : ℕ) (a b : ℤ) : IsCompact (closedCell K a b) := by
  let R : Set (Fin 2 → ℝ) := upi fun i =>
    if i = 0 then Icc ((a : ℝ) / K) (((a + 1 : ℤ) : ℝ) / K) else Icc ((b : ℝ) / K) (((b + 1 : ℤ) : ℝ) / K)
  have hR : IsCompact R := isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc
  have heq : {z : Plane2 | z 0 ∈ Icc ((a : ℝ) / K) (((a + 1 : ℤ) : ℝ) / K) ∧
      z 1 ∈ Icc ((b : ℝ) / K) (((b + 1 : ℤ) : ℝ) / K)} = (WithLp.toLp 2) '' R := by
    ext z; sO [mem_ofPred_eq, Set.mem_image, R, Set.mem_pi, sMu, true_implies]
    exact ⟨fun ⟨h0, h1⟩ => ⟨z.ofLp, fun i => by fin_cases i; exact h0; exact h1, rfl⟩, fun ⟨f, hf, hfz⟩ =>
      hfz ▸ ⟨by simpa using hf 0, by simpa using hf 1⟩⟩
  rw [closedCell, heq, ← Set.image_comp]
  exact hR.image (continuous_toTorus2.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)))
private lemma closedCell_diam_le {K : ℕ} (hK : 0 < K) (a b : ℤ) {x y : Torus2}
    (hx : x ∈ closedCell K a b) (hy : y ∈ closedCell K a b) : dist x y ≤ sqrt 2 / K := by
  obtain ⟨z, ⟨hz0, hz1⟩, rfl⟩ := hx; obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := hy; refine (dist_toTorus2_le z w).trans ?_
  have hK0 := npos hK; rw [Int.cast_add, Int.cast_one, add_div] at hz0 hw0 hz1 hw1
  have h0 : |z 0 - w 0| ≤ 1 / ↑K := abs_sub_le_iff.mpr ⟨by linarith [hz0.2, hw0.1], by linarith [hw0.2, hz0.1]⟩
  have h1 : |z 1 - w 1| ≤ 1 / ↑K := abs_sub_le_iff.mpr ⟨by linarith [hz1.2, hw1.1], by linarith [hw1.2, hz1.1]⟩
  rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; sO [PiLp.sub_apply, norm_eq_abs, sq_abs]
  have hsq : (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 ≤ (sqrt 2 / K) ^ 2 := by
    rw [div_pow, sq_sqrt m2_nn]
    have s0 : (z 0 - w 0) ^ 2 ≤ (1 / ↑K) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) h0 2
    have s1 : (z 1 - w 1) ^ 2 ≤ (1 / ↑K) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) h1 2
    linarith [show (1 / ↑K) ^ 2 + (1 / ↑K) ^ 2 = 2 / (K : ℝ) ^ 2 by ring]
  exact (sqrt_le_sqrt hsq).trans_eq (sqrt_sq bp)
private lemma exists_closedCell_mem {K : ℕ} (hK : 0 < K) (x : Torus2) : ∃ a b : Fin K, x ∈ closedCell K a.1 b.1 := by
  have hK0 := npos hK; let u : Fin 2 → ℝ := fun i => (AddCircle.equivIco oR 0 (x i)).1
  have hu : ∀ i, u i ∈ Ico zR 1 := fun i => by simpa [u] using (AddCircle.equivIco oR 0 (x i)).2
  let c : Fin 2 → Fin K := fun i => ⟨nF (K * u i),
    (Nat.floor_lt (mnn hK0.le (hu i).1)).mpr (mul_lt_of_lt_one_right hK0 (hu i).2)⟩
  have hmem : ∀ i, u i ∈ Icc (((c i).1 : ℝ) / K) ((((c i).1 : ℤ) + 1 : ℤ) / (K : ℝ)) := fun i => by
    constructor
    · rw [dli hK0, mul_comm]; exact Nat.floor_le (mnn hK0.le (hu i).1)
    · rw [ldi hK0, mul_comm]; push_cast; exact (lt_floor_add_one _).le
  refine ⟨c 0, c 1, WithLp.toLp 2 ![u 0, u 1], ⟨by simpa using hmem 0, by simpa using hmem 1⟩, ?_⟩; ext i; fin_cases i
  · exact (AddCircle.equivIco oR 0).symm_apply_apply (x 0)
  · exact (AddCircle.equivIco oR 0).symm_apply_apply (x 1)
private lemma exists_offset_cell_of_dist {K M : ℕ} (hK : 0 < K) {r : ℝ} (_hr0 : 0 < r) (_hr14 : r < 1 /
    4) (hKM : ↑K * r + 2 ≤ M) {a0 b0 : Fin K} {x y : Torus2} (hx : x ∈ closedCell K a0.1 b0.1) (hxy : dist x y ≤
    r) : ∃ da db : Fin (2 * M + 1), y ∈ closedCell K ((a0.1 : ℤ) + (da.1 : ℤ) - M) ((b0.1 : ℤ) + (db.1 : ℤ) - M) := by
  have hK0 := npos hK; obtain ⟨zx, ⟨hz0, hz1⟩, rfl⟩ := hx
  let v : Plane2 := liftPlane2 (y - toTorus2 zx); have hv_norm : ‖v‖ = dist (toTorus2 zx) y := by
    rw [dist_comm, dist_eq_norm, ← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2]
  let w : Plane2 := zx + v; have hw_eq : toTorus2 w = y := by
    ext i; sO [w, toTorus2, PiLp.add_apply, QuotientAddGroup.mk_add]
    have hvi : ((v i : ℝ) : AC1) = (y - toTorus2 zx) i := by
      simpa [toTorus2, v] using congrFun (congrArg WithLp.ofLp (toTorus2_liftPlane2 (y - toTorus2 zx))) i
    rw [hvi]; simp [toTorus2]
  have hcoord : ∀ (i : Fin 2) (c0 : Fin K), zx i ∈ Icc ((c0.1 : ℝ) / K) (((c0.1 + 1 : ℤ) : ℝ) / K) →
      ∃ d : Fin (2 * M + 1), w i ∈ Icc ((((c0.1 : ℤ) + (d.1 : ℤ) - M : ℤ) : ℝ) / K)
        (((((c0.1 : ℤ) + (d.1 : ℤ) - M) + 1 : ℤ) : ℝ) / K) := fun i c0 hzi => by
    let c1 : ℤ := Int.floor (↑K * w i); have hvi : |v i| ≤ r := (PiLp.norm_apply_le v i).trans (hv_norm.le.trans hxy)
    have hzxi : ↑c0.1 ≤ ↑K * zx i ∧ ↑K * zx i ≤ (c0.1 : ℝ) + 1 := by
      push_cast at hzi
      exact ⟨(dli hK0).mp hzi.1 |>.trans_eq (mul_comm _ _), (mul_comm _ _).trans_le ((ldi hK0).mp hzi.2)⟩
    have hkv : |↑K * v i| ≤ ↑K * r := by rw [abs_mul, abs_of_pos hK0]; exact mml hvi hK0.le
    have hdiff : ↑K * w i = ↑K * zx i + ↑K * v i := by simp [w, mul_add]
    have hbd : |(c1 : ℝ) - (c0.1 : ℝ)| ≤ (M : ℝ) := abs_le.mpr
      ⟨by linarith [(abs_le.mp hkv).1, Int.lt_floor_add_one (↑K * w i)],
       by linarith [(abs_le.mp hkv).2, Int.floor_le (↑K * w i)]⟩
    have hint : -(M : ℤ) ≤ c1 - c0.1 ∧ c1 - c0.1 ≤ M := by
      have ⟨h1, h2⟩ := abs_le.mp hbd
      exact ⟨by exact_mod_cast (by push_cast; linarith : -↑M ≤ ((c1 - c0.1 : ℤ) : ℝ)),
        by exact_mod_cast (by push_cast; linarith : ((c1 - c0.1 : ℤ) : ℝ) ≤ (M : ℝ))⟩
    refine ⟨⟨(c1 - c0.1 + M).toNat, by omega⟩, ?_⟩
    rw [show ((c0.1 : ℤ) + (((c1 - c0.1 + M).toNat : ℤ)) - M) = c1 by omega]
    exact ⟨(dli hK0).mpr (by rw [mul_comm]; exact Int.floor_le _), (ldi hK0).mpr
      (by rw [mul_comm]; push_cast; exact (Int.lt_floor_add_one _).le)⟩
  obtain ⟨da, hda⟩ := hcoord 0 a0 hz0; obtain ⟨db, hdb⟩ := hcoord 1 b0 hz1; exact ⟨da, db, w, ⟨hda, hdb⟩, hw_eq⟩
private lemma dense_omega_upper_bound {n m : ℕ} (hm : 1 ≤ m) {r η : ℝ} (hr0 : 0 < r)
    (hD14 : r * (1 + 3 / ↑m) < 1 / 4) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm_eta : (1 + 3 / ↑m) ^ 2 ≤ 1 + η / 3) : let K := Nat.ceil (↑m / r); let M := m + 3
    rM n {X | (1 + η) * (↑n * (π4 * r ^ 2)) ≤ (ωG (tG X r) : ℝ)} ≤ ofR (((K : ℝ) ^ 2 * tR ^ ((2 * M + 1) ^ 2)) *
        exp (-((η / 2) ^ 2 * (↑n * (π4 * (r * (1 + 3 / ↑m)) ^ 2)) / 6))) := by
  intro K M; have hm0 : zR < m := npos bo; have hK_ge : ↑m / r ≤ K := Nat.le_ceil _
  have hK_pos : 0 < K := Nat.ceil_pos.mpr bp; have hK0 : zR < K := npos hK_pos; have hKM : ↑K * r + 2 ≤ M := by
    have hlt : ↑K < ↑m / r + 1 := nCla bp
    have h1 : ↑K * r < m + r := by simpa [add_mul, div_mul_cancel₀ _ hr0.ne'] using mul_lt_mul_of_pos_right hlt hr0
    have hr1 : r < 1 := bO[hD14, mul_add1_le hr0.le (dnn m3p.le hm0.le)]; dsimp [M]; push_cast; linarith
  set D := r * (1 + 3 / ↑m); have hD0 : 0 < D := bp; set q := π4 * D ^ 2; have hq0 : 0 < q := bp
  have hq1 : q ≤ 1 := (pi4_r2_le_half hD0.le (hD14.le.trans bO[])).trans bO[]; by_cases hn0 : n = 0
  · subst hn0; refine prob_le_one.trans ?_; rw [ofReal_one.symm]; refine ofL ?_
    sO [Nat.cast_zero, zero_mul, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
    have hK1 : oR ≤ ↑K := by exact_mod_cast hK_pos
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ one_le_two)
  have hn_pos := npos (Nat.pos_of_ne_zero hn0)
  let idx := (Fin K × Fin K) × Finset (Fin (2 * M + 1) × Fin (2 * M + 1)); let U (p : idx) : Set Torus2 :=
    ⋃ d ∈ p.2, closedCell K ((p.1.1.1 : ℤ) + (d.1.1 : ℤ) - M) ((p.1.2.1 : ℤ) + (d.2.1 : ℤ) - M)
  let good : Finset idx := Fu.filter fun p => tM (U p) ≤ ofR q
  have hsub : {X : FnT n | (1 + η) * (↑n * (π4 * r ^ 2)) ≤ (ωG (tG X r) : ℝ)} ⊆ ⋃ p ∈ good, {X : FnT n |
        (1 + η / 2) * (↑n * q) ≤ (#(Fu.filter fun u => X u ∈ U p) : ℝ)} := by
    intro X hX; have hX' : (1 + η) * (↑n * (π4 * r ^ 2)) ≤ (ωG (tG X r) : ℝ) := hX
    have hne_cl : 0 < ωG (tG X r) := Nat.cast_pos.mp (lt_of_lt_of_le bp hX')
    obtain ⟨C, hCmem, hCcard⟩ := exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) =>
      (tG X r).IsClique (S : Set (Fin n))) ⟨∅, fMpr ⟨fMu _, fun _ h => absurd h (notMem_empty _)⟩⟩ Finset.card
    have hC_cl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (tG X r).Adj u v := (fMp hCmem).2
    obtain ⟨u0, hu0⟩ := card_pos.mp (by rw [← hCcard]; exact hne_cl)
    obtain ⟨a0, b0, hx0⟩ := exists_closedCell_mem hK_pos (X u0)
    have hoff : ∀ u ∈ C, ∃ d : Fin (2 * M + 1) × Fin (2 * M + 1),
        X u ∈ closedCell K ((a0.1 : ℤ) + (d.1.1 : ℤ) - M) ((b0.1 : ℤ) + (d.2.1 : ℤ) - M) := fun u hu => by
      have hdist : dist (X u0) (X u) ≤ r := by
        by_cases heq : u0 = u; · rw [heq, dist_self]; exact hr0.le
        · exact (hC_cl u0 hu0 u hu heq).2
      obtain ⟨da, db, hmem⟩ := exists_offset_cell_of_dist hK_pos hr0 (by
        lO [hD14, mul_add1_le hr0.le (dnn m3p.le hm0.le)])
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
        have hinv : 1 / ↑K ≤ r / m :=
          by rw [div_le_div_iff₀ hK0 hm0, one_mul]; exact (dli hr0).mp hK_ge |>.trans_eq (mul_comm _ _)
        have h2s : 2 * sqrt 2 < 3 := bO[((Real.sqrt_lt' (by norm_num)).mpr (by norm_num) : sqrt 2 < 3 / 2)]
        rw [show 2 * (sqrt 2 / K) = (2 * sqrt 2) * (1 / K) by ring, show 3 * r / m = 3 * (r / m) by ring]
        exact mul_le_mul h2s.le hinv (odn hK0.le) m3p.le
      linarith [closedCell_diam_le hK_pos _ _ hx1 hXu1, closedCell_diam_le hK_pos _ _ hXu2 hy2,
        dist_triangle x (X u1) y, dist_triangle (X u1) (X u2) y, show D = r + 3 * r / ↑m by dsimp [D]; ring]
    · have hC_sub : C ⊆ Fu.filter fun u : Fin n => X u ∈ U p := fun u hu => by
        obtain ⟨d, hd⟩ := hoff u hu; exact fMpr ⟨fMu _, mem_biUnion (fMpr ⟨fMu _, u, hu, hd⟩) hd⟩
      have hcard_le : (ωG (tG X r) : ℝ) ≤ (#(Fu.filter fun u => X u ∈ U p) : ℝ) := cast_le.mpr
        (by unfold cliqueNumber; rw [hCcard]; exact Finset.card_le_card hC_sub)
      have hq_le : q ≤ (1 + η / 3) * (π4 * r ^ 2) := by
        dsimp [q, D]; rw [mul_pow, show π4 * (r ^ 2 * (1 + 3 / ↑m) ^ 2) = (1 + 3 / ↑m) ^ 2 * (π4 * r ^ 2) by ring]
        exact mmr hm_eta bp
      have hηsq : η ^ 2 ≤ η := by rw [sq]; exact (mmr (bO[hη1] : η ≤ 1) hη0.le).trans_eq (one_mul η)
      have hcoef : (1 + η / 2) * (↑n * q) ≤ (1 + η) * (↑n * (π4 * r ^ 2)) :=
        (by gcongr : _ ≤ (1 + η / 2) * (↑n * ((1 + η / 3) * (π4 * r ^ 2)))).trans <|
        (by ring : _ = ((1 + η / 2) * (1 + η / 3)) * (↑n * (π4 * r ^ 2))).trans_le
          (mmr (by rw [add_mul, mul_add]; lO [hηsq, hη0]) bp)
      exact hcoef.trans (hX'.trans hcard_le)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le good _).trans ?_); have heach : ∀ p ∈ good, rM n {X |
        (1 + η / 2) * (↑n * q) ≤ (#(Fu.filter fun u => X u ∈ U p) : ℝ)} ≤
      ofR (exp (-((η / 2) ^ 2 * (↑n * q) / 6))) := fun p hp => by
    have hle : tM (U p) ≤ ofR q := (fMp hp).2
    exact pi_count_upper_le tM n (p.2.isCompact_biUnion fun d _ => isCompact_closedCell K _ _).measurableSet tRn (tRl
      hq0.le hle) hq1 bl bl (ofReal_toReal (ne_top_of_le_ne_top ofReal_ne_top hle)).symm
  refine (sum_le_sum heach).trans ?_; rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_]
  refine ofL (mmr ((cast_le.mpr (card_le_univ _)).trans_eq ?_) en_)
  sO [idx, card_prod, cfin, Fintype.card_finset, cast_mul, cast_pow, cast_ofNat]; ring
private lemma dense_chi_lower_deterministic {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr15 : r < 1 / 5)
    (X : FnT n) : s32 * (↑n * r ^ 2) ≤ (χG (tG X r) : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  obtain ⟨S, hSmem, hScard⟩ := exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) => ∀ u ∈ S, ∀ v ∈ S,
    ¬(tG X r).Adj u v) ⟨∅, fMpr ⟨fMu _, fun _ h => absurd h (notMem_empty _)⟩⟩ Finset.card
  have hSind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r < dist (X u) (X v) := fun u hu v hv huv => by_contra fun hle =>
    (fMp hSmem).2 u hu v hv ⟨huv, not_lt.mp hle⟩
  have hinj : Set.InjOn X (S : Set (Fin n)) := fun u hu v hv hEq =>
    by_contra fun huv => by have hlt := hSind u hu v hv huv; rw [hEq, dist_self] at hlt; linarith
  have hpack := torus2_thue_packing_card_le hr0 hr15 fun x hx y hy hxy => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hSind u hu v hv fun h => hxy (congrArg X h)
  rw [Finset.card_image_of_injOn hinj, ← hScard] at hpack
  have hprod : (n : ℝ) ≤ (αG (tG X r) : ℝ) * (χG (tG X r) : ℝ) := by exact_mod_cast card_le_indep_mul_chromatic (tG X r)
  have h1 := mml hprod (mnn s32n (sqn r)); have h2 := mmr hpack (nnn (χG (tG X r)))
  have h3 : s32 * (↑n * r ^ 2) ≤ ((αG (tG X r) : ℝ) * (s32 * r ^ 2)) * (χG (tG X r) : ℝ) := bl
  exact h3.trans (by unfold independenceNumber; simpa using h2)
private def shearCell (A B M : ℕ) (k : Fin A) (l : Fin (2 * B)) (p q : Fin M) : Set Torus2 :=
  {x : Torus2 |
    let u0 := (eI0 (x 0)).1; let u1 := (eI0 (x 1)).1
    (2 * B : ℝ) * u1 ∈ Ioc ((l.1 : ℝ) + (q.1 : ℝ) / M) ((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) ∧
    (↑A * u0 - ↑B * u1 - ↑(Int.floor (↑A * u0 - ↑B * u1))) ∈ Ico ((p.1 : ℝ) / M) (((p.1 + 1 : ℕ) : ℝ) / M) ∧
    Int.floor (↑A * u0 - ↑B * u1) % (A : ℤ) = (k.1 : ℤ)}
private lemma measurableSet_shearCell (A B M : ℕ) (k : Fin A) (l : Fin (2 * B)) (p q : Fin M) :
    MS (shearCell A B M k l p q) := by
  have hmc : ∀ i : Fin 2, Measurable fun x : Torus2 => (eI0 (x i)).1 := fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc oR 0).measurable.comp (PiLp.continuous_apply 2 _
      i).measurable)
  have hms : Measurable fun x : Torus2 => ↑A * (eI0 (x 0)).1 - ↑B * (eI0 (x 1)).1 :=
    (measurable_const.mul (hmc 0)).sub (measurable_const.mul (hmc 1))
  have hmfl := measurable_int_floor.comp hms
  exact (measurableSet_Ioc.preimage (measurable_const.mul (hmc 1))).inter ((measurableSet_Ico.preimage (hms.sub
    (measurable_from_top.comp hmfl))).inter ((measurableSet_singleton _).preimage ((measurable_from_top : Measurable
    (· % (A : ℤ))).comp hmfl)))
private lemma torusMeas2_shearCell_eq {A B M : ℕ} (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (k : Fin A) (l : Fin (2 *
    B)) (p q : Fin M) : tM (shearCell A B M k l p q) = ofR (1 / (2 * ↑A * ↑B * ↑M ^ 2)) := by
  have hA0 := npos hA; have hB0 := npos hB; have hM0 := npos hM; let S : Set (ℝ × ℝ) := {u | u.1 ∈ I01 ∧ u.2 ∈ I01 ∧
    (2 * B : ℝ) * u.2 ∈ Ioc ((l.1 : ℝ) + (q.1 : ℝ) / M) ((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) ∧
    (↑A * u.1 - ↑B * u.2 - ↑(Int.floor (↑A * u.1 - ↑B * u.2))) ∈ Ico ((p.1 : ℝ) / M) (((p.1 + 1 : ℕ) : ℝ) / M) ∧
    Int.floor (↑A * u.1 - ↑B * u.2) % (A : ℤ) = (k.1 : ℤ)}
  have hmS : MS S := by
    have hms : Measurable fun u : ℝ × ℝ => ↑A * u.1 - ↑B * u.2 := (measurable_const.mul measurable_fst).sub
      (measurable_const.mul measurable_snd)
    have hmfl := measurable_int_floor.comp hms
    exact (measurableSet_Ioc.preimage measurable_fst).inter ((measurableSet_Ioc.preimage measurable_snd).inter
      ((measurableSet_Ioc.preimage (measurable_const.mul measurable_snd)).inter ((measurableSet_Ico.preimage (hms.sub
      (measurable_from_top.comp hmfl))).inter ((measurableSet_singleton _).preimage ((measurable_from_top : Measurable
      (· % (A : ℤ))).comp hmfl)))))
  have hvol_eq : tM (shearCell A B M k l p q) = (volume : Measure (ℝ × ℝ)) S := by
    have h1d : MeasurePreserving (fun t : AC1 => (eI0 t).1) volume (volume.restrict I01) := by
      simpa [zero_add, Function.comp_def] using (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
        (measurableSet_Ioc (a := zR) (b := 0 + 1))).comp (measurePreserving_equivIoc oR (a := 0))
    have hbase : MeasurePreserving (fun x : Torus2 => (x 0, x 1)) tM (volume.prod volume) :=
      (volume_preserving_finTwoArrow AC1).comp ⟨(PiLp.continuous_ofLp 2 _).measurable, by
        unfold torusMeas2; rw [map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
        exact Measure.map_id⟩
    have hpre : (fun x : Torus2 => ((eI0 (x 0)).1, (eI0 (x 1)).1)) ⁻¹' S = shearCell A B M k l p q := by
      ext x; sO [mPr, mem_ofPred_eq, S, shearCell]
      have h0 : (eI0 (x 0)).1 ∈ I01 := by simpa using (eI0 (x 0)).2
      have h1 : (eI0 (x 1)).1 ∈ I01 := (by simpa using (eI0 (x 1)).2); simp [h0, h1]
    have hmp1 : MeasurePreserving (fun x : Torus2 => ((eI0 (x 0)).1, (eI0 (x 1)).1)) tM ((volume.restrict (Ioc zR
      1)).prod (volume.restrict I01)) := (h1d.prod h1d).comp hbase
    rw [← hpre, hmp1.measure_preimage hmS.nullMeasurableSet, Measure.prod_restrict, rAp hmS,
      inter_eq_left.mpr (show S ⊆ I01 ×ˢ I01 from fun u hu => ⟨hu.1, hu.2.1⟩), volume_eq_prod]
  rw [hvol_eq, volume_eq_prod, Measure.prod_apply_symm hmS]
  let Iy : Set ℝ := Ioc (((l.1 : ℝ) + (q.1 : ℝ) / M) / (2 * B)) (((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) / (2 * B))
  have hIy_sub : Iy ⊆ I01 := fun y hy => by
    have hl : (l.1 : ℝ) + 1 ≤ 2 * B := by exact_mod_cast l.2
    have hq : ((q.1 + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hM0).mpr (by exact_mod_cast q.2)
    exact ⟨lt_of_le_of_lt bp hy.1, hy.2.trans ((div_le_one bp).mpr bl)⟩
  have hsec : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' S) = Iy.indicator (fun _ => ofR (1 / (↑A * ↑M))) y := fun y => by
    by_cases hy : y ∈ Iy
    · rw [indicator_of_mem hy]; have hy01 : y ∈ I01 := hIy_sub hy
      have hty : (2 * B : ℝ) * y ∈ Ioc ((l.1 : ℝ) + (q.1 : ℝ) / M) ((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) :=
        ⟨(div_lt_iff₀ bp).mp hy.1 |>.trans_eq (mul_comm _ _), (mul_comm _ _).trans_le ((ldi bp).mp hy.2)⟩
      let P : Set ℝ := {s | (s - ↑(Int.floor s)) ∈ Ico ((p.1 : ℝ) / M) (((p.1 + 1 : ℕ) : ℝ) / M) ∧ Int.floor s % (A : ℤ)
        = (k.1 : ℤ)}
      have hmP : MS P := (measurableSet_Ico.preimage (measurable_id.sub (measurable_from_top.comp
        measurable_int_floor))).inter ((measurableSet_singleton _).preimage ((measurable_from_top : Measurable (· % (A :
        ℤ))).comp measurable_int_floor))
      let T : Set ℝ := Ioc (-↑B * y) (↑A - ↑B * y) ∩ P
      have hpre_x : (fun x => (x, y)) ⁻¹' S = (fun x : ℝ => ↑A * x - ↑B * y) ⁻¹' T := by
        ext x; sO [mPr, mem_ofPred_eq, S, T, P, mem_inter_iff, hy01, hty, true_and]
        exact and_congr_left fun _ => ⟨fun ⟨h0, h1⟩ => ⟨bO[mul_pos hA0 h0], bO[mmr h1 hA0.le]⟩,
           fun ⟨h0, h1⟩ => ⟨(mul_pos_iff_of_pos_left hA0).mp (bO[h0]), (mul_le_iff_le_one_right hA0).mp (bO[h1])⟩⟩
      have hper_int : ∀ (z : ℤ) (s : ℝ), s + ↑z * ↑A ∈ P ↔ s ∈ P := fun z s => by
        sO [mem_ofPred_eq, P]; have hfl : Int.floor (s + ↑z * ↑A) = Int.floor s + z * (A : ℤ) := by
          rw [show (z : ℝ) * ↑A = ((z * (A : ℤ) : ℤ) : ℝ) by push_cast; rfl, Int.floor_add_intCast]
        rw [hfl, Int.add_mul_emod_self_right]; push_cast; rw [add_sub_add_right_eq_sub]
      let qA : ℤ := Int.ceil (↑B * y / A); let c : ℝ := -↑B * y + (qA : ℝ) * ↑A
      have hc0 : 0 ≤ c := by have := (dli hA0).mp (Int.le_ceil (↑B * y / A)); dsimp [c, qA]; linarith
      have hcA : c < ↑A := by
        have := (lt_div_iff₀ hA0).mp (by linarith [Int.ceil_lt_add_one (↑B * y / A)] : (qA : ℝ) - 1 < ↑B * y / A)
        dsimp [c, qA]; linarith
      have hshift : ∀ (a b : ℝ) (z : ℤ), volume (Ioc (a + ↑z * ↑A) (b + ↑z * ↑A) ∩ P) =
          volume (Ioc a b ∩ P) := fun a b z => by
        have hpre_z : (· + (z : ℝ) * ↑A) ⁻¹' (Ioc (a + ↑z * ↑A) (b + ↑z * ↑A) ∩ P) = Ioc a b ∩ P := by
          ext s; sO [mPr, mem_inter_iff, Set.mem_Ioc, hper_int]
          exact ⟨fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨bl, bl⟩, hP⟩, fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨bl, bl⟩, hP⟩⟩
        rw [← hpre_z, (measurePreserving_add_right volume ((z : ℝ) * ↑A)).measure_preimage (measurableSet_Ioc.inter
          hmP).nullMeasurableSet]
      have hT_shift : volume T = volume (Ioc c (c + A) ∩ P) := by
        rw [show Ioc c (c + A) = Ioc (-↑B * y + (qA : ℝ) * ↑A) ((↑A - ↑B * y) + (qA : ℝ) * ↑A)
          by congr 1; dsimp [c]; ring]
        exact (hshift (-↑B * y) (↑A - ↑B * y) qA).symm
      have hsplit : ∀ a b m : ℝ, a ≤ m → m ≤ b → Ioc a b ∩ P = (Ioc a m ∩ P) ∪ (Ioc m b ∩ P) := fun a b m ham hmb => by
        ext s; sO [mem_inter_iff, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, hP⟩ => (le_or_gt s m).elim (fun h => Or.inl ⟨⟨h1, h⟩, hP⟩) (fun h => Or.inr ⟨⟨h, h2⟩,
            hP⟩),
          fun h => h.elim (fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨h1, h2.trans hmb⟩, hP⟩) (fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨ham.trans_lt h1,
            h2⟩, hP⟩)⟩
      have hshift2 : volume (Ioc ↑A (c + A) ∩ P) = volume (Ioc 0 c ∩ P) := by simpa using hshift 0 c 1
      have hsplit1 := hsplit c (c + A) A hcA.le bl; have hsplit0 := hsplit 0 A c hc0 hcA.le
      have h0A_eq : Ico zR A ∩ P = Ico ((k.1 : ℝ) + (p.1 : ℝ) / M) ((k.1 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) / M) := by
        ext s; sO [mem_inter_iff, Set.mem_Ico, mem_ofPred_eq, P]; constructor
        · rintro ⟨⟨hs0, hsA⟩, ⟨hf1, hf2⟩, hmod⟩; have hflk : Int.floor s = (k.1 : ℤ) := by
            rw [Int.emod_eq_of_lt (Int.floor_nonneg.mpr hs0) (Int.floor_lt.mpr (by exact_mod_cast hsA))] at hmod; exact
                hmod
          rw [hflk, Int.cast_natCast] at hf1 hf2; exact ⟨bl, bl⟩
        · rintro ⟨h1, h2⟩; have hp_lt1 : ((p.1 + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hM0).mpr (by exact_mod_cast p.2)
          have hk_le : (k.1 : ℝ) + 1 ≤ A := (by exact_mod_cast k.2); have hflk : Int.floor s = (k.1 : ℤ) :=
              Int.floor_eq_iff.mpr
            ⟨by rw [Int.cast_natCast]; linarith [show zR ≤ p.1 / M by positivity], by
              rw [Int.cast_natCast]; linarith⟩
          rw [hflk, Int.cast_natCast]; exact ⟨⟨by linarith [show zR ≤ p.1 / M by positivity], bl⟩, ⟨bl, bl⟩,
            Int.emod_eq_of_lt bo (by exact_mod_cast k.2)⟩
      have hvol_T : volume T = ofR (1 / ↑M) := by
        rw [hT_shift, hsplit1, measure_union (disjoint_left.mpr fun _ h1 h2 =>
            not_lt_of_ge h1.1.2 h2.1.1) (measurableSet_Ioc.inter hmP),
          hshift2, add_comm, ← measure_union (disjoint_left.mpr fun _ h1 h2 =>
            not_lt_of_ge h1.1.2 h2.1.1) (measurableSet_Ioc.inter hmP),
          ← hsplit0, measure_congr ((Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm).inter EventuallyEq.rfl), h0A_eq,
            volume_Ico]
        congr 1; push_cast; ring
      have hscale : volume ((fun x : ℝ => ↑A * x - ↑B * y) ⁻¹' T) = ofR ((A : ℝ)⁻¹) * volume T := by
        rw [show (fun x : ℝ => ↑A * x - ↑B * y) ⁻¹' T = (fun x : ℝ => ↑A * x) ⁻¹' ((· - (B : ℝ) *
          y) ⁻¹' T) from rfl, Real.volume_preimage_mul_left hA0.ne', (measurePreserving_sub_right volume ((B : ℝ) *
          y)).measure_preimage (measurableSet_Ioc.inter hmP).nullMeasurableSet, abs_of_pos (inv_pos.mpr hA0)]
      rw [hpre_x, hscale, hvol_T, ← ofReal_mul (inv_nonneg.mpr hA0.le)]; congr 1; ring
    · have hemp : (fun x => (x, y)) ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hy ⟨(div_lt_iff₀ bp).mpr (by linarith [hx.2.2.1.1]), (ldi bp).mpr (by linarith [hx.2.2.1.2])⟩
      rw [indicator_of_notMem hy, hemp, measure_empty]
  simp_rw [hsec]; rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
    show volume Iy = ofR (1 / (2 * ↑B * ↑M)) by dO [Iy]; rw [volume_Ioc]; congr 1; push_cast; field_simp; ring,
    ← ofReal_mul (odn bp)]; congr 1; ring
private lemma tri_lattice_Q_ge {M : ℕ} (hM : 5 ≤ M) {dk dl : ℤ} (hne : dk ≠ 0 ∨ dl ≠ 0)
    {d1 d2 : ℝ} (hd1 : |d1| < 1 / ↑M) (hd2 : |d2| < 1 / ↑M) :
    (1 - 2 / ↑M) ^ 2 ≤ (↑dk + d1) ^ 2 + (↑dk + d1) * (↑dl + d2) + (↑dl + d2) ^ 2 := by
  have hM0 : zR < M := npos bo; let embed (a b : ℝ) : Plane2 := WithLp.toLp 2 ![a + b / 2, (sqrt 3 / 2) * b]
  have h3 : sq3 ^ 2 = 3 := sq3sq; have hnsq : ∀ a b : ℝ, ‖embed a b‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := fun a b => by
    rw [plane2_norm_sq]; sO [embed, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [mul_pow, div_pow, sq3sq]; ring
  let pInt := embed dk dl; let pFr := embed d1 d2
  have hnorm_sum : ‖pInt + pFr‖ ^ 2 = (↑dk + d1) ^ 2 + (↑dk + d1) * (↑dl + d2) + (↑dl + d2) ^ 2 := by
    rw [show pInt + pFr = embed (dk + d1) (dl + d2) by ext i; fin_cases i <;> simp [pInt, pFr, embed] <;> ring, hnsq]
  have hInt_ge : 1 ≤ ‖pInt‖ := by
    have hsq : 1 ≤ ‖pInt‖ ^ 2 := by
      rw [hnsq]; have hint : (1 : ℤ) ≤ dk ^ 2 + dk * dl + dl ^ 2 := by
        have h4 : 4 * (dk ^ 2 + dk * dl + dl ^ 2) = (2 * dk + dl) ^ 2 + 3 * dl ^ 2 := br
        have hsqn : (0 : ℤ) ≤ (2 * dk + dl) ^ 2 := sq_nonneg _; rcases hne with hdk | hdl
        · by_cases hdl0 : dl = 0
          · subst hdl0; lO [h4, hsqn, (sq_pos_of_ne_zero hdk : (1 : ℤ) ≤ dk ^ 2)]
          · lO [h4, hsqn, (sq_pos_of_ne_zero hdl0 : (1 : ℤ) ≤ dl ^ 2)]
        · lO [h4, hsqn, (sq_pos_of_ne_zero hdl : (1 : ℤ) ≤ dl ^ 2)]
      exact_mod_cast hint
    exact lsq (norm_nonneg pInt) (bl)
  have hFr_le : ‖pFr‖ ≤ 2 / ↑M := by
    have hsq : ‖pFr‖ ^ 2 ≤ (2 / ↑M) ^ 2 := by
      rw [hnsq]; have ha : d1 ^ 2 ≤ (1 / ↑M) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) hd1.le 2
      have hb : d2 ^ 2 ≤ (1 / ↑M) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) hd2.le 2
      have hab : d1 * d2 ≤ (1 / ↑M) ^ 2 := ((le_abs_self _).trans_eq (abs_mul _ _)).trans ((mul_le_mul hd1.le
        hd2.le (abs_nonneg _) bp).trans_eq br)
      linarith [sq_nonneg (1 / (M : ℝ)), show (2 / (M : ℝ)) ^ 2 = 4 * (1 / (M : ℝ)) ^ 2 by ring]
    exact lsq bp hsq
  have htri : 1 - 2 / ↑M ≤ ‖pInt + pFr‖ := by
    have h1 := norm_sub_le (pInt + pFr) pFr; rw [add_sub_cancel_right] at h1; linarith
  rw [← hnorm_sum];
      have h2M : tR / M ≤ 2 / 5 := div_le_div_of_nonneg_left m2_nn (by norm_num : zR < 5) (by exact_mod_cast hM)
  exact plp bl htri 2
private lemma shearCell_nonadj_of_diff_block {A B M : ℕ} (hA : 0 < A) (hB : 0 < B) (hM : 5 ≤ M) {r : ℝ} (hr0 : 0 <
    r) (hAL : r * (1 + 4 / ↑M) ≤ 1 / ↑A) (hBL : s32 * (r * (1 + 4 / ↑M)) ≤ 1 / (2 *
    (B : ℝ))) {k1 k2 : Fin A} {l1 l2 : Fin (2 * B)} {p q : Fin M} (hne : (k1, l1) ≠ (k2,
    l2)) {x y : Torus2} (hx : x ∈ shearCell A B M k1 l1 p q) (hy : y ∈ shearCell A B M k2 l2 p q) : r < dist x y := by
  have hA0 := npos hA; have hB0 := npos hB; have hM0 : zR < M := npos bo
  let u0 := (eI0 (x 0)).1; let u1 := (eI0 (x 1)).1; let v0 := (eI0 (y 0)).1; let v1 := (eI0 (y 1)).1
  let w : Plane2 := liftPlane2 (y - x); have hw_norm : ‖w‖ = dist x y := by
    rw [dist_comm, dist_eq_norm, ← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2]
  have hwm : ∀ i : Fin 2, ∃ m : ℤ, w i = (eI0 (y i)).1 - (eI0 (x i)).1 + (m : ℝ) := fun i => by
    have hwm_i : ((w i : ℝ) : AC1) = y i - x i := by
      simpa [toTorus2, w] using congrFun (congrArg WithLp.ofLp (toTorus2_liftPlane2 (y - x))) i
    have hq : ((w i - ((eI0 (y i)).1 - (eI0 (x i)).1) : ℝ) : AC1) = (zR : AC1) := by
      have hcx : (((eI0 (x i)).1 : ℝ) : AC1) = x i := (eI0).symm_apply_apply _
      have hcy : (((eI0 (y i)).1 : ℝ) : AC1) = y i := (eI0).symm_apply_apply _
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hwm_i, hcy, hcx, sub_self]; rfl
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq)
    exact ⟨-m, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢; linarith⟩
  obtain ⟨m0, hm0⟩ := hwm 0; obtain ⟨m1, hm1⟩ := hwm 1
  let U1 : ℝ := ↑A * w 0 - ↑B * w 1; let U2 : ℝ := (2 * B : ℝ) * w 1
  let sx := ↑A * u0 - ↑B * u1; let sy := ↑A * v0 - ↑B * v1
  let dk : ℤ := Int.floor sy - Int.floor sx + (A : ℤ) * m0 - (B : ℤ) * m1
  let dl : ℤ := (l2.1 : ℤ) - (l1.1 : ℤ) + (2 * (B : ℤ)) * m1
  let dfrac1  := (sy - ↑(Int.floor sy)) - (sx - ↑(Int.floor sx))
  let dfrac2  := ((2 * B : ℝ) * v1 - (l2.1 : ℝ)) - ((2 * B : ℝ) * u1 - (l1.1 : ℝ)); have hU1 : U1 = ↑dk + dfrac1 :=
    by dO [U1, dk, dfrac1, sy, sx, u0, u1, v0, v1]; rw [hm0, hm1]; push_cast; ring
  have hU2 : U2 = (dl : ℝ) + dfrac2 := by dO [U2, dl, dfrac2, u1, v1]; rw [hm1]; push_cast; ring
  have hd1_lt : |dfrac1| < 1 / ↑M := by
    have hx1 := hx.2.1; have hy1 := hy.2.1; rw [cast_add, cast_one, add_div] at hx1 hy1
    exact abs_sub_lt_iff.mpr ⟨by linarith [hy1.2, hx1.1], by linarith [hx1.2, hy1.1]⟩
  have hd2_lt : |dfrac2| < 1 / ↑M := by
    have hx2 := hx.1; have hy2 := hy.1; rw [cast_add, cast_one, add_div] at hx2 hy2
    exact abs_sub_lt_iff.mpr ⟨by linarith [hy2.2, hx2.1], by linarith [hx2.2, hy2.1]⟩
  have hne_int : dk ≠ 0 ∨ dl ≠ 0 := by
    by_contra hboth; push Not at hboth; obtain ⟨hdk0, hdl0⟩ := hboth; have hl_eq : l1 = l2 := by
      have hdvd : (2 * (B : ℤ)) ∣ ((l2.1 : ℤ) - (l1.1 : ℤ)) := ⟨-m1, by dsimp only [dl] at hdl0; linarith⟩
      have hmeq : (l2.1 : ℤ) % (2 * (B : ℤ)) = (l1.1 : ℤ) % (2 * (B : ℤ)) := (Int.modEq_iff_dvd.mpr hdvd).symm
      have hmod1 : (l1.1 : ℤ) % (2 * (B : ℤ)) = l1.1 := Int.emod_eq_of_lt bo (by exact_mod_cast l1.2)
      have hmod2 : (l2.1 : ℤ) % (2 * (B : ℤ)) = l2.1 :=
          Int.emod_eq_of_lt bo (by exact_mod_cast l2.2); rw [hmod1, hmod2] at hmeq
      exact Fin.ext bo
    have hm1_0 : m1 = 0 := by
      have heq : (l1.1 : ℤ) = l2.1 := congrArg (fun z : Fin (2 * B) => (z.1 : ℤ)) hl_eq
      dsimp only [dl] at hdl0; rw [heq, sub_self, zero_add] at hdl0
      exact (mul_eq_zero.mp hdl0).resolve_left (Int.mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr hB.ne'))
    have hk_eq : k1 = k2 := by
      have hdvd : (A : ℤ) ∣ (Int.floor sy - Int.floor sx) := ⟨-m0,
        by dsimp only [dk] at hdk0; rw [hm1_0] at hdk0; linarith⟩
      have heq : Int.floor sy % (A : ℤ) = Int.floor sx % (A : ℤ) := (Int.modEq_iff_dvd.mpr hdvd).symm
      rw [hx.2.2, hy.2.2] at heq; exact Fin.ext bo
    exact hne (Prod.ext hk_eq hl_eq)
  let L := r * (1 + 4 / ↑M); have hL0 : 0 < L := mpos hr0 (add_pos_of_pos_of_nonneg zero_lt_one (dnn m4n hM0.le))
  have hnorm_ge : L ^ 2 * (U1 ^ 2 + U1 * U2 + U2 ^ 2) ≤ ‖w‖ ^ 2 := by
    rw [plane2_norm_sq w, show w 0 = (U1 + U2 / 2) / A
      by dsimp [U1, U2]; field_simp; ring, show w 1 = U2 / (2 * B) by dsimp [U2]; field_simp]
    have h1 : L ^ 2 * (U1 + U2 / 2) ^ 2 ≤ ((U1 + U2 / 2) / A) ^ 2 := by
      rw [div_pow, show (U1 + U2 / 2) ^ 2 / ↑A ^ 2 = (1 / (A : ℝ)) ^ 2 * (U1 + U2 / 2) ^ 2 by ring]
      exact mmr (plp hL0.le hAL 2) (sqn _)
    have h2 : (3 / 4 : ℝ) * L ^ 2 * U2 ^ 2 ≤ (U2 / (2 * B)) ^ 2 := by
      have hsq3 : (s32 * L) ^ 2 = (3 / 4 : ℝ) * L ^ 2 := by rw [mul_pow, div_pow, sq3sq]; ring
      rw [← hsq3, div_pow, show U2 ^ 2 / (2 * ↑B) ^ 2 = (1 / (2 * (B : ℝ))) ^ 2 * U2 ^ 2 by ring]
      exact mmr (plp bp hBL 2) (sqn _)
    lO [h1, h2, show L ^ 2 * (U1 ^ 2 + U1 * U2 + U2 ^ 2) =
      L ^ 2 * (U1 + U2 / 2) ^ 2 + (3 / 4 : ℝ) * L ^ 2 * U2 ^ 2 by ring]
  have hQ_ge : (1 - 2 / ↑M) ^ 2 ≤ U1 ^ 2 + U1 * U2 + U2 ^ 2 :=
    by rw [hU1, hU2]; exact tri_lattice_Q_ge hM hne_int hd1_lt hd2_lt
  have hprod_gt : r < L * (1 - 2 / ↑M) := by
    have hM5 : (5 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : (1 + 4 / ↑M) * (1 - 2 / ↑M) = 1 + (2 * ↑M - 8) / (M : ℝ) ^ 2 := by field_simp; ring
    have hpos : 0 < (2 * ↑M - 8) / (M : ℝ) ^ 2 := div_pos bl (sq_pos_of_pos hM0)
    calc r < r + r * ((2 * ↑M - 8) / ↑M ^ 2) := lt_add_of_pos_right r (mul_pos hr0 hpos)
      _ = L * (1 - 2 / ↑M) := by dO [L]; rw [mul_assoc, h1]; ring
  rw [← hw_norm]
  have h1 : (L * (1 - 2 / ↑M)) ^ 2 ≤ ‖w‖ ^ 2 := by rw [mul_pow]; exact (mml hQ_ge (sqn L)).trans hnorm_ge
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) ((pow_lt_pow_left₀ hprod_gt hr0.le two_ne_zero).trans_le h1)
private lemma shearCell_cover {A B M : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M) (x : Torus2) :
    ∃ t : Fin A × Fin (2 * B) × Fin M × Fin M, x ∈ shearCell A B M t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have hA0 := npos hA; have hB0 := npos hB; have hM0 := npos hM
  let u0 := (eI0 (x 0)).1; let u1 := (eI0 (x 1)).1; have hu1 : u1 ∈ I01 := by simpa using (eI0 (x 1)).2
  let tval := (2 * B : ℝ) * u1; have ht0 : 0 < tval := mpos bp hu1.1
  have ht_le : tval ≤ 2 * B := mul_le_of_le_one_right (mpos m2_pos hB0).le hu1.2
  let l0 : ℕ := Nat.ceil tval - 1; have hcl_ge1 : 1 ≤ Nat.ceil tval := Nat.ceil_pos.mpr ht0
  have hcl_le : Nat.ceil tval ≤ 2 * B := Nat.ceil_le.mpr (by exact_mod_cast ht_le)
  have hl_lo : (l0 : ℝ) < tval := by dO [l0]; rw [cast_sub hcl_ge1, cast_one]; exact sub_lt_iff_lt_add.mpr (nCla ht0.le)
  have hl_hi : tval ≤ (l0 : ℝ) + 1 := by dO [l0]; rw [cast_sub hcl_ge1, cast_one]; linarith [Nat.le_ceil tval]
  let f2 := tval - l0; have hf2_0 : 0 < f2 := sub_pos.mpr hl_lo; have hf2_1 : f2 ≤ 1 := sub_le_iff_le_add'.mpr hl_hi
  let q0 : ℕ := Nat.ceil (M * f2) - 1; have hcq_ge1 : 1 ≤ Nat.ceil (M * f2) := Nat.ceil_pos.mpr bp
  have hcq_le : Nat.ceil (M * f2) ≤ M := Nat.ceil_le.mpr (mul_le_of_le_one_right hM0.le hf2_1)
  let sval := ↑A * u0 - ↑B * u1; let f1 := sval - Int.floor sval; have hf1_0 : 0 ≤ f1 := sbn (Int.floor_le sval);
      have hf1_1 : f1 < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one sval)
  let p0 : ℕ := nF (M * f1); let k0 : ℕ := (Int.floor sval % (A : ℤ)).toNat
  have hk_nn := Int.emod_nonneg (Int.floor sval) (show (A : ℤ) ≠ 0 by omega)
  have hk_lt : k0 < A := by have := Int.emod_lt_of_pos (Int.floor sval) (show (0 : ℤ) < A by omega); omega
  refine ⟨(⟨k0, hk_lt⟩, ⟨l0, by omega⟩, ⟨p0, (Nat.floor_lt (mnn hM0.le hf1_0)).mpr (mul_lt_of_lt_one_right hM0 hf1_1)⟩,
    ⟨q0, by omega⟩), ⟨⟨?_, ?_⟩, ?_, (Int.toNat_of_nonneg hk_nn).symm⟩⟩
  · have h1 : (q0 : ℝ) < ↑M * f2 := by
      dO [q0]; rw [cast_sub hcq_ge1, cast_one]; exact sub_lt_iff_lt_add.mpr (nCla (mnn hM0.le hf2_0.le))
    have h2 : (q0 : ℝ) / M < f2 := (div_lt_iff₀ hM0).mpr (h1.trans_eq (mul_comm _ _)); dsimp only [f2] at h2; linarith
  · have h1 : ↑M * f2 ≤ ((q0 + 1 : ℕ) : ℝ) := by rw [show q0 + 1 = Nat.ceil (M * f2) by omega]; exact Nat.le_ceil _
    have h2 : f2 ≤ ((q0 + 1 : ℕ) : ℝ) / M := (ldi hM0).mpr ((mul_comm f2 _).trans_le h1); dsimp only [f2] at h2;
        linarith
  · exact ⟨(dli hM0).mpr (by linarith [Nat.floor_le (mnn hM0.le hf1_0)]),
      (lt_div_iff₀ hM0).mpr (by push_cast; linarith [lt_floor_add_one (↑M * f1)])⟩
private lemma dense_chi_upper_bound {n M : ℕ} (hM : 5 ≤ M) {r η : ℝ} (hr0 : 0 < r) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hL_small : sq3 * (r * (1 + 4 / ↑M)) ≤ 1 / 2)
    (hcoef_le : (1 + η / 4) * (↑n / (2 * (nF (1 / (r * (1 + 4 / ↑M))) : ℝ) * (nF (1 / (sq3 * (r * (1 + 4 /
      (M : ℝ))))) : ℝ))) + ↑M ^ 2 ≤ (1 + η) * (s32 * (↑n * r ^ 2))) :
    let L := r * (1 + 4 / ↑M); let A := nF (1 / L); let B := nF (1 / (sq3 * L))
    rM n {X | (1 + η) * (s32 * (↑n * r ^ 2)) < (χG (tG X r) : ℝ)} ≤ ofR ((2 * ↑A * B * M ^ 2) *
        exp (-((η / 4) ^ 2 * (↑n * (1 / (2 * ↑A * B * M ^ 2))) / 6))) := by
  intro L A B; have hM0 : zR < M := npos bo; have hL0 : 0 < L := mpos hr0 bO[dnn m4n hM0.le];
      have hsq3 : 0 < sq3 := sq3p
  have hL_le1 : L ≤ 1 := (le_mul_of_one_le_left hL0.le sq3_ge1).trans (hL_small.trans bO[])
  have hsq3L_le1 : sq3 * L ≤ 1 := bl; have hA_ge1 : 1 ≤ A := Nat.floor_pos.mpr ((one_le_div hL0).mpr hL_le1)
  have hB_ge1 : 1 ≤ B := Nat.floor_pos.mpr ((one_le_div bp).mpr hsq3L_le1)
  have hA0 : zR < A := npos hA_ge1; have hB0 : zR < B := npos hB_ge1
  have hAL : L ≤ 1 / ↑A := (ldi hA0).mpr ((mul_comm _ _).trans_le ((ldi hL0).mp (Nat.floor_le bp)))
  have hBL : s32 * L ≤ 1 / (2 * ↑B) := by
    rw [ldi (mpos m2_pos hB0)];
        lO [(ldi (mpos hsq3 hL0)).mp (Nat.floor_le (odn (mnn hsq3.le hL0.le)) : (B : ℝ) ≤ 1 / (sqrt 3 * L))]
  set pcell := 1 / (2 * (A : ℝ) * B * M ^ 2);
      have hp0 : 0 < pcell := odp (mpos (mpos (mpos m2_pos hA0) hB0) (sq_pos_of_pos hM0))
  have hp1 : pcell ≤ 1 := (div_le_one bp).mpr (by
    have h1 : oR ≤ A := (by exact_mod_cast hA_ge1); have h2 : oR ≤ B := by exact_mod_cast hB_ge1
    have h3 : oR ≤ M := (by exact_mod_cast (by omega : 1 ≤ M)); have hAB := one_le_mul_of_one_le_of_one_le h1 h2
    have hM2 := one_le_pow₀ (n := 2) h3; have hABM := one_le_mul_of_one_le_of_one_le hAB hM2
    lO [hABM, show (A : ℝ) * B * ↑M ^ 2 ≤ 2 * ↑A * B * M ^ 2 by
      have : 0 ≤ (A : ℝ) * B * ↑M ^ 2 := mnn (mnn hA0.le hB0.le) (sqn _); lO [this]])
  let C : ℕ := nF ((1 + η / 4) * (↑n * pcell)); let idx := Fin A × Fin (2 * B) × Fin M × Fin M
  let cell (t : idx) : Set Torus2 := shearCell A B M t.1 t.2.1 t.2.2.1 t.2.2.2
  have hcover : ∀ x : Torus2, ∃ t : idx, x ∈ cell t := fun x => shearCell_cover hA_ge1 hB_ge1 (by omega : 1 ≤ M) x
  have hsub : {X : FnT n | (1 + η) * (s32 * (↑n * r ^ 2)) < (χG (tG X r) : ℝ)} ⊆ ⋃ t ∈ (Fu : Finset idx), {X : FnT n |
        (1 + η / 4) * (↑n * pcell) ≤ (#(Fu.filter fun u => X u ∈ cell t) : ℝ)} := by
    intro X hX; by_contra hno; simp only [mem_iUnion, fMu, mem_ofPred_eq, not_exists] at hno
    have hcell_le : ∀ t : idx, #(Fu.filter fun u => X u ∈ cell t) ≤ C := fun t =>
      Nat.le_floor (not_le.mp (hno t trivial)).le
    let pick (u : Fin n) : idx := Classical.choose (hcover (X u))
    have hpick : ∀ u, X u ∈ cell (pick u) := fun u => Classical.choose_spec (hcover (X u))
    let rank (u : Fin n) : Fin (C + 1) := ⟨#(Fu.filter fun w => pick w = pick u ∧ w < u),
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
          have hss : (Fu.filter fun w => pick w = pick a ∧ w < a) ⊂ (Fu.filter fun w => pick w = pick b ∧ w < b) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => fMpr ⟨fMu _, (fMp hw).2.1.trans hab, (fMp hw).2.2.trans hlt⟩,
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
    have hchi_le : χG (tG X r) ≤ M * M * (C + 1) := sInf_le ⟨SimpleGraph.Coloring.mk (fun u =>
      eCol (col u)) fun huv h => hcol_prop _ _ huv (eCol.injective h)⟩
    have hC_le : (C : ℝ) ≤ (1 + η / 4) * (↑n * pcell) := Nat.floor_le (mnn bO[hη0] (mnn (nnn n) hp0.le))
    have h1 : (χG (tG X r) : ℝ) ≤ ↑M ^ 2 * ((C : ℝ) + 1) := by
      have := cast_le (α := ℝ).mpr hchi_le; push_cast at this; linarith
    have h2 : ↑M ^ 2 * ((1 + η / 4) * (↑n * pcell)) = (1 + η / 4) * (↑n / (2 * ↑A * B)) := by dsimp [pcell]; field_simp
    have hX' : (1 + η) * (s32 * (↑n * r ^ 2)) < (χG (tG X r) : ℝ) := hX; have hM := mml hC_le (sqn (M : ℝ))
    rw [← mul_assoc] at hM; linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le Fu _).trans ?_)
  refine (sum_le_sum fun t _ => pi_count_upper_le tM n (measurableSet_shearCell A B M t.1 t.2.1 t.2.2.1 t.2.2.2) hp0.le
    le_rfl hp1 bl bl (torusMeas2_shearCell_eq hA_ge1 hB_ge1 bo _ _ _ _)).trans ?_
  rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_]; refine ofL (mmr ?_ en_)
  sO [card_univ, idx, card_prod, cfin, cast_mul, cast_ofNat]; lO []
private lemma dense_tendsto_h2 {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_dense : TdTop (fun n => ↑n * r n ^ 2 / log ↑n))
    (hnr2_top : TdTop (fun n => ↑n * r n ^ 2)) {m : ℕ} (hm1 : 1 ≤ m) {η : ℝ} (hη0 : 0 < η) :
    Tendsto (fun n => ((↑(Nat.ceil (↑m / r n)) ^ 2 * tR ^ ((2 * (m + 3) + 1) ^ 2)) *
      exp (-((η / 2) ^ 2 * (↑n * (π4 * (r n * (1 + 3 / ↑m)) ^ 2)) / 6)))) atTop (𝓝 0) := by
  let c2 : ℝ := (η / 2) ^ 2 * π4 / 6; have hc2 : 0 < c2 := dpos bp (by norm_num)
  let C2  := ((2 * ↑m) ^ 2) * tR ^ ((2 * (m + 3) + 1) ^ 2)
  have hC2 : 0 < C2 := mpos (sq_pos_of_pos bp) (pow_pos m2_pos ((2 * (m + 3) + 1) ^ 2))
  refine tendsto_Cn_exp_neg2log hC2 (fun _ => mnn (mnn (sqn _) (pwn m2_nn _)) en_) ?_
  filter_upwards [hr_dense.eventually_ge_atTop (2 / c2), hr_zero.eventually (bNh 0 hf_p),
    hnr2_top.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hrat hrz hnr1 hn3
  have hr0 := hr_pos n; have hLpos : 0 < log ↑n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hK_le : ↑(Nat.ceil (↑m / r n)) ≤ 2 * ↑m / r n := by
    have hrm : r n ≤ ↑m :=
      by linarith [show r n < 1 / 2 by simpa [rde, abs_of_pos hr0] using hrz, show oR ≤ m by exact_mod_cast hm1]
    linarith [nCla (dnn (nnn m) hr0.le), (one_le_div hr0).mpr hrm, show 2 * (m : ℝ) / r n = ↑m / r n + ↑m / r n by ring]
  have hKsq : ↑(Nat.ceil (↑m / r n)) ^ 2 ≤ (2 * ↑m) ^ 2 * (n : ℝ) := by
    have h1 : ↑(Nat.ceil (↑m / r n)) ^ 2 ≤ (2 * ↑m) ^ 2 / r n ^ 2 := by rw [← div_pow]; exact plp nnn_ hK_le 2
    have h2 : 1 / r n ^ 2 ≤ (n : ℝ) := (dli (sq_pos_of_pos hr0)).mpr bl; exact (h1.trans_eq br).trans (mml h2 (sqn _))
  have hexp_le : -((η / 2) ^ 2 * (↑n * (π4 * (r n * (1 + 3 / ↑m)) ^ 2)) / 6) ≤ -2 * log ↑n := by
    have hmul : 2 * log ↑n ≤ c2 * (↑n * r n ^ 2) := by
      have h1 := mml ((ldi hLpos).mp hrat) hc2.le; rwa [← mul_assoc, mul_div_cancel₀ _ hc2.ne'] at h1
    have h1ge : oR ≤ (1 + 3 / ↑m) ^ 2 := one_le_pow₀ bO[dnn m3p.le (nnn m)]
    have hfac : c2 * (↑n * r n ^ 2) ≤ (η / 2) ^ 2 * (↑n * (π4 * (r n * (1 + 3 / ↑m)) ^ 2)) / 6 := by
      rw [mul_pow, show (η / 2) ^ 2 * (↑n * (π4 * (r n ^ 2 * (1 + 3 / ↑m) ^ 2))) / 6 =
        (c2 * (↑n * r n ^ 2)) * (1 + 3 / ↑m) ^ 2 by dO [c2]; ring]
      exact le_mul_of_one_le_right bp h1ge
    linarith
  refine mul_le_mul ?_ (eLe hexp_le) en_ (mnn (mpos (sq_pos_of_pos (mpos m2_pos (npos hm1))) (pow_pos m2_pos _)).le (nnn
      n))
  dsimp [C2]; exact (mmr hKsq (pwn m2_nn ((2 * (m + 3) + 1) ^ 2))).trans_eq (by ring)
private lemma dense_tendsto_h3 {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_dense : Tendsto
    (fun n : ℕ => ↑n * r n ^ 2 / log ↑n) atTop atTop) (hnr2_top : Tendsto (fun n : ℕ =>
    ↑n * r n ^ 2) atTop atTop) {M : ℕ} (hM5 : 5 ≤ M) {η : ℝ} (hη0 : 0 < η) : Tendsto (fun n : ℕ =>
    ((2 * (nF (1 / (r n * (1 + 4 / ↑M))) : ℝ) * (nF (1 / (sq3 * (r n * (1 + 4 / ↑M)))) : ℝ) * ↑M ^ 2) *
    exp (-((η / 4) ^ 2 * ((n : ℝ) * (1 / (2 * (nF (1 / (r n * (1 + 4 / ↑M))) : ℝ) * (nF (1 / (sq3 * (r n * (1 + 4 /
    ↑M)))) : ℝ) * ↑M ^ 2))) / 6)))) atTop (𝓝 0) := by
  have hM0 : zR < M := npos bo; let c3 : ℝ := (η / 4) ^ 2 * s32 / (6 * ↑M ^ 2); have hc3 : 0 < c3 := dpos bp bp
  let C3  := 2 * (M : ℝ) ^ 2;
      refine tendsto_Cn_exp_neg2log (mpos m2_pos (sq_pos_of_pos hM0)) (fun _ => mnn (mnn bp (sqn _)) en_) ?_
  filter_upwards [hr_dense.eventually_ge_atTop (2 / c3), hr_zero.eventually (bNh 0
      (odp (mpos m4p (add_pos_of_pos_of_nonneg zero_lt_one (dnn m4n hM0.le))))),
    hnr2_top.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hrat hrsm3 hnr1 hn3
  have hr0 := hr_pos n; have hLpos : 0 < log ↑n := log_pos (by exact_mod_cast (by omega : 1 < n))
  let L := r n * (1 + 4 / ↑M); let A := nF (1 / L); let B := nF (1 / (sq3 * L))
  have hL0 : 0 < L := mpos hr0 (add_pos_of_pos_of_nonneg zero_lt_one (dnn m4n hM0.le)); have hL_lt : L < 1 / 4 := by
    have h1 : r n < 1 / (4 * (1 + 4 / ↑M)) := by simpa [rde, abs_of_pos hr0] using hrsm3
    have h2 := (lt_div_iff₀ (mpos m4p bO[dnn m4n hM0.le])).mp h1; dsimp [L]; linarith
  have hA_pos : 0 < (A : ℝ) := npos (Nat.floor_pos.mpr ((one_le_div hL0).mpr bl))
  have hB_pos : 0 < (B : ℝ) := npos (Nat.floor_pos.mpr ((one_le_div bp).mpr
    (by have := mml (bl : L ≤ 1 / 4) (le_trans zero_le_one sq3_ge1); lO [this, sq3_lt2])))
  have hAB_le : 2 * ↑A * B ≤ 2 / (sq3 * L ^ 2) := calc
    _ ≤ 2 * (1 / L) * (1 / (sq3 * L)) := by
        gcongr; exact Nat.floor_le (odn hL0.le); exact Nat.floor_le (odn (mnn sq3p.le hL0.le))
    _ = 2 / (sq3 * L ^ 2) := br
  have hLge : r n ≤ L := mul_add1_le hr0.le bp; have hAB_n : 2 * ↑A * B * ↑M ^ 2 ≤ C3 * ↑n := by
    have h1 : 2 / (sq3 * L ^ 2) ≤ 2 / r n ^ 2 := div_le_div_of_nonneg_left m2_nn (sq_pos_of_pos hr0)
      ((one_mul _).symm.trans_le (mul_le_mul sq3_ge1 (plp hr0.le hLge 2) (sqn _) (le_trans zero_le_one sq3_ge1)))
    have h3 : 2 * (A : ℝ) * B ≤ 2 * (n : ℝ) := hAB_le.trans (h1.trans (by
      linarith [(dli (sq_pos_of_pos hr0)).mpr (by linarith : oR ≤ ↑n * r n ^ 2), show 2 / r n ^ 2 = 2 *
        (1 / r n ^ 2) by ring]))
    calc _ ≤ (2 * ↑n) * ↑M ^ 2 := mmr h3 (sqn _)
      _ = C3 * ↑n := by dO [C3]; ring
  have hexp_le : -((η / 4) ^ 2 * (↑n * (1 / (2 * ↑A * B * ↑M ^ 2))) / 6) ≤ -2 * log ↑n := by
    have hinv_ge : s32 * r n ^ 2 / ↑M ^ 2 ≤ 1 / (2 * ↑A * B * ↑M ^ 2) := by
      have h1 : s32 * L ^ 2 ≤ 1 / (2 * ↑A * B) := by
        rw [ldi (mpos (mpos m2_pos hA_pos) hB_pos)]; have h1' := mml hAB_le (mnn s32n (sqn L))
        have hsimp : s32 * L ^ 2 * (2 / (sq3 * L ^ 2)) = 1 := (by field_simp); linarith
      exact (dvr ((mml (plp hr0.le hLge 2) s32n).trans h1) (sqn (M : ℝ))).trans_eq br
    have hmul : 2 * log ↑n ≤ c3 * (↑n * r n ^ 2) := by
      have h1 := mml ((ldi hLpos).mp hrat) hc3.le; rwa [← mul_assoc, mul_div_cancel₀ _ hc3.ne'] at h1
    have h3' := mml (mml hinv_ge (nnn n)) (dnn (sqn (η / 4)) (by norm_num : zR ≤ 6))
    have hl : (η / 4) ^ 2 / 6 * (↑n * (s32 * r n ^ 2 / ↑M ^ 2)) = c3 * (↑n * r n ^ 2) := by dO [c3]; ring
    have hr' : (η / 4) ^ 2 / 6 * (↑n * (1 / (2 * ↑A * B * ↑M ^ 2))) = (η / 4) ^ 2 * ((n : ℝ) * (1 / (2 *
      ↑A * B * ↑M ^ 2))) / 6 := br
    linarith
  exact mul_le_mul hAB_n (eLe hexp_le) en_ (mnn (mpos m2_pos (sq_pos_of_pos hM0)).le (nnn n))
private lemma dense_chi_coef_le {n M : ℕ} {rn η : ℝ} (hr0 : 0 < rn) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hM_eta : (1 + 4 / ↑M) ^ 2 ≤ 1 + η / 4) (hr_lt2 : rn * (1 + 4 / ↑M) < η / 100)
    (hnr_big : 16 * ↑M ^ 2 / η ≤ ↑n * rn ^ 2) : let L := rn * (1 + 4 / ↑M)
    (1 + η / 4) * (↑n / (2 * ↑(nF (1 / L)) * ↑(nF (1 / (sq3 * L))))) + ↑M ^ 2 ≤ (1 + η) * (s32 * (↑n * rn ^ 2)) := by
  intro L; let A := nF (1 / L); let B := nF (1 / (sq3 * L))
  have hL0 : 0 < L := mpos hr0 bO[dnn m4n (nnn M)]; have hsq3_lt := sq3_lt2; have hsq3_ge := sq3_ge1
  have hfl_lo : ∀ {t : ℝ}, 0 < t → t ≤ η / 16 → (1 - η / 16) / t ≤ ↑(nF (1 / t)) := fun {t} ht0 htle => by
    linarith [(one_le_div ht0).mpr htle, (Nat.sub_one_lt_floor (1 / t)).le, show (1 - η / 16) / t = 1 / t - (η / 16) / t
      by ring]
  have hA_lo : (1 - η / 16) / L ≤ ↑A := hfl_lo hL0 (by dsimp [L]; lO [hr_lt2, hη0])
  have hB_lo : (1 - η / 16) / (sq3 * L) ≤ ↑B := hfl_lo (mpos sq3p hL0) (by
    have h1 := mml hr_lt2.le sq3p.le; have h2 := mmr hsq3_lt.le (dnn hη0.le (by norm_num : zR ≤ 100))
    dsimp [L] at h1 ⊢; lO [h1, h2, hη0])
  have hAB_pos : 0 < 2 * (A : ℝ) * B := by
    have : 0 < (A : ℝ) := lt_of_lt_of_le (div_pos (bO[hη1]) hL0) hA_lo
    have hBp : 0 < (B : ℝ) := lt_of_lt_of_le (dpos bO[hη1] bp) hB_lo; exact mpos bp hBp
  have hAB_ge : (1 - η / 8) * (2 / (sq3 * L ^ 2)) ≤ 2 * ↑A * B := by
    have hmul := mul_le_mul hA_lo hB_lo (dnn (bO[hη1]) bp) (le_trans (dnn (bO[hη1]) hL0.le) hA_lo)
    calc _ ≤ (1 - η / 16) ^ 2 * (2 / (sq3 * L ^ 2)) :=
        mmr (sub_eps_sq (η / 8) |>.trans_eq (by ring)) (dnn m2_nn (mnn sq3p.le (sqn L)))
      _ = 2 * ((1 - η / 16) / L * ((1 - η / 16) / (sq3 * L))) := br
      _ ≤ 2 * ↑A * B := bO[mml hmul m2_nn]
  have hinv : 1 / (2 * ↑A * B) ≤ s32 * L ^ 2 / (1 - η / 8) := by
    rw [div_le_div_iff₀ hAB_pos (bO[hη1]), one_mul]; have h1 := mml hAB_ge (mnn s32n (sqn L))
    have h2 : s32 * L ^ 2 * ((1 - η / 8) * (2 / (sq3 * L ^ 2))) = 1 - η / 8 := (by field_simp); linarith
  have hterm1 : (1 + η / 4) * (↑n / (2 * ↑A * B)) ≤ (1 + 7 * η / 8) * (s32 * (↑n * rn ^ 2)) := by
    have hL2 : L ^ 2 ≤ (1 + η / 4) * rn ^ 2 := by
        dsimp [L]; rw [mul_pow]; exact (mml hM_eta (sqn rn)).trans_eq (mul_comm _ _)
    have h1η8 : 0 ≤ 1 - η / 8 := (bO[hη1]); have h1 : (1 + η / 4) * (↑n / (2 * ↑A * B)) ≤
        ((1 + η / 4) * (1 + η / 4) / (1 - η / 8)) * (s32 * (↑n * rn ^ 2)) := calc
      _ = (1 + η / 4) * ↑n * (1 / (2 * ↑A * B)) := br
      _ ≤ (1 + η / 4) * ↑n * (s32 * L ^ 2 / (1 - η / 8)) := mml hinv (mnn bO[hη0] (nnn n))
      _ ≤ (1 + η / 4) * ↑n * (s32 * ((1 + η / 4) * rn ^ 2) / (1 - η / 8)) := by gcongr
      _ = _ := br
    have hη2 : η ^ 2 ≤ qtR * η := by rw [sq]; exact mmr hη1 hη0.le
    exact h1.trans (mmr ((dli (bO[hη1])).mpr (by
      rw [add_mul, mul_add]; lO [hη2, hη0])) bp)
  have hterm2 : ↑M ^ 2 ≤ (η / 8) * (s32 * (↑n * rn ^ 2)) := by
    have h1 := (dli hη0).mp hnr_big |>.trans_eq (mul_comm _ _); have h2 : ↑M ^ 2 ≤ (η / 16) * (↑n * rn ^ 2) := bl
    have h3 := mmr (le_mul_of_one_le_right hη0.le hsq3_ge) (mnn (nnn n) (sqn rn)); linarith
  linarith
private lemma dense_good_of_bounds {ω χ nr2 η ε : ℝ} (hnrp : 0 < nr2) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hη_eps : η ≤ ε /
    4) (hη_rat : η ≤ πR * ε / (16 * sq3)) (hω_lo : (1 - η) * (nr2 * π4) < ω) (hω_hi : ω < (1 + η) * (nr2 * (πR /
    4))) (hχ_lo : s32 * nr2 ≤ χ) (hχ_hi : χ ≤ (1 + η) * (s32 * nr2)) : |ω / nr2 - π4| ≤ ε ∧ |χ / nr2 -
    sq3 / 2| ≤ ε ∧ |χ / ω - 2 * sq3 / πR| ≤ ε := by
  have hpi := pi_pos; have hsq3 : 0 < sq3 := sqrt_pos.mpr (by norm_num); have hsq3_lt := sq3_lt2
  have hω_div_lo := (ldi hnrp).mpr (bO[hω_lo] : (1 - η) * π4 * nr2 ≤ ω)
  have hω_div_hi := (dli hnrp).mpr (bO[hω_hi] : ω ≤ (1 + η) * π4 * nr2)
  have hχ_div_lo := (ldi hnrp).mpr (bO[hχ_lo] : s32 * nr2 ≤ χ)
  have hχ_div_hi := (dli hnrp).mpr (bO[hχ_hi] : χ ≤ (1 + η) * s32 * nr2)
  rw [sub_mul, one_mul] at hω_div_lo; rw [add_mul, one_mul] at hω_div_hi hχ_div_hi
  have hηπ : η * π4 ≤ η := mul_le_of_le_one_right hη0.le (bO[pi_lt_four])
  have hηs : η * s32 ≤ η := mul_le_of_le_one_right hη0.le (bl)
  refine ⟨abs_le.mpr ⟨bO[hω_div_lo, hηπ, hη_eps, hη0], bO[hω_div_hi, hηπ, hη_eps, hη0]⟩,
    abs_le.mpr ⟨bO[hχ_div_lo, hη_eps, hη0], bO[hχ_div_hi, hηs, hη_eps, hη0]⟩, ?_⟩
  have h1m : 0 < 1 - η := bO[hη1]; have hωp : 0 < ω := lt_trans (mul_pos h1m (mul_pos hnrp (pi4p))) hω_lo
  have hrat_lo : (2 * sq3 / πR) / (1 + η) ≤ χ / ω := by
    rw [div_le_div_iff₀ (bO[hη0] : 0 < 1 + η) hωp]
    have h1 : (2 * sq3 / πR) * ((1 + η) * (nr2 * π4)) = (1 + η) * (s32 * nr2) := by field_simp; ring
    have h2 := mml hω_hi.le (dnn (mnn m2_nn sq3p.le) pi_n); have h3 := mml hχ_lo (bO[hη0] : 0 ≤ 1 + η); linarith
  have hrat_hi : χ / ω ≤ (1 + η) / (1 - η) * (2 * sq3 / πR) := by
    rw [dli hωp]; have h1 : (1 + η) / (1 - η) * (2 * sq3 / πR) * ((1 - η) * (nr2 * π4)) =
        (1 + η) * (s32 * nr2) := by have : 1 - η ≠ 0 := h1m.ne'; field_simp; ring
    have hfac_nn : 0 ≤ (1 + η) / (1 - η) * (2 * sq3 / πR) := mnn (dnn (bO[hη0]) h1m.le) bp
    lO [h1, hχ_hi, mml hω_lo.le hfac_nn]
  have h4 : (2 * sq3 / πR) * (4 * η) ≤ ε := by
    have hmul := (ldi bp).mp hη_rat; rw [div_mul_eq_mul_div, dli hpi]; have hnn := mnn hsq3.le hη0.le
    have hmul' : 8 * (sq3 * η) ≤ ε * πR := (by linarith [hmul, hnn]); convert hmul' using 1; ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hsub_eq : (2 * sq3 / πR) - (2 * sq3 / πR) / (1 + η) = (2 * sq3 / πR) * (η / (1 + η)) := by
      have : 1 + η ≠ 0 := bO[hη0]; field_simp; ring
    have hmul := mml (div_le_self hη0.le (bO[hη0] : 1 ≤ 1 + η)) (dnn (mnn m2_nn sq3p.le) pi_n)
    have h4' : 4 * ((2 * sq3 / πR) * η) ≤ ε := (by ring : 4 * ((2 * sq3 / πR) * η) = (2 * sq3 / πR) * (4 * η)) ▸ h4
    have hnn : 0 ≤ (2 * sq3 / πR) * η := mnn bp hη0.le; linarith
  · have hbd : (1 + η) / (1 - η) - 1 ≤ 4 * η := by
      rw [sub_le_iff_le_add, dli h1m]; have hsq : η ^ 2 ≤ qtR * η := by rw [sq]; exact mmr hη1 hη0.le
      rw [add_mul, mul_sub]; lO [hsq, hη0]
    lO [mmr hbd (dnn (mnn m2_nn sq3p.le) pi_n), hrat_hi, h4]
/-- **McDiarmid '03 (Dense Regime, `doi:10.1002/rsa.10077`):** for `r_n → 0` with `n r_n^2 / log n → ∞`, `ω(G_n) / (n
r_n^2) → π / 4`, `χ(G_n) / (n r_n^2) → √3 / 2`, and `χ(G_n) / ω(G_n) → 2 √3 / π` in probability. -/
theorem mcdiarmid03_dense_clique_chromatic_ratio {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_dense : Tendsto (fun n => ↑n * r n ^ 2 / log ↑n) atTop atTop) : ∀ ε : ℝ,
    0 < ε → Tendsto (fun n => (rM n {X | |(ωG (tG X (r n)) : ℝ) / (↑n * r n ^ 2) - πR / 4| ≤
    ε ∧ |(χG (tG X (r n)) : ℝ) / (↑n * r n ^ 2) - sq3 / 2| ≤ ε ∧ |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) -
    2 * sq3 / πR| ≤ ε}).toReal) atTop (𝓝 1) := by
  intro ε hε; have hpi := pi_pos; have hsq3 : 0 < sq3 := sq3p
  let η : ℝ := min (min (ε / 4) (1 / 4)) (πR * ε / (16 * sq3));
      have hη0 : 0 < η := lt_min (lt_min (dpos hε m4p) qt_p) (dpos (mpos pi_pos hε) (mpos (by norm_num) sq3p))
  have hη1 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_eps : η ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_rat : η ≤ πR * ε / (16 * sq3) := min_le_right _ _
  let m : ℕ := max 1 (Nat.ceil (24 / η)); have hm1 : 1 ≤ m := le_max_left _ _; have hm0 : zR < m := npos hm1
  have hm_eta : (1 + 3 / ↑m) ^ 2 ≤ 1 + η / 3 := by
    have hm_ge : 24 / η ≤ ↑m := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h3m : 3 / ↑m ≤ η / 8 := by rw [div_le_div_iff₀ hm0 (by norm_num : zR < 8)]; lO [(dli hη0).mp hm_ge]
    have h1 := plp bp h3m 2; have h2 : η ^ 2 ≤ qtR * η := by rw [sq]; exact mmr hη1 hη0.le
    rw [add_sq, div_pow]; rw [div_pow, div_pow] at h1; lO [h1, h2, h3m, hη0]
  let M : ℕ := max 5 (Nat.ceil (48 / η)); have hM5 : 5 ≤ M := le_max_left _ _; have hM0 : zR < M := npos bo
  have hM_eta : (1 + 4 / ↑M) ^ 2 ≤ 1 + η / 4 := by
    have hM_ge : 48 / η ≤ ↑M := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 5 _)
    have h4M : 4 / ↑M ≤ η / 12 := by rw [div_le_div_iff₀ hM0 (by norm_num : zR < 12)]; lO [(dli hη0).mp hM_ge]
    have h1 := plp bp h4M 2; have h2 : η ^ 2 ≤ qtR * η := by rw [sq]; exact mmr hη1 hη0.le
    rw [add_sq, div_pow]; rw [div_pow, div_pow] at h1; lO [h1, h2, h4M, hη0]
  have hnr2_top : TdTop (fun n => ↑n * r n ^ 2) := tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 3] with n hn; exact div_le_self bp ((le_log_iff_exp_le (npos bo)).mpr
        (by linarith [exp_one_lt_d9, show (3 : ℝ) ≤ n by exact_mod_cast hn]))) hr_dense
  let goodEv (n : ℕ) : Set (FnT n) := {X | |(ωG (tG X (r n)) : ℝ) / (↑n * r n ^ 2) - π4| ≤ ε ∧
    |(χG (tG X (r n)) : ℝ) / (↑n * r n ^ 2) - sq3 / 2| ≤ ε ∧
    |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 2 * sq3 / πR| ≤ ε}
  have hbad_zero : Tendsto (fun n => (rM n (goodEv n)ᶜ).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => exp (-(η ^ 2 * (↑n * (π4 * r n ^ 2)) / 4))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (hnr2_top.const_mul_atTop (dpos (mpos (sq_pos_of_pos
          hη0) pi4p) m4p))).congr
        fun _ => by dsimp; ring)
    have hsum_zero := (h1.add (dense_tendsto_h2 hr_pos hr_zero hr_dense hnr2_top hm1 hη0)).add (dense_tendsto_h3 hr_pos
      hr_zero hr_dense hnr2_top hM5 hη0)
    simp only [add_zero] at hsum_zero; refine squeeze_zero' (evfa fun _ => tRn) ?_ hsum_zero
    filter_upwards [hr_zero.eventually (bNh 0
        (lt_min (odp (mpos (by norm_num : zR < 10) (add_pos_of_pos_of_nonneg zero_lt_one (dnn m3p.le hm0.le))))
          (dpos hη0 (mpos (by norm_num : zR < 100) (add_pos_of_pos_of_nonneg zero_lt_one (dnn m4n hM0.le)))))),
      hnr2_top.eventually_ge_atTop (16 * ↑M ^ 2 / η)] with n hrn hnr_big
    have hr0 := hr_pos n; have hr_abs : r n < min (1 / (10 * (1 + 3 / (m : ℝ)))) (η / (100 * (1 + 4 / ↑M))) :=
      by simpa [rde, abs_of_pos hr0] using hrn
    have hr_lt1 : r n * (1 + 3 / ↑m) < 1 / 4 := by
      have := hr_abs.trans_le (min_le_left _ _);
          rw [lt_div_iff₀ (mpos (by norm_num : zR < 10) (add_pos_of_pos_of_nonneg zero_lt_one (dnn m3p.le hm0.le)))]
            at this; lO [this]
    have hr_lt2 : r n * (1 + 4 / ↑M) < η / 100 := by
      have := hr_abs.trans_le (min_le_right _ _);
          rw [lt_div_iff₀ (mpos (by norm_num) bO[dnn m4n hM0.le])] at this; lO [this]
    have hr15 : r n < 1 / 5 := bO[hr_lt2, hη1, mul_add1_le hr0.le (dnn m4n (nnn M))]
    have hL_small : sq3 * (r n * (1 + 4 / ↑M)) ≤ 1 / 2 := by
      have h := mml (hr_lt2.le.trans (bO[hη1] : η / 100 ≤ 1 / 400)) (le_trans zero_le_one sq3_ge1)
      have h2 := mmr sq3_lt2.le (dnn zero_le_one (by norm_num : zR ≤ 400)); linarith
    have hbad_sub : (goodEv n)ᶜ ⊆ {X | (ωG (tG X (r n)) : ℝ) ≤ (1 - η) * (↑n * (π4 * r n ^ 2))} ∪
        {X | (1 + η) * (↑n * (π4 * r n ^ 2)) ≤ (ωG (tG X (r n)) : ℝ)} ∪
        {X | (1 + η) * (s32 * (↑n * r n ^ 2)) < (χG (tG X (r n)) : ℝ)} := by
      intro X hX; by_contra hno; simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hno
      obtain ⟨⟨hω_lo, hω_hi⟩, hχ_hi⟩ := hno; have hmul_eq : ↑n * (π4 * r n ^ 2) = ↑n * r n ^ 2 * π4 := br
      rw [hmul_eq] at hω_lo hω_hi
      exact hX (dense_good_of_bounds (lt_of_lt_of_le bp hnr_big) hη0 hη1 hη_eps hη_rat hω_lo hω_hi
        (dense_chi_lower_deterministic hr0 hr15 X) hχ_hi)
    have hmeas := (measure_mono (μ := rM n) hbad_sub).trans ((measure_union_le (μ :=
      rM n) _ _).trans (add_le_add (measure_union_le (μ := rM n) _ _) le_rfl))
    have htot := hmeas.trans (add_le_add (add_le_add (dense_omega_lower_bound (n :=
      n) hr0 bl hη0 bl) (dense_omega_upper_bound (n := n) hm1 hr0 hr_lt1 hη0 bl hm_eta)) (dense_chi_upper_bound (n :=
      n) hM5 hr0 hη0 bl hL_small (dense_chi_coef_le hr0 hη0 hη1 hM_eta hr_lt2 hnr_big)))
    exact tRl bp (htot.trans_eq (by rw [← ofReal_add bp bp, ← ofReal_add bp bp]))
  exact prob_tendsto_one_of_compl rM (fun n => mTG (r n) fun G => |(ωG G : ℝ) / (↑n * r n ^ 2) - π4| ≤ ε ∧
    |(χG G : ℝ) / (↑n * r n ^ 2) - sq3 / 2| ≤ ε ∧ |(χG G : ℝ) / (ωG G : ℝ) - 2 * sq3 / πR| ≤ ε) hbad_zero
/-! ### Section 3D: Sparse McDiarmid '03 (`χ / ω → 1`) -/
private lemma rgg_deg_ge_prob_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr14 : r < 1 /
    4) (hmu_lt : ↑n * (πR * r ^ 2) < k) (u : Fin n) : rM n {X | k ≤ #(Fu.filter fun w : Fin n =>
    (tG X r).Adj u w)} ≤ ofR ((exp 1 * (↑n * (πR * r ^ 2)) / (k : ℝ)) ^ k) := by
  set p := πR * r ^ 2; have hp0 : 0 < p := mpos pi_pos (sq_pos_of_pos hr0);
      have hp1 : p ≤ 1 := (mul_le_mul pi_lt_four.le (plp hr0.le hr14.le 2) (sqn _) m4n).trans (by norm_num)
  have hk0 : zR < k := npos bo; set μ := n1R n * p; have hμ0 : 0 < μ := mul_pos (npos bo) hp0; have hμ_lt_k : μ < k :=
    (mmr (by exact_mod_cast Nat.sub_le n 1) hp0.le).trans_lt hmu_lt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => tM) u
  let S : Set (Fin (m + 1) → Torus2) := {X | k ≤ #(Fu.filter fun w : Fin (m + 1) => (tG X r).Adj u w)}
  have hmS : MS S := mTG r fun G => k ≤ #(Fu.filter fun w => G.Adj u w)
  let T : Set (Torus2 × (FnT m)) := {q | k ≤ #(Fu.filter fun j : Fin m => q.2 j ∈ cB q.1 r)}
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Torus2) u) ⁻¹' T = S := by
    ext X; sO [mPr, mem_ofPred_eq, T, S, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    have hcard : #(Fu.filter fun j => X (u.succAbove j) ∈ cB (X u) r) =
        #(Fu.filter fun w : Fin (m + 1) => (tG X r).Adj u w) := by
      refine card_bij (fun j _ => u.succAbove j)
        (fun j hj => fMpr ⟨fMu _, (u.succAbove_ne j).symm, by rw [dist_comm]; exact mem_closedBall.mp (fMp hj).2⟩)
        (fun _ _ _ _ h => u.succAbove_right_injective h) fun w hw => ?_
      have ⟨hune, hdist⟩ := (fMp hw).2; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hune.symm
      exact ⟨j, fMpr ⟨fMu _, by rw [mem_closedBall, dist_comm]; exact hdist⟩, rfl⟩
    change k ≤ #(Fu.filter fun j => X (u.succAbove j) ∈ cB (X u) r) ↔ _; rw [hcard]
  have hmT : MS T := by
    rw [show T = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Torus2) u).symm ⁻¹' S
      by rw [← hpre]; ext q; simp]
    exact hmS.preimage (MeasurableEquiv.measurable _)
  change rM (m + 1) S ≤ _; rw [show rggMeasure (m + 1) = mPi fun _ : Fin (m + 1) => torusMeas2 from rfl, ← hpre,
    hmp.measure_preimage hmT.nullMeasurableSet, Measure.prod_apply hmT]
  have hsec : ∀ x : Torus2, rM m (Prod.mk x ⁻¹' T) ≤ ofR ((exp 1 * (↑(m + 1 : ℕ) * p) / ↑k) ^ k) := fun x => by
    have h1 := pi_count_prob_eq_binom tM m isClosed_closedBall.measurableSet hp0.le hp1 (torusMeas2_closedBall_eq x
      hr0.le bl) (fun j : ℕ => (k : ℝ) ≤ (j : ℝ))
    rw [show Prod.mk x ⁻¹' T = {Y : FnT m | (k : ℝ) ≤ (#(Fu.filter fun j : Fin m => Y j ∈ closedBall x r) : ℝ)} by
      ext Y; sO [mPr, mem_ofPred_eq, T, cast_le], show rggMeasure m = mPi fun _ : Fin m => torusMeas2 from rfl, h1]
    refine ofL ?_; set t := log (↑k / μ)
    refine (binom_chernoff_upper_exp m hp0.le hp1 (log_nonneg ((one_le_div hμ0).mpr hμ_lt_k.le))).trans ?_
    have hval : exp (-t * ↑k + ↑m * p * (exp t - 1)) = (exp 1 * μ / ↑k) ^ k * exp (-μ) := by
      have hμm : ↑m * p = μ := rfl
      rw [hμm, exp_log (dpos hk0 hμ0), show μ * (↑k / μ - 1) = ↑k - μ by field_simp,
        show -t * ↑k + (↑k - μ) = ↑k * (1 - t) + (-μ) by ring, exp_add, show ↑k * (1 - t) = ↑k * log (exp 1 * μ / ↑k) by
          rw [log_div (mpos (exp_pos 1) hμ0).ne' hk0.ne', log_mul (exp_pos 1).ne' hμ0.ne', Real.log_exp,
              show t = log ↑k - log μ from log_div hk0.ne' hμ0.ne']; ring, exp_nat_mul, exp_log bp]
    rw [hval]; have hμ_le : μ ≤ ↑(m + 1 : ℕ) * p := mmr (by exact_mod_cast Nat.sub_le (m + 1) 1) hp0.le
    exact ((mml (Real.exp_le_one_iff.mpr bO[hμ0]) (pwn (dnn (mnn (exp_pos 1).le hμ0.le) hk0.le) k)).trans_eq (mul_one
        _)).trans (by gcongr)
  exact (lintegral_mono hsec).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
private lemma sparse_maxDeg_upper_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr14 : r < 1 /
    4) (hmu_lt : ↑n * (πR * r ^ 2) < k) : rM n {X | k ≤ maxDeg (tG X r)} ≤ ofR (↑n * (exp 1 *
    (↑n * (πR * r ^ 2)) / (k : ℝ)) ^ k) := by
  have hsub : {X : FnT n | k ≤ maxDeg (tG X r)} ⊆
      ⋃ u ∈ (Fu : Finset (Fin n)), {X : FnT n | k ≤ #(Fu.filter fun w : Fin n => (tG X r).Adj u w)} := by
    intro X hX; by_contra hno; simp only [mem_iUnion, fMu, mem_ofPred_eq, not_exists, not_le] at hno
    have hmax : maxDeg (tG X r) ≤ k - 1 := Finset.sup_le fun u _ => Nat.le_sub_one_of_lt (hno u trivial)
    have hX' : k ≤ maxDeg (tG X r) := hX; omega
  refine ((measure_mono hsub).trans ((measure_biUnion_finset_le Fu _).trans (sum_le_sum fun u _ =>
    rgg_deg_ge_prob_le hn hk hr0 hr14 hmu_lt u))).trans ?_
  rw [sum_const, card_univ, cfin, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_]
private lemma pi_disjoint_pair_count_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k : ℕ) (_h2k : 2 * k ≤ n) {A B : Set Ω} (hmA : MS A) (hmB : MS B) (hdisj : Disjoint A B) {p : ℝ} (hp0 : 0 ≤
    p) (h2p1 : 2 * p ≤ 1) (hμA : μ A = ofR p) (hμB : μ B = ofR p) : (mPi fun _ => μ) {X : Fin n →
    Ω | #(Fu.filter fun u => X u ∈ A) = k ∧ #(Fu.filter fun u => X u ∈ B) = k} =
    ofR (((n.choose k : ℝ) * ((n - k).choose k : ℝ)) * p ^ (2 * k) * (1 - 2 * p) ^ (n - 2 * k)) := by
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) := Fu.filter fun q => q.1.card = k ∧ q.2.card = k ∧
    Disjoint q.1 q.2
  let cell (q : Finset (Fin n) × Finset (Fin n)) : Set (Fin n → Ω) :=
    upi fun u => if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ
  have hmcell : ∀ q, MS (cell q) := fun q =>
    mPiU fun u => by split_ifs; exact hmA; exact hmB; exact (hmA.union hmB).compl
  have hrec : ∀ q ∈ pairs, ∀ X ∈ cell q, (Fu.filter fun u => X u ∈ A) = q.1 ∧ (Fu.filter fun u => X u ∈ B) = q.2 :=
    fun ⟨S, T⟩ hq X hX => by
      have hST := (fMp hq).2.2.2
      refine ⟨by ext u; sO [mem_filter, fMu, true_and]
                 have hu := hX u (sMu u); dsimp only at hu; split_ifs at hu with h1 h2
                 · exact ⟨fun _ => h1, fun _ => hu⟩
                 · exact ⟨fun hA => absurd hu (disjoint_left.mp hdisj hA), fun h => absurd h h1⟩
                 · exact ⟨fun hA => absurd (Or.inl hA) hu, fun h => absurd h h1⟩,
              by ext u; sO [mem_filter, fMu, true_and]
                 have hu := hX u (sMu u); dsimp only at hu; split_ifs at hu with h1 h2
                 · exact ⟨fun hB => absurd hB (disjoint_left.mp hdisj hu), fun h =>
                     absurd h (Finset.disjoint_left.mp hST h1)⟩
                 · exact ⟨fun _ => h2, fun _ => hu⟩
                 · exact ⟨fun hB => absurd (Or.inr hB) hu, fun h => absurd h h2⟩⟩
  have hpart : {X : Fin n → Ω | #(Fu.filter fun u => X u ∈ A) = k ∧ #(Fu.filter fun u => X u ∈ B) = k} =
      ⋃ q ∈ pairs, cell q := by
    ext X; sO [mem_ofPred_eq, mem_iUnion]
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
      ← ofReal_add hp0 hp0, show p + p = 2 * p by ring, ofReal_one.symm, ← ofReal_sub _ bl]
  have hcell_meas : ∀ q ∈ pairs, (mPi fun _ => μ) (cell q) =
      ofR (p ^ (2 * k) * (1 - 2 * p) ^ (n - 2 * k)) := fun q hq => by
    obtain ⟨hS, hT, hST⟩ := (fMp hq).2; rw [pi_pi, ← prod_filter_mul_prod_filter_not Fu (· ∈ q.1)]
    have h1 : ∏ u ∈ Fu.filter (· ∈ q.1), μ (if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ) = ofR (p ^ k) := by
      rw [show Fu.filter (· ∈ q.1) = q.1 by ext; simp, prod_congr rfl (g := fun _ => ofR p) fun u hu => by
        sO [hu, ↓reduceIte, hμA], prod_const, hS, ofReal_pow hp0]
    rw [h1, ← prod_filter_mul_prod_filter_not (Fu.filter (· ∉ q.1)) (· ∈ q.2)]
    have h2 : ∏ u ∈ (Fu.filter (· ∉ q.1)).filter (· ∈ q.2), μ (if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ) =
        ofR (p ^ k) := by
      rw [show (Fu.filter (· ∉ q.1)).filter (· ∈ q.2) = q.2
          by ext u; sO [mem_filter, fMu, true_and]; exact ⟨fun h => h.2, fun h => ⟨Finset.disjoint_right.mp hST h, h⟩⟩,
        prod_congr rfl (g := fun _ => ofR p) fun u hu =>
          by sO [Finset.disjoint_right.mp hST hu, hu, ↓reduceIte, hμB], prod_const, hT, ofReal_pow hp0]
    have h3 : ∏ u ∈ (Fu.filter (· ∉ q.1)).filter (· ∉ q.2), μ (if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ) =
        ofR ((1 - 2 * p) ^ (n - 2 * k)) := by
      have hcard : (Fu \ (q.1 ∪ q.2)).card = n - 2 * k :=
        by rw [card_sdiff_of_subset (fSu _), card_univ, cfin, Finset.card_union_of_disjoint hST, hS, hT, two_mul]
      rw [show (Fu.filter (· ∉ q.1)).filter (· ∉ q.2) = Fu \ (q.1 ∪ q.2) by ext u; simp [not_or],
        prod_congr rfl (g := fun _ => ofR (1 - 2 * p)) fun u hu =>
          by have hnot := (Finset.mem_sdiff.mp hu).2; simp only [Finset.mem_union, not_or] at hnot; sO [hnot.1,
              hnot.2, ↓reduceIte, hmc], prod_const, hcard, ofReal_pow (sbn h2p1)]
    rw [h2, h3, ← ofReal_mul (pwn hp0 _), ← ofReal_mul (pwn hp0 _)]
    congr 1; rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega]
  have hpairs_card : pairs.card = n.choose k * (n - k).choose k := by
    have heq : pairs = ((Fu : Finset (Fin n)).powersetCard k).biUnion
        (fun S => ((Fu \ S).powersetCard k).image (fun T => (S, T))) := by
      ext ⟨S, T⟩; sO [pairs, mem_filter, fMu, true_and, Finset.mem_biUnion, mem_powersetCard,
        fSu, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hS, hT, hST⟩ => ⟨S, hS, T, ⟨fun u hu => Finset.mem_sdiff.mpr ⟨fMu _, Finset.disjoint_right.mp hST hu⟩,
          hT⟩, rfl, rfl⟩,
        fun ⟨_, hS', _, ⟨hsub, hT'⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hS', hT', Finset.disjoint_right.mpr fun u hu =>
          (Finset.mem_sdiff.mp (hsub hu)).2⟩⟩
    rw [heq, Finset.card_biUnion]
    · calc ∑ S ∈ (Fu : Finset (Fin n)).powersetCard k, (((Fu \ S).powersetCard k).image (fun T => (S, T))).card
          = ∑ _S ∈ (Fu : Finset (Fin n)).powersetCard k, (n - k).choose k := sum_congr rfl fun S hS => by
              rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, card_powersetCard,
                card_sdiff_of_subset (fSu _), card_univ, cfin, (mem_powersetCard.mp hS).2]
        _ = n.choose k * (n - k).choose k := by rw [sum_const, card_powersetCard, card_univ, cfin, smul_eq_mul]
    · intro S1 _ S2 _ hne; exact Finset.disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst hEq).symm
  rw [hpart, measure_biUnion_finset hdisj_c fun q _ => hmcell q, sum_congr rfl hcell_meas, sum_const, hpairs_card,
    nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul nnn_, cast_mul]; congr 1; ring
private lemma sparse_omega_lower_bound {n k : ℕ} (h2k : 2 * k ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr16 : r < 1 /
    6) : let M := nF (1 / (2 * r)); let p := π4 * r ^ 2; let q := binomProb n p k
    0 < ↑M ^ 2 * q → ((rM n) {X : FnT n | ωG (tG X r) < k}).toReal ≤ 1 / (↑M ^ 2 * q) + ((1 - p)⁻¹ ^ (2 * k) - 1) := by
  intro M p q hμ_pos; have hM_ge1 : 1 ≤ M := Nat.floor_pos.mpr ((one_le_div bp).mpr bO[hr16])
  have hM0 : zR < M := npos hM_ge1; have hp0 : 0 < p := mpos pi4p (sq_pos_of_pos hr0); have h2p1 : 2 * p ≤ 1 := by
    have h := mmr (pi4_r2_le_half hr0.le (bO[hr16] : r ≤ 1 / 2)) m2_nn; dsimp [p]; lO [h]
  have h2r_le : 2 * r ≤ 1 / ↑M :=
      (ldi hM0).mpr ((mul_comm _ _).trans_le ((ldi bp).mp (Nat.floor_le (odn (mnn m2_nn hr0.le)))))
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
            by linarith [(div_lt_one hM0).mpr (by exact_mod_cast b.2 : (b.1 : ℝ) < M), dnn (nnn a.1) hM0.le]
          have hd_hi : d < 1 :=
            by linarith [(div_lt_one hM0).mpr (by exact_mod_cast a.2 : (a.1 : ℝ) < M), dnn (nnn b.1) hM0.le]
          have hd_eq : |d| = |(a.1 : ℝ) - (b.1 : ℝ)| / M :=
            by rw [show d = ((a.1 : ℝ) - (b.1 : ℝ)) / M by dsimp [d]; ring, abs_div, abs_of_pos hM0]
          have hd_ge : 1 / (M : ℝ) ≤ |d| :=
            by rw [hd_eq]; exact dvr
                (by exact_mod_cast Int.one_le_abs (show (a.1 : ℤ) - (b.1 : ℤ) ≠ 0 from fun h => hab (Fin.ext
                                          bo))) hM0.le
          have h1d_ge : 1 / (M : ℝ) ≤ 1 - |d| := by
            have hmax : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ ↑M - 1 :=
              by have ha := a.2; have hb := b.2; exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |(a.1 : ℤ) - (b.1 :
                  ℤ)| ≤ (M : ℤ) - 1)
            linarith [show |d| ≤ (↑M - 1) / M
              by rw [hd_eq]; exact dvr hmax hM0.le, show (↑M - 1) / M = 1 - 1 / (M : ℝ) by field_simp]
          have hrbd : round d = -1 ∨ round d = 0 ∨ round d = 1 := by
            have h1 := abs_le.mp (abs_sub_round d); have : (-1 : ℤ) ≤ round d ∧ round d ≤ 1 := ⟨by_contra fun h => by
                have : (round d : ℝ) ≤ -2 := (by exact_mod_cast (show round d ≤ -2 by omega)); linarith,
              by_contra fun h => by
                  have : tR ≤ (round d : ℝ) := (by exact_mod_cast (show 2 ≤ round d by omega)); linarith⟩
            omega
          rcases hrbd with hr1 | hr0' | hr2
          · rw [hr1, Int.cast_neg, Int.cast_one, sub_neg_eq_add]; have hd_neg : d < 0 := by_contra fun hge => by
              have h2 := abs_sub_round d; rw [hr1, Int.cast_neg, Int.cast_one, sub_neg_eq_add, abs_of_nonneg bl] at h2
              linarith
            rw [abs_of_pos bl]; rw [abs_of_neg hd_neg] at h1d_ge; linarith
          · rw [hr0', Int.cast_zero, sub_zero]; exact hd_ge
          · rw [hr2, Int.cast_one]; have hd_pos : 0 < d := by_contra fun hle => by
              have h2 := abs_sub_round d; rw [hr2, Int.cast_one, abs_of_nonpos bl] at h2; linarith
            rw [abs_of_neg bl]; rw [abs_of_pos hd_pos] at h1d_ge; linarith
      have hsep : 1 / (M : ℝ) ≤ dist (center i) (center j) := by
        rcases (by_contra fun h => hij (Prod.ext (not_or.mp h |>.1 |> not_not.mp) (not_or.mp h |>.2 |> not_not.mp)) :
          i.1 ≠ j.1 ∨ i.2 ≠ j.2) with h0 | h1
        · exact (h1d i.1 j.1 h0).trans
            (by simpa [dist_eq_norm, center, toTorus2] using PiLp.norm_apply_le (center i - center j) 0)
        · exact (h1d i.2 j.2 h1).trans
            (by simpa [dist_eq_norm, center, toTorus2] using PiLp.norm_apply_le (center i - center j) 1)
      linarith
  have hdisk_vol : ∀ j : Fin M × Fin M, tM (disk j) = ofR p := fun j => by
    rw [torusMeas2_closedBall_eq (center j) (dnn hr0.le m2_nn) bO[hr16]]; congr 1; ring
  let E (j : Fin M × Fin M) : Set (FnT n) := {X | #(Fu.filter fun u => X u ∈ disk j) = k}
  have hmE : ∀ j, MS (E j) := fun j => by
    rw [show E j = ⋃ S ∈ (Fu : Finset (Fin n)).powersetCard k, upi fun u => if u ∈ S then disk j else (disk j)ᶜ by
      ext X; sO [E, mem_ofPred_eq, mem_iUnion, mem_powersetCard, fSu, true_and, Set.mem_pi, sMu, forall_true_left]
      exact ⟨fun h => ⟨Fu.filter fun u => X u ∈ disk j, h, fun u => by
        split_ifs with hu; exact (mem_filter.mp hu).2; exact fun hc => hu (mem_filter.mpr ⟨fMu _, hc⟩)⟩,
        fun ⟨S, hS, hX⟩ => (show (Fu.filter fun u => X u ∈ disk j) = S by
          ext u; sO [mem_filter, fMu, true_and]; have hu := hX u; split_ifs at hu with h
          · exact ⟨fun _ => h, fun _ => hu⟩
          · exact ⟨fun hc => absurd hc hu, fun h' => absurd h' h⟩).symm ▸ hS⟩]
    exact MeasurableSet.biUnion (countable_toSet _) fun _ _ => mPiU fun _ =>
        by split_ifs; exact isClosed_closedBall.measurableSet; exact isClosed_closedBall.measurableSet.compl
  have hsub : {X : FnT n | ωG (tG X r) < k} ⊆ {X | ∀ j, X ∉ E j} := fun X hX j hXj => by
    have hcl : #(Fu.filter fun u => X u ∈ disk j) ≤ ωG (tG X r) :=
      le_sup (f := Finset.card) (fMpr ⟨fMu _, fun u hu v hv huv => ⟨huv, by
        have := dist_triangle (X u) (center j) (X v); rw [dist_comm (center j) (X v)] at this
        linarith [mem_closedBall.mp (mem_filter.mp hu).2, mem_closedBall.mp (mem_filter.mp hv).2]⟩⟩)
    have hX' : ωG (tG X r) < k := hX; have hXj' : #(Fu.filter fun u => X u ∈ disk j) = k := hXj; omega
  have hprobE : ∀ j, ((rM n) (E j)).toReal = q := fun j => by
    have h1 := pi_count_prob_eq_binom tM n isClosed_closedBall.measurableSet hp0.le bl (hdisk_vol j) (fun m => m = k)
    have hsum : ∑ m ∈ (range (n + 1)).filter (fun m => m = k), binomProb n p m = q := by
      rw [show (range (n + 1)).filter (fun m => m = k) = {k} by
        ext m; sO [mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, sum_singleton]
    have hEq : rM n (E j) = ofR q := by
      change (mPi fun _ => tM) {X : FnT n | #(Fu.filter fun u => X u ∈ cB (center j) (r / 2)) = k} = _
      exact h1.trans (congrArg ofR (by convert hsum))
    rw [hEq, toReal_ofReal (binomProb_nonneg n hp0.le bl k)]
  have hμ_eq : (∑ j : Fin M × Fin M, ((rM n) (E j)).toReal) = ↑M ^ 2 * q := by
    rw [sum_congr rfl fun j _ => hprobE j, sum_const, card_univ, card_prod, cfin, nsmul_eq_mul, cast_mul]; ring
  have hPZ := (toReal_mono (measure_ne_top (rM n) _) (measure_mono hsub)).trans (prob_zero_sum_le (rM n) E hmE
    (by rwa [hμ_eq]))
  rw [hμ_eq] at hPZ
  have hpair_le : ∀ i j : Fin M × Fin M, i ≠ j → ((rM n) (E i ∩ E j)).toReal ≤ (1 - p)⁻¹ ^ (2 * k) * q ^ 2 :=
      fun i j hij => by
    have hEq : rM n (E i ∩ E j) = ofR (((n.choose k : ℝ) * ((n - k).choose k : ℝ)) * p ^ (2 * k) * (1 - 2 * p) ^ (n -
      2 * k)) := pi_disjoint_pair_count_prob tM n k h2k isClosed_closedBall.measurableSet
      isClosed_closedBall.measurableSet (hdisk_disj i j hij) hp0.le h2p1 (hdisk_vol i) (hdisk_vol j)
    rw [hEq, toReal_ofReal bp]
    have hch : ((n - k).choose k : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n k)
    have h12p : (1 - 2 * p) ^ (n - 2 * k) ≤ (1 - p) ^ (2 * (n - 2 * k)) :=
      by rw [pow_mul]; exact plp (bO[h2p1]) (by rw [sub_sq]; linarith only [sqn p]) _
    have hqsq : q ^ 2 = (n.choose k : ℝ) ^ 2 * p ^ (2 * k) * (1 - p) ^ (2 * (n - 2 * k)) * (1 - p) ^ (2 * k) := by
      dsimp [q, binomProb]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (n - k) * 2 = 2 * (n - 2 * k) + 2 * k
        by omega, pow_add, mul_comm k 2]; ring
    have hcancel : (1 - p)⁻¹ ^ (2 * k) * (1 - p) ^ (2 * k) = 1 := by rw [← mul_pow, inv_mul_cancel₀ bl, one_pow]
    calc _ ≤ ((n.choose k : ℝ) * (n.choose k : ℝ)) * p ^ (2 * k) * (1 - p) ^ (2 * (n - 2 * k)) := by gcongr
      _ = ((n.choose k : ℝ) ^ 2 * p ^ (2 * k) * (1 - p) ^ (2 * (n - 2 * k))) * ((1 - p)⁻¹ ^ (2 * k) * (1 - p) ^ (2 *
          k)) := by rw [hcancel]; ring
      _ = (1 - p)⁻¹ ^ (2 * k) * q ^ 2 := by rw [hqsq]; ring
  have hsum_pair : ∑ i : Fin M × Fin M, ∑ j ∈ Fu.erase i, ((rM n) (E i ∩ E j)).toReal ≤ (1 - p)⁻¹ ^ (2 * k) *
      (↑M ^ 2 * q) ^ 2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j hj => hpair_le i j (mem_erase.mp hj).1.symm).trans ?_
    sO [sum_const, card_erase_of_mem (fMu _), card_univ, card_prod, cfin, nsmul_eq_mul, cast_mul]
    have hsub1 : ((M * M - 1 : ℕ) : ℝ) ≤ ↑M ^ 2 :=
      by have : ((M * M - 1 : ℕ) : ℝ) ≤ ((M * M : ℕ) : ℝ) := cast_le.mpr (Nat.sub_le _ 1); push_cast at this; lO [this]
    have hnn : 0 ≤ (1 - p)⁻¹ ^ (2 * k) * q ^ 2 := mnn (pwn (inv_nonneg.mpr bl) _) (sqn q)
    exact (mml (mmr hsub1 hnn) bp).trans_eq br
  refine (hPZ.trans (dvr (sub_le_sub_right (add_le_add le_rfl hsum_pair) _) (sqn _))).trans_eq ?_
  have hne : ↑M ^ 2 * q ≠ 0 := hμ_pos.ne'; have hqne : q ≠ 0 := fun h => hne (by rw [h, mul_zero]); field_simp; ring
private lemma sparse_maxDeg_step {n khi : ℕ} {rn δ Qn Ln : ℝ} (hn10 : 10 ≤ n) (hr0 : 0 < rn) (hr12 : rn < 1 /
    12) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 4) (hL4 : 4 ≤ log ↑n) (hQdef : Qn = log ↑n / ((n : ℝ) *
    rn ^ 2)) (hLdef : Ln = log ↑n / log Qn) (hlogQ10 : 10 ≤ log Qn) (hL20 : 20 ≤ Ln) (hllQ : (log (exp 1 * πR) +
    log (log Qn)) / log Qn < δ / (4 * (1 + δ))) (hkhi_ge' : (1 + δ) * Ln ≤ ↑khi) : ((rM n) {X : Fin n →
    Torus2 | khi ≤ maxDeg (tG X rn)}).toReal ≤ exp (-(δ / 2) * log ↑n) := by
  have hnp : zR < n := npos bo; have hQp : 0 < Qn := by rw [hQdef]; exact dpos (bl) bp
  have hkhi_ge_L : Ln ≤ ↑khi := (mul_add1_le (bl) hδ0.le).trans_eq (mul_comm _ _) |>.trans hkhi_ge'
  have hkhi_ge : 1 ≤ khi := by exact_mod_cast (bl : oR ≤ ↑khi)
  have hnr_eq : ↑n * rn ^ 2 = log ↑n / Qn := by rw [hQdef]; field_simp
  have hmu_lt_khi : ↑n * (πR * rn ^ 2) < (khi : ℝ) := by
    have hlt1 : (log (exp 1 * πR) + log (log Qn)) / log Qn < 1 :=
      hllQ.trans ((div_lt_one (bO[hδ0] : 0 < 4 * (1 + δ))).mpr (bO[hδ0]))
    have hsum_lt : log (exp 1 * πR * log Qn) < log Qn := by rw [log_mul bp (bl)]; exact (div_lt_one (bl)).mp hlt1
    have hpi_lt : πR * log Qn < Qn := by
      have h1 := (Real.log_lt_log_iff bp hQp).mp hsum_lt; have h2 : πR * log Qn ≤ exp 1 * πR * log Qn :=
        mmr (le_mul_of_one_le_left pi_pos.le (bO[exp_one_gt_d9])) (bl)
      linarith
    have h2 : ↑n * (πR * rn ^ 2) = πR * log ↑n / Qn := by rw [mul_left_comm ↑n πR (rn ^ 2), hnr_eq]; ring
    have h3 : πR * log ↑n / Qn < Ln := by
      rw [hLdef, div_lt_div_iff₀ hQp (bl), mul_comm πR (log ↑n), mul_assoc]; exact mul_lt_mul_of_pos_left hpi_lt (bl)
    linarith
  refine (tRl bp (sparse_maxDeg_upper_bound bo hkhi_ge hr0 (bl) hmu_lt_khi)).trans ?_
  have hrat_le : exp 1 * (↑n * (πR * rn ^ 2)) / ↑khi ≤ exp (log (exp 1 * πR) + log (log Qn) - log Qn) := by
    have h1 : exp 1 * (↑n * (πR * rn ^ 2)) / ↑khi ≤ exp 1 * πR * log Qn / Qn :=
      (div_le_div_of_nonneg_left bp (bl) hkhi_ge_L).trans_eq
      (by rw [mul_left_comm ↑n πR (rn ^ 2), hnr_eq, hLdef]; field_simp)
    exact h1.trans_eq (by rw [exp_sub, exp_add, exp_log bp, exp_log (bl), exp_log hQp])
  have hpow_le : (exp 1 * (↑n * (πR * rn ^ 2)) / (khi : ℝ)) ^ khi ≤ exp (-(1 + δ / 2) * log ↑n) := by
    refine (plp bp hrat_le khi).trans ?_; rw [← exp_nat_mul]; refine eLe ?_
    have hneg_fac : log (exp 1 * πR) + log (log Qn) - log Qn ≤ -(1 - δ / (4 * (1 + δ))) * log Qn := by
      lO [(div_lt_iff₀ (bl : 0 < log Qn)).mp hllQ]
    have hneg : -(1 - δ / (4 * (1 + δ))) * log Qn ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sbn ((div_le_one (bO[hδ0] : 0 < 4 * (1 +
          δ))).mpr (bO[hδ0])))) (bl)
    have h1 := (mml hneg_fac nnn_).trans (mul_le_mul_of_nonpos_right hkhi_ge' hneg)
    have hsimp : ((1 + δ) * Ln) * (-(1 - δ / (4 * (1 + δ))) * log Qn) = -(1 + 3 * δ / 4) * log ↑n :=
      by rw [hLdef]; field_simp; ring
    linarith [h1.trans_eq hsimp, mul_pos hδ0 (by linarith : 0 < log ↑n)]
  exact (mml hpow_le hnp.le).trans_eq <| (congrArg (· * _) (exp_log hnp).symm).trans (by rw [← exp_add]; congr 1; ring)
private lemma sparse_Mq_ge_step {n klo : ℕ} {rn δ Qn Ln : ℝ} (hn10 : 10 ≤ n) (hklo1 : 1 ≤ klo) (h2klo : 2 * klo ≤
    n) (hr0 : 0 < rn) (hr12 : rn < 1 / 12) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 4) (hL4 : 4 ≤ log ↑n) (hQdef : Qn =
    log ↑n / (↑n * rn ^ 2)) (hLdef : Ln = log ↑n / log Qn) (hlogQ_big : max 10 (8 / πR) ≤
    log Qn) (hL20 : 20 ≤ Ln) (hnr_sp : ↑n * rn ^ 2 / log ↑n < min (δ / (4 * πR)) (1 / (8 * πR))) (hlln : log
    (9 * log ↑n) ≤ (δ / 4) * log ↑n) (hklo_le : ↑klo ≤ (1 - δ) * Ln) : exp ((δ / 4) * log ↑n) ≤
    ↑(nF (1 / (2 * rn))) ^ 2 * binomProb n (π4 * rn ^ 2) klo := by
  have hnp : zR < n := npos bo; have hQp : 0 < Qn := by rw [hQdef]; exact dpos (bl) bp
  have hlogQ10 : 10 ≤ log Qn := le_trans (le_max_left _ _) hlogQ_big
  set M := nF (1 / (2 * rn)); set p := π4 * rn ^ 2; have hp0 : 0 < p := mpos pi4p (sq_pos_of_pos hr0)
  have hMsq_ge : ↑n / (9 * log ↑n) ≤ ↑M ^ 2 := by
    have hM_ge : 1 / (3 * rn) ≤ ↑M :=
      by linarith [(one_le_div bp).mpr (by linarith : 6 * rn ≤ 1), (Nat.sub_one_lt_floor (1 / (2 * rn))).le, show 1 / (2
          * rn) - 1 / (6 * rn) = 1 / (3 * rn) by field_simp; ring]
    have h1 : 1 / (9 * rn ^ 2) ≤ ↑M ^ 2 :=
      by have := plp bp hM_ge 2; rwa [div_pow, one_pow, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] at this
    have hnr_lt : ↑n * rn ^ 2 < log ↑n := (((div_lt_iff₀ (by linarith : 0 < log ↑n)).mp (hnr_sp.trans_le
      (min_le_right _ _))).trans_eq (show 1 / (8 * πR) * log ↑n = log ↑n / (8 * πR)
      by ring)).trans_le (div_le_self bl (by linarith [pi_gt_three]))
    exact ((div_le_div_iff₀ (mpos (by norm_num : zR < 9) bl) (mpos (by norm_num : zR < 9) (sq_pos_of_pos hr0))).mpr
        (by rw [mul_left_comm, one_mul]; exact mml hnr_lt.le (by norm_num : zR ≤ 9))).trans h1
  have hchoose_ge : (((n - klo : ℕ) : ℝ) / (klo : ℝ)) ^ klo ≤ (n.choose klo : ℝ) := by
    have hdesc : ∀ j ≤ klo, (n - klo) ^ j ≤ n.descFactorial j := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ih => intro hj; rw [Nat.descFactorial_succ, pow_succ, mul_comm (n - j)]; exact Nat.mul_le_mul (ih bo) bo
    have h1 : ((n - klo : ℕ) : ℝ) ^ klo / (klo.factorial : ℝ) ≤ (n.choose klo : ℝ) := by
      have hfac_eq : (n.descFactorial klo : ℝ) = (n.choose klo : ℝ) * (klo.factorial : ℝ) :=
        by exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n klo).trans (mul_comm _ _)
      rw [dli (npos (Nat.factorial_pos _)), ← hfac_eq]; exact_mod_cast hdesc klo le_rfl
    exact (div_pow _ _ _).trans_le ((div_le_div_of_nonneg_left bp (npos (Nat.factorial_pos _))
      (by exact_mod_cast Nat.factorial_le_pow klo)).trans h1)
  have hbase_ge : 1 / Qn ≤ ↑(n - klo : ℕ) * p / ↑klo := by
    have hnk_ge : (n : ℝ) / 2 ≤ ((n - klo : ℕ) : ℝ) :=
      by rw [cast_sub bo]; linarith [show (2 * klo : ℝ) ≤ (n : ℝ) by exact_mod_cast h2klo]
    have hk_le_L : ↑klo ≤ Ln := hklo_le.trans (mul_le_of_le_one_left (bl) (bO[hδ0]))
    have hlogQ_ge : 8 / πR ≤ log Qn := le_trans (le_max_right _ _) hlogQ_big; have hklo_pos := npos hklo1
    calc 1 / Qn = (πR / 8) * (8 / πR) / Qn := by field_simp
      _ ≤ (πR / 8) * log Qn / Qn := by gcongr
      _ = (↑n / 2) * p / Ln := by rw [hLdef, hQdef]; dsimp [p]; field_simp; ring
      _ ≤ ↑(n - klo : ℕ) * p / ↑klo := by gcongr
  have hp12 : p ≤ 1 / 2 := pi4_r2_le_half hr0.le (bl); have hpow1p : exp (-(2 * ↑n * p)) ≤ (1 - p) ^ (n - klo) := by
    have hsub : ((n - klo : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n klo
    have hp2 : p + 2 * p ^ 2 ≤ 2 * p := by
      have h : 2 * p ^ 2 ≤ p := by rw [sq, ← mul_assoc]; exact (mmr (bl : 2 * p ≤ 1) hp0.le).trans_eq (one_mul p)
      linarith
    have h1 : ↑(n - klo : ℕ) * p + 2 * ↑(n - klo : ℕ) * p ^ 2 ≤ 2 * ↑n * p := calc
      ↑(n - klo : ℕ) * p + 2 * ↑(n - klo : ℕ) * p ^ 2 = ↑(n - klo : ℕ) * (p + 2 * p ^ 2) := br
      _ ≤ (n : ℝ) * (2 * p) := mul_le_mul hsub hp2 (add_nonneg hp0.le (mnn m2_nn (sqn p))) hnp.le
      _ = 2 * ↑n * p := br
    exact (eLe (bl)).trans (exp_le_one_sub_pow hp0.le hp12 (n - klo))
  have hq_ge : (1 / Qn) ^ klo * exp (-(2 * ↑n * p)) ≤ binomProb n p klo := by
    dsimp [binomProb]; have h1p_nn : 0 ≤ (1 - p) ^ (n - klo) := pwn bl _
    exact (mul_le_mul (plp bp hbase_ge klo) hpow1p en_ bp).trans
      ((by rw [mul_div_right_comm, mul_pow] : (↑(n - klo : ℕ) * p / ↑klo) ^ klo * (1 - p) ^ (n - klo) =
            _).trans_le (by gcongr))
  have hQk_ge : exp (-(1 - δ) * log ↑n) ≤ (1 / Qn) ^ klo := by
    rw [show (1 / Qn) ^ klo = exp (-↑klo * log Qn)
      by rw [one_div, inv_pow, ← exp_log (pow_pos hQp klo), log_pow, ← exp_neg]; congr 1; ring]
    have hmul : ↑klo * log Qn ≤ (1 - δ) * log ↑n := (mmr hklo_le bl).trans_eq (by rw [hLdef]; field_simp); exact eLe bl
  have h2np_le : 2 * ↑n * p ≤ (δ / 4) * log ↑n := by
    have h1 := (div_lt_iff₀ (bl : 0 < log ↑n)).mp (hnr_sp.trans_le (min_le_left _ _))
    have h2 := mml h1.le (dnn pi_pos.le m2_nn); dsimp [p]; lO [h2, mul_pos hδ0 (bl : 0 < log ↑n),
      show 2 * ↑n * (π4 * rn ^ 2) = (πR / 2) * (↑n * rn ^ 2) by ring,
      show (πR / 2) * (δ / (4 * πR) * log ↑n) = (δ / 8) * log ↑n by field_simp; ring]
  calc exp ((δ / 4) * log ↑n) ≤ exp ((log ↑n - log (9 * log ↑n)) - (1 - δ) * log ↑n - 2 * ↑n * p) :=
        eLe (bO[hlln, h2np_le, mul_pos hδ0 (bl : 0 < log ↑n)])
    _ = exp (log ↑n - log (9 * log ↑n)) * (exp (-(1 - δ) * log ↑n) * exp (-(2 * ↑n * p))) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
    _ = (↑n / (9 * log ↑n)) * (exp (-(1 - δ) * log ↑n) * exp (-(2 * ↑n * p))) := by
        rw [exp_sub, exp_log hnp, exp_log (show 0 < 9 * log ↑n by linarith)]
    _ ≤ ↑M ^ 2 * binomProb n p klo := mul_le_mul hMsq_ge ((mmr hQk_ge en_).trans hq_ge) bp bp
private lemma sparse_good_ratio {n klo khi : ℕ} {ε δ Ln : ℝ} (hklo1 : 1 ≤ klo) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 /
    4) (hδ_eps : δ ≤ ε / 4) (hL_big : max 20 (8 / δ) ≤ Ln) (hkhi_le : ↑khi ≤ (1 + δ) * Ln + 1) (hklo_ge : (1 - δ) *
    Ln - 1 ≤ (klo : ℝ)) (G : SimpleGraph (Fin n)) (hω_ge : klo ≤ ωG G) (hΔ_lt : maxDeg G < khi) : |(χG G : ℝ) /
    (ωG G : ℝ) - 1| ≤ ε := by
  have hω_pos : 0 < (ωG G : ℝ) := npos bo; have hrat_lo := (one_le_div hω_pos).mpr (cast_le.mpr
    (cliqueNumber_le_chromaticNumber G))
  have hχ_le_Δ : (χG G : ℝ) ≤ (maxDeg G : ℝ) + 1 := by exact_mod_cast chromaticNumber_le_maxDeg_add_one G
  have hΔ1_le : (maxDeg G : ℝ) + 1 ≤ ↑khi := by exact_mod_cast hΔ_lt
  have h1_le : 1 ≤ (δ / 8) * Ln := by linarith [(dli hδ0).mp (le_trans (le_max_right 20 (8 / δ)) hL_big)]
  have hnum : (χG G : ℝ) ≤ (1 + 9 * δ / 8) * Ln := bl; have hden : (1 - 9 * δ / 8) * Ln ≤ (ωG G : ℝ) := by
    have : ↑klo ≤ (ωG G : ℝ) := cast_le.mpr hω_ge; linarith
  have hrat_hi : (χG G : ℝ) / (ωG G : ℝ) ≤ 1 + ε := by
    rw [dli hω_pos]; have hL20 : 20 ≤ Ln := le_trans (le_max_left _ _) hL_big
    have hcoef : 1 + 9 * δ / 8 ≤ (1 + ε) * (1 - 9 * δ / 8) := by
      have h1 : (1 + 4 * δ) * (1 - 9 * δ / 8) ≤ (1 + ε) * (1 - 9 * δ / 8) := mmr (bO[hδ_eps]) (bO[hδ1])
      have h2 : δ ^ 2 ≤ qtR * δ := (by rw [sq]; exact mmr hδ1 hδ0.le); rw [add_mul, mul_sub] at *; lO [h1, h2, hδ0]
    exact hnum.trans ((mmr hcoef bl).trans (by rw [mul_assoc]; exact mml hden bl))
  exact abs_le.mpr ⟨bl, bl⟩
/-- **McDiarmid '03 (Sparse Sub-Logarithmic Regime, `doi:10.1002/rsa.10077`):** for `r_n → 0` with `n r_n^2 → ∞` and `n
r_n^2 / log n → 0`, `χ(G_n) / ω(G_n) → 1` in probability. -/
theorem mcdiarmid03_sparse_chi_div_omega_tendsto_one {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop
    (𝓝 0)) (hr_grow : Tendsto (fun n => ↑n * r n ^ 2) atTop atTop) (hr_sparse : Tendsto (fun n : ℕ =>
    ↑n * r n ^ 2 / log ↑n) atTop (𝓝 0)) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
    (rM n {X | |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 1| ≤ ε}).toReal) atTop (𝓝 1) := by
  intro ε hε; let δ : ℝ := min (ε / 4) (1 / 4); have hδ0 : 0 < δ := lt_min (dpos hε m4p) qt_p
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _; have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  let Q (n : ℕ) : ℝ := log ↑n / (↑n * r n ^ 2); let L (n : ℕ) : ℝ := log ↑n / log (Q n); have hQ_top : TdTop Q :=
    (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_sparse (by
      filter_upwards [eventually_ge_atTop 2] with n hn; exact div_pos (mul_pos (npos bo) (sq_pos_of_pos (hr_pos n)))
        (log_pos (by exact_mod_cast (by omega : 1 < n)))))).congr fun n => inv_div _ _
  have hlogQ_top : Tendsto (fun n : ℕ => log (Q n)) atTop atTop := tendsto_log_atTop.comp hQ_top
  have hlogn_top : TdTop (fun n : ℕ => log ↑n) := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL_top : TdTop L := by
    refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_sqrt_atTop.comp hlogn_top).atTop_div_const m2_pos)
    filter_upwards [hr_grow.eventually_ge_atTop 1, hQ_top.eventually_ge_atTop 3, hlogn_top.eventually_ge_atTop 4] with n
      hnr1 hQ3 hL4
    have hlog_le : log (Q n) ≤ 2 * sqrt (log ↑n) := by
      have h1 := log_le_log bl (div_le_self (by linarith : 0 ≤ log ↑n) hnr1)
      have hsq : log (sqrt (log ↑n)) ≤ sqrt (log ↑n) := (log_le_sub_one_of_pos (sqrt_pos.mpr bl)).trans bl
      have h2 : log (log ↑n) = 2 * log (sqrt (log ↑n)) := by
        conv_lhs => rw [← sq_sqrt (by linarith : 0 ≤ log ↑n)]
        rw [log_pow]; push_cast; rfl
      linarith
    dsimp [L]; rw [div_le_div_iff₀ (by norm_num) (log_pos bl)]; exact (mml hlog_le (sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc, mul_comm _ 2, mul_assoc, Real.mul_self_sqrt bl, mul_comm])
  let goodEv (n : ℕ) : Set (FnT n) := {X | |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 1| ≤ ε}
  have hbad_zero : Tendsto (fun n => (rM n (goodEv n)ᶜ).toReal) atTop (𝓝 0) := by
    let err (n : ℕ) : ℝ := exp (-(δ / 2) * log ↑n) + exp (-(δ / 4) * log ↑n) +
      ((1 - π4 * r n ^ 2)⁻¹ ^ (2 * nF ((1 - δ) * L n)) - 1)
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      have hexp_d : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => exp (-c * log ↑n)) atTop (𝓝 0) := fun c hc =>
        tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (hlogn_top.const_mul_atTop hc)).congr fun _ =>
          by dsimp; ring)
      have ha := hexp_d (δ / 2) bp; have hb := hexp_d (δ / 4) (dpos hδ0 m4p)
      have hkp_zero : Tendsto (fun n => ((2 * nF ((1 - δ) * L n) : ℕ) : ℝ) * (π4 * r n ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (2 * π4) * ((log ↑n) ^ 2 / ↑n)) atTop (𝓝 0) := by
          have hlogsq : Tendsto (fun n : ℕ => (log ↑n) ^ 2 / ↑n) atTop (𝓝 0) := by
            simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
                tendsto_natCast_atTop_atTop
          simpa using hlogsq.const_mul (2 * π4)
        refine squeeze_zero' (evfa fun _ => mnn nnn_ bp) ?_ h1
        filter_upwards [hlogQ_top.eventually_ge_atTop 1, hr_sparse.eventually (bNh 0 zero_lt_one),
          hlogn_top.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hq1 hsp hL1 hn3
        have hr0 := hr_pos n; have hnp : zR < n := npos bo
        have hnr_lt : ↑n * r n ^ 2 < log ↑n := (div_lt_one bO[hL1]).mp (lt_of_mem_ball_zero (dpos bp bO[hL1]) hsp)
        have hk_le : (nF ((1 - δ) * L n) : ℝ) ≤ log ↑n := (Nat.floor_le (mnn (bO[hδ1]) (dnn (bO[hL1]) (bO[hq1])))).trans
          ((mml (div_le_self (zero_le_one.trans hL1) hq1) (bO[hδ1])).trans (mul_le_of_le_one_left (zero_le_one.trans
              hL1) (bO[hδ0])))
        have hr2_le : r n ^ 2 ≤ log ↑n / ↑n := (ldi hnp).mpr bl; push_cast
        calc 2 * (nF ((1 - δ) * L n) : ℝ) * (π4 * r n ^ 2) ≤ 2 * log ↑n * (π4 * (log ↑n / ↑n)) := by gcongr
          _ = _ := br
      have hc : Tendsto (fun n => (1 - π4 * r n ^ 2)⁻¹ ^ (2 * nF ((1 - δ) * L n)) - 1) atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun n => exp (2 * (((2 * nF ((1 - δ) * L n) : ℕ) : ℝ) * (π4 * r n ^ 2))) -
            1) atTop (𝓝 0) := by
          simpa using ((Real.continuous_exp.tendsto 0).comp (by simpa using hkp_zero.const_mul 2)).sub_const 1
        refine squeeze_zero' ?_ ?_ hexp0
        · filter_upwards [hr_zero.eventually (bNh 0 qt_p)] with n hrn
          have hr0 := hr_pos n; have hr14 := lt_of_mem_ball_zero hr0 hrn
          have hp12 : π4 * r n ^ 2 ≤ 1 / 2 := pi4_r2_le_half hr0.le (bO[hr14])
          exact sbn (one_le_pow₀ ((one_le_inv₀ (bO[hp12])).mpr (bO[mnn pi4p.le (sqn (r n))])))
        · filter_upwards [hr_zero.eventually (bNh 0 qt_p)] with n hrn
          have hr0 := hr_pos n; have hr14 := lt_of_mem_ball_zero hr0 hrn
          set p := π4 * r n ^ 2; have hp12 : p ≤ 1 / 2 := pi4_r2_le_half hr0.le (bO[hr14])
          have hinv_le : (1 - p)⁻¹ ≤ exp (2 * p) := ((inv_le_iff_one_le_mul₀' bO[hp12]).mpr
                (by rw [show (1 - p) * (1 + 2 * p) = 1 + p * (1 - 2 * p) by ring]; exact le_add_of_nonneg_right (mnn bp
                bO[hp12]))).trans ((add_comm 1 (2 * p)).trans_le (add_one_le_exp (2 * p)))
          have hpow := plp (inv_nonneg.mpr (sbn (hp12.trans (by norm_num : hfR ≤ 1)))) hinv_le (2 * nF ((1 - δ) * L n))
          rw [← exp_nat_mul] at hpow; exact sub_le_sub_right (hpow.trans_eq (by congr 1; ring)) 1
      simpa [err] using (ha.add hb).add hc
    refine squeeze_zero' (evfa fun _ => tRn) ?_ herr_zero
    have hld : ∀ {f : ℕ → ℝ}, TdTop f → ∀ c : ℝ, Tendsto (fun n => (c + log (f n)) / f n) atTop (𝓝 0) := fun hf c => by
      simpa [add_div, Function.comp_def] using (tendsto_const_nhds.div_atTop hf).add
        ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hf)
    have hloglogQ := hld hlogQ_top (log (exp 1 * πR))
    have hloglogn : Tendsto (fun n : ℕ => log (9 * log ↑n) / log ↑n) atTop (𝓝 0) := (hld hlogn_top (log 9)).congr'
        (by filter_upwards [hlogn_top.eventually_ge_atTop 1] with n hL1; rw [log_mul (by norm_num) bO[hL1]])
    have hlogn_div_n : Tendsto (fun n : ℕ => log ↑n / ↑n) atTop (𝓝 0) := by
        simpa using hld tendsto_natCast_atTop_atTop 0
    filter_upwards [eventually_ge_atTop 10, hr_zero.eventually (bNh 0 (by norm_num : zR < 1 / 12)),
      hr_sparse.eventually (bNh 0 (lt_min (dpos hδ0 (mpos m4p pi_pos)) (odp (mpos (by norm_num : zR < 8) pi_pos)))),
      hlogQ_top.eventually_ge_atTop (max 10 (8 / πR)), hL_top.eventually_ge_atTop (max 20 (8 / δ)),
      hloglogQ.eventually (bNh 0 (dpos hδ0 (mpos m4p (add_pos_of_pos_of_nonneg zero_lt_one hδ0.le)))),
          hloglogn.eventually (bNh 0 (dpos hδ0 m4p)), hlogn_div_n.eventually (bNh 0 qt_p),
            hlogn_top.eventually_ge_atTop 4]
      with n hn10 hrn hsp hlogQ_big hL_big hllQ hlln hln_n hL4
    have hr0 := hr_pos n; have hnp : zR < n := npos bo; have hr12 := lt_of_mem_ball_zero hr0 hrn
    have hnr_sp := lt_of_mem_ball_zero (dpos (mpos hnp (sq_pos_of_pos hr0)) bO[hL4]) hsp
    have hlogQ10 : 10 ≤ log (Q n) := le_trans (le_max_left _ _) hlogQ_big
    have hL20 : 20 ≤ L n := le_trans (le_max_left _ _) hL_big
    have hllQ' := lt_of_mem_ball_zero (div_pos (add_pos (log_pos (by
      have hexp := le_mul_of_one_le_left pi_pos.le (bO[exp_one_gt_d9] : 1 ≤ exp 1)
      lO [pi_gt_three, hexp])) (log_pos (bO[hlogQ10]))) (bO[hlogQ10])) hllQ
    have hlln' : log (9 * log ↑n) ≤ (δ / 4) * log ↑n := ((div_lt_iff₀ (bO[hL4])).mp
      (lt_of_mem_ball_zero (div_pos (log_pos (bO[hL4])) (bO[hL4])) hlln)).le
    set klo := nF ((1 - δ) * L n); set khi := Nat.ceil ((1 + δ) * L n)
    have hklo1 : 1 ≤ (1 - δ) * L n := (bO[hδ1, hL20] : oR ≤ (1 - δ) * 20).trans (mml (bO[hL20]) (bO[hδ1]))
    have hklo_ge : 1 ≤ klo := Nat.floor_pos.mpr hklo1; have h2klo : 2 * klo ≤ n := by
      have hln4 : log ↑n < (n : ℝ) / 4 := ((div_lt_iff₀ hnp).mp (lt_of_mem_ball_zero (div_pos
        (bO[hL4] : 0 < log ↑n) hnp) hln_n)).trans_eq br
      have hk_le : ↑klo ≤ log ↑n := (Nat.floor_le (bO[hklo1])).trans
        ((mul_le_of_le_one_left (dnn bO[hL4] bO[hlogQ10]) (bO[hδ0])).trans (div_le_self (bO[hL4]) (bO[hlogQ10])))
      exact_mod_cast (bO[hk_le, hln4] : (2 * klo : ℝ) ≤ (n : ℝ))
    have hmaxDeg_bd := sparse_maxDeg_step hn10 hr0 hr12 hδ0 hδ1 hL4 rfl rfl hlogQ10 hL20 hllQ' (Nat.le_ceil _)
    have hMq_ge := sparse_Mq_ge_step hn10 hklo_ge h2klo hr0 hr12 hδ0 hδ1 hL4 rfl rfl hlogQ_big hL20 hnr_sp hlln'
      (Nat.floor_le (bO[hklo1]))
    have hMq_pos := lt_of_lt_of_le (exp_pos _) hMq_ge
    have homega_bd : ((rM n) {X : FnT n | ωG (tG X (r n)) < klo}).toReal ≤
        exp (-(δ / 4) * log ↑n) + ((1 - π4 * r n ^ 2)⁻¹ ^ (2 * klo) - 1) := by
      refine (sparse_omega_lower_bound h2klo hklo_ge hr0 bl hMq_pos).trans (add_le_add ?_ le_rfl)
      rw [one_div_le hMq_pos (exp_pos _), one_div, ← exp_neg, neg_mul, neg_neg]; exact hMq_ge
    have hbad_sub : (goodEv n)ᶜ ⊆ {X | ωG (tG X (r n)) < klo} ∪ {X | khi ≤ maxDeg (tG X (r n))} := by
      intro X hX; by_contra hno; simp only [Set.mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hno
      exact hX (sparse_good_ratio hklo_ge hδ0 hδ1 hδ_eps hL_big (nCla (mnn (bO[hδ0]) (bO[hL20]))).le
          (Nat.sub_one_lt_floor _).le
        (tG X (r n)) hno.1 hno.2)
    have htr := toReal_mono (add_ne_top.mpr ⟨measure_ne_top (rM n) _, measure_ne_top (rM n) _⟩) ((measure_mono
      hbad_sub).trans (measure_union_le _ _))
    rw [toReal_add (measure_ne_top (rM n) _) (measure_ne_top (rM n) _)] at htr; dsimp [err]; linarith
  exact prob_tendsto_one_of_compl rM (fun n => mTG (r n) fun G => |(χG G : ℝ) / (ωG G : ℝ) - 1| ≤ ε) hbad_zero
/-! ### Section 3E: Erdős–Rényi `G(n, p)` Separation (`χ / ω → ∞` vs RGG `χ / ω → 2 √3 / π`) -/
/-- Undirected edge index type `{ (u, v) : Fin n × Fin n // u < v }` for `G(n, p)`. -/
abbrev EdgeIdx (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
/-- Bernoulli probability measure on `Bool` with `P(true) = p`, `P(false) = 1 - p`. -/
noncomputable def bernoulliBool (p : ℝ) : Measure Bool := ofR (1 - p) • dirac false + ofR p • dirac true
/-- Erdős–Rényi `G(n, p)` product probability measure on `EdgeIdx n → Bool`. -/
noncomputable def erMeasure (n : ℕ) (p : ℝ) : Measure (EdgeIdx n → Bool) := mPi fun _ : EdgeIdx n => bernoulliBool p
/-- Simple graph on `Fin n` induced by an edge-indicator configuration `ω : EdgeIdx n → Bool`. -/
def erGraph (n : ℕ) (ω : EdgeIdx n → Bool) : SimpleGraph (Fin n) where
  Adj u v := if h : u < v then ω ⟨(u, v), h⟩ = true else if h' : v < u then ω ⟨(v, u), h'⟩ = true else False
  symm := ⟨fun u v huv => by
    by_cases h1 : u < v
    · simp only [h1, ↓reduceDIte] at huv; sO [not_lt_of_gt h1, ↓reduceDIte, h1, huv]
    · by_cases h2 : v < u
      · simp only [h1, ↓reduceDIte, h2] at huv; sO [h2, ↓reduceDIte, huv]
      · simp only [h1, h2, ↓reduceDIte] at huv⟩
  loopless := ⟨fun u hu => by simp only [lt_irrefl, ↓reduceDIte] at hu⟩
private lemma bernoulliBool_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (bernoulliBool p) :=
    ⟨by simp [bernoulliBool, ← ofReal_add (sbn hp1) hp0]⟩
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
          upi fun e : EdgeIdx n => if e ∈ E_S then ({b} : Set Bool) else sUv := by
        ext ω; sO [mem_ofPred_eq, Set.mem_pi, sMu, true_implies, E_S, mem_filter]
        exact ⟨fun h e => by split_ifs with he; exact h e he.2.1 he.2.2; trivial,
          fun h e h1 h2 => by have := h e; simp [h1, h2] at this; exact this⟩
      have hcard : E_S.card = k.choose 2 := by
        have hbij : E_S.card = (S.powersetCard 2).card := card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin n)))
            (fun e he => mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_insert.mp hx).elim (fun h =>
              h ▸ (fMp he).2.1) (fun h => (Finset.mem_singleton.mp h) ▸ (fMp he).2.2), Finset.card_pair e.2.ne⟩)
            (fun e1 _ e2 _ hEq => by
              have hm1 : e1.1.1 ∈ ({e2.1.1, e2.1.2} : Finset (Fin n)) := hEq ▸ mem_insert_self _ _
              have hm2 : e1.1.2 ∈ ({e2.1.1, e2.1.2} : Finset (Fin n)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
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
                  hsub (mem_insert_self _ _), hsub (mem_insert_of_mem (mem_singleton_self _))⟩, rfl⟩
              · exact ⟨⟨(v, u), hgt⟩, fMpr ⟨fMu _,
                  hsub (mem_insert_of_mem (mem_singleton_self _)), hsub (mem_insert_self _ _)⟩, Finset.pair_comm v u⟩)
        rw [hbij, card_powersetCard, (mem_powersetCard.mp hS).2]
      rw [hpi, erMeasure, pi_pi, ← prod_filter_mul_prod_filter_not Fu (· ∈ E_S)]
      have h1 : ∏ e ∈ Fu.filter (· ∈ E_S), bernoulliBool p (if e ∈ E_S then {b} else sUv) = ofR (q ^ k.choose 2) := by
        rw [show Fu.filter (· ∈ E_S) = E_S by ext; simp,
          prod_congr rfl (g := fun _ => ofR q) fun e he => by sO [he, ↓reduceIte, hb],
          prod_const, hcard, ofReal_pow hq0]
      have h2 : ∏ e ∈ Fu.filter (· ∉ E_S), bernoulliBool p (if e ∈ E_S then {b} else sUv) = 1 :=
        Finset.prod_eq_one fun e he => by sO [(mem_filter.mp he).2, ↓reduceIte, measure_univ]
      rw [h1, h2, mul_one]
  rw [sum_congr rfl hsub, sum_const, card_powersetCard, card_univ, cfin, nsmul_eq_mul, ← ofReal_natCast,
    ← ofReal_mul nnn_]
  refine ofL (mmr ?_ (pwn hq0 _)); exact_mod_cast (Nat.choose_le_descFactorial n k).trans (Nat.descFactorial_le_pow n k)
private lemma er_choose2_cast (k : ℕ) (hk : 2 ≤ k) : ((k.choose 2 : ℕ) : ℝ) = ↑k * (↑k - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self k).two_dvd m2_pos.ne', cast_mul, cast_sub bo]
  push_cast; rfl
private lemma er_k_tail_bound {n : ℕ} (hL2 : 2 ≤ log ↑n) (hnp : zR < n) {a : ℝ} (ha0 : 0 < a) (haL : a ≤ log ↑n) :
    let k := nF (3 * log ↑n / a) + 2
    (k : ℝ) ≤ 5 * log ↑n / a ∧ (n : ℝ) ^ k * exp (-(((k.choose 2 : ℕ) : ℝ) * a)) ≤ 1 / (n : ℝ) := by
  intro k; have hk_ge : 3 * log ↑n / a + 1 ≤ ↑k := by
    have := lt_floor_add_one (3 * log ↑n / a); dO [k]; push_cast; lO [this]
  refine ⟨by
    have h1 : ↑k ≤ 3 * log ↑n / a + 2 := by dO [k]; push_cast; lO [Nat.floor_le (dnn (mnn m3p.le bO[hL2]) ha0.le)]
    lO [h1, (one_le_div ha0).mpr haL, show 5 * log ↑n / a = 3 * log ↑n / a + 2 * (log ↑n / a) by ring], ?_⟩
  rw [← exp_log (pow_pos hnp k), log_pow, ← exp_add, one_div, ← exp_log (inv_pos.mpr hnp), log_inv]
  refine eLe ?_; rw [er_choose2_cast k (by dO [k]; omega)]; have h1 : (3 / 2 : ℝ) * log ↑n ≤ (↑k - 1) / 2 * a := by
    have := mmr (bO[hk_ge] : 3 * log ↑n / a ≤ ↑k - 1) ha0.le; rw [div_mul_cancel₀ _ ha0.ne'] at this; lO [this]
  have hk2 : tR ≤ k := (by exact_mod_cast (show 2 ≤ k by dO [k]; omega)); have hk_mul := mml h1 (bO[hk2] : zR ≤ ↑k)
  have hl_mul := mml (bO[hk2] : oR ≤ ↑k / 2) (bO[hL2] : 0 ≤ log ↑n)
  lO [hk_mul, hl_mul, show ↑k * ((3 / 2 : ℝ) * log ↑n) = ↑k * log ↑n + (↑k / 2) * log ↑n by ring]
private lemma er_omega_tail_sub (n k : ℕ) : {ω : EdgeIdx n → Bool | k ≤ ωG (erGraph n ω)} ⊆
      ⋃ S ∈ (Fu : Finset (Fin n)).powersetCard k, {ω | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = true} := by
  intro ω hω; obtain ⟨C, hCmem, hCcard⟩ := exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) =>
    (erGraph n ω).IsClique (S : Set (Fin n))) ⟨∅, fMpr ⟨fMu _, by sO [Finset.coe_empty, SimpleGraph.isClique_empty]⟩⟩
        Finset.card
  obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq ((hω : k ≤ _).trans_eq hCcard)
  exact mem_biUnion (mem_powersetCard.mpr ⟨fSu _, hScard⟩) fun e h1 h2 =>
    by simpa [erGraph, e.2] using (fMp hCmem).2 (hSC h1) (hSC h2) e.2.ne
private lemma er_alpha_tail_sub (n k : ℕ) : {ω : EdgeIdx n → Bool | k ≤ αG (erGraph n ω)} ⊆
      ⋃ S ∈ (Fu : Finset (Fin n)).powersetCard k, {ω | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = false} := by
  intro ω hω; obtain ⟨C, hCmem, hCcard⟩ := exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) => ∀ u ∈ S,
    ∀ v ∈ S, ¬(erGraph n ω).Adj u v) ⟨∅, fMpr ⟨fMu _, fun _ h => absurd h (notMem_empty _)⟩⟩ Finset.card
  obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq ((hω : k ≤ _).trans_eq hCcard)
  refine mem_biUnion (mem_powersetCard.mpr ⟨fSu _, hScard⟩) fun e h1 h2 => ?_
  have hnt : ω e ≠ true := by simpa [erGraph, e.2] using (fMp hCmem).2 e.1.1 (hSC h1) e.1.2 (hSC h2)
  cases h : ω e
  · rfl
  · exact absurd h hnt
/-- **McDiarmid '03 RGG vs Erdős–Rényi `G(n, p)` Separation (`doi:10.1002/rsa.10077`):** at matching expected degree
`p_n = π r_n^2` (`r_n → 0`, `n r_n^2 / (log n)^2 → ∞`), the 2D RGG has bounded ratio `χ / ω → 2 √3 / π` in probability,
whereas `G(n, p_n)` has `χ / ω → ∞` in probability. -/
theorem mcdiarmid03_rgg_vs_er_chi_omega_separation {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_super : Tendsto (fun n => ↑n * r n ^ 2 / (log ↑n) ^ 2) atTop atTop) : (∀ ε : ℝ,
    0 < ε → Tendsto (fun n => (rM n {X | |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 2 * sq3 /
    πR| ≤ ε}).toReal) atTop (𝓝 1)) ∧ (∀ M : ℝ, Tendsto (fun n => (erMeasure n (πR * r n ^ 2) {ω : EdgeIdx n →
    Bool | M ≤ (χG (erGraph n ω) : ℝ) / (ωG (erGraph n ω) : ℝ)}).toReal) atTop (𝓝 1)) := by
  have hlogn_top : TdTop (fun n : ℕ => log ↑n) := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr_dense : TdTop (fun n => ↑n * r n ^ 2 / log ↑n) := tendsto_atTop_mono' atTop (by
      filter_upwards [hlogn_top.eventually_ge_atTop 1] with n hL1
      rw [sq (log ↑n), ← div_div]; exact div_le_self (dnn bp bl) hL1) hr_super
  refine ⟨fun ε hε => ?_, fun M => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (mcdiarmid03_dense_clique_chromatic_ratio hr_pos hr_zero hr_dense ε
      hε)
      tendsto_const_nhds
      (evfa fun n => toReal_mono (measure_ne_top (rM n) _) (measure_mono fun _ hX => hX.2.2))
      (evfa fun n => tRl zero_le_one (by simpa using prob_le_one))
  · let goodER (n : ℕ) : Set (EdgeIdx n → Bool) := {ω | M ≤ (χG (erGraph n ω) : ℝ) / (ωG (erGraph n ω) : ℝ)}
    have hbad_zero : Tendsto (fun n => (erMeasure n (πR * r n ^ 2) (goodER n)ᶜ).toReal) atTop (𝓝 0) := by
      refine squeeze_zero' (evfa fun _ =>
          tRn) ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ =>
        2 / (n : ℝ)) atTop (𝓝 0))
      filter_upwards [eventually_ge_atTop 10, hr_zero.eventually (bNh 0 qt_p),
        hr_super.eventually_ge_atTop (max 4 (25 * max M 1 / πR)), hlogn_top.eventually_ge_atTop 2] with n hn10 hrn hsup
          hL2
      have hr0 := hr_pos n; have hnp : zR < n := npos bo
      have hr14 : r n < 1 / 4 := by simpa [rde, abs_of_pos hr0] using hrn
      set p := πR * r n ^ 2; have hp0 : 0 < p := mpos pi_pos (sq_pos_of_pos hr0); have hp13 : p < 1 / exp 1 := by
        have h1 := one_div_lt_one_div_of_lt (exp_pos 1) (bO[exp_one_lt_d9] : exp 1 < 4)
        have h2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr14 hr0.le two_ne_zero) pi_pos
        dsimp [p]; lO [h1, h2, mul_le_mul_of_nonneg_right pi_lt_four.le (by norm_num : zR ≤ (1 / 4) ^ 2)]
      have hp1 : p ≤ 1 := bO[(div_le_one (exp_pos 1)).mpr (bO[exp_one_gt_d9] : oR ≤ exp 1), hp13]
      have := erMeasure_isProb n hp0.le hp1; have hlog_inv_ge1 : 1 ≤ log (1 / p) := by
        rw [le_log_iff_exp_le (odp hp0), ldi hp0]; lO [(lt_div_iff₀ (exp_pos 1)).mp hp13]
      have hlog_inv_le : log (1 / p) ≤ log ↑n := log_le_log (odp hp0) ((dli hp0).mpr (by
        have h1 := (ldi (sq_pos_of_pos (bl : 0 < log ↑n))).mp (le_trans (le_max_left _ _) hsup)
        have h2 : (4 : ℝ) ≤ (log ↑n) ^ 2 := (by norm_num : (4 : ℝ) = 2 ^ 2).symm ▸ plp m2_nn hL2 2
        have h3 : 1 ≤ 3 * (↑n * r n ^ 2) := bl; have h4 : 3 * (↑n * r n ^ 2) ≤ ↑n * p := by
          dsimp [p]; rw [mul_left_comm (3 : ℝ) n]; exact mml (mmr pi_gt_three.le (sqn (r n))) hnp.le
        linarith))
      set kω := nF (3 * log ↑n / log (1 / p)) + 2; set kα := nF (3 * log ↑n / p) + 2
      obtain ⟨hkω_le, hbω'⟩ := er_k_tail_bound hL2 hnp bl hlog_inv_le
      obtain ⟨hkα_le, hbα'⟩ := er_k_tail_bound hL2 hnp hp0 bl
      have hbω : (n : ℝ) ^ kω * p ^ (kω.choose 2) ≤ 1 / (n : ℝ) := by
        rwa [show p ^ (kω.choose 2) = exp (-(((kω.choose 2 : ℕ) : ℝ) * log (1 / p))) by
          rw [← exp_log (pow_pos hp0 _), log_pow, show log p = -log (1 / p) by rw [one_div, log_inv, neg_neg], mul_neg]]
      have hbα : (n : ℝ) ^ kα * (1 - p) ^ (kα.choose 2) ≤ 1 / (n : ℝ) := (mml (one_sub_pow_le_exp hp0.le hp1 _)
        (pwn hnp.le _)).trans hbα'
      have hω_sub := er_omega_tail_sub n kω; have hα_sub := er_alpha_tail_sub n kα
      have hbad_sub : (goodER n)ᶜ ⊆ {ω | kω ≤ ωG (erGraph n ω)} ∪ {ω | kα ≤ αG (erGraph n ω)} := by
        intro ω hω; by_contra hno; simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le] at hno
        obtain ⟨hω_lt, hα_lt⟩ := hno; have hprod : (n : ℝ) ≤ (αG (erGraph n ω) : ℝ) * (χG (erGraph n ω) : ℝ) := by
          exact_mod_cast card_le_indep_mul_chromatic (erGraph n ω)
        have hω_pos : 0 < (ωG (erGraph n ω) : ℝ) := npos <| Nat.succ_le_iff.mp <| by
          have h0 : ({⟨0, by omega⟩} : Finset (Fin n)).card ≤ ωG (erGraph n ω) :=
            le_sup (f := Finset.card) (fMpr ⟨fMu _, fun u hu v hv huv => by
              rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact absurd rfl huv⟩)
          simpa using h0
        have hchi_ge : ↑n / ↑kα ≤ (χG (erGraph n ω) : ℝ) := (dli bp).mpr (hprod.trans
          (by rw [mul_comm]; exact mml (cast_le.mpr hα_lt.le) nnn_))
        have hrat_ge : ↑n / (↑kα * ↑kω) ≤ (χG (erGraph n ω) : ℝ) / (ωG (erGraph n ω) : ℝ) := by
          rw [← div_div]
          exact (div_le_div_of_nonneg_left bp hω_pos (cast_le.mpr hω_lt.le)).trans (dvr hchi_ge hω_pos.le)
        have hM_le : M ≤ (n : ℝ) / (↑kα * ↑kω) := by
          have h2 : 25 * max M 1 * (log ↑n) ^ 2 ≤ ↑n * p := by
            have := (div_le_div_iff₀ pi_pos (sq_pos_of_pos (by linarith : 0 < log ↑n))).mp (le_trans (le_max_right
              _ _) hsup)
            dsimp [p]; linarith
          have hprod_le : (kα : ℝ) * (kω : ℝ) ≤ 25 * (log ↑n) ^ 2 / p := (mul_le_mul hkα_le hkω_le bp bp).trans
            ((by gcongr : _ ≤ (5 * log ↑n / p) * (5 * log ↑n / 1)).trans_eq br)
          refine (le_max_left M 1).trans ((ldi bp).mpr ?_)
          calc max M 1 * ((kα : ℝ) * (kω : ℝ)) ≤ (25 * max M 1 * (log ↑n) ^ 2) / p :=
                (mml hprod_le (le_trans zero_le_one (le_max_right M 1))).trans_eq br
            _ ≤ (↑n * p) / p := dvr h2 hp0.le
            _ = (n : ℝ) := mul_div_cancel_right₀ _ hp0.ne'
        exact hω (hM_le.trans hrat_ge)
      have htot := (measure_mono hbad_sub).trans ((measure_union_le _ _).trans (add_le_add
        ((measure_mono hω_sub).trans ((er_mono_subset_upper_le hp0.le hp1 hp0.le true (by simp [bernoulliBool])).trans
          (ofL hbω)))
        ((measure_mono hα_sub).trans ((er_mono_subset_upper_le hp0.le hp1 (sbn hp1) false
          (by simp [bernoulliBool])).trans (ofL hbα)))))
      rw [(ofReal_add (odn hnp.le) (odn hnp.le)).symm, ← two_mul, mul_one_div] at htot; exact tRl bp htot
    have hcompl : ∀ᶠ n in atTop, (erMeasure n (πR * r n ^ 2) (goodER n)).toReal =
        1 - (erMeasure n (πR * r n ^ 2) (goodER n)ᶜ).toReal := by
      filter_upwards [hr_zero.eventually (bNh 0 qt_p)] with n hrn
      have hr0 := hr_pos n; have hr14 : r n < 1 / 4 := by simpa [rde, abs_of_pos hr0] using hrn
      have := erMeasure_isProb n bp ((mul_le_mul pi_lt_four.le (plp hr0.le hr14.le 2) (sqn _) m4n).trans (by norm_num))
      have h1 := congrArg ENNReal.toReal ((measure_compl (MeasurableSet.of_discrete : MS (goodER n))
        (measure_ne_top (erMeasure n (πR * r n ^ 2)) _)).trans (by rw [measure_univ]))
      rw [toReal_sub_of_le prob_le_one one_ne_top, toReal_one] at h1; linarith
    change Tendsto (fun n => (erMeasure n (πR * r n ^ 2) (goodER n)).toReal) atTop (𝓝 1)
    exact (tendsto_congr' hcompl).mpr (by simpa using tendsto_const_nhds.sub hbad_zero)
end PNP.RGGCliqueChromaticAndERSeparationCore
