/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RGGCliqueChromaticAndERSeparationCore
import PNP.PenroseKConnectivityBoundaryAndPoissonizeCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Penrose '97 Longest MST Edge Coincidence, Gumbel Limit, & Gupta–Kumar '99 Connectivity Law

Formalizes sharp connectivity and MST longest-edge thresholds for 2D random geometric graphs (`RGG`):

1. **Deterministic Bottleneck-MST (`Section 1`):** `threshGraph`, `minDegOneThreshold` (`M_n`),
   `connThreshold` (`C_n`), `IsMST`, `maxEdgeWeight` (`M'_n`), `exists_mst`, and cut-exchange
   `M'_n = C_n` (`penrose97_mst_longest_edge_eq_conn_threshold`) for `|V| ≥ 2`.
2. **Flat Torus & Exclusion Geometry (`Section 2`):** `Torus2`, half-disk `(1/2) π r²`, sheared-strip
   `r · d`, bounding-box collar `(1 + 1/2000) π r²`, and discrete grid-halo separation bounds.
3. **Penrose '97 Gumbel & Coincidence (`Section 3`):** Bonferroni `bonferroni_even_odd`, isolated
   vertex factorial moments `𝔼[(I_n)_m] → (e^{-α})^m`, `rgg_isoCount_zero_tendsto_gumbel`, small-
   component elimination (`rgg_split_component_tendsto_zero`), and `penrose97_mst_longest_edge_gumbel_limit`.
4. **Gupta–Kumar '99 `0`-`1` Law (`Section 4`):** `gk99_critical_connectivity_zero_one_law` for
   `π r_n² = (log n + c_n) / n`.

## Literature & Prior-Art Deductions

- Mathew D. Penrose (1997), *Annals of Applied Probability* 7(2):340–361, `doi:10.1214/aoap/1034625335`.
- Piyush Gupta & P. R. Kumar (1999), *Stoch. Anal., Control, Optim. Appl.*, pp. 547–566,
  `doi:10.1007/978-1-4612-1784-8_33`.
- Deducted Lean 4 library: `https://github.com/google-deepmind/formal-papers` (commit
  `5f21eec9435764e68c48865fc2afdb2717764574`): `RandomGeometricGraph.lean#L76-L315` and
  `UnitSquareGeometry.lean#L1229-L1289` (super-logarithmic `n p_RG / log n → ∞` regime only).
-/

set_option autoImplicit false

namespace PNP.PenroseMSTLongestEdgeAndConnectivityCore

open scoped BigOperators Classical ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set
open SimpleGraph (Walk Connected IsTree Adj Reachable IsBridge)
open PNP.RGGCliqueChromaticAndERSeparationCore
open PNP.PenroseKConnectivityBoundaryAndPoissonizeCore
open scoped PNP.PenroseKConnectivityBoundaryAndPoissonizeCore
open scoped PNP.RGGCliqueChromaticAndERSeparationCore

section SharedM1Helpers
private theorem torusMeas2_closedBall_le (x : Torus2) (r : ℝ) :
    torusMeas2 (Metric.closedBall x r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  have htrans : (x + ·) ⁻¹' Metric.closedBall x r = Metric.closedBall (0 : Torus2) r := by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← (torusMeas2_measurePreserving_add_left x).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    htrans, ← measurePreserving_toTorus2.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Measure.restrict_apply (measurable_toTorus2 measurableSet_closedBall), toTorus2_preimage_closedBall_zero]
  refine (measure_mono Set.inter_subset_left).trans ?_; rw [EuclideanSpace.volume_closedBall_fin_two]
  rcases le_or_gt r 0 with hr | hr
  · simp [ENNReal.ofReal_eq_zero.mpr hr]
  · rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private theorem inner_halfBall_diff_volume_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x y : E} {r : ℝ} (hr : 0 < r) (hdist : r < dist x y) :
    volume (Metric.closedBall y r) ≤ 2 * volume (Metric.closedBall y r \ Metric.closedBall x r) := by
  let v : E := y - x
  have hv_norm : r < ‖v‖ := by simpa [v, dist_eq_norm, norm_sub_rev] using hdist
  have hv_ne : v ≠ 0 := fun hv0 => by rw [hv0, norm_zero] at hv_norm; linarith
  let Hpos : Set E := {z | 0 < inner ℝ (z - y) v}
  let Hneg : Set E := {z | inner ℝ (z - y) v < 0}; let Hzero : Set E := {z | inner ℝ (z - y) v = 0}
  have mHpos : MeasurableSet Hpos := measurableSet_lt measurable_const
    ((continuous_inner.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
  have hsub_diff : Metric.closedBall y r ∩ Hpos ⊆ Metric.closedBall y r \ Metric.closedBall x r := by
    rintro z ⟨hzB, hzH⟩; refine ⟨hzB, ?_⟩; simp only [Metric.mem_closedBall, not_le, dist_eq_norm]
    have hsq : ‖z - x‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ (z - y) v + ‖z - y‖ ^ 2 := by
      rw [show z - x = v + (z - y) from by simp only [v]; abel, norm_add_sq_real, real_inner_comm]
    have : r ^ 2 < ‖z - x‖ ^ 2 := by
      linarith [sq_lt_sq' (by linarith) hv_norm, sq_nonneg ‖z - y‖, show 0 < inner ℝ (z - y) v from hzH]
    nlinarith [norm_nonneg (z - x)]
  have hpres_refl : MeasurePreserving (fun z : E => (2 : ℝ) • y - z) volume volume := by
    convert (measurePreserving_add_left volume ((2 : ℝ) • y)).comp (Measure.measurePreserving_neg volume) using 1
    ext z; simp [sub_eq_add_neg]
  have hvol_eq : volume (Metric.closedBall y r ∩ Hneg) = volume (Metric.closedBall y r ∩ Hpos) := by
    have hpre_ball : (fun z : E => (2 : ℝ) • y - z) ⁻¹' Metric.closedBall y r = Metric.closedBall y r := by
      ext z; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      rw [show (2 : ℝ) • y - z - y = -(z - y) from by rw [two_smul]; abel, norm_neg]
    have hpre_pos : (fun z : E => (2 : ℝ) • y - z) ⁻¹' Hpos = Hneg := by
      ext z; simp only [Set.mem_preimage, Hpos, Hneg, Set.mem_ofPred_eq]
      rw [show (2 : ℝ) • y - z - y = -(z - y) from by rw [two_smul]; abel, inner_neg_left, neg_pos]
    calc volume (Metric.closedBall y r ∩ Hneg)
        = volume ((fun z : E => (2 : ℝ) • y - z) ⁻¹' (Metric.closedBall y r ∩ Hpos)) := by
          rw [Set.preimage_inter, hpre_ball, hpre_pos]
      _ = volume (Metric.closedBall y r ∩ Hpos) :=
          hpres_refl.measure_preimage (measurableSet_closedBall.inter mHpos).nullMeasurableSet
  have hzero_vol : volume Hzero = 0 := by
    let W : Submodule ℝ E := (Submodule.span ℝ {v})ᗮ
    have hW_ne : W ≠ ⊤ := fun htop => hv_ne <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      simpa [W, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] using
        (htop ▸ Submodule.mem_top : v ∈ W)
    have hsub_W : Hzero = (fun z => -y + z) ⁻¹' (W : Set E) := by
      ext z; simp only [Hzero, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, W,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [show -y + z = z - y from by abel, real_inner_comm]
    rw [hsub_W, (measurePreserving_add_left volume (-y)).measure_preimage
      W.closed_of_finiteDimensional.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_submodule volume W hW_ne
  calc volume (Metric.closedBall y r)
      ≤ volume ((Metric.closedBall y r ∩ Hpos) ∪ (Metric.closedBall y r ∩ Hneg) ∪ Hzero) := measure_mono fun z hz => by
        rcases lt_trichotomy (inner ℝ (z - y) v) 0 with h | h | h
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨hz, h⟩)
    _ ≤ volume ((Metric.closedBall y r ∩ Hpos) ∪ (Metric.closedBall y r ∩ Hneg)) + volume Hzero := measure_union_le _ _
    _ ≤ volume (Metric.closedBall y r ∩ Hpos) + volume (Metric.closedBall y r ∩ Hneg) + volume Hzero :=
        add_le_add (measure_union_le _ _) le_rfl
    _ = 2 * volume (Metric.closedBall y r ∩ Hpos) := by rw [hvol_eq, hzero_vol, add_zero, two_mul]
    _ ≤ 2 * volume (Metric.closedBall y r \ Metric.closedBall x r) := by gcongr

private theorem torusMeas2_two_balls_union_ge_halfDisk (x y : Torus2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 4)
    (hdist : r < dist x y) :
    ENNReal.ofReal ((3 / 2 : ℝ) * Real.pi * r ^ 2) ≤ torusMeas2 (Metric.closedBall x r ∪ Metric.closedBall y r) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  have hdist_u : r < dist (liftPlane2 (x - y)) (0 : Plane2) := by
    calc r < dist x y := hdist
      _ = ‖x - y‖ := dist_eq_norm x y
      _ = ‖liftPlane2 (x - y)‖ := by rw [← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2]
      _ = dist (liftPlane2 (x - y)) (0 : Plane2) := (dist_zero_right _).symm
  have hhalf := inner_halfBall_diff_volume_ge hr_pos hdist_u
  have hhalf' : ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * r ^ 2) ≤
      torusMeas2 (Metric.closedBall y r \ Metric.closedBall x r) := by
    rw [torusMeas2_closedBall_diff_eq x y hr]
    have hball_eq : volume (Metric.closedBall (0 : Plane2) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr0,
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hmul : ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * r ^ 2) * 2 = volume (Metric.closedBall (0 : Plane2) r) := by
      rw [hball_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hle : ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * r ^ 2) * 2 ≤
        volume (Metric.closedBall (0 : Plane2) r \ Metric.closedBall (liftPlane2 (x - y)) r) * 2 := by
      rw [← hmul, mul_comm 2 _] at hhalf; exact hhalf
    exact (ENNReal.mul_le_mul_iff_left (by norm_num) (by norm_num)).mp hle
  rw [show Metric.closedBall x r ∪ Metric.closedBall y r =
      Metric.closedBall x r ∪ (Metric.closedBall y r \ Metric.closedBall x r) by
        ext; simp only [Set.mem_union, Set.mem_sdiff]; tauto,
    measure_union disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall),
    torusMeas2_closedBall_eq x hr0 (by linarith)]
  calc ENNReal.ofReal ((3 / 2 : ℝ) * Real.pi * r ^ 2)
      = ENNReal.ofReal (Real.pi * r ^ 2) + ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * r ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ _ := add_le_add le_rfl hhalf'

private theorem torus2_box_collar_area_ge {k : ℕ} (hk : 1 ≤ k) (Q : Fin k → Torus2) {r : ℝ} (hr : 0 < r)
    (hr_small : r < 1 / 2000) (hclose : ∀ i : Fin k, dist (Q i) (Q ⟨0, by omega⟩) ≤ 300 * r)
    (hdiam : ∃ i j : Fin k, r / 400 < dist (Q i) (Q j)) :
    MeasurableSet (torusBox hk Q) ∧ (∀ i : Fin k, Q i ∈ torusBox hk Q) ∧
      ENNReal.ofReal ((1 + 1 / 2000 : ℝ) * Real.pi * r ^ 2) ≤
        torusMeas2 ((⋃ i : Fin k, Metric.closedBall (Q i) r) \ torusBox hk Q) :=
  torus2_box_collar_area_ge_of_rad hk Q hr (by norm_num) (by linarith) hclose hdiam



/-! ### Analytic & Measure-Theoretic Helpers for Random Geometric Graphs -/


private lemma complex_norm_sub_pow_div_factorial_tendsto_zero (x : ℝ) :
    Tendsto (fun n : ℕ => |x| ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * |x|); let C : ℝ := |x| ^ K / (K.factorial : ℝ)
  have hle : ∀ m : ℕ, |x| ^ (K + m) / ((K + m).factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp [C]
    | succ m ih =>
      have hpos : (0 : ℝ) < (K + m + 1 : ℕ) := by positivity
      have hstep : |x| / ((K + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]
        have hKm : (K : ℝ) ≤ (K + m + 1 : ℕ) := by norm_cast; omega
        nlinarith
      calc |x| ^ (K + (m + 1)) / ((K + (m + 1)).factorial : ℝ)
          = (|x| ^ (K + m) / ((K + m).factorial : ℝ)) * (|x| / ((K + m + 1 : ℕ) : ℝ)) := by
            rw [show K + (m + 1) = (K + m) + 1 by omega, pow_succ, Nat.factorial_succ]
            have hf : ((K + m).factorial : ℝ) ≠ 0 := by positivity
            have hs : ((K + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
        _ ≤ (C * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) := by gcongr
        _ = C * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hC : Tendsto (fun m : ℕ => C * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [Metric.tendsto_atTop] at hC ⊢; intro ε hε; obtain ⟨M, hM⟩ := hC ε hε; refine ⟨K + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; have hm := hM (M + m) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm ⊢; rw [add_assoc K M m]
  exact (hle (M + m)).trans_lt hm

private theorem exp_partial_sum_close {lam : ℝ} (_hlam : 0 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, |Real.exp (-lam) - ∑ j ∈ Finset.range (2 * M + 1), (-lam) ^ j / (j.factorial : ℝ)| < ε ∧
      |Real.exp (-lam) - ∑ j ∈ Finset.range (2 * M + 2), (-lam) ^ j / (j.factorial : ℝ)| < ε := by
  have ht := complex_norm_sub_pow_div_factorial_tendsto_zero (-lam)
  rw [Metric.tendsto_atTop] at ht; obtain ⟨N₀, hN₀⟩ := ht (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * |-lam|); let M : ℕ := max N₀ K
  have hbound : ∀ n : ℕ, 2 * M ≤ n →
      |Real.exp (-lam) - ∑ j ∈ Finset.range n, (-lam) ^ j / (j.factorial : ℝ)| < ε := fun n hn => by
    have hcx : ‖((-lam : ℝ) : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hKn : (K : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast (by omega : K ≤ n.succ)
      linarith
    have hb := Complex.exp_bound' (x := ((-lam : ℝ) : ℂ)) (n := n) hcx
    have hcast : Complex.exp ((-lam : ℝ) : ℂ) - ∑ j ∈ Finset.range n, ((-lam : ℝ) : ℂ) ^ j / (j.factorial : ℂ) =
        ((Real.exp (-lam) - ∑ j ∈ Finset.range n, (-lam) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]; push_cast; rfl
    rw [Complex.norm_real, Real.norm_eq_abs, hcast, Complex.norm_real, Real.norm_eq_abs] at hb
    have hlt := hN₀ n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hb.trans_lt (by linarith)
  exact ⟨M, hbound (2 * M + 1) (by omega), hbound (2 * M + 2) (by omega)⟩

private theorem bonferroni_even_odd (k M : ℕ) :
    (∑ j ∈ Finset.range (2 * M + 2), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤ (if k = 0 then (1 : ℝ) else 0) ∧
      (if k = 0 then (1 : ℝ) else 0) ≤ ∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero =>
    simp only [↓reduceIte]
    have hsum : ∀ K : ℕ, 1 ≤ K → ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := fun K hK => by
      obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK; rw [Finset.sum_range_succ']; simp [Nat.choose_zero_succ]
    rw [hsum (2 * M + 2) (by omega), hsum (2 * M + 1) (by omega)]; exact ⟨le_rfl, le_rfl⟩
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hint := fun r => Int.alternating_sum_range_choose_eq_choose (m := r) (n := m)
    have hcast : ∀ K : ℕ, (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ)) =
        ((∑ j ∈ Finset.range K, ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) : ℤ) : ℝ) := fun K => by push_cast; rfl
    constructor
    · rw [hcast (2 * M + 2), show Finset.range (2 * M + 2) = Finset.range ((2 * M + 1) + 1) by ring_nf,
        hint (2 * M + 1), show (-1 : ℤ) ^ (2 * M + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
      push_cast; linarith [show (0 : ℝ) ≤ (m.choose (2 * M + 1) : ℝ) by positivity]
    · rw [hcast (2 * M + 1), hint (2 * M), show (-1 : ℤ) ^ (2 * M) = 1 by rw [pow_mul]; norm_num]; push_cast; positivity

private lemma rggMeasure_proj_eq {n m : ℕ} (ι : Fin m ↪ Fin n)
    {P : (Fin m → Torus2) → Prop} (hP : MeasurableSet {Y : Fin m → Torus2 | P Y}) :
    (rggMeasure n) {X : Fin n → Torus2 | P (fun k => X (ι k))} =
      (Measure.pi fun _ : Fin m => torusMeas2) {Y : Fin m → Torus2 | P Y} := by
  have hm_pre : MeasurableSet {X : Fin n → Torus2 | P (fun k => X (ι k))} :=
    hP.preimage (measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (ι k) : Measurable fun X : Fin n → Torus2 => X (ι k)))
  rw [← setLIntegral_one _, ← lintegral_indicator hm_pre (fun _ => 1),
    ← setLIntegral_one _, ← lintegral_indicator hP (fun _ => 1)]
  exact lintegral_rgg_proj_eq ι (measurable_const.indicator hP)


private lemma measurable_torusMeas2_iUnion_ball (j : ℕ) (r : ℝ) :
    Measurable (fun Y : Fin j → Torus2 => torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) r)) := by
  have hm_set : MeasurableSet {p : (Fin j → Torus2) × Torus2 | p.2 ∈ ⋃ a : Fin j, Metric.closedBall (p.1 a) r} := by
    rw [show {p : (Fin j → Torus2) × Torus2 | p.2 ∈ ⋃ a : Fin j, Metric.closedBall (p.1 a) r} =
        ⋃ a : Fin j, {p : (Fin j → Torus2) × Torus2 | dist p.2 (p.1 a) ≤ r} by ext p; simp [Metric.mem_closedBall]]
    exact MeasurableSet.iUnion fun a =>
      measurableSet_le (measurable_snd.dist ((measurable_pi_apply a).comp measurable_fst)) measurable_const
  rw [show (fun Y : Fin j → Torus2 => torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) r)) =
      fun Y => ∫⁻ y : Torus2, Set.indicator
        {p : (Fin j → Torus2) × Torus2 | p.2 ∈ ⋃ a : Fin j, Metric.closedBall (p.1 a) r}
        (fun _ => 1) (Y, y) ∂torusMeas2 by
    ext Y; rw [← setLIntegral_one (⋃ a : Fin j, Metric.closedBall (Y a) r),
      ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_closedBall)]; congr 1]
  exact Measurable.lintegral_prod_right (measurable_const.indicator hm_set)

private lemma lInfLift_step_le {K : ℕ} (hK : 4000 < K) (e₀ : Fin K × Fin K) {p q : Fin K × Fin K}
    (hp : lInfLift K e₀ p ≤ 940) (hpq : rookAdj (by omega : 0 < K) p q) :
    lInfLift K e₀ q ≤ lInfLift K e₀ p + 1 :=
  lInfLift_step_le_gen (by omega) e₀ (by omega) hpq

private lemma lInfLift_ring_connected {K : ℕ} (hK : 4000 < K) (e₀ : Fin K × Fin K) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 900) :
    let R := Finset.univ.filter (fun q : Fin K × Fin K => lInfLift K e₀ q = s)
    ∀ u ∈ R, ∀ v ∈ R, GridReach (rookAdj (by omega : 0 < K)) R u v :=
  lInfLift_ring_connected_gen e₀ hs1 (by omega)

end SharedM1Helpers


/-! ## Section 1: Deterministic Metric Threshold Graphs, `M_n`, `C_n`, & MST Longest Edge `M'_n` -/

section DeterministicMST

/-- Symmetric weight of an edge `e = s(u, v)` induced by `Ψ : V → X`. -/
def edgeWeight {V X : Type*} [PseudoMetricSpace X] (Ψ : V → X) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => dist (Ψ u) (Ψ v), fun _ _ => dist_comm _ _⟩ e

/-- Evaluation of `edgeWeight` on a pair `s(u, v)`. -/
@[simp]
theorem edgeWeight_mk {V X : Type*} [PseudoMetricSpace X] (Ψ : V → X) (u v : V) :
    edgeWeight Ψ s(u, v) = dist (Ψ u) (Ψ v) :=
  rfl

open Classical in
/-- Total edge weight of a finite graph `T` under `Ψ : V → X`. -/
noncomputable def weightSum {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (T : SimpleGraph V) : ℝ :=
  ∑ e ∈ T.edgeFinset, edgeWeight Ψ e

open Classical in
/-- Longest edge weight `M'_n` of a graph `T` (`0` when `T` is edgeless). -/
noncomputable def maxEdgeWeight {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (T : SimpleGraph V) : ℝ :=
  if h : T.edgeFinset.Nonempty then T.edgeFinset.sup' h (edgeWeight Ψ) else 0

/-- `T` is a Minimum Spanning Tree (`MST`) for `Ψ` if it is a tree minimizing `weightSum Ψ T`. -/
def IsMST {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ T' : SimpleGraph V, T'.IsTree → weightSum Ψ T ≤ weightSum Ψ T'

/-- Every edge of `T` has weight at most `maxEdgeWeight Ψ T`. -/
theorem edgeWeight_le_maxEdgeWeight {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    {Ψ : V → X} {T : SimpleGraph V} {u v : V} (hadj : T.Adj u v) :
    dist (Ψ u) (Ψ v) ≤ maxEdgeWeight Ψ T := by
  classical
  have hmem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  have hne : T.edgeFinset.Nonempty := ⟨s(u, v), hmem⟩
  unfold maxEdgeWeight
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (edgeWeight Ψ) hmem

/-- Any tree `T` is a subgraph of `threshGraph Ψ (maxEdgeWeight Ψ T)`. -/
theorem le_threshGraph_maxEdgeWeight {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    {Ψ : V → X} {T : SimpleGraph V} :
    T ≤ threshGraph Ψ (maxEdgeWeight Ψ T) := by
  intro u v hadj
  exact ⟨hadj.ne, edgeWeight_le_maxEdgeWeight hadj⟩

/-- Whenever `2 ≤ |V|`, the complete graph admits a spanning tree, hence an `MST` exists. -/
theorem exists_mst {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (hV : 2 ≤ Fintype.card V) : ∃ T : SimpleGraph V, IsMST Ψ T := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T₀, _, hT₀⟩ := (SimpleGraph.connected_top : (⊤ : SimpleGraph V).Connected).exists_isTree_le
  let trees : Finset (SimpleGraph V) := Finset.univ.filter SimpleGraph.IsTree
  obtain ⟨T, hTm, hTmin⟩ := Finset.exists_min_image trees (weightSum Ψ)
    ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  exact ⟨T, (Finset.mem_filter.mp hTm).2, fun T' hT' => hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩

open Classical in
/-- Distinct-pair distances realized by `Ψ : V → X`. -/
noncomputable def pairDists {V X : Type*} [Fintype V] [PseudoMetricSpace X] (Ψ : V → X) : Finset ℝ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 ≠ p.2)).image (fun p => dist (Ψ p.1) (Ψ p.2))

open Classical in
/-- Connectivity threshold `C_n(Ψ)` when `2 ≤ |V|` (`0` for `|V| < 2`). -/
noncomputable def connThreshold {V X : Type*} [Fintype V] [PseudoMetricSpace X] (Ψ : V → X) : ℝ :=
  let connSet := (pairDists Ψ).filter (fun r => (threshGraph Ψ r).Connected)
  if h : connSet.Nonempty then connSet.inf' h id else 0

open Classical in
/-- Minimum-isolated-vertex threshold `M_n(Ψ) = max_u min_{v ≠ u} dist(Ψ u, Ψ v)` when `2 ≤ |V|`. -/
noncomputable def minDegOneThreshold {V X : Type*} [Fintype V] [PseudoMetricSpace X] (Ψ : V → X) : ℝ :=
  if hV : 2 ≤ Fintype.card V then
    have hneV : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    Finset.univ.sup' hneV fun u =>
      have hneU : (Finset.univ.erase u).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega)
      (Finset.univ.erase u).inf' hneU (fun v => dist (Ψ u) (Ψ v))
  else 0

private lemma pairDists_nonempty {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (hV : 2 ≤ Fintype.card V) : (pairDists Ψ).Nonempty := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨dist (Ψ u) (Ψ v), Finset.mem_image.mpr
    ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩, rfl⟩⟩

private lemma connSet_nonempty {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (hV : 2 ≤ Fintype.card V) :
    ((pairDists Ψ).filter (fun r => (threshGraph Ψ r).Connected)).Nonempty := by
  classical
  obtain ⟨rmax, hrmax_mem, hrmax_eq⟩ := Finset.exists_mem_eq_sup' (pairDists_nonempty Ψ hV) id
  have htop : (⊤ : SimpleGraph V) ≤ threshGraph Ψ rmax := fun u v huv => by
    rw [show rmax = (pairDists Ψ).sup' (pairDists_nonempty Ψ hV) id from hrmax_eq.symm]
    have hmem : dist (Ψ u) (Ψ v) ∈ pairDists Ψ := Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩, rfl⟩
    exact ⟨huv, Finset.le_sup' id hmem⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨rmax, Finset.mem_filter.mpr ⟨hrmax_mem, SimpleGraph.connected_top.mono htop⟩⟩

/-- Exact characterization: `threshGraph Ψ r` is connected iff `connThreshold Ψ ≤ r`. -/
theorem threshGraph_connected_iff_ge_connThreshold {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (hV : 2 ≤ Fintype.card V) (r : ℝ) :
    (threshGraph Ψ r).Connected ↔ connThreshold Ψ ≤ r := by
  classical
  have hne := connSet_nonempty Ψ hV
  constructor
  · intro hconn
    have hedge : (threshGraph Ψ r).edgeFinset.Nonempty := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨w⟩ := hconn u v
      exact ⟨s(u, w.snd), SimpleGraph.mem_edgeFinset.mpr (w.adj_snd (Walk.not_nil_of_ne huv))⟩
    let r' := (threshGraph Ψ r).edgeFinset.sup' hedge (edgeWeight Ψ)
    obtain ⟨e, he_mem, he_eq⟩ := Finset.exists_mem_eq_sup' hedge (edgeWeight Ψ)
    have he_adj : (threshGraph Ψ r).Adj e.out.1 e.out.2 := by
      have := SimpleGraph.mem_edgeFinset.mp he_mem; rwa [← Quot.out_eq e] at this
    have hlift : edgeWeight Ψ e = dist (Ψ e.out.1) (Ψ e.out.2) := by
      conv_lhs => rw [← Quot.out_eq e]
      rfl
    have hr'_mem : r' ∈ pairDists Ψ := Finset.mem_image.mpr
      ⟨(e.out.1, e.out.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_adj.ne⟩, by
        change dist (Ψ e.out.1) (Ψ e.out.2) = r'; linarith⟩
    have hle_r' : threshGraph Ψ r ≤ threshGraph Ψ r' := fun u v huv => by
      have hmem : s(u, v) ∈ (threshGraph Ψ r).edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      exact ⟨huv.1, by simpa [edgeWeight] using Finset.le_sup' (edgeWeight Ψ) hmem⟩
    have hconn' : (threshGraph Ψ r').Connected := hconn.mono hle_r'
    have hmin_le : connThreshold Ψ ≤ r' := by
      unfold connThreshold; simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨hr'_mem, hconn'⟩)
    have h2 : dist (Ψ e.out.1) (Ψ e.out.2) ≤ r := he_adj.2
    linarith [hmin_le, he_eq, hlift]
  · intro hle
    obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_inf' hne id
    have hEq : connThreshold Ψ = s := by unfold connThreshold; simp only [hne, ↓reduceDIte]; exact hs_eq
    exact (hEq ▸ (Finset.mem_filter.mp hs_mem).2).mono (threshGraph_mono Ψ hle)

/-- `threshGraph Ψ (connThreshold Ψ)` is always connected when `2 ≤ |V|`. -/
theorem threshGraph_connThreshold_connected {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (Ψ : V → X) (hV : 2 ≤ Fintype.card V) :
    (threshGraph Ψ (connThreshold Ψ)).Connected :=
  (threshGraph_connected_iff_ge_connThreshold Ψ hV (connThreshold Ψ)).mpr le_rfl

/-- Exact characterization: every vertex has degree `≥ 1` in `threshGraph Ψ r` iff
`minDegOneThreshold Ψ ≤ r`. -/
theorem threshGraph_minDeg_pos_iff_ge_minDegOneThreshold {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) (hV : 2 ≤ Fintype.card V) (r : ℝ) :
    (∀ u : V, ∃ v : V, (threshGraph Ψ r).Adj u v) ↔ minDegOneThreshold Ψ ≤ r := by
  classical
  unfold minDegOneThreshold; simp only [hV, ↓reduceDIte]
  have hneV : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  simp only [Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h u; obtain ⟨v, huv⟩ := h u
    exact (Finset.inf'_le (fun w => dist (Ψ u) (Ψ w)) (Finset.mem_erase.mpr ⟨huv.1.symm, Finset.mem_univ v⟩)).trans
      huv.2
  · intro h u
    have hneU : (Finset.univ.erase u).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega)
    obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hneU (fun w => dist (Ψ u) (Ψ w))
    exact ⟨v, (Finset.mem_erase.mp hv_mem).1.symm, hv_eq.symm.trans_le (h u)⟩

/-- Every connected graph on `≥ 2` vertices has minimum degree `≥ 1`, hence
`minDegOneThreshold Ψ ≤ connThreshold Ψ`. -/
theorem minDegOneThreshold_le_connThreshold {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) (hV : 2 ≤ Fintype.card V) :
    minDegOneThreshold Ψ ≤ connThreshold Ψ := by
  rw [← threshGraph_minDeg_pos_iff_ge_minDegOneThreshold Ψ hV]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro u; obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := threshGraph_connThreshold_connected Ψ hV u v
  exact ⟨w.snd, w.adj_snd (Walk.not_nil_of_ne huv.symm)⟩

private lemma tree_delete_edge_split {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) :
    let T' := T.deleteEdges {s(u, v)}
    ¬ T'.Reachable u v ∧ ∀ x : V, T'.Reachable u x ∨ T'.Reachable v x := by
  intro T'
  refine ⟨(SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hadj, fun x => ?_⟩
  obtain ⟨p⟩ := hT.connected u x
  suffices ∀ {a : V} (q : T.Walk a x),
      (T'.Reachable u a ∨ T'.Reachable v a) → (T'.Reachable u x ∨ T'.Reachable v x) from
    this p (Or.inl Reachable.rfl)
  clear p; intro a q
  induction q with
  | nil => exact id
  | @cons a₁ b₁ c₁ hab _ ih =>
    intro ha; apply ih
    by_cases he : s(a₁, b₁) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2 ▸ Or.inr Reachable.rfl
      · exact h2 ▸ Or.inl Reachable.rfl
    · have hadj' : T'.Adj a₁ b₁ := SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using he⟩
      exact ha.elim (fun h => Or.inl (h.trans hadj'.reachable)) (fun h => Or.inr (h.trans hadj'.reachable))

/-- **Penrose '97 Deterministic Bottleneck-MST Equivalence (`M'_n = C_n`):**
for every finite metric embedding `Ψ : V → X` with `|V| ≥ 2` and every Minimum Spanning Tree
`T` of `(V, dist ∘ Ψ)`, the longest edge `maxEdgeWeight Ψ T` of `T` equals the connectivity
threshold `connThreshold Ψ`. -/
theorem penrose97_mst_longest_edge_eq_conn_threshold {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] {Ψ : V → X} (hV : 2 ≤ Fintype.card V)
    {T : SimpleGraph V} (hT : IsMST Ψ T) :
    maxEdgeWeight Ψ T = connThreshold Ψ := by
  classical
  have htree : T.IsTree := hT.1
  have hconn_le : connThreshold Ψ ≤ maxEdgeWeight Ψ T := by
    rw [← threshGraph_connected_iff_ge_connThreshold Ψ hV]; exact htree.connected.mono le_threshGraph_maxEdgeWeight
  have hmax_le : maxEdgeWeight Ψ T ≤ connThreshold Ψ := by
    by_cases hedge : T.edgeFinset.Nonempty
    · unfold maxEdgeWeight; simp only [hedge, ↓reduceDIte, Finset.sup'_le_iff]
      rintro ⟨u, v⟩ he
      have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have ⟨hnot_uv, hcover⟩ := tree_delete_edge_split htree hadj
      let T' := T.deleteEdges {s(u, v)}
      obtain ⟨w⟩ := threshGraph_connThreshold_connected Ψ hV u v
      obtain ⟨a, b, hab_r, ha, hb⟩ := walk_crosses_partition (T'.Reachable u) Reachable.rfl hnot_uv w
      have hvb : T'.Reachable v b := (hcover b).resolve_left hb
      by_cases hne_ab : s(a, b) = s(u, v)
      · change edgeWeight Ψ s(u, v) ≤ connThreshold Ψ; rw [← hne_ab]; exact hab_r.2
      · have hnot_T_ab : ¬ T.Adj a b := fun hTab =>
          hb (ha.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hTab, by simpa using hne_ab⟩).reachable)
        let Eab : SimpleGraph V := SimpleGraph.fromEdgeSet {s(a, b)}
        let T'' : SimpleGraph V := T' ⊔ Eab
        have hEab_adj : ∀ x y, Eab.Adj x y ↔ x ≠ y ∧ s(x, y) = s(a, b) := fun x y => by
          simp only [Eab, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; tauto
        have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        have hT''_conn : T''.Connected := Connected.mk fun x y => by
          have rab : T''.Reachable a b := Adj.reachable (Or.inr ((hEab_adj a b).mpr ⟨hab_r.ne, rfl⟩))
          have rT' : ∀ x y, T'.Reachable x y → T''.Reachable x y := fun _ _ h => h.mono le_sup_left
          rcases hcover x with hux | hvx <;> rcases hcover y with huy | hvy
          · exact rT' x y (hux.symm.trans huy)
          · exact (rT' x a (hux.symm.trans ha)).trans (rab.trans (rT' b y (hvb.symm.trans hvy)))
          · exact (rT' x b (hvx.symm.trans hvb)).trans (rab.symm.trans (rT' a y (ha.symm.trans huy)))
          · exact rT' x y (hvx.symm.trans hvy)
        have h_s_uv : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        have h_s_ab : s(a, b) ∉ T'.edgeFinset := fun h =>
          hnot_T_ab (by simp only [T', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff] at h; exact h.1)
        have hT'_edge : T'.edgeFinset = T.edgeFinset.erase s(u, v) := by
          ext e'; simp [T', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase, and_comm]
        have hEab_edge : Eab.edgeFinset = {s(a, b)} := by
          ext e'; simp only [Eab, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
            Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_singleton]
          exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, by subst h1; simp [hab_r.ne]⟩⟩
        have hT''_edge : T''.edgeFinset = insert s(a, b) (T.edgeFinset.erase s(u, v)) := by
          ext e'; simp [T'', SimpleGraph.edgeFinset_sup, hT'_edge, hEab_edge]
        have hT''_tree : T''.IsTree := by
          rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hT''_conn, ?_⟩
          have hcard_eq : Nat.card T''.edgeSet = Nat.card T.edgeSet := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
              ← SimpleGraph.edgeFinset_card, hT''_edge,
              Finset.card_insert_of_notMem (by simpa [← hT'_edge] using h_s_ab), Finset.card_erase_of_mem h_s_uv]
            exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨s(u, v), h_s_uv⟩)
          rw [hcard_eq]; exact (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
        have hw_le : weightSum Ψ T ≤ weightSum Ψ T'' := hT.2 T'' hT''_tree
        have h_eq1 : (∑ e' ∈ T''.edgeFinset, edgeWeight Ψ e') =
            edgeWeight Ψ s(a, b) + ∑ e' ∈ T'.edgeFinset, edgeWeight Ψ e' := by
          rw [hT''_edge, ← hT'_edge, Finset.sum_insert h_s_ab]
        have h_eq2 : (∑ e' ∈ T.edgeFinset, edgeWeight Ψ e') =
            edgeWeight Ψ s(u, v) + ∑ e' ∈ T'.edgeFinset, edgeWeight Ψ e' := by
          rw [hT'_edge, Finset.add_sum_erase T.edgeFinset (edgeWeight Ψ) h_s_uv]
        have hwT : weightSum Ψ T = ∑ e' ∈ T.edgeFinset, edgeWeight Ψ e' := by unfold weightSum; congr 1
        have hwT'' : weightSum Ψ T'' = ∑ e' ∈ T''.edgeFinset, edgeWeight Ψ e' := by
          unfold weightSum; congr 1; ext x; simp
        exact (show dist (Ψ u) (Ψ v) ≤ dist (Ψ a) (Ψ b) by
          change edgeWeight Ψ s(u, v) ≤ edgeWeight Ψ s(a, b); linarith).trans hab_r.2
    · exfalso; have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨w⟩ := htree.connected u v
      exact hedge ⟨s(u, w.snd), SimpleGraph.mem_edgeFinset.mpr (w.adj_snd (Walk.not_nil_of_ne huv))⟩
  exact le_antisymm hmax_le hconn_le

/-- Whenever `minDegOneThreshold Ψ ≤ r` and `r < connThreshold Ψ`, `threshGraph Ψ r` has
minimum degree `≥ 1` yet is disconnected, so it admits a proper connected component `S` with
`2 ≤ S.card ≤ Fintype.card V / 2` and `∀ a ∈ S, ∀ b ∉ S, r < dist (Ψ a) (Ψ b)`. -/
theorem penrose97_mst_ne_minDegOne_imp_component_ge_two {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] {Ψ : V → X} (hV : 2 ≤ Fintype.card V)
    {r : ℝ} (hmin : minDegOneThreshold Ψ ≤ r) (hnot : r < connThreshold Ψ) :
    ∃ S : Finset V, 2 ≤ S.card ∧ S.card ≤ Fintype.card V / 2 ∧
      ((threshGraph Ψ r).induce (S : Set V)).Connected ∧
      (∀ a ∈ S, ∀ b ∉ S, r < dist (Ψ a) (Ψ b)) := by
  classical
  let G := threshGraph Ψ r
  have hdeg : ∀ u : V, ∃ v : V, G.Adj u v := (threshGraph_minDeg_pos_iff_ge_minDegOneThreshold Ψ hV r).mpr hmin
  have hnconn : ¬ G.Connected := by rw [threshGraph_connected_iff_ge_connThreshold Ψ hV]; exact not_le.mpr hnot
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀, v₀, hnreach⟩ := by simpa [SimpleGraph.Preconnected] using (fun hp => hnconn ⟨hp⟩)
  let comp : V → Finset V := fun x => Finset.univ.filter (G.Reachable x)
  have mk_ok : ∀ x : V, 2 ≤ (comp x).card ∧ ((G.induce (comp x : Set V)).Connected) ∧
      (∀ a ∈ comp x, ∀ b ∉ comp x, r < dist (Ψ a) (Ψ b)) := fun x => by
    have hx : x ∈ comp x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩
    obtain ⟨w, hxw⟩ := hdeg x
    have hge2 : 2 ≤ (comp x).card :=
      Finset.one_lt_card.mpr ⟨x, hx, w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw.reachable⟩, hxw.ne⟩
    have : Nonempty (comp x : Set V) := ⟨⟨x, hx⟩⟩
    have hconn : (G.induce (comp x : Set V)).Connected := Connected.mk fun a b => by
      have ha : G.Reachable x a.1 := (Finset.mem_filter.mp a.2).2
      have hb : G.Reachable x b.1 := (Finset.mem_filter.mp b.2).2
      obtain ⟨p⟩ := ha.symm.trans hb
      exact ⟨p.induce (comp x : Set V) fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans (p.takeUntil z hz).reachable⟩⟩
    refine ⟨hge2, hconn, fun a ha b hb => ?_⟩
    by_contra hle; push Not at hle
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2.trans (Adj.reachable ⟨fun h => hb (h ▸ ha), hle⟩)⟩)
  by_cases hle1 : (comp u₀).card ≤ Fintype.card V / 2
  · exact ⟨comp u₀, (mk_ok u₀).1, hle1, (mk_ok u₀).2⟩
  · have hdisj : Disjoint (comp u₀) (comp v₀) := Finset.disjoint_left.mpr fun z hzu hzv =>
      hnreach ((Finset.mem_filter.mp hzu).2.trans (Finset.mem_filter.mp hzv).2.symm)
    have hsum := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
    exact ⟨comp v₀, (mk_ok v₀).1, by omega, (mk_ok v₀).2⟩

end DeterministicMST

/-! ## Section 2: Penrose '97 Gumbel Limit & Small-Component Elimination -/

section Penrose97GumbelAndMST

/-- Finset of isolated vertices in `threshGraph X r`. -/
noncomputable def isoFinset {n : ℕ} (X : Fin n → Torus2) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ j : Fin n, j ≠ i → r < dist (X i) (X j))

/-- Number `I_n` of isolated vertices in `threshGraph X r`. -/
noncomputable def isoCount {n : ℕ} (X : Fin n → Torus2) (r : ℝ) : ℕ := (isoFinset X r).card

/-- `isoCount X r = 0` iff `minDegOneThreshold X ≤ r` (for `n ≥ 2`). -/
theorem isoCount_eq_zero_iff_minDegOneThreshold_le {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Torus2) (r : ℝ) :
    isoCount X r = 0 ↔ minDegOneThreshold X ≤ r := by
  rw [← threshGraph_minDeg_pos_iff_ge_minDegOneThreshold X (by simpa using hn) r,
    isoCount, isoFinset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h u; have hu := h (Finset.mem_univ u); push Not at hu; obtain ⟨v, hne, hle⟩ := hu; exact ⟨v, hne.symm, hle⟩
  · intro h u _; obtain ⟨v, huv⟩ := h u; push Not; exact ⟨v, huv.1.symm, huv.2⟩

private lemma measurableSet_subset_isoFinset {n : ℕ} (S : Finset (Fin n)) (r : ℝ) :
    MeasurableSet {X : Fin n → Torus2 | S ⊆ isoFinset X r} := by
  have heq : {X : Fin n → Torus2 | S ⊆ isoFinset X r} =
      ⋂ i ∈ S, ⋂ j ∈ Finset.univ.erase i, {X : Fin n → Torus2 | r < dist (X i) (X j)} := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff, isoFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_imp]
    exact ⟨fun h i hi j hne _ => h hi j hne, fun h i hi j hne => h i hi j hne True.intro⟩
  exact heq ▸ MeasurableSet.biInter S.countable_toSet fun i _ =>
    MeasurableSet.biInter (Finset.univ.erase i).countable_toSet fun j _ =>
      measurableSet_lt measurable_const (measurable_rgg_dist i j)

private lemma measurableSet_isoCount_eq_zero {n : ℕ} (r : ℝ) :
    MeasurableSet {X : Fin n → Torus2 | isoCount X r = 0} := by
  have heq : {X : Fin n → Torus2 | isoCount X r = 0} =
      ⋂ i : Fin n, ⋃ j ∈ Finset.univ.erase i, {X : Fin n → Torus2 | dist (X i) (X j) ≤ r} := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_erase, ne_eq,
      exists_prop, Finset.mem_univ, and_true, isoCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, isoFinset]
    exact ⟨fun h i => by by_contra hno; push Not at hno; exact h True.intro fun j hne => hno j hne,
      fun h i _ hi => by obtain ⟨j, hne, hle⟩ := h i; exact (hi j hne).not_ge hle⟩
  exact heq ▸ MeasurableSet.iInter fun i => MeasurableSet.biUnion (Finset.univ.erase i).countable_toSet
    fun j _ => measurableSet_le (measurable_rgg_dist i j) measurable_const

private lemma rgg_bonferroni_isoCount_zero {n M : ℕ} (r : ℝ) :
    (∑ j ∈ Finset.range (2 * M + 2), (-1 : ℝ) ^ j *
        ∑ S ∈ Finset.univ.powersetCard j, ((rggMeasure n) {X | S ⊆ isoFinset X r}).toReal) ≤
      ((rggMeasure n) {X | isoCount X r = 0}).toReal ∧
    ((rggMeasure n) {X | isoCount X r = 0}).toReal ≤
      ∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j *
        ∑ S ∈ Finset.univ.powersetCard j, ((rggMeasure n) {X | S ⊆ isoFinset X r}).toReal := by
  have := rggMeasure_isProbabilityMeasure n; let μ := rggMeasure n
  let ind0 : (Fin n → Torus2) → ℝ := Set.indicator {X | isoCount X r = 0} (fun _ => 1)
  let indS : Finset (Fin n) → (Fin n → Torus2) → ℝ := fun S => Set.indicator {X | S ⊆ isoFinset X r} (fun _ => 1)
  have hint0 : Integrable ind0 μ := Integrable.of_bound
    (measurable_const.indicator (measurableSet_isoCount_eq_zero r)).aestronglyMeasurable 1
    (Eventually.of_forall fun X => by by_cases h : X ∈ {X | isoCount X r = 0} <;> simp [ind0, h])
  have hintS : ∀ S, Integrable (indS S) μ := fun S => Integrable.of_bound
    (measurable_const.indicator (measurableSet_subset_isoFinset S r)).aestronglyMeasurable 1
    (Eventually.of_forall fun X => by by_cases h : X ∈ {X | S ⊆ isoFinset X r} <;> simp [indS, h])
  have hind0_eq : ∫ X, ind0 X ∂μ = (μ {X | isoCount X r = 0}).toReal := by
    rw [integral_indicator (measurableSet_isoCount_eq_zero r), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hindS_eq : ∀ S, ∫ X, indS S X ∂μ = (μ {X | S ⊆ isoFinset X r}).toReal := fun S => by
    rw [integral_indicator (measurableSet_subset_isoFinset S r), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  let fsum : ℕ → (Fin n → Torus2) → ℝ := fun K X =>
    ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * ∑ S ∈ Finset.univ.powersetCard j, indS S X
  have hint_fsum : ∀ K, Integrable (fsum K) μ := fun K =>
    integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun S _ => hintS S).const_mul _
  have hint_eq : ∀ K, ∫ X, fsum K X ∂μ = ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j *
      ∑ S ∈ Finset.univ.powersetCard j, (μ {X | S ⊆ isoFinset X r}).toReal := fun K => by
    simp only [fsum]; rw [integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun S _ => hintS S).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun S _ => hintS S]
    congr 1; exact Finset.sum_congr rfl fun S _ => hindS_eq S
  have hf_val : ∀ K X, fsum K X = ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * ((isoCount X r).choose j : ℝ) := fun K X =>
    Finset.sum_congr rfl fun j _ => congrArg _ <| by
      have hf : (Finset.univ.powersetCard j).filter (· ⊆ isoFinset X r) = (isoFinset X r).powersetCard j := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]; tauto
      simp_rw [fun S => (by by_cases h : S ⊆ isoFinset X r <;> simp [indS, h] :
        indS S X = if S ⊆ isoFinset X r then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hf, Finset.card_powersetCard]; rfl
  have hind0_val : ∀ X, ind0 X = if isoCount X r = 0 then (1 : ℝ) else 0 :=
    fun X => by by_cases h : isoCount X r = 0 <;> simp [ind0, h]
  rw [← hind0_eq, ← hint_eq (2 * M + 2), ← hint_eq (2 * M + 1)]
  exact ⟨integral_mono (hint_fsum _) hint0 fun X => by rw [hf_val, hind0_val]; exact (bonferroni_even_odd _ M).1,
    integral_mono hint0 (hint_fsum _) fun X => by rw [hf_val, hind0_val]; exact (bonferroni_even_odd _ M).2⟩

private lemma isoSubset_prob_eq {n j : ℕ} (S : Finset (Fin n)) (hS : S.card = j) (r : ℝ) :
    (rggMeasure n) {X : Fin n → Torus2 | S ⊆ isoFinset X r} =
      ∫⁻ Y : Fin j → Torus2, ({Y : Fin j → Torus2 | ∀ a b : Fin j, a ≠ b → r < dist (Y a) (Y b)}).indicator
          (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) r)) ^ (n - j)) Y
          ∂(Measure.pi fun _ : Fin j => torusMeas2) := by
  let e : Fin j ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let P : (Fin j → Torus2) → Prop := fun Y => ∀ a b : Fin j, a ≠ b → r < dist (Y a) (Y b)
  let U : (Fin j → Torus2) → Set Torus2 := fun Y => ⋃ a : Fin j, Metric.closedBall (Y a) r
  have hmP : MeasurableSet {Y : Fin j → Torus2 | P Y} := by
    rw [show {Y : Fin j → Torus2 | P Y} = ⋂ a : Fin j, ⋂ b ∈ Finset.univ.erase a, {Y | r < dist (Y a) (Y b)} by
      ext Y; simp [P, ne_comm]]
    exact MeasurableSet.iInter fun a => MeasurableSet.biInter (Finset.univ.erase a).countable_toSet fun b _ =>
      measurableSet_lt measurable_const (measurable_rgg_dist a b)
  have hmU : MeasurableSet {p : (Fin j → Torus2) × Torus2 | p.2 ∈ U p.1} := by
    rw [show {p : (Fin j → Torus2) × Torus2 | p.2 ∈ U p.1} = ⋃ a : Fin j, {p | dist p.2 (p.1 a) ≤ r} by
      ext p; simp [U, Metric.mem_closedBall]]
    exact MeasurableSet.iUnion fun a =>
      measurableSet_le (measurable_snd.dist ((measurable_pi_apply a).comp measurable_fst)) measurable_const
  have hset : {X : Fin n → Torus2 | S ⊆ isoFinset X r} =
      {X | P (fun a => X (e a).1) ∧ ∀ v ∉ S, X v ∉ U (fun a => X (e a).1)} := by
    ext X; simp only [Set.mem_ofPred_eq, Finset.subset_iff, isoFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, P, U, Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
    refine ⟨fun h => ⟨fun a b hab => ?_, fun v hv a => ?_⟩, fun ⟨hP, hU⟩ v hv u hu => ?_⟩
    · exact h (e a).2 (e b).1 fun hEq => hab (e.injective (Subtype.ext hEq.symm))
    · rw [dist_comm]; exact h (e a).2 v fun hEq => hv (hEq ▸ (e a).2)
    · by_cases huS : u ∈ S
      · simpa using hP (e.symm ⟨v, hv⟩) (e.symm ⟨u, huS⟩) fun hEq =>
          hu (by simpa using congrArg (fun t => (e t).1) hEq.symm)
      · rw [dist_comm]; simpa using hU u huS (e.symm ⟨v, hv⟩)
  rw [hset]; exact rgg_subset_with_avoid_prob_eq S e P hmP U hmU

private noncomputable def clusterCompRep {j : ℕ} (Y : Fin j → Torus2) (r : ℝ) (v : Fin j) : Fin j :=
  (Finset.univ.filter ((threshGraph Y (2 * r)).Reachable v)).min'
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩⟩

private lemma torusMeas2_closedBall_union_disjoint_ge {j : ℕ} (Y : Fin j → Torus2) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1 / 4) (hiso : ∀ a b : Fin j, a ≠ b → r < dist (Y a) (Y b))
    {a₀ b₀ : Fin j} (hne : a₀ ≠ b₀) (h2r : dist (Y a₀) (Y b₀) ≤ 2 * r) :
    let R := Finset.univ.filter (fun v => clusterCompRep Y r v = v)
    ENNReal.ofReal (((R.card : ℝ) + 1 / 2) * (Real.pi * r ^ 2)) ≤
      torusMeas2 (⋃ i : Fin j, Metric.closedBall (Y i) r) := by
  intro R
  let G := threshGraph Y (2 * r); let compRep := clusterCompRep Y r
  have hrep_idemp : ∀ u v : Fin j, G.Reachable u v → compRep u = compRep v := fun u v huv => by
    have hset : Finset.univ.filter (G.Reachable u) = Finset.univ.filter (G.Reachable v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun huw => huv.symm.trans huw, fun hvw => huv.trans hvw⟩
    exact le_antisymm
      (Finset.min'_le _ _ (hset.symm ▸ Finset.min'_mem (Finset.univ.filter (G.Reachable v)) _))
      (Finset.min'_le _ _ (hset ▸ Finset.min'_mem (Finset.univ.filter (G.Reachable u)) _))
  have hrep_reach : ∀ v : Fin j, G.Reachable v (compRep v) := fun v =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (G.Reachable v)) _)).2
  let u₀ := compRep a₀
  have hu₀_mem : u₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrep_idemp _ _ (hrep_reach a₀)).symm⟩
  have hrep_b₀ : compRep b₀ = u₀ := (hrep_idemp a₀ b₀ (Adj.reachable ⟨hne, h2r⟩)).symm
  let piece : Fin j → Set Torus2 := fun u =>
    if u = u₀ then Metric.closedBall (Y a₀) r ∪ Metric.closedBall (Y b₀) r else Metric.closedBall (Y u) r
  have hsub : (⋃ u ∈ R, piece u) ⊆ ⋃ i : Fin j, Metric.closedBall (Y i) r := fun z hz => by
    simp only [Set.mem_iUnion, exists_prop] at hz ⊢
    rcases hz with ⟨u, _, hzu⟩
    by_cases hu : u = u₀
    · simp only [piece, hu, ↓reduceIte, Set.mem_union] at hzu; exact hzu.elim (fun h => ⟨a₀, h⟩) (fun h => ⟨b₀, h⟩)
    · simp only [piece, hu, ↓reduceIte] at hzu; exact ⟨u, hzu⟩
  have hdisj : (R : Set (Fin j)).PairwiseDisjoint piece := fun u hu v hv huv => by
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv; rw [Function.onFun, Set.disjoint_left]; intro z hzu hzv
    have hbal : ∀ {x y : Fin j}, compRep x = u → compRep y = v →
        z ∈ Metric.closedBall (Y x) r → z ∈ Metric.closedBall (Y y) r → False := fun {x y} hx hy hzx hzy => by
      have hgt : 2 * r < dist (Y x) (Y y) := by
        by_contra hle; exact huv (hx.symm.trans ((hrep_idemp x y
          (Adj.reachable ⟨fun h => huv (hx.symm.trans (h ▸ hy)), not_lt.mp hle⟩)).trans hy))
      linarith [dist_triangle (Y x) z (Y y), show dist (Y x) z ≤ r by simpa [dist_comm] using hzx,
        show dist z (Y y) ≤ r from hzy]
    by_cases hu0 : u = u₀ <;> by_cases hv0 : v = u₀
    · exact huv (hu0.trans hv0.symm)
    · simp only [piece, hu0, ↓reduceIte, Set.mem_union, hv0] at hzu hzv
      exact hzu.elim (hbal hu0.symm hv.2 · hzv) (hbal (hrep_b₀.trans hu0.symm) hv.2 · hzv)
    · simp only [piece, hu0, ↓reduceIte, Set.mem_union, hv0] at hzu hzv
      exact hzv.elim (hbal hu.2 hv0.symm hzu) (hbal hu.2 (hrep_b₀.trans hv0.symm) hzu)
    · simp only [piece, hu0, ↓reduceIte, hv0] at hzu hzv; exact hbal hu.2 hv.2 hzu hzv
  have hm_piece : ∀ u ∈ R, MeasurableSet (piece u) := fun u _ => by
    dsimp [piece]; split_ifs <;>
      first | exact measurableSet_closedBall | exact measurableSet_closedBall.union measurableSet_closedBall
  calc ENNReal.ofReal (((R.card : ℝ) + 1 / 2) * (Real.pi * r ^ 2))
      = ENNReal.ofReal (∑ u ∈ R, if u = u₀ then (3 / 2 : ℝ) * Real.pi * r ^ 2 else Real.pi * r ^ 2) := by
          have hs : ∑ x ∈ R.erase u₀,
              (if x = u₀ then (3 / 2 : ℝ) * Real.pi * r ^ 2 else Real.pi * r ^ 2) =
              ∑ _ ∈ R.erase u₀, Real.pi * r ^ 2 := Finset.sum_congr rfl fun x hx => by
            have hne_x : x ≠ u₀ := (Finset.mem_erase.mp hx).1; simp only [hne_x, ↓reduceIte]
          congr 1; rw [← Finset.add_sum_erase R _ hu₀_mem]; simp only [↓reduceIte]
          rw [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu₀_mem,
            Nat.cast_sub (Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩), Nat.cast_one]
          ring
    _ = ∑ u ∈ R, ENNReal.ofReal (if u = u₀ then (3 / 2 : ℝ) * Real.pi * r ^ 2 else Real.pi * r ^ 2) :=
          ENNReal.ofReal_sum_of_nonneg fun u _ => by split_ifs <;> positivity
    _ ≤ ∑ u ∈ R, torusMeas2 (piece u) := Finset.sum_le_sum fun u _ => by
          dsimp [piece]; split_ifs
          · exact torusMeas2_two_balls_union_ge_halfDisk (Y a₀) (Y b₀) hr0 hr (hiso a₀ b₀ hne)
          · exact (torusMeas2_closedBall_eq (Y u) hr0 (by linarith)).ge
    _ = torusMeas2 (⋃ u ∈ R, piece u) := (measure_biUnion_finset hdisj hm_piece).symm
    _ ≤ torusMeas2 (⋃ i : Fin j, Metric.closedBall (Y i) r) := measure_mono hsub

private lemma walk_eq_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length = 0) : u = v := by cases w with | nil => rfl | cons _ _ => simp at hw

private lemma walk_split_head {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (hne : u ≠ v) :
    ∃ b : V, G.Adj u b ∧ ∃ w' : G.Walk b v, w'.length + 1 = w.length := by
  cases w with | nil => exact absurd rfl hne | cons hadj w' => exact ⟨_, hadj, w', rfl⟩

private lemma walk_length_cast {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : v = w) (p : G.Walk u v) : (h ▸ p).length = p.length := by subst h; rfl

private lemma cluster_forest_witness {j : ℕ} (Y : Fin j → Torus2) {r : ℝ}
    (h2r : ∃ a b : Fin j, a ≠ b ∧ dist (Y a) (Y b) ≤ 2 * r) :
    ∃ d p : Fin j → Fin j, (∀ v : Fin j, (d v : ℕ) = 0 ↔ clusterCompRep Y r v = v) ∧
      1 ≤ (Finset.univ.filter (fun v => (d v : ℕ) = 0)).card ∧
      (Finset.univ.filter (fun v => (d v : ℕ) = 0)).card < j ∧
      (∀ v : Fin j, (d v : ℕ) ≠ 0 → (d (p v) : ℕ) < (d v : ℕ) ∧ dist (Y v) (Y (p v)) ≤ 2 * r) := by
  classical
  obtain ⟨a₀, b₀, hne, hdist⟩ := h2r
  have hj2 : 2 ≤ j := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨a₀, b₀, hne⟩)
  let G := threshGraph Y (2 * r); let compRep := clusterCompRep Y r
  have hrep_reach : ∀ v : Fin j, G.Reachable v (compRep v) := fun v =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (G.Reachable v)) _)).2
  have hrep_idemp : ∀ u v : Fin j, G.Reachable u v → compRep u = compRep v := fun u v huv => by
    have hset : Finset.univ.filter (G.Reachable u) = Finset.univ.filter (G.Reachable v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => huv.symm.trans h, fun h => huv.trans h⟩
    exact le_antisymm (Finset.min'_le _ _ (hset.symm ▸ Finset.min'_mem (Finset.univ.filter (G.Reachable v)) _))
      (Finset.min'_le _ _ (hset ▸ Finset.min'_mem (Finset.univ.filter (G.Reachable u)) _))
  have hpath_ex : ∀ v : Fin j, ∃ L : ℕ, L < j ∧ ∃ w : G.Walk v (compRep v), w.length = L := fun v => by
    obtain ⟨w⟩ := hrep_reach v; let q := w.toPath
    have hcard := List.Nodup.length_le_card q.2.support_nodup; rw [SimpleGraph.Walk.length_support] at hcard
    exact ⟨q.1.length, by simpa using hcard, q.1, rfl⟩
  let dNat : Fin j → ℕ := fun v => Nat.find (hpath_ex v)
  let d : Fin j → Fin j := fun v => ⟨dNat v, (Nat.find_spec (hpath_ex v)).1⟩
  have hd_zero_iff : ∀ v : Fin j, dNat v = 0 ↔ v = compRep v := fun v =>
    ⟨fun h0 => by obtain ⟨_, w, hw⟩ := Nat.find_spec (hpath_ex v); exact walk_eq_of_length_zero w (h0 ▸ hw),
     fun heq => Nat.eq_zero_of_le_zero (Nat.find_min' (hpath_ex v)
       (by rw [← heq]; exact ⟨by omega, SimpleGraph.Walk.nil, rfl⟩))⟩
  have hwalk_ex : ∀ v : Fin j, v ≠ compRep v → ∃ u : Fin j, G.Adj v u ∧ dNat u + 1 = dNat v := fun v hne_rep => by
    obtain ⟨hvd, w, hw⟩ := Nat.find_spec (hpath_ex v); change w.length = dNat v at hw
    obtain ⟨b, hvb, w', hw'⟩ := walk_split_head w hne_rep; rw [hw] at hw'
    have hrep_eq : compRep b = compRep v := hrep_idemp b v hvb.symm.reachable
    have hle : dNat b ≤ w'.length := Nat.find_min' (hpath_ex b)
      ⟨by change dNat v < j at hvd; omega, hrep_eq ▸ w', walk_length_cast hrep_eq.symm w'⟩
    obtain ⟨_, wb, hwb_eq⟩ := Nat.find_spec (hpath_ex b); change wb.length = dNat b at hwb_eq
    have hge : dNat v ≤ dNat b + 1 := Nat.find_min' (hpath_ex v)
      ⟨by change dNat v < j at hvd; omega, SimpleGraph.Walk.cons hvb (hrep_eq.symm ▸ wb),
        by rw [SimpleGraph.Walk.length_cons, walk_length_cast hrep_eq wb, hwb_eq]⟩
    exact ⟨b, hvb, by omega⟩
  let p : Fin j → Fin j := fun v => if h : v = compRep v then v else Classical.choose (hwalk_ex v h)
  refine ⟨d, p, fun v => (hd_zero_iff v).trans eq_comm,
    Finset.card_pos.mpr ⟨compRep a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hd_zero_iff _).mpr (hrep_idemp _ a₀ (hrep_reach a₀).symm).symm⟩⟩, ?_, fun v hv => ?_⟩
  · have hcompl : ∃ x : Fin j, (d x : ℕ) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (((hd_zero_iff a₀).mp (hall a₀)).trans
        ((hrep_idemp a₀ b₀ (Adj.reachable ⟨hne, hdist⟩)).trans ((hd_zero_iff b₀).mp (hall b₀)).symm))
    obtain ⟨x, hx⟩ := hcompl
    simpa using Finset.card_lt_card
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨x, Finset.mem_univ x, by simp [hx]⟩)
  · have hne_rep : v ≠ compRep v := fun h => hv ((hd_zero_iff v).mpr h)
    have hspec := Classical.choose_spec (hwalk_ex v hne_rep)
    have hp_eq : p v = Classical.choose (hwalk_ex v hne_rep) := by
      dsimp only [p]; split_ifs with h; exact absurd h hne_rep; rfl
    rw [hp_eq]; exact ⟨by change dNat _ < dNat v; omega, hspec.1.2⟩

private lemma lmarginal_layer_inBall_le {j : ℕ} (s : Finset (Fin j)) (p : Fin j → Fin j)
    (hp : ∀ i ∈ s, p i ∉ s) (r2 : ℝ) (_hr2 : 0 ≤ r2) (g : (Fin j → Torus2) → ℝ≥0∞)
    (hg_indep : ∀ X Y : Fin j → Torus2, (∀ i ∉ s, X i = Y i) → g X = g Y) (hg_m : Measurable g) :
    ∫⋯∫⁻_s, (fun Y : Fin j → Torus2 =>
        (∏ i ∈ s, Set.indicator (Metric.closedBall (Y (p i)) r2) (fun _ => (1 : ℝ≥0∞)) (Y i)) *
          g Y) ∂(fun _ => torusMeas2) ≤
      fun Y => (ENNReal.ofReal (Real.pi * r2 ^ 2)) ^ s.card * g Y := by
  induction s using Finset.induction generalizing g with
  | empty => intro Y; simp
  | @insert a s' ha ih =>
    have hp' : ∀ i ∈ s', p i ∉ s' := fun i hi hm => hp i (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hm)
    have hpa : p a ∉ insert a s' := hp a (Finset.mem_insert_self a s')
    have hpa_ne : p a ≠ a := fun h => hpa (by rw [h]; exact Finset.mem_insert_self a s')
    have hg' : ∀ X Y : Fin j → Torus2, (∀ i ∉ s', X i = Y i) → g X = g Y :=
      fun X Y hXY => hg_indep X Y fun i hi => hXY i fun hm => hi (Finset.mem_insert_of_mem hm)
    have hm_ind : ∀ i : Fin j, Measurable (fun Y : Fin j → Torus2 =>
        Set.indicator (Metric.closedBall (Y (p i)) r2) (fun _ => (1 : ℝ≥0∞)) (Y i)) := fun i => by
      rw [show (fun Y : Fin j → Torus2 => Set.indicator (Metric.closedBall (Y (p i)) r2) (fun _ => (1 : ℝ≥0∞)) (Y i)) =
          Set.indicator {Y : Fin j → Torus2 | dist (Y i) (Y (p i)) ≤ r2} (fun _ => 1) by
        ext Y; by_cases h : dist (Y i) (Y (p i)) ≤ r2 <;> simp [Metric.mem_closedBall, h]]
      exact measurable_const.indicator (measurableSet_le (measurable_rgg_dist i (p i)) measurable_const)
    have hm_full : Measurable (fun Y : Fin j → Torus2 =>
        (∏ i ∈ insert a s', Set.indicator (Metric.closedBall (Y (p i)) r2) (fun _ => 1) (Y i)) * g Y) := by
      rw [show (fun Y : Fin j → Torus2 =>
          (∏ i ∈ insert a s', Set.indicator (Metric.closedBall (Y (p i)) r2) (fun _ => 1) (Y i)) * g Y) =
          fun Y => Set.indicator (Metric.closedBall (Y (p a)) r2) (fun _ => 1) (Y a) *
            ((∏ i ∈ s', Set.indicator (Metric.closedBall (Y (p i)) r2) (fun _ => 1) (Y i)) * g Y) by
        ext Y; rw [Finset.prod_insert ha, mul_assoc]]
      exact (hm_ind a).mul ((Finset.measurable_prod s' fun i _ => hm_ind i).mul hg_m)
    intro Y; rw [MeasureTheory.lmarginal_insert _ hm_full ha Y]
    have hstep : ∀ yₐ : Torus2,
        (∫⋯∫⁻_s', (fun Z : Fin j → Torus2 =>
            (∏ i ∈ insert a s', Set.indicator (Metric.closedBall (Z (p i)) r2) (fun _ => (1 : ℝ≥0∞)) (Z i)) *
            g Z) ∂(fun _ => torusMeas2)) (Function.update Y a yₐ) ≤
        Set.indicator (Metric.closedBall (Y (p a)) r2) (fun _ => 1) yₐ *
          ((ENNReal.ofReal (Real.pi * r2 ^ 2)) ^ s'.card * g Y) := fun yₐ => by
      let Y' := Function.update Y a yₐ
      let g' : (Fin j → Torus2) → ℝ≥0∞ :=
        fun Z => Set.indicator (Metric.closedBall (Z (p a)) r2) (fun _ => 1) (Z a) * g Z
      have hg'_indep : ∀ X₁ X₂ : Fin j → Torus2, (∀ i ∉ s', X₁ i = X₂ i) → g' X₁ = g' X₂ := fun X₁ X₂ hX => by
        simp only [g', hX a ha, hX (p a) (fun hm => hpa (Finset.mem_insert_of_mem hm)), hg' X₁ X₂ hX]
      rw [show (fun Z : Fin j → Torus2 =>
          (∏ i ∈ insert a s', Set.indicator (Metric.closedBall (Z (p i)) r2) (fun _ => (1 : ℝ≥0∞)) (Z i)) * g Z) =
          fun Z => (∏ i ∈ s', Set.indicator (Metric.closedBall (Z (p i)) r2) (fun _ => (1 : ℝ≥0∞)) (Z i)) * g' Z by
        ext Z; simp only [g', Finset.prod_insert ha]; ring]
      refine (ih hp' g' hg'_indep ((hm_ind a).mul hg_m) Y').trans_eq ?_
      have hgY' : g Y' = g Y := hg_indep Y' Y fun i hi => by
        have hia : i ≠ a := fun h => hi (by rw [h]; exact Finset.mem_insert_self a s')
        exact Function.update_of_ne hia yₐ Y
      simp only [g', Y', Function.update_self, Function.update_of_ne hpa_ne yₐ Y, hgY']; ring
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_closedBall),
      lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul,
      Finset.card_insert_of_notMem ha, pow_succ _ s'.card]
    calc torusMeas2 (Metric.closedBall (Y (p a)) r2) * ((ENNReal.ofReal (Real.pi * r2 ^ 2)) ^ s'.card * g Y)
        ≤ ENNReal.ofReal (Real.pi * r2 ^ 2) * ((ENNReal.ofReal (Real.pi * r2 ^ 2)) ^ s'.card * g Y) :=
          mul_le_mul_left (torusMeas2_closedBall_le (Y (p a)) r2) _
      _ = _ := by ring

private lemma lintegral_cluster_forest_le {j : ℕ} (d p : Fin j → Fin j)
    {r c : ℝ} (hr0 : 0 ≤ r) (hd_le : ∀ v : Fin j, (d v : ℕ) ≠ 0 → (d (p v) : ℕ) < (d v : ℕ)) :
    let R := Finset.univ.filter (fun v => (d v : ℕ) = 0)
    ∫⁻ Y : Fin j → Torus2,
      ({Y : Fin j → Torus2 | ∀ v : Fin j, (d v : ℕ) ≠ 0 → dist (Y v) (Y (p v)) ≤ 2 * r}).indicator
        (fun _ => ENNReal.ofReal c) Y ∂(Measure.pi fun _ : Fin j => torusMeas2) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (4 * Real.pi * r ^ 2)) ^ (j - R.card) := by
  intro R
  let predSet : ℕ → Set (Fin j → Torus2) := fun K =>
    {Z | ∀ v : Fin j, (d v : ℕ) ≠ 0 → (d v : ℕ) ≤ K → dist (Z v) (Z (p v)) ≤ 2 * r}
  let fullSet : Set (Fin j → Torus2) := {Z | ∀ v : Fin j, (d v : ℕ) ≠ 0 → dist (Z v) (Z (p v)) ≤ 2 * r}
  let f : ℕ → (Fin j → Torus2) → ℝ≥0∞ := fun K Y => (predSet K).indicator (fun _ => ENNReal.ofReal c) Y
  have hm_f : ∀ K, Measurable (f K) := fun K => by
    let S_K := Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ K)
    have heq : predSet K = ⋂ v ∈ S_K, {Z : Fin j → Torus2 | dist (Z v) (Z (p v)) ≤ 2 * r} := by
      ext Z; simp only [predSet, S_K, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, and_imp]
    exact measurable_const.indicator (heq ▸ MeasurableSet.biInter S_K.countable_toSet fun v _ =>
      measurableSet_le (measurable_rgg_dist v (p v)) measurable_const)
  have hstep : ∀ K : ℕ, ∫⁻ Y, f (K + 1) Y ∂(Measure.pi fun _ : Fin j => torusMeas2) ≤
      (ENNReal.ofReal (4 * Real.pi * r ^ 2)) ^ (Finset.univ.filter (fun v : Fin j => (d v : ℕ) = K + 1)).card *
        ∫⁻ Y, f K Y ∂(Measure.pi fun _ : Fin j => torusMeas2) := fun K => by
    let L := Finset.univ.filter (fun v : Fin j => (d v : ℕ) = K + 1)
    have hL_p : ∀ v ∈ L, p v ∉ L := fun v hv hm => by rw [Finset.mem_filter] at hv hm; have := hd_le v (by omega); omega
    have hL_indep : ∀ X Y : Fin j → Torus2, (∀ i ∉ L, X i = Y i) → f K X = f K Y := fun X Y hXY => by
      have hs : ∀ A B : Fin j → Torus2, (∀ i ∉ L, A i = B i) → A ∈ predSet K → B ∈ predSet K :=
        fun A B hAB hA v hv0 hvK => by
          have := hd_le v hv0; rw [← hAB v (by simp [L]; omega), ← hAB (p v) (by simp [L]; omega)]; exact hA v hv0 hvK
      by_cases hX : X ∈ predSet K
      · simp only [f, Set.indicator_of_mem hX, Set.indicator_of_mem (hs X Y hXY hX)]
      · simp only [f, Set.indicator_of_notMem hX,
          Set.indicator_of_notMem (fun h => hX (hs Y X (fun i hi => (hXY i hi).symm) h))]
    have hpoint : ∀ Y : Fin j → Torus2, f (K + 1) Y =
        (∏ v ∈ L, Set.indicator (Metric.closedBall (Y (p v)) (2 * r)) (fun _ => 1) (Y v)) * f K Y := fun Y => by
      by_cases hK1 : Y ∈ predSet (K + 1)
      · have hK : Y ∈ predSet K := fun v hv0 hvK => hK1 v hv0 (by omega)
        have hprod : ∏ v ∈ L, Set.indicator (Metric.closedBall (Y (p v)) (2 * r)) (fun _ => (1 : ℝ≥0∞)) (Y v) = 1 :=
          Finset.prod_eq_one fun v hv => by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            simp [Metric.mem_closedBall, hK1 v (by omega) (by omega)]
        dsimp only [f]; rw [Set.indicator_of_mem hK1, Set.indicator_of_mem hK, hprod, one_mul]
      · have hK1' := hK1; simp only [predSet, Set.mem_ofPred_eq, not_forall, not_le] at hK1'
        obtain ⟨v₀, hv₀, hvle, hdist⟩ := hK1'
        by_cases hvK : (d v₀ : ℕ) ≤ K
        · dsimp only [f]; rw [Set.indicator_of_notMem hK1,
            Set.indicator_of_notMem (show Y ∉ predSet K from fun h => hdist.not_ge (h v₀ hv₀ hvK)) _, mul_zero]
        · have hvL : v₀ ∈ L := by simp [L]; omega
          dsimp only [f]; rw [Set.indicator_of_notMem hK1,
            Finset.prod_eq_zero hvL (by simp [Metric.mem_closedBall, hdist]), zero_mul]
    have hm_lhs : Measurable (fun Y : Fin j → Torus2 =>
        (∏ v ∈ L, Set.indicator (Metric.closedBall (Y (p v)) (2 * r)) (fun _ => 1) (Y v)) * f K Y) :=
      (show (fun Y => _) = f (K + 1) from (funext hpoint).symm) ▸ hm_f (K + 1)
    have hlmg := lmarginal_layer_inBall_le L p hL_p (2 * r) (by linarith) (f K) hL_indep (hm_f K)
    rw [show Real.pi * (2 * r) ^ 2 = 4 * Real.pi * r ^ 2 by ring] at hlmg
    have hrhs_marg : ∫⋯∫⁻_L, (fun Y => (ENNReal.ofReal (4 * Real.pi * r ^ 2)) ^ L.card * f K Y)
        ∂(fun _ => torusMeas2) = fun Y => (ENNReal.ofReal (4 * Real.pi * r ^ 2)) ^ L.card * f K Y := by
      ext Y; have hconst : ∀ y : ↥L → Torus2, f K (Function.updateFinset Y L y) = f K Y := fun y =>
        hL_indep _ Y (fun i hi => by simp [Function.updateFinset, hi])
      simp_rw [MeasureTheory.lmarginal, hconst]; simp [measure_univ]
    rw [← hrhs_marg] at hlmg
    calc ∫⁻ Y, f (K + 1) Y ∂(Measure.pi fun _ : Fin j => torusMeas2)
        = ∫⁻ Y, _ ∂(Measure.pi fun _ : Fin j => torusMeas2) := by congr 1; exact funext hpoint
      _ ≤ ∫⁻ Y, (ENNReal.ofReal (4 * Real.pi * r ^ 2)) ^ L.card * f K Y ∂(Measure.pi fun _ : Fin j => torusMeas2) :=
          MeasureTheory.lintegral_le_of_lmarginal_le L hm_lhs ((hm_f K).const_mul _) hlmg
      _ = _ := lintegral_const_mul _ (hm_f K)
  have hbound : ∀ K : ℕ, ∫⁻ Y, f K Y ∂(Measure.pi fun _ : Fin j => torusMeas2) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (4 * Real.pi * r ^ 2)) ^
        (Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ K)).card := fun K => by
    induction K with
    | zero =>
      simp_rw [show ∀ Y, f 0 Y = ENNReal.ofReal c from fun Y => Set.indicator_of_mem
        (show Y ∈ predSet 0 from fun v hv0 hvle => absurd (by omega) hv0) _,
        show (Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ 0)).card = 0 from
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ⟨h0, hle⟩ => by omega)]
      simp [measure_univ]
    | succ K ih =>
      have hsplit : Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ K + 1) =
          Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ K) ∪
            Finset.univ.filter (fun v : Fin j => (d v : ℕ) = K + 1) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ⟨_, _⟩ _ => by omega), pow_add]
      calc ∫⁻ Y, f (K + 1) Y ∂(Measure.pi fun _ : Fin j => torusMeas2)
          ≤ _ := hstep K
        _ ≤ _ := mul_le_mul_right ih _
        _ = _ := by ring
  have hfull_eq : (fun Y : Fin j → Torus2 => fullSet.indicator (fun _ => ENNReal.ofReal c) Y) = f j := by
    ext Y; have hiff : Y ∈ fullSet ↔ Y ∈ predSet j := ⟨fun h v hv _ => h v hv, fun h v hv => h v hv (d v).2.le⟩
    by_cases h : Y ∈ fullSet
    · simp only [f, Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · simp only [f, Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
  have hcard_j : (Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ j)).card = j - R.card := by
    rw [show Finset.univ.filter (fun v : Fin j => (d v : ℕ) ≠ 0 ∧ (d v : ℕ) ≤ j) = Finset.univ \ R by
        ext v; simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h0, _⟩ => h0, fun h0 => ⟨h0, (d v).2.le⟩⟩,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  change ∫⁻ Y, fullSet.indicator (fun _ => ENNReal.ofReal c) Y ∂(Measure.pi fun _ => torusMeas2) ≤ _
  rw [hfull_eq, ← hcard_j]; exact hbound j

private lemma pi_two_ball_pair_prob_le {m : ℕ} {a b : Fin m} (hab : a ≠ b) {s : ℝ} (_hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin m => torusMeas2) {X : Fin m → Torus2 | dist (X a) (X b) ≤ s} ≤
      ENNReal.ofReal (Real.pi * s ^ 2) := by
  let ι : Fin 2 ↪ Fin m :=
    ⟨fun k => if k = 0 then a else b, fun x y hxy => by fin_cases x <;> fin_cases y <;> simp_all⟩
  let P2 : (Fin 2 → Torus2) → Prop := fun Y => dist (Y 0) (Y 1) ≤ s
  let S2 : Set (Fin 2 → Torus2) := {Y | P2 Y}
  have hm2 : MeasurableSet S2 := measurableSet_le (measurable_rgg_dist (n := 2) 0 1) measurable_const
  change (rggMeasure m) {X : Fin m → Torus2 | P2 (fun k => X (ι k))} ≤ _
  rw [rggMeasure_proj_eq ι hm2]
  have hm0 : ∀ Y : Fin 2 → Torus2,
      (∫⋯∫⁻_{0}, S2.indicator (fun _ => (1 : ℝ≥0∞)) ∂(fun _ => torusMeas2)) Y ≤ ENNReal.ofReal (Real.pi * s ^ 2) :=
    fun Y => by
      rw [MeasureTheory.lmarginal_singleton]; dsimp only
      have hfun : (fun x₀ : Torus2 => S2.indicator (fun _ => (1 : ℝ≥0∞)) (Function.update Y 0 x₀)) =
          (Metric.closedBall (Y 1) s).indicator (fun _ => 1) := by
        ext x₀; by_cases h : dist x₀ (Y 1) ≤ s <;> simp [S2, P2, Metric.mem_closedBall, h]
      rw [hfun, lintegral_indicator measurableSet_closedBall, setLIntegral_one]; exact torusMeas2_closedBall_le (Y 1) s
  change (Measure.pi fun _ : Fin 2 => torusMeas2) S2 ≤ _
  rw [← setLIntegral_one S2, ← lintegral_indicator hm2 (fun _ => (1 : ℝ≥0∞))]
  calc ∫⁻ Y : Fin 2 → Torus2, S2.indicator (fun _ => 1) Y ∂(Measure.pi fun _ => torusMeas2)
      ≤ ∫⁻ _ : Fin 2 → Torus2, ENNReal.ofReal (Real.pi * s ^ 2) ∂(Measure.pi fun _ => torusMeas2) :=
        MeasureTheory.lintegral_le_of_lmarginal_le {0} (measurable_const.indicator hm2) measurable_const fun Y => by
          rw [MeasureTheory.lmarginal_singleton, MeasureTheory.lmarginal_singleton, lintegral_const,
            measure_univ, mul_one]
          simpa [MeasureTheory.lmarginal_singleton] using hm0 Y
    _ = ENNReal.ofReal (Real.pi * s ^ 2) := by have := rggMeasure_isProbabilityMeasure 2; simp

private lemma tendsto_choose_div_pow_atTop (j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  have hfin : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (n : ℝ)))
      atTop (𝓝 (∏ i ∈ Finset.range j, (1 : ℝ))) := tendsto_finsetProd _ fun i _ => by
    have hi : Tendsto (fun n : ℕ => (1 : ℝ) - (i : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (1 - (i : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul (i : ℝ))
    simpa [div_eq_mul_inv] using hi
  have hprod : Tendsto (fun n : ℕ => (1 / (j.factorial : ℝ)) *
      ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 (1 / (j.factorial : ℝ))) := by
    simpa using tendsto_const_nhds.mul hfin
  refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_trans (le_max_right j 1) hn
  have hdesc : (n.choose j : ℝ) * (j.factorial : ℝ) = ∏ i ∈ Finset.range j, ((n : ℝ) - (i : ℝ)) := by
    have h1 : ((n.choose j * j.factorial : ℕ) : ℝ) = ((n.descFactorial j : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) (by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose n j).symm)
    rw [Nat.cast_mul, Nat.descFactorial_eq_prod_range, Nat.cast_prod] at h1
    exact h1.trans (Finset.prod_congr rfl fun i hi => Nat.cast_sub (by rw [Finset.mem_range] at hi; omega))
  have hprod_eq : ∏ i ∈ Finset.range j, ((n : ℝ) - (i : ℝ)) =
      (n : ℝ) ^ j * ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (n : ℝ)) := by
    conv_rhs => rw [show (n : ℝ) ^ j = ∏ _i ∈ Finset.range j, (n : ℝ) by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by field_simp
  rw [eq_div_iff (pow_ne_zero j hn_pos.ne')]
  calc (1 / (j.factorial : ℝ) * ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (n : ℝ))) * (n : ℝ) ^ j
      = ((n : ℝ) ^ j * ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (n : ℝ))) / (j.factorial : ℝ) := by ring
    _ = ((n.choose j : ℝ) * (j.factorial : ℝ)) / (j.factorial : ℝ) := by rw [← hprod_eq, hdesc]
    _ = (n.choose j : ℝ) := by field_simp

private lemma rgg_pi_r2_tendsto_zero (α : ℝ) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log n + α) :
    Tendsto (fun n : ℕ => Real.pi * (r n) ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 : ℝ) + α * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero 1 zero_lt_one).add
      (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat (a := α))
  refine ht.congr' ?_; filter_upwards [hr, eventually_ge_atTop 1] with n ⟨_, hpi⟩ _
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_one]
  calc Real.log n / (n : ℝ) + α * (1 / (n : ℝ)) = (Real.log n + α) / n := by ring
    _ = Real.pi * (n : ℝ) * (r n) ^ 2 / n := by rw [hpi]
    _ = _ := by field_simp

private lemma rgg_exp_pow_tendsto (c α : ℝ) (hc : 0 ≤ c) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log n + α) (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ c * (1 - c * Real.pi * (r n) ^ 2) ^ (n - m)) atTop (𝓝 (Real.exp (-c * α))) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  have hlim0 := rgg_pi_r2_tendsto_zero α hr
  have hsmall : ∀ᶠ n in atTop, c * (Real.pi * (r n) ^ 2) ≤ 1 / 2 :=
    ((show Tendsto (fun n => c * (Real.pi * (r n) ^ 2)) atTop (𝓝 0) by simpa using hlim0.const_mul c).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hlim_sq : Tendsto (fun n : ℕ => 2 * (n : ℝ) * (c * Real.pi * (r n) ^ 2) ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 2 * c ^ 2 * (Real.log n ^ 2 / (n : ℝ) ^ (1 : ℝ) +
        (2 * α * (Real.log n / (n : ℝ) ^ (1 : ℝ)) + α ^ 2 * (1 / (n : ℝ))))) atTop (𝓝 0) := by
      simpa using ((tendsto_log_pow_div_rpow_zero 2 zero_lt_one).add
        (((tendsto_log_pow_div_rpow_zero 1 zero_lt_one).const_mul (2 * α)).add
          (tendsto_one_div_atTop_nhds_zero_nat.const_mul (α ^ 2)))).const_mul (2 * c ^ 2)
    refine ht.congr' ?_; filter_upwards [hr, eventually_ge_atTop 1] with n ⟨_, hpi⟩ _
    have hn_pos : (n : ℝ) ≠ 0 := by positivity
    rw [Real.rpow_one]; field_simp
    have hsq : (Real.pi * (n : ℝ) * (r n) ^ 2) ^ 2 = (Real.log n + α) ^ 2 := congrArg (· ^ 2) hpi; linarith
  have hlo : ∀ᶠ n : ℕ in atTop, Real.exp (-c * α) * Real.exp ((m : ℝ) * c * (Real.pi * (r n) ^ 2) -
        2 * (n : ℝ) * (c * Real.pi * (r n) ^ 2) ^ 2) ≤ (n : ℝ) ^ c * (1 - c * Real.pi * (r n) ^ 2) ^ (n - m) := by
    filter_upwards [hr, hsmall, eventually_ge_atTop (max m 1)] with n ⟨_, hpi⟩ hhalf hn
    have hm_le : m ≤ n := le_trans (le_max_left _ _) hn
    have hsub := exp_le_one_sub_pow (by positivity) (by linarith : c * Real.pi * (r n) ^ 2 ≤ 1 / 2) (n - m)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
    have hna : ((n - m : ℕ) : ℝ) * (c * Real.pi * (r n) ^ 2) =
        c * Real.log n + c * α - (m : ℝ) * c * (Real.pi * (r n) ^ 2) := by rw [Nat.cast_sub hm_le]; nlinarith [hpi]
    calc Real.exp (-c * α) *
          Real.exp ((m : ℝ) * c * (Real.pi * (r n) ^ 2) - 2 * (n : ℝ) * (c * Real.pi * (r n) ^ 2) ^ 2)
        = (n : ℝ) ^ c * Real.exp (-(c * Real.log n) - c * α + (m : ℝ) * c * (Real.pi * (r n) ^ 2) -
            2 * (n : ℝ) * (c * Real.pi * (r n) ^ 2) ^ 2) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) c, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (n : ℝ) ^ c * Real.exp (-(((n - m : ℕ) : ℝ) * (c * Real.pi * (r n) ^ 2)) -
            2 * ((n - m : ℕ) : ℝ) * (c * Real.pi * (r n) ^ 2) ^ 2) := by
          gcongr; rw [hna]; nlinarith [sq_nonneg (c * Real.pi * (r n) ^ 2)]
      _ ≤ (n : ℝ) ^ c * (1 - c * Real.pi * (r n) ^ 2) ^ (n - m) := mul_le_mul_of_nonneg_left hsub (by positivity)
  have hhi : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c * (1 - c * Real.pi * (r n) ^ 2) ^ (n - m) ≤
      Real.exp (-c * α) * Real.exp ((m : ℝ) * c * (Real.pi * (r n) ^ 2)) := by
    filter_upwards [hr, hsmall, eventually_ge_atTop (max m 1)] with n ⟨_, hpi⟩ hhalf hn
    have hm_le : m ≤ n := le_trans (le_max_left _ _) hn
    have hsub := one_sub_pow_le_exp (by positivity) (by linarith : c * Real.pi * (r n) ^ 2 ≤ 1) (n - m)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hna : ((n - m : ℕ) : ℝ) * (c * Real.pi * (r n) ^ 2) =
        c * Real.log n + c * α - (m : ℝ) * c * (Real.pi * (r n) ^ 2) := by rw [Nat.cast_sub hm_le]; nlinarith [hpi]
    calc (n : ℝ) ^ c * (1 - c * Real.pi * (r n) ^ 2) ^ (n - m)
        ≤ (n : ℝ) ^ c * Real.exp (-(((n - m : ℕ) : ℝ) * (c * Real.pi * (r n) ^ 2))) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = Real.exp (-c * α) * Real.exp ((m : ℝ) * c * (Real.pi * (r n) ^ 2)) := by
          rw [hna, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) c, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hlo_t : Tendsto (fun n : ℕ => Real.exp (-c * α) * Real.exp ((m : ℝ) * c * (Real.pi * (r n) ^ 2) -
      2 * (n : ℝ) * (c * Real.pi * (r n) ^ 2) ^ 2)) atTop (𝓝 (Real.exp (-c * α))) := by
    simpa using (tendsto_const_nhds (x := Real.exp (-c * α))).mul
      ((Real.continuous_exp.tendsto 0).comp (by simpa using (hlim0.const_mul ((m : ℝ) * c)).sub hlim_sq))
  have hhi_t : Tendsto (fun n : ℕ => Real.exp (-c * α) * Real.exp ((m : ℝ) * c * (Real.pi * (r n) ^ 2)))
      atTop (𝓝 (Real.exp (-c * α))) := by
    simpa using (tendsto_const_nhds (x := Real.exp (-c * α))).mul
      ((Real.continuous_exp.tendsto 0).comp (by simpa using hlim0.const_mul ((m : ℝ) * c)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t hlo hhi

/-- Tail partial sum bound `∑_{k=2}^{⌊n/2⌋} x^{k-2} / (k-2)! ≤ exp x`. -/
lemma sum_Icc2_div_fact_le_exp {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.Icc 2 (n / 2), x ^ (k - 2) / ((k - 2).factorial : ℝ) ≤ Real.exp x := by
  let img := (Finset.Icc 2 (n / 2)).image (fun k : ℕ => k - 2)
  have hinj : ∀ a ∈ Finset.Icc 2 (n / 2), ∀ b ∈ Finset.Icc 2 (n / 2), a - 2 = b - 2 → a = b := fun a ha b hb h => by
    have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
  have hsub : img ⊆ Finset.range n := Finset.image_subset_iff.mpr fun k hk =>
    Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega)
  have hle : ∑ i ∈ img, x ^ i / (i.factorial : ℝ) ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_image (f := fun i : ℕ => x ^ i / (i.factorial : ℝ)) (fun a ha b hb h => hinj a ha b hb h)] at hle
  exact hle.trans (Real.sum_le_exp_of_nonneg hx _)

private lemma rgg_dispersed_and_iso_moment_tendsto (α : ℝ) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log n + α) (j : ℕ) :
    Tendsto (fun n : ℕ => ∑ S ∈ Finset.univ.powersetCard j,
        ((rggMeasure n) {X : Fin n → Torus2 | S ⊆ isoFinset X (r n)}).toReal)
      atTop (𝓝 (Real.exp (-α) ^ j / (j.factorial : ℝ))) := by
  have := rggMeasure_isProbabilityMeasure
  have hsum_all : ∀ n : ℕ, j ≤ n →
      (∑ S ∈ Finset.univ.powersetCard j, ((rggMeasure n) {X | S ⊆ isoFinset X (r n)}).toReal) =
        (n.choose j : ℝ) * (∫⁻ Y : Fin j → Torus2,
          ({Y : Fin j → Torus2 | ∀ a b : Fin j, a ≠ b → r n < dist (Y a) (Y b)}).indicator
            (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y
            ∂(Measure.pi fun _ : Fin j => torusMeas2)).toReal := fun n _ => by
    rw [Finset.sum_congr rfl fun S hS =>
        congrArg ENNReal.toReal (isoSubset_prob_eq S (Finset.mem_powersetCard.mp hS).2 (r n)),
      Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hlim0 := rgg_pi_r2_tendsto_zero α hr
  have hsmall : ∀ᶠ n in atTop, ((j : ℝ) + 4) * (Real.pi * (r n) ^ 2) < 1 / 4 ∧ r n < 1 / 4 := by
    have h1 := ((show Tendsto (fun n => ((j : ℝ) + 4) * (Real.pi * (r n) ^ 2)) atTop (𝓝 0) by
      simpa using hlim0.const_mul ((j : ℝ) + 4)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    have h2 := ((show Tendsto (fun n => 4 * (Real.pi * (r n) ^ 2)) atTop (𝓝 0) by
      simpa using hlim0.const_mul 4).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    filter_upwards [hr, h1, h2] with n ⟨_, _⟩ _ _; exact ⟨‹_›, by nlinarith [Real.two_le_pi, sq_nonneg (r n)]⟩
  by_cases hj0 : j = 0
  · subst hj0; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by simp [Finset.powersetCard_zero])
  by_cases hj1 : j = 1
  · subst hj1; simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hprob1 := rggMeasure_isProbabilityMeasure 1
    refine (by simpa using rgg_exp_pow_tendsto 1 α zero_le_one hr 1 :
        Tendsto (fun n : ℕ => (n : ℝ) ^ (1 : ℝ) * (1 - 1 * Real.pi * (r n) ^ 2) ^ (n - 1)) atTop
          (𝓝 (Real.exp (-α)))).congr' ?_
    filter_upwards [hr, hsmall, eventually_ge_atTop 1] with n ⟨hr0, _⟩ ⟨_, hr14⟩ hn1
    rw [hsum_all n hn1]
    have hm_eq : ∀ Y : Fin 1 → Torus2,
        ({Y : Fin 1 → Torus2 | ∀ a b : Fin 1, a ≠ b → r n < dist (Y a) (Y b)}).indicator
          (fun Y => (1 - torusMeas2 (⋃ a : Fin 1, Metric.closedBall (Y a) (r n))) ^ (n - 1)) Y =
          (ENNReal.ofReal (1 - Real.pi * (r n) ^ 2)) ^ (n - 1) := fun Y => by
      rw [Set.indicator_of_mem (show Y ∈ {Y : Fin 1 → Torus2 | ∀ a b : Fin 1, a ≠ b → r n < dist (Y a) (Y b)} from
          fun a b hab => absurd (Subsingleton.elim a b) hab),
        show (⋃ a : Fin 1, Metric.closedBall (Y a) (r n)) = Metric.closedBall (Y 0) (r n) by ext; simp,
        torusMeas2_closedBall_eq (Y 0) hr0 (by linarith), ENNReal.ofReal_sub _ (by positivity)]; simp
    have h1sub : 0 ≤ 1 - Real.pi * (r n) ^ 2 := by nlinarith [sq_nonneg (r n), Real.pi_pos]
    simp_rw [hm_eq]; rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow h1sub,
      ENNReal.toReal_ofReal (pow_nonneg h1sub _)]; simp [Nat.choose_one_right, Real.rpow_one]
  have hj2 : 2 ≤ j := by omega
  let μj := Measure.pi fun _ : Fin j => torusMeas2; have : IsProbabilityMeasure μj := rggMeasure_isProbabilityMeasure j
  let G_fn : ℕ → Set (Fin j → Torus2) := fun n => {Y | ∀ a b : Fin j, a ≠ b → r n < dist (Y a) (Y b)}
  let D_fn : ℕ → Set (Fin j → Torus2) := fun n => {Y | ∀ a b : Fin j, a ≠ b → 2 * r n < dist (Y a) (Y b)}
  let C_fn : ℕ → Set (Fin j → Torus2) := fun n =>
    {Y | (∀ a b : Fin j, a ≠ b → r n < dist (Y a) (Y b)) ∧ ∃ a b : Fin j, a ≠ b ∧ dist (Y a) (Y b) ≤ 2 * r n}
  let dispProb : ℕ → ℝ := fun n => (μj (D_fn n)).toReal
  have hdisp_lim : Tendsto dispProb atTop (𝓝 1) := by
    have hlo : ∀ᶠ n in atTop, 1 - (j * j : ℝ) * (4 * Real.pi * (r n) ^ 2) ≤ dispProb n := by
      filter_upwards [hr] with n ⟨_, _⟩
      let badSet : Set (Fin j → Torus2) :=
        ⋃ a : Fin j, ⋃ b ∈ Finset.univ.erase a, {Y : Fin j → Torus2 | dist (Y a) (Y b) ≤ 2 * r n}
      have hm_bad : MeasurableSet badSet := MeasurableSet.iUnion fun a => MeasurableSet.biUnion
        (Finset.univ.erase a).countable_toSet fun b _ => measurableSet_le (measurable_rgg_dist a b) measurable_const
      have hbad_le : μj badSet ≤ ∑ a : Fin j, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (Real.pi * (2 * r n) ^ 2) :=
        (measure_iUnion_fintype_le μj _).trans <| Finset.sum_le_sum fun a _ =>
          (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun b hb =>
            pi_two_ball_pair_prob_le (Finset.mem_erase.mp hb).1.symm (by positivity)
      have hsum_real : (∑ a : Fin j, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (Real.pi * (2 * r n) ^ 2)) ≤
          ((j * j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (r n) ^ 2) := by
        simp_rw [show Real.pi * (2 * r n) ^ 2 = 4 * Real.pi * (r n) ^ 2 by ring, Finset.sum_const, nsmul_eq_mul]
        calc ∑ a : Fin j, ((Finset.univ.erase a).card : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (r n) ^ 2)
            ≤ ∑ _a : Fin j, (j : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (r n) ^ 2) := Finset.sum_le_sum fun _ _ =>
              mul_le_mul_left (Nat.cast_le.mpr ((Finset.card_erase_le).trans (by simp))) _
          _ = ((j * j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (r n) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; norm_cast
      have hbad_real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        (hbad_le.trans hsum_real)
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * (r n) ^ 2)] at hbad_real
      rw [show dispProb n = (μj badSetᶜ).toReal by
          simp [dispProb, show D_fn n = badSetᶜ by ext; simp [D_fn, badSet, ne_comm]],
        measure_compl hm_bad (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) (by simp),
        ENNReal.toReal_one]
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [mul_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hlim0.const_mul 4).const_mul (j * j : ℝ)))
      tendsto_const_nhds hlo (Eventually.of_forall fun _ => by
        simpa using ENNReal.toReal_mono (by simp) (measure_mono (Set.subset_univ _) : _ ≤ μj Set.univ))
  have hdisp_term : Tendsto (fun n : ℕ =>
      (n.choose j : ℝ) * dispProb n * (1 - (j : ℝ) * Real.pi * (r n) ^ 2) ^ (n - j))
      atTop (𝓝 (Real.exp (-α) ^ j / (j.factorial : ℝ))) := by
    have hcomb := ((tendsto_choose_div_pow_atTop j).mul hdisp_lim).mul (rgg_exp_pow_tendsto j α (by positivity) hr j)
    rw [show (1 / (j.factorial : ℝ)) * 1 * Real.exp (-(j : ℝ) * α) =
        Real.exp (-α) ^ j / (j.factorial : ℝ) by rw [← Real.exp_nat_mul]; ring_nf] at hcomb
    refine hcomb.congr' (by filter_upwards [eventually_ge_atTop 1] with n _; have : (n : ℝ) ≠ 0 := by positivity
                            rw [Real.rpow_natCast]; field_simp)
  have hclu_term : Tendsto (fun n : ℕ => (n.choose j : ℝ) * (∫⁻ Y : Fin j → Torus2,
      (C_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y
        ∂μj).toReal) atTop (𝓝 0) := by
    let F_j : Set ((Fin j → Fin j) × (Fin j → Fin j)) := {dp |
      let R := Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)
      1 ≤ R.card ∧ R.card < j ∧ ∀ v : Fin j, (dp.1 v : ℕ) ≠ 0 → (dp.1 (dp.2 v) : ℕ) < (dp.1 v : ℕ)}
    have hfin_term : ∀ dp ∈ F_j, Tendsto (fun n : ℕ =>
        let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
        (n : ℝ) ^ j * (1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j) *
          (4 * Real.pi * (r n) ^ 2) ^ (j - k)) atTop (𝓝 0) := fun dp hdp => by
      dsimp [F_j] at hdp; set k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
      have hkj : k < j := hdp.2.1
      have hlog_pow : Tendsto (fun n : ℕ =>
          (n : ℝ) ^ ((j : ℝ) - ((k : ℝ) + 1 / 2)) * (4 * Real.pi * (r n) ^ 2) ^ (j - k)) atTop (𝓝 0) := by
        have hstep : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range (j - k + 1),
            (((j - k).choose t : ℝ) * α ^ (j - k - t)) * (Real.log n ^ t / (n : ℝ) ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum _ fun t _ => (tendsto_log_pow_div_rpow_zero t (by norm_num)).const_mul _
        have hstep' : Tendsto (fun n : ℕ => (Real.log n + α) ^ (j - k) / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
          hstep.congr' (by filter_upwards [eventually_ge_atTop 1] with n _
                           rw [add_pow (Real.log n) α (j - k), Finset.sum_div]
                           exact Finset.sum_congr rfl fun t _ => by ring)
        have hpoly : Tendsto (fun n : ℕ => (4 : ℝ) ^ (j - k) * ((Real.log n + α) ^ (j - k) /
            (n : ℝ) ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by simpa using hstep'.const_mul ((4 : ℝ) ^ (j - k))
        refine hpoly.congr' ?_; filter_upwards [hr, eventually_ge_atTop 1] with n ⟨_, hpi⟩ hn1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hmul : 4 * Real.pi * (r n) ^ 2 = 4 * (Real.log n + α) / n := by
          calc 4 * Real.pi * (r n) ^ 2 = 4 * (Real.pi * (n : ℝ) * (r n) ^ 2) / n := by field_simp
            _ = _ := by rw [hpi]
        have heq2 : (n : ℝ) ^ ((j : ℝ) - ((k : ℝ) + 1 / 2)) / (n : ℝ) ^ (j - k) = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_natCast (n : ℝ) (j - k), ← Real.rpow_sub hn_pos, Nat.cast_sub hkj.le,
            show (j : ℝ) - ((k : ℝ) + 1 / 2) - ((j : ℝ) - k) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le]
        calc (4 : ℝ) ^ (j - k) * ((Real.log n + α) ^ (j - k) / (n : ℝ) ^ ((1 : ℝ) / 2))
            = (4 * (Real.log n + α)) ^ (j - k) * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by rw [mul_pow]; ring
          _ = (n : ℝ) ^ ((j : ℝ) - ((k : ℝ) + 1 / 2)) * (4 * (Real.log n + α) / n) ^ (j - k) := by
              rw [← heq2, div_pow]; ring
          _ = _ := by rw [← hmul]
      have hmul_tend' : Tendsto (fun n : ℕ => ((n : ℝ) ^ ((k : ℝ) + 1 / 2) *
            (1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j)) *
            ((n : ℝ) ^ ((j : ℝ) - ((k : ℝ) + 1 / 2)) * (4 * Real.pi * (r n) ^ 2) ^ (j - k))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (rgg_exp_pow_tendsto ((k : ℝ) + 1 / 2) α (by positivity) hr j).mul hlog_pow
      refine hmul_tend'.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hadd : (n : ℝ) ^ ((k : ℝ) + 1 / 2) * (n : ℝ) ^ ((j : ℝ) - ((k : ℝ) + 1 / 2)) = (n : ℝ) ^ j := by
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]
      rw [← hadd]; ring
    have hsum_fin : Tendsto (fun n : ℕ => ∑ dp ∈ (Finset.univ.filter (· ∈ F_j)),
        let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
        (n : ℝ) ^ j * (1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j) *
          (4 * Real.pi * (r n) ^ 2) ^ (j - k)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum _ fun dp hdp => hfin_term dp (Finset.mem_filter.mp hdp).2
    have hle_sum : ∀ᶠ n in atTop, (n.choose j : ℝ) * (∫⁻ Y : Fin j → Torus2,
          (C_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y
            ∂μj).toReal ≤
        ∑ dp ∈ (Finset.univ.filter (· ∈ F_j)),
          let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
          (n : ℝ) ^ j * (1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j) *
            (4 * Real.pi * (r n) ^ 2) ^ (j - k) := by
      filter_upwards [hr, hsmall] with n ⟨hr0, _⟩ ⟨hjpi, hr14⟩
      let ev_dp : ((Fin j → Fin j) × (Fin j → Fin j)) → Set (Fin j → Torus2) := fun dp =>
        {Y | ∀ v : Fin j, (dp.1 v : ℕ) ≠ 0 → dist (Y v) (Y (dp.2 v)) ≤ 2 * r n}
      have hm_ev : ∀ dp, MeasurableSet (ev_dp dp) := fun dp => by
        let S_ne := Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) ≠ 0)
        rw [show ev_dp dp = ⋂ v ∈ S_ne, {Y : Fin j → Torus2 | dist (Y v) (Y (dp.2 v)) ≤ 2 * r n} by
          ext; simp [ev_dp, S_ne]]
        exact MeasurableSet.biInter S_ne.countable_toSet fun v _ =>
          measurableSet_le (measurable_rgg_dist v (dp.2 v)) measurable_const
      have hpw : ∀ Y : Fin j → Torus2,
          (C_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ≤
            ∑ dp ∈ Finset.univ.filter (· ∈ F_j),
              let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
              (ev_dp dp).indicator
                (fun _ => ENNReal.ofReal ((1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j))) Y := fun Y => by
        by_cases hYc : Y ∈ C_fn n
        · obtain ⟨d, p, hroot, hk1, hkj, hstep⟩ := cluster_forest_witness Y hYc.2
          obtain ⟨a₀, b₀, hne0, h2r0⟩ := hYc.2
          have hdp_mem : (d, p) ∈ Finset.univ.filter (· ∈ F_j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hkj, fun v hv => (hstep v hv).1⟩
          have hvol_lo := torusMeas2_closedBall_union_disjoint_ge Y hr0 hr14 hYc.1 hne0 h2r0
          rw [show Finset.univ.filter (fun v : Fin j => clusterCompRep Y (r n) v = v) =
              Finset.univ.filter (fun v : Fin j => (d v : ℕ) = 0) from by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hroot v).symm] at hvol_lo
          set k := (Finset.univ.filter (fun v : Fin j => (d v : ℕ) = 0)).card
          have hterm_le : (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j) ≤
              ENNReal.ofReal ((1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j)) := by
            have hk_le : (k : ℝ) ≤ j := by exact_mod_cast hkj.le
            rw [ENNReal.ofReal_pow (by nlinarith [sq_nonneg (r n), Real.pi_pos])]
            refine pow_le_pow_left' ?_ (n - j)
            have hsub_le := tsub_le_tsub_left hvol_lo (1 : ℝ≥0∞)
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by positivity)] at hsub_le
            simpa [mul_assoc] using hsub_le
          calc (C_fn n).indicator
                (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y
              = (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j) := Set.indicator_of_mem hYc _
            _ ≤ (ev_dp (d, p)).indicator
                  (fun _ => ENNReal.ofReal ((1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j))) Y := by
                rw [Set.indicator_of_mem (show Y ∈ ev_dp (d, p) from fun v hv => (hstep v hv).2)]; exact hterm_le
            _ ≤ _ := Finset.single_le_sum (f := fun dp : (Fin j → Fin j) × (Fin j → Fin j) =>
                  let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
                  (ev_dp dp).indicator
                    (fun _ => ENNReal.ofReal ((1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j))) Y)
                  (fun _ _ => by positivity) hdp_mem
        · rw [Set.indicator_of_notMem hYc]; exact zero_le
      have hint_le : ∫⁻ Y : Fin j → Torus2, (C_fn n).indicator
            (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ∂μj ≤
          ∑ dp ∈ Finset.univ.filter (· ∈ F_j),
            let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
            ENNReal.ofReal ((1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j)) *
              (ENNReal.ofReal (4 * Real.pi * (r n) ^ 2)) ^ (j - k) :=
        (lintegral_mono hpw).trans <| (lintegral_finsetSum _ fun dp _ => measurable_const.indicator (hm_ev dp)).le.trans
          (Finset.sum_le_sum fun dp hdp =>
            lintegral_cluster_forest_le dp.1 dp.2 hr0 (fun v hv => (Finset.mem_filter.mp hdp).2.2.2 v hv))
      have hreal_le := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hint_le
      rw [ENNReal.toReal_sum (fun _ _ => by simp [ENNReal.mul_eq_top])] at hreal_le
      have hreal_le' : (∫⁻ Y, (C_fn n).indicator _ Y ∂μj).toReal ≤ ∑ dp ∈ Finset.univ.filter (· ∈ F_j),
          let k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
          (1 - ((k : ℝ) + 1 / 2) * Real.pi * (r n) ^ 2) ^ (n - j) * (4 * Real.pi * (r n) ^ 2) ^ (j - k) :=
        hreal_le.trans_eq <| Finset.sum_congr rfl fun dp hdp => by
          set k := (Finset.univ.filter (fun v : Fin j => (dp.1 v : ℕ) = 0)).card
          have hk_le : (k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_filter.mp hdp).2.2.1.le
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by nlinarith [sq_nonneg (r n), Real.pi_pos]) _),
            ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * (r n) ^ 2)]
      calc (n.choose j : ℝ) * (∫⁻ Y, (C_fn n).indicator _ Y ∂μj).toReal
          ≤ (n : ℝ) ^ j * ∑ dp ∈ Finset.univ.filter (· ∈ F_j), _ :=
            mul_le_mul (by exact_mod_cast Nat.choose_le_pow n j) hreal_le' (by positivity) (by positivity)
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun dp _ => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_fin
      (Eventually.of_forall fun _ => by positivity) hle_sum
  have hsplit : ∀ᶠ n in atTop,
      (n.choose j : ℝ) * (∫⁻ Y : Fin j → Torus2, (G_fn n).indicator
          (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ∂μj).toReal =
      (n.choose j : ℝ) * dispProb n * (1 - (j : ℝ) * Real.pi * (r n) ^ 2) ^ (n - j) +
      (n.choose j : ℝ) * (∫⁻ Y : Fin j → Torus2, (C_fn n).indicator
          (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ∂μj).toReal := by
    filter_upwards [hr, hsmall] with n ⟨hr0, _⟩ ⟨hjpi, hr14⟩
    have hmD : MeasurableSet (D_fn n) := by
      rw [show D_fn n = ⋂ a : Fin j, ⋂ b ∈ Finset.univ.erase a, {Y | 2 * r n < dist (Y a) (Y b)} by
        ext; simp [D_fn, ne_comm]]
      exact MeasurableSet.iInter fun a => MeasurableSet.biInter (Finset.univ.erase a).countable_toSet
        fun b _ => measurableSet_lt measurable_const (measurable_rgg_dist a b)
    have hm_union : Measurable (fun Y : Fin j → Torus2 =>
        (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) :=
      (measurable_const.sub (measurable_torusMeas2_iUnion_ball j (r n))).pow_const _
    have hsplit_fn : ∀ Y : Fin j → Torus2,
        (G_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y =
        (D_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y +
        (C_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y :=
      fun Y => by
        by_cases hD : Y ∈ D_fn n
        · have hC : Y ∉ C_fn n := fun ⟨_, a, b, hab, hle⟩ => (hD a b hab).not_ge hle
          simp [Set.indicator_of_mem (show Y ∈ G_fn n from fun a b hab => by linarith [hD a b hab]),
            Set.indicator_of_mem hD, Set.indicator_of_notMem hC]
        · by_cases hG : Y ∈ G_fn n
          · simp [Set.indicator_of_mem hG, Set.indicator_of_notMem hD, Set.indicator_of_mem
              (show Y ∈ C_fn n from ⟨hG, by by_contra hno; push Not at hno; exact hD fun a b hab => hno a b hab⟩)]
          · simp [Set.indicator_of_notMem hG, Set.indicator_of_notMem hD,
              Set.indicator_of_notMem (show Y ∉ C_fn n from fun ⟨h, _⟩ => hG h)]
    have hD_eval : (∫⁻ Y : Fin j → Torus2, (D_fn n).indicator
          (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ∂μj) =
        μj (D_fn n) * ENNReal.ofReal ((1 - (j : ℝ) * Real.pi * (r n) ^ 2) ^ (n - j)) := by
      have hcongr : ∀ Y : Fin j → Torus2,
          (D_fn n).indicator (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y =
          (D_fn n).indicator (fun _ => ENNReal.ofReal ((1 - (j : ℝ) * Real.pi * (r n) ^ 2) ^ (n - j))) Y := fun Y => by
        by_cases hY : Y ∈ D_fn n
        · simp only [Set.indicator_of_mem hY]
          have hdisj : Pairwise fun a b : Fin j =>
              Disjoint (Metric.closedBall (Y a) (r n)) (Metric.closedBall (Y b) (r n)) := fun a b hab =>
            Set.disjoint_left.mpr fun z hza hzb => by
              linarith [hY a b hab, dist_triangle (Y a) z (Y b),
                show dist (Y a) z ≤ r n by simpa [dist_comm] using Metric.mem_closedBall.mp hza,
                Metric.mem_closedBall.mp hzb]
          have hunion : torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n)) =
              ENNReal.ofReal ((j : ℝ) * Real.pi * (r n) ^ 2) := by
            rw [show (⋃ a : Fin j, Metric.closedBall (Y a) (r n)) =
                ⋃ a ∈ (Finset.univ : Finset (Fin j)), Metric.closedBall (Y a) (r n) by simp,
              measure_biUnion_finset (fun a _ b _ hab => hdisj hab) (fun _ _ => measurableSet_closedBall)]
            simp_rw [torusMeas2_closedBall_eq _ hr0 (by linarith : r n < 1 / 2)]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
          rw [hunion, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by positivity),
            ENNReal.ofReal_pow (by nlinarith [sq_nonneg (r n), Real.pi_pos])]
        · simp [Set.indicator_of_notMem hY]
      simp_rw [hcongr]; rw [lintegral_indicator hmD, setLIntegral_const, mul_comm]
    rw [lintegral_congr hsplit_fn, lintegral_add_left (hm_union.indicator hmD), hD_eval]
    have hK_ne : ∫⁻ Y, (C_fn n).indicator
        (fun Y => (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ∂μj ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : (∫⁻ _ : Fin j → Torus2, (1 : ℝ≥0∞) ∂μj) ≠ ⊤) <| lintegral_mono fun Y => by
        by_cases hY : Y ∈ C_fn n
        · rw [Set.indicator_of_mem hY]; exact pow_le_one₀ (by simp) tsub_le_self
        · rw [Set.indicator_of_notMem hY]; simp
    have h1s : 0 ≤ 1 - (j : ℝ) * Real.pi * (r n) ^ 2 := by nlinarith [sq_nonneg (r n), Real.pi_pos]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hK_ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1s _)]
    change (n.choose j : ℝ) * _ = _; dsimp [dispProb]; ring
  have hcomb : Tendsto (fun n : ℕ =>
      (n.choose j : ℝ) * dispProb n * (1 - (j : ℝ) * Real.pi * (r n) ^ 2) ^ (n - j) +
      (n.choose j : ℝ) * (∫⁻ Y : Fin j → Torus2, (C_fn n).indicator (fun Y =>
        (1 - torusMeas2 (⋃ a : Fin j, Metric.closedBall (Y a) (r n))) ^ (n - j)) Y ∂μj).toReal)
      atTop (𝓝 (Real.exp (-α) ^ j / (j.factorial : ℝ))) := by simpa only [add_zero] using hdisp_term.add hclu_term
  refine hcomb.congr' ?_; filter_upwards [hsplit, eventually_ge_atTop j] with n hsp hnj
  rw [hsum_all n hnj, ← hsp]

/-- **Penrose '97 Isolated-Vertex Elimination Threshold Gumbel Limit:**
for `π n r_n^2 = log n + α` on `Torus2`, `ℙ(minDegOneThreshold ≤ r_n) → exp (-exp (-α))`. -/
theorem rgg_isoCount_zero_tendsto_gumbel (α : ℝ) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log n + α) :
    Tendsto (fun n : ℕ => ((rggMeasure n) {X : Fin n → Torus2 | isoCount X (r n) = 0}).toReal)
      atTop (𝓝 (Real.exp (-Real.exp (-α)))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM1, hM2⟩ := exp_partial_sum_close (Real.exp_nonneg (-α)) (by linarith : 0 < ε / 2)
  let S_bnd : ℕ → ℕ → ℝ := fun K n => ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j *
    ∑ S ∈ Finset.univ.powersetCard j, ((rggMeasure n) {X : Fin n → Torus2 | S ⊆ isoFinset X (r n)}).toReal
  have hS_lim : ∀ K : ℕ, Tendsto (S_bnd K) atTop
      (𝓝 (∑ j ∈ Finset.range K, (-Real.exp (-α)) ^ j / (j.factorial : ℝ))) := fun K =>
    tendsto_finsetSum _ fun j _ => by
      simpa [mul_div_assoc', ← mul_pow, neg_one_mul] using
        (rgg_dispersed_and_iso_moment_tendsto α hr j).const_mul ((-1 : ℝ) ^ j)
  have hN1 : ∀ᶠ n in atTop, |S_bnd (2 * M + 1) n -
      ∑ j ∈ Finset.range (2 * M + 1), (-Real.exp (-α)) ^ j / (j.factorial : ℝ)| < ε / 2 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp (hS_lim (2 * M + 1)) (ε / 2) (by linarith))
  have hN2 : ∀ᶠ n in atTop, |S_bnd (2 * M + 2) n -
      ∑ j ∈ Finset.range (2 * M + 2), (-Real.exp (-α)) ^ j / (j.factorial : ℝ)| < ε / 2 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp (hS_lim (2 * M + 2)) (ε / 2) (by linarith))
  obtain ⟨N, hN⟩ := (hN1.and hN2).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩; obtain ⟨h1, h2⟩ := hN n hn
  have hbonf := rgg_bonferroni_isoCount_zero (n := n) (M := M) (r n)
  rw [Real.dist_eq, abs_sub_lt_iff]; rw [abs_sub_lt_iff] at hM1 hM2 h1 h2
  exact ⟨by linarith [hbonf.1], by linarith [hbonf.2]⟩

/-- Star-ball product measure upper bound around root vertex `root : Fin k`. -/
lemma pi_closedBall_star_le {k : ℕ} (root : Fin k) {rad : ℝ} (hrad : 0 ≤ rad) :
    (Measure.pi fun _ : Fin k => torusMeas2) {Y : Fin k → Torus2 | ∀ i : Fin k, dist (Y i) (Y root) ≤ rad} ≤
      ENNReal.ofReal ((Real.pi * rad ^ 2) ^ (k - 1)) := by
  have := rggMeasure_isProbabilityMeasure k
  let s : Finset (Fin k) := Finset.univ.erase root
  let S : Set (Fin k → Torus2) := {Y | ∀ i : Fin k, dist (Y i) (Y root) ≤ rad}
  have hmS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin k, {Y : Fin k → Torus2 | dist (Y i) (Y root) ≤ rad} by ext Y; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_rgg_dist i root) measurable_const
  have hpoint : ∀ Y : Fin k → Torus2, S.indicator (fun _ => (1 : ℝ≥0∞)) Y =
      (∏ i ∈ s, Set.indicator (Metric.closedBall (Y root) rad) (fun _ => (1 : ℝ≥0∞)) (Y i)) * 1 := fun Y => by
    by_cases hY : Y ∈ S
    · rw [Set.indicator_of_mem hY, mul_one, Finset.prod_eq_one fun i _ => by simp [Metric.mem_closedBall, hY i]]
    · have hY' := hY; simp only [S, Set.mem_ofPred_eq, not_forall, not_le] at hY'; obtain ⟨i₀, hi₀⟩ := hY'
      have hi_ne : i₀ ≠ root := fun h => by rw [h, dist_self] at hi₀; linarith
      have hnot : Y i₀ ∉ Metric.closedBall (Y root) rad := by simpa [Metric.mem_closedBall] using hi₀
      rw [Set.indicator_of_notMem hY,
        Finset.prod_eq_zero (i := i₀) (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ _⟩)
          (Set.indicator_of_notMem hnot _), zero_mul]
  have hm_lhs : Measurable (fun Y : Fin k → Torus2 =>
      (∏ i ∈ s, Set.indicator (Metric.closedBall (Y root) rad) (fun _ => (1 : ℝ≥0∞)) (Y i)) * 1) :=
    (show (fun Y => _) = S.indicator (fun _ => (1 : ℝ≥0∞)) from (funext hpoint).symm) ▸
      measurable_const.indicator hmS
  have hlmg := lmarginal_layer_inBall_le s (fun _ => root) (fun _ _ hm => (Finset.mem_erase.mp hm).1 rfl)
    rad hrad (fun _ => (1 : ℝ≥0∞)) (fun _ _ _ => rfl) measurable_const
  have hrhs_marg : ∫⋯∫⁻_s, (fun _ : Fin k → Torus2 => (ENNReal.ofReal (Real.pi * rad ^ 2)) ^ s.card * (1 : ℝ≥0∞))
      ∂(fun _ => torusMeas2) = fun _ => (ENNReal.ofReal (Real.pi * rad ^ 2)) ^ s.card * 1 := by
    ext Y; simp_rw [MeasureTheory.lmarginal]; simp [measure_univ]
  rw [← hrhs_marg] at hlmg; rw [← setLIntegral_one S, ← lintegral_indicator hmS (fun _ => 1), lintegral_congr hpoint]
  refine (MeasureTheory.lintegral_le_of_lmarginal_le s hm_lhs measurable_const hlmg).trans ?_
  rw [lintegral_const, measure_univ, mul_one, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

/-- Finite geometric partial sum `∑_{i < m} q^i ≤ (1 - q)⁻¹` for `0 ≤ q < 1`. -/
lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction m with
  | zero => simpa using inv_nonneg.mpr h1q.le
  | succ m ih =>
    have hsum : ∑ i ∈ Finset.range (m + 1), q ^ i = 1 + q * ∑ i ∈ Finset.range m, q ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [← pow_succ']; ring
    calc ∑ i ∈ Finset.range (m + 1), q ^ i = 1 + q * ∑ i ∈ Finset.range m, q ^ i := hsum
      _ ≤ 1 + q * (1 - q)⁻¹ := by gcongr
      _ = (1 - q)⁻¹ := by field_simp; ring

/-- Union-bound helper summed over subset sizes `k ∈ [a, b]` and root vertices `u₀ ∈ S`. -/
lemma biUnion_powersetCard_u₀_le {n a b : ℕ} (A : Set (Fin n → Torus2))
    (ev : Finset (Fin n) → Fin n → Set (Fin n → Torus2)) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc a b, 0 ≤ f k)
    (hsub : A ⊆ ⋃ k ∈ Finset.Icc a b, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ⋃ u₀ ∈ S, ev S u₀)
    (hterm : ∀ k ∈ Finset.Icc a b, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∀ u₀ ∈ S,
      (rggMeasure n) (ev S u₀) ≤ ENNReal.ofReal (f k)) :
    ((rggMeasure n) A).toReal ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) * (n.choose k : ℝ) * f k := by
  have := rggMeasure_isProbabilityMeasure n
  have hmu := (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans <|
    Finset.sum_le_sum fun k hk => (measure_biUnion_finset_le _ _).trans <|
      Finset.sum_le_sum fun S hS => (measure_biUnion_finset_le _ _).trans <|
        Finset.sum_le_sum fun u₀ hu₀ => hterm k hk S hS u₀ hu₀)
  have hfin := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top) hmu
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)] at hfin
  refine hfin.trans_eq (Finset.sum_congr rfl fun k hk => ?_)
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal (hf k hk),
    Finset.sum_const, nsmul_eq_mul]
  have hs : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S.card : ℝ) * f k =
      ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (k : ℝ) * f k :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hs, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Binomial absorption bound `k (k - 1) choose(n, k) ≤ n^k / (k - 2)!` for `k ≥ 2`. -/
lemma choose_mul_two_le {n k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k / ((k - 2).factorial : ℝ) := by
  have hkf : k * (k - 1) * (k - 2).factorial = k.factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 = (m + 1) + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 + 1 - 2 = m by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hle : k * (k - 1) * n.choose k * (k - 2).factorial ≤ n ^ k := calc
    k * (k - 1) * n.choose k * (k - 2).factorial
        = (k * (k - 1) * (k - 2).factorial) * n.choose k := by ring
    _ = k.factorial * n.choose k := by rw [hkf]
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hle

private lemma split_case1_prob_le {n : ℕ} (_hn : 2 ≤ n) {d₀ r_lo : ℝ} (hd₀ : 0 ≤ d₀) (hr0 : 0 ≤ r_lo)
    (hr_half : r_lo < 1 / 2) (hpi_half : Real.pi * r_lo ^ 2 ≤ 1 / 2) (hstep : 4 * (n : ℝ) * Real.pi * d₀ ^ 2 ≤ 1 / 2) :
    ((rggMeasure n) {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      ∃ u₀ ∈ S, (∀ w ∈ S, dist (X w) (X u₀) ≤ d₀) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)}).toReal ≤
      8 * (n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * (4 * (n : ℝ) * Real.pi * d₀ ^ 2) := by
  let ev (S : Finset (Fin n)) (u₀ : Fin n) : Set (Fin n → Torus2) :=
    {X | (∀ w ∈ S, dist (X w) (X u₀) ≤ d₀) ∧ ∀ v ∉ S, r_lo < dist (X u₀) (X v)}
  have hsub : {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ∃ u₀ ∈ S, (∀ w ∈ S, dist (X w) (X u₀) ≤ d₀) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)} ⊆
      ⋃ k ∈ Finset.Icc 2 (n / 2), ⋃ S ∈ Finset.univ.powersetCard k, ⋃ u₀ ∈ S, ev S u₀ := by
    rintro X ⟨S, hk2, hkn, u₀, hu₀, hS, hsep⟩; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨S.card, Finset.mem_Icc.mpr ⟨hk2, hkn⟩, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      u₀, hu₀, hS, fun v hv => hsep u₀ hu₀ v hv⟩
  have hterm : ∀ k ∈ Finset.Icc 2 (n / 2), ∀ S ∈ Finset.univ.powersetCard k, ∀ u₀ ∈ S,
      (rggMeasure n) (ev S u₀) ≤ ENNReal.ofReal ((1 - Real.pi * r_lo ^ 2) ^ (n - k) *
        (Real.pi * d₀ ^ 2) ^ (k - 1)) := fun k _ S hS u₀ hu₀ => by
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using (Finset.mem_powersetCard.mp hS).2)).symm
    let root : Fin k := e.symm ⟨u₀, hu₀⟩
    have hrt : (e root).1 = u₀ := congrArg Subtype.val (e.apply_symm_apply ⟨u₀, hu₀⟩)
    let P : (Fin k → Torus2) → Prop := fun Y => ∀ i : Fin k, dist (Y i) (Y root) ≤ d₀
    let U : (Fin k → Torus2) → Set Torus2 := fun Y => Metric.closedBall (Y root) r_lo
    have hmP : MeasurableSet {Y : Fin k → Torus2 | P Y} := by
      rw [show {Y : Fin k → Torus2 | P Y} = ⋂ i : Fin k, {Y | dist (Y i) (Y root) ≤ d₀} by ext; simp [P]]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_rgg_dist i root) measurable_const
    have hmU : MeasurableSet {p : (Fin k → Torus2) × Torus2 | p.2 ∈ U p.1} :=
      measurableSet_le (measurable_snd.dist ((measurable_pi_apply root).comp measurable_fst)) measurable_const
    have hev_sub : ev S u₀ =
        {X : Fin n → Torus2 | P (fun a => X (e a).1) ∧ ∀ v ∉ S, X v ∉ U (fun a => X (e a).1)} := by
      ext X; simp only [Set.mem_ofPred_eq, ev, P, U, Metric.mem_closedBall, not_le, hrt]
      exact ⟨fun ⟨hSS, hsep⟩ => ⟨fun i => hSS (e i).1 (e i).2, fun v hv => by rw [dist_comm]; exact hsep v hv⟩,
        fun ⟨hP, hU⟩ => ⟨fun w hw => by simpa using hP (e.symm ⟨w, hw⟩),
          fun v hv => by rw [dist_comm]; exact hU v hv⟩⟩
    rw [hev_sub, rgg_subset_with_avoid_prob_eq S e P hmP U hmU]
    have h1s : 0 ≤ 1 - Real.pi * r_lo ^ 2 := by linarith
    have hconst : ∀ Y : Fin k → Torus2,
        ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U Y)) ^ (n - k)) Y =
        ({Y | P Y}).indicator (fun _ => ENNReal.ofReal ((1 - Real.pi * r_lo ^ 2) ^ (n - k))) Y := fun Y => by
      by_cases hY : P Y
      · rw [Set.indicator_of_mem (show Y ∈ {Y | P Y} from hY), Set.indicator_of_mem (show Y ∈ {Y | P Y} from hY),
          show U Y = Metric.closedBall (Y root) r_lo from rfl, torusMeas2_closedBall_eq (Y root) hr0 hr_half,
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_pow h1s]
      · rw [Set.indicator_of_notMem (show Y ∉ {Y | P Y} from hY),
          Set.indicator_of_notMem (show Y ∉ {Y | P Y} from hY)]
    rw [lintegral_congr hconst, lintegral_indicator hmP, setLIntegral_const, ENNReal.ofReal_mul (pow_nonneg h1s _)]
    exact mul_le_mul_right (pi_closedBall_star_le root hd₀) _
  have hsum_le := biUnion_powersetCard_u₀_le _ ev
    (fun k => (1 - Real.pi * r_lo ^ 2) ^ (n - k) * (Real.pi * d₀ ^ 2) ^ (k - 1))
    (fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by positivity) _)) hsub hterm
  have hgeom : ∑ k ∈ Finset.Icc 2 (n / 2), (1 / 2 : ℝ) ^ (k - 2) ≤ 2 := by
    let img := (Finset.Icc 2 (n / 2)).image (fun k : ℕ => k - 2)
    have hinj : ∀ a ∈ Finset.Icc 2 (n / 2), ∀ b ∈ Finset.Icc 2 (n / 2), a - 2 = b - 2 → a = b := fun a ha b hb h => by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
    have hsub_r : img ⊆ Finset.range n := Finset.image_subset_iff.mpr fun k hk =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega)
    have hle : ∑ i ∈ img, (1 / 2 : ℝ) ^ i ≤ ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)
    rw [Finset.sum_image (f := fun i : ℕ => (1 / 2 : ℝ) ^ i) (fun a ha b hb h => hinj a ha b hb h)] at hle
    exact hle.trans ((geom_sum_le_inv_one_sub (by norm_num) (by norm_num) n).trans (by norm_num))
  have hk_bound : ∀ k ∈ Finset.Icc 2 (n / 2), (k : ℝ) * (n.choose k : ℝ) *
      ((1 - Real.pi * r_lo ^ 2) ^ (n - k) * (Real.pi * d₀ ^ 2) ^ (k - 1)) ≤
      4 * (n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * (4 * (n : ℝ) * Real.pi * d₀ ^ 2) *
        (1 / 2 : ℝ) ^ (k - 2) := fun k hk => by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (Nat.div_le_self n 2)
    have hpow2 : (1 - Real.pi * r_lo ^ 2) ^ (n - k) ≤ 2 ^ k * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) := by
      have hp := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - Real.pi * r_lo ^ 2) k)
        (pow_nonneg (by linarith : 0 ≤ 1 - Real.pi * r_lo ^ 2) (n - k))
      rw [← pow_add, show k + (n - k) = n by omega] at hp
      calc (1 - Real.pi * r_lo ^ 2) ^ (n - k) = 2 ^ k * ((1 / 2 : ℝ) ^ k * (1 - Real.pi * r_lo ^ 2) ^ (n - k)) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ 2 ^ k * Real.exp (-((n : ℝ) * (Real.pi * r_lo ^ 2))) :=
          mul_le_mul_of_nonneg_left (hp.trans (one_sub_pow_le_exp (by positivity) (by linarith) n)) (by positivity)
        _ = 2 ^ k * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) := by congr 2; ring
    have hk_pow2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
    have h4k : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hpow_sp : (4 * (n : ℝ) * Real.pi * d₀ ^ 2) ^ (k - 1) ≤
        (4 * (n : ℝ) * Real.pi * d₀ ^ 2) * (1 / 2 : ℝ) ^ (k - 2) := by
      rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) (by positivity)
    have hk_eq : k = 1 + (k - 1) := by omega
    calc (k : ℝ) * (n.choose k : ℝ) * ((1 - Real.pi * r_lo ^ 2) ^ (n - k) * (Real.pi * d₀ ^ 2) ^ (k - 1))
        ≤ (2 ^ k * (n : ℝ) ^ k) * ((2 ^ k * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) * (Real.pi * d₀ ^ 2) ^ (k - 1)) :=
          mul_le_mul (mul_le_mul hk_pow2 hch (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right hpow2 (by positivity))
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by positivity) _)) (by positivity)
      _ = 4 * (n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * (4 * (n : ℝ) * Real.pi * d₀ ^ 2) ^ (k - 1) := by
          have hpow4 : (2 : ℝ) ^ k * (n : ℝ) ^ k * ((2 : ℝ) ^ k * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) *
              (Real.pi * d₀ ^ 2) ^ (k - 1)) = ((4 : ℝ) ^ k * (n : ℝ) ^ k * (Real.pi * d₀ ^ 2) ^ (k - 1)) *
              Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) := by rw [← h4k]; ring
          rw [hpow4, hk_eq, pow_add, pow_one, pow_add, pow_one, show 1 + (k - 1) - 1 = k - 1 by omega]
          simp only [mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow_sp (by positivity)).trans_eq (by ring)
  calc ((rggMeasure n) _).toReal ≤ _ := hsum_le
    _ ≤ 4 * (n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * (4 * (n : ℝ) * Real.pi * d₀ ^ 2) *
          ∑ k ∈ Finset.Icc 2 (n / 2), (1 / 2 : ℝ) ^ (k - 2) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hk_bound
    _ ≤ 4 * (n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * (4 * (n : ℝ) * Real.pi * d₀ ^ 2) * 2 := by gcongr
    _ = _ := by ring

private lemma split_case2_prob_le {n : ℕ} (_hn : 2 ≤ n) {d₀ r_lo : ℝ} (hd₀ : 0 < d₀) (hr0 : 0 < r_lo)
    (hr4 : r_lo < 1 / 4) (hnr : 1 ≤ (n : ℝ) * Real.pi * r_lo ^ 2)
    (hpi_small : Real.pi * r_lo ^ 2 + (1 / 8) * r_lo ^ 2 / 400 ≤ 1 / 10) (hcov : r_lo / 400 < (5 / 4 : ℝ) ^ n * d₀) :
    ((rggMeasure n) {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      ∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ d₀ < dist (X u₀) (X v₀) ∧ dist (X u₀) (X v₀) ≤ r_lo / 400 ∧
      (∀ w ∈ S, dist (X w) (X u₀) ≤ dist (X u₀) (X v₀)) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)}).toReal ≤
      (500000 : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) / ((n : ℝ) * r_lo * d₀) := by
  have := rggMeasure_isProbabilityMeasure n
  let a : ℕ → ℝ := fun m => (5 / 4 : ℝ) ^ m * d₀
  let Ms : Finset ℕ := (Finset.range n).filter (fun m => a m ≤ r_lo / 400)
  let ev (m : ℕ) (S : Finset (Fin n)) (u₀ v₀ : Fin n) : Set (Fin n → Torus2) :=
    {X | a m < dist (X u₀) (X v₀) ∧ (∀ w ∈ S, dist (X w) (X u₀) ≤ (5 / 4 : ℝ) * a m) ∧
      ∀ v ∉ S, X v ∉ Metric.closedBall (X u₀) r_lo ∪ Metric.closedBall (X v₀) r_lo}
  let slice (m : ℕ) : Set (Fin n → Torus2) :=
    ⋃ k ∈ Finset.Icc 2 (n / 2), ⋃ S ∈ Finset.univ.powersetCard k, ⋃ u₀ ∈ S, ⋃ v₀ ∈ S.erase u₀, ev m S u₀ v₀
  have hsub : {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ d₀ < dist (X u₀) (X v₀) ∧ dist (X u₀) (X v₀) ≤ r_lo / 400 ∧
        (∀ w ∈ S, dist (X w) (X u₀) ≤ dist (X u₀) (X v₀)) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)} ⊆
      ⋃ m ∈ Ms, slice m := by
    rintro X ⟨S, hk2, hkn, u₀, hu₀, v₀, hv₀, hne, hlo, hhi, hmax, hsep⟩
    have hex_m : ∃ m : ℕ, dist (X u₀) (X v₀) ≤ (5 / 4 : ℝ) * a m :=
      ⟨n - 1, by dsimp [a]; rw [← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]; linarith⟩
    let m := Nat.find hex_m; have hm_hi : dist (X u₀) (X v₀) ≤ (5 / 4 : ℝ) * a m := Nat.find_spec hex_m
    have hm_lo : a m < dist (X u₀) (X v₀) := by
      cases hm0 : m with
      | zero => simpa [a, hm0] using hlo
      | succ m' =>
        have hprev : ¬ dist (X u₀) (X v₀) ≤ (5 / 4 : ℝ) * a m' := Nat.find_min hex_m (by change m' < m; omega)
        have ha_succ : a m = (5 / 4 : ℝ) * a m' := by rw [hm0]; simp [a, pow_succ']; ring
        rw [← ha_succ, hm0] at hprev; exact lt_of_not_ge hprev
    have hm_lt : m < n := by
      by_contra hge
      have hp : (5 / 4 : ℝ) ^ n * d₀ ≤ a m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ m)) hd₀.le
      linarith [hm_lo, hhi, hcov, hp]
    simp only [slice, Set.mem_iUnion, exists_prop]
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, by linarith⟩,
      S.card, Finset.mem_Icc.mpr ⟨hk2, hkn⟩, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      u₀, hu₀, v₀, Finset.mem_erase.mpr ⟨hne.symm, hv₀⟩, hm_lo, fun w hw => (hmax w hw).trans hm_hi, fun v hv hmem => by
        simp only [Set.mem_union, Metric.mem_closedBall] at hmem
        exact hmem.elim (fun h => (hsep u₀ hu₀ v hv).not_ge (dist_comm (X u₀) (X v) ▸ h))
          (fun h => (hsep v₀ hv₀ v hv).not_ge (dist_comm (X v₀) (X v) ▸ h))⟩
  have hterm : ∀ m ∈ Ms, ∀ k ∈ Finset.Icc 2 (n / 2), ∀ S ∈ Finset.univ.powersetCard k, ∀ u₀ ∈ S,
      (rggMeasure n) (⋃ v₀ ∈ S.erase u₀, ev m S u₀ v₀) ≤ ENNReal.ofReal (((k - 1 : ℕ) : ℝ) *
        ((1 - (Real.pi * r_lo ^ 2 + (1 / 8 : ℝ) * r_lo * a m)) ^ (n - k) *
          (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1))) := fun m hm k _ S hS u₀ hu₀ => by
    have ham_le : a m ≤ r_lo / 400 := (Finset.mem_filter.mp hm).2
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let lo := Real.pi * r_lo ^ 2 + (1 / 8 : ℝ) * r_lo * a m
    have hlo_nn : 0 ≤ lo := by positivity
    have hlo_le1 : lo ≤ 1 := by dsimp [lo]; nlinarith [hr0, ham_le]
    have hsingle : ∀ v₀ ∈ S.erase u₀, (rggMeasure n) (ev m S u₀ v₀) ≤
        ENNReal.ofReal ((1 - lo) ^ (n - k) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)) := fun v₀ hv₀ => by
      let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using hSk)).symm
      let j₀ := e.symm ⟨u₀, hu₀⟩; let j₁ := e.symm ⟨v₀, (Finset.mem_erase.mp hv₀).2⟩
      have hj₀ : (e j₀).1 = u₀ := congrArg Subtype.val (e.apply_symm_apply ⟨u₀, hu₀⟩)
      have hj₁ : (e j₁).1 = v₀ := congrArg Subtype.val (e.apply_symm_apply ⟨v₀, (Finset.mem_erase.mp hv₀).2⟩)
      let P : (Fin k → Torus2) → Prop :=
        fun Y => a m < dist (Y j₀) (Y j₁) ∧ ∀ i : Fin k, dist (Y i) (Y j₀) ≤ (5 / 4 : ℝ) * a m
      let U : (Fin k → Torus2) → Set Torus2 := fun Y => Metric.closedBall (Y j₀) r_lo ∪ Metric.closedBall (Y j₁) r_lo
      have hmP : MeasurableSet {Y : Fin k → Torus2 | P Y} :=
        (measurableSet_lt measurable_const (measurable_rgg_dist j₀ j₁)).inter <| by
          change MeasurableSet {Y : Fin k → Torus2 | ∀ i : Fin k, dist (Y i) (Y j₀) ≤ (5 / 4 : ℝ) * a m}
          rw [show {Y : Fin k → Torus2 | ∀ i : Fin k, dist (Y i) (Y j₀) ≤ (5 / 4 : ℝ) * a m} =
              ⋂ i, {Y | dist (Y i) (Y j₀) ≤ (5 / 4 : ℝ) * a m} by ext; simp]
          exact MeasurableSet.iInter fun i => measurableSet_le (measurable_rgg_dist i j₀) measurable_const
      have hmU : MeasurableSet {p : (Fin k → Torus2) × Torus2 | p.2 ∈ U p.1} :=
        (measurableSet_le (measurable_snd.dist ((measurable_pi_apply j₀).comp measurable_fst)) measurable_const).union
          (measurableSet_le (measurable_snd.dist ((measurable_pi_apply j₁).comp measurable_fst)) measurable_const)
      have hev_eq : ev m S u₀ v₀ =
          {X : Fin n → Torus2 | P (fun i => X (e i).1) ∧ ∀ v ∉ S, X v ∉ U (fun i => X (e i).1)} := by
        ext X; simp only [Set.mem_ofPred_eq, ev, P, U, hj₀, hj₁]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun i => h2 (e i).1 (e i).2⟩, h3⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun w hw => by simpa using h2 (e.symm ⟨w, hw⟩), h3⟩⟩
      rw [hev_eq, rgg_subset_with_avoid_prob_eq S e P hmP U hmU]
      have hpt_le : ∀ Y : Fin k → Torus2,
          ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U Y)) ^ (n - k)) Y ≤
          ({Y | P Y}).indicator (fun _ => ENNReal.ofReal ((1 - lo) ^ (n - k))) Y := fun Y => by
        by_cases hY : P Y
        · rw [Set.indicator_of_mem (show Y ∈ {Y | P Y} from hY),
            Set.indicator_of_mem (show Y ∈ {Y | P Y} from hY), ENNReal.ofReal_pow (by linarith)]
          refine pow_le_pow_left' ?_ (n - k)
          have hsub_le := tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal (show lo ≤ Real.pi * r_lo ^ 2 +
            (1 / 8 : ℝ) * r_lo * min r_lo (dist (Y j₀) (Y j₁)) by
              dsimp [lo]; gcongr; exact le_min (by linarith) hY.1.le)).trans
            (torusMeas2_two_balls_union_ge_crescent (Y j₀) (Y j₁) hr0.le hr4)) (1 : ℝ≥0∞)
          exact hsub_le.trans_eq (by rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ hlo_nn])
        · rw [Set.indicator_of_notMem (show Y ∉ {Y | P Y} from hY),
            Set.indicator_of_notMem (show Y ∉ {Y | P Y} from hY)]
      calc ∫⁻ Y, ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U Y)) ^ (n - k)) Y
            ∂(Measure.pi fun _ : Fin k => torusMeas2)
          ≤ ENNReal.ofReal ((1 - lo) ^ (n - k)) * (Measure.pi fun _ : Fin k => torusMeas2) {Y | P Y} := by
              rw [← setLIntegral_const, ← lintegral_indicator hmP]; exact lintegral_mono hpt_le
        _ ≤ ENNReal.ofReal ((1 - lo) ^ (n - k)) * ENNReal.ofReal ((Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)) := by
            gcongr; exact (measure_mono (fun _ (h : P _) => h.2)).trans (pi_closedBall_star_le j₀ (by positivity))
        _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hsingle).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem hu₀, hSk, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hsum_m : ∀ m ∈ Ms, ((rggMeasure n) (slice m)).toReal ≤
      (100000 : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) / ((n : ℝ) * r_lo * d₀) * (4 / 5 : ℝ) ^ m :=
    fun m hm => by
      have ham_le : a m ≤ r_lo / 400 := (Finset.mem_filter.mp hm).2; have ham_pos : 0 < a m := by dsimp [a]; positivity
      let lo := Real.pi * r_lo ^ 2 + (1 / 8 : ℝ) * r_lo * a m; have hlo_le10 : lo ≤ 1 / 10 := by dsimp [lo]; nlinarith
      let x := (10 / 9 : ℝ) * (n : ℝ) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2)
      let y := (1 / 8 : ℝ) * (n : ℝ) * r_lo * a m
      have hslice_le := biUnion_powersetCard_u₀_le (slice m) (fun S u₀ => ⋃ v₀ ∈ S.erase u₀, ev m S u₀ v₀)
        (fun k => ((k - 1 : ℕ) : ℝ) * ((1 - lo) ^ (n - k) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by positivity) _))) (Set.Subset.refl _) (hterm m hm)
      have hk_term : ∀ k ∈ Finset.Icc 2 (n / 2), (k : ℝ) * (n.choose k : ℝ) * (((k - 1 : ℕ) : ℝ) *
            ((1 - lo) ^ (n - k) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1))) ≤
          ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) *
            ((10 / 9 : ℝ) * Real.exp (-y) * x) * (x ^ (k - 2) / ((k - 2).factorial : ℝ)) := fun k hk => by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (Nat.div_le_self n 2)
        have hpow10 : (1 - lo) ^ (n - k) ≤ (10 / 9 : ℝ) ^ k *
            (Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * Real.exp (-y)) := by
          have hp := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) (by linarith : (9 / 10 : ℝ) ≤ 1 - lo) k)
            (pow_nonneg (by linarith : 0 ≤ 1 - lo) (n - k))
          rw [← pow_add, show k + (n - k) = n by omega] at hp
          calc (1 - lo) ^ (n - k) = (10 / 9 : ℝ) ^ k * ((9 / 10 : ℝ) ^ k * (1 - lo) ^ (n - k)) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ (10 / 9 : ℝ) ^ k * Real.exp (-((n : ℝ) * lo)) :=
              mul_le_mul_of_nonneg_left (hp.trans (one_sub_pow_le_exp (by positivity) (by linarith) n)) (by positivity)
            _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [lo, y]; ring
        have hpow_fac : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n.choose k : ℝ) *
              ((1 - lo) ^ (n - k) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)) ≤
            ((n : ℝ) ^ k / ((k - 2).factorial : ℝ)) *
              ((10 / 9 : ℝ) ^ k * (Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2) * Real.exp (-y)) *
                (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)) :=
          mul_le_mul (choose_mul_two_le (n := n) hk2) (mul_le_mul_of_nonneg_right hpow10 (by positivity))
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by positivity) _)) (by positivity)
        calc (k : ℝ) * (n.choose k : ℝ) * (((k - 1 : ℕ) : ℝ) *
              ((1 - lo) ^ (n - k) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)))
            = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n.choose k : ℝ) *
                ((1 - lo) ^ (n - k) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1)) := by ring
          _ ≤ _ := hpow_fac
          _ = ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) *
                ((10 / 9 : ℝ) * Real.exp (-y) * x) * (x ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
            have hk0 : k = 2 + (k - 2) := by omega
            have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (k - 2) := by
              rw [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring, ← pow_add, ← hk0]
            have h10k : (10 / 9 : ℝ) ^ k = (10 / 9 : ℝ) * (10 / 9 : ℝ) * (10 / 9 : ℝ) ^ (k - 2) := by
              rw [show (10 / 9 : ℝ) * (10 / 9 : ℝ) = (10 / 9 : ℝ) ^ 2 by ring, ← pow_add, ← hk0]
            have hradk : (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 1) =
                (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) * (Real.pi * ((5 / 4 : ℝ) * a m) ^ 2) ^ (k - 2) := by
              rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
            dsimp only [x]; rw [hnk, h10k, hradk]; simp only [mul_pow]; ring
      have hxy : x ≤ (1 / 8 : ℝ) * y := by
        have h1 : (n : ℝ) * a m ^ 2 ≤ (n : ℝ) * a m * (r_lo / 400) :=
          (mul_le_mul_of_nonneg_left ham_le (by positivity)).trans_eq' (by ring)
        have h2 : Real.pi * ((n : ℝ) * a m ^ 2) ≤ (3.15 : ℝ) * ((n : ℝ) * a m * (r_lo / 400)) :=
          mul_le_mul Real.pi_lt_d2.le h1 (by positivity) (by norm_num)
        calc x = (10 / 9 * 25 / 16 : ℝ) * (Real.pi * ((n : ℝ) * a m ^ 2)) := by dsimp [x]; ring
          _ ≤ (10 / 9 * 25 / 16 : ℝ) * ((3.15 : ℝ) * ((n : ℝ) * a m * (r_lo / 400))) := by gcongr
          _ = ((10 / 9 * 25 / 16 * 3.15 / 400 : ℝ) * 64) * ((1 / 8 : ℝ) * y) := by dsimp [y]; ring
          _ ≤ 1 * ((1 / 8 : ℝ) * y) := by gcongr; norm_num
          _ = _ := one_mul _
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hexp_cube : Real.exp (-(7 / 8 : ℝ) * y) ≤ 6 / ((7 / 8 : ℝ) * y) ^ 3 := by
        have hterm3 : ((7 / 8 : ℝ) * y) ^ 3 / 6 ≤ Real.exp ((7 / 8 : ℝ) * y) := by
          have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (7 / 8 : ℝ) * y) 4
          have h1 := Finset.single_le_sum (f := fun i => ((7 / 8 : ℝ) * y) ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (by norm_num : 3 < 4))
          have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          linarith [h1.trans hs, show ((7 / 8 : ℝ) * y) ^ 3 / (Nat.factorial 3 : ℝ) =
            ((7 / 8 : ℝ) * y) ^ 3 / 6 by rw [h6]]
        rw [show -(7 / 8 : ℝ) * y = -((7 / 8 : ℝ) * y) by ring, Real.exp_neg, ← one_div, le_div_iff₀ (by positivity)]
        calc 1 / Real.exp ((7 / 8 : ℝ) * y) * ((7 / 8 : ℝ) * y) ^ 3
            ≤ 1 / (((7 / 8 : ℝ) * y) ^ 3 / 6) * ((7 / 8 : ℝ) * y) ^ 3 := by gcongr
          _ = 6 := by field_simp [show ((7 / 8 : ℝ) * y) ^ 3 ≠ 0 by positivity]
      have hprod_bound : (10 / 9 : ℝ) * x * Real.exp (x - y) ≤ 100000 / ((n : ℝ) * r_lo * d₀) * (4 / 5 : ℝ) ^ m := by
        have hexp_le : Real.exp (x - y) ≤ 6 / ((7 / 8 : ℝ) * y) ^ 3 :=
          (Real.exp_le_exp.mpr (by linarith)).trans hexp_cube
        have hpi1 := Real.pi_pos; have hpi2 := Real.pi_lt_d2; have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hnr2_inv : ((n : ℝ) * r_lo ^ 2)⁻¹ ≤ Real.pi := by
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith
        have ha_inv : a m ^ 2 / a m ^ 3 = (4 / 5 : ℝ) ^ m / d₀ := by
          have h54 : (5 / 4 : ℝ) ^ m * (4 / 5 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
          dsimp [a]; rw [div_eq_div_iff (by positivity) hd₀.ne']
          calc ((5 / 4 : ℝ) ^ m * d₀) ^ 2 * d₀ =
                ((5 / 4 : ℝ) ^ m * d₀) ^ 2 * d₀ * ((5 / 4 : ℝ) ^ m * (4 / 5 : ℝ) ^ m) := by rw [h54, mul_one]
            _ = _ := by ring
        have hpi_c : ((10 / 9 : ℝ) * 6 / (7 / 8 : ℝ) ^ 3) * (10 / 9 : ℝ) * (25 / 16 : ℝ) *
            Real.pi * 512 * Real.pi ≤ 100000 := by norm_num; nlinarith [mul_nonneg hpi1.le hpi1.le]
        calc (10 / 9 : ℝ) * x * Real.exp (x - y)
            ≤ (10 / 9 : ℝ) * x * (6 / ((7 / 8 : ℝ) * y) ^ 3) := by gcongr
          _ = ((10 / 9 : ℝ) * 6 / (7 / 8 : ℝ) ^ 3) * (10 / 9 : ℝ) * (25 / 16 : ℝ) * Real.pi * 512 *
                ((n : ℝ) * r_lo ^ 2)⁻¹ / ((n : ℝ) * r_lo) * (a m ^ 2 / a m ^ 3) := by dsimp [x, y]; field_simp; ring
          _ ≤ ((10 / 9 : ℝ) * 6 / (7 / 8 : ℝ) ^ 3) * (10 / 9 : ℝ) * (25 / 16 : ℝ) * Real.pi * 512 *
                Real.pi / ((n : ℝ) * r_lo) * ((4 / 5 : ℝ) ^ m / d₀) := by rw [ha_inv]; gcongr
          _ = ((10 / 9 : ℝ) * 6 / (7 / 8 : ℝ) ^ 3) * (10 / 9 : ℝ) * (25 / 16 : ℝ) * Real.pi * 512 * Real.pi /
                ((n : ℝ) * r_lo * d₀) * (4 / 5 : ℝ) ^ m := by ring
          _ ≤ _ := by gcongr
      calc ((rggMeasure n) (slice m)).toReal ≤ _ := hslice_le
        _ ≤ ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) * ((10 / 9 : ℝ) * x * (Real.exp (-y) *
                ∑ k ∈ Finset.Icc 2 (n / 2), x ^ (k - 2) / ((k - 2).factorial : ℝ))) := by
            refine (Finset.sum_le_sum hk_term).trans_eq ?_; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) * ((10 / 9 : ℝ) * x * Real.exp (x - y)) := by
            have hexp_s : Real.exp (-y) * ∑ k ∈ Finset.Icc 2 (n / 2), x ^ (k - 2) / ((k - 2).factorial : ℝ) ≤
                Real.exp (x - y) := by
              calc Real.exp (-y) * _ ≤ Real.exp (-y) * Real.exp x :=
                    mul_le_mul_of_nonneg_left (sum_Icc2_div_fact_le_exp (n := n) (by positivity)) (by positivity)
                _ = Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_s (by positivity)) (by positivity)
        _ ≤ _ := (mul_le_mul_of_nonneg_left hprod_bound (by positivity)).trans_eq (by ring)
  have hfin := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun m _ => measure_ne_top (rggMeasure n) (slice m))
    ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
  rw [ENNReal.toReal_sum (fun m _ => measure_ne_top (rggMeasure n) (slice m))] at hfin
  calc ((rggMeasure n) _).toReal ≤ ∑ m ∈ Ms, ((rggMeasure n) (slice m)).toReal := hfin
    _ ≤ ((100000 : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) / ((n : ℝ) * r_lo * d₀)) *
          ∑ m ∈ Ms, (4 / 5 : ℝ) ^ m := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hsum_m
    _ ≤ ((100000 : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * r_lo ^ 2)) / ((n : ℝ) * r_lo * d₀)) * 5 := by
        gcongr; exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)).trans
          ((geom_sum_le_inv_one_sub (by norm_num) (by norm_num) n).trans (by norm_num))
    _ = _ := by ring

private noncomputable def case3P {k : ℕ} (r_lo : ℝ) (j₀ : Fin k) (Y : Fin k → Torus2) : Prop :=
  (∀ i : Fin k, dist (Y i) (Y j₀) ≤ 300 * r_lo) ∧ ∃ a b : Fin k, r_lo / 400 < dist (Y a) (Y b)

private noncomputable def case3U {k : ℕ} (hk1 : 1 ≤ k) (r_lo : ℝ) (sw : Fin k ≃ Fin k)
    (Y : Fin k → Torus2) : Set Torus2 :=
  (⋃ i : Fin k, Metric.closedBall (Y (sw i)) r_lo) \ torusBox hk1 (fun i => Y (sw i))

private lemma measurableSet_case3P {k : ℕ} (r_lo : ℝ) (j₀ : Fin k) :
    MeasurableSet {Y : Fin k → Torus2 | case3P r_lo j₀ Y} := by
  have hm1 : MeasurableSet {Y : Fin k → Torus2 | ∀ i : Fin k, dist (Y i) (Y j₀) ≤ 300 * r_lo} := by
    rw [show {Y : Fin k → Torus2 | ∀ i : Fin k, dist (Y i) (Y j₀) ≤ 300 * r_lo} =
        ⋂ i, {Y : Fin k → Torus2 | dist (Y i) (Y j₀) ≤ 300 * r_lo} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_rgg_dist i j₀) measurable_const
  have hm2 : MeasurableSet {Y : Fin k → Torus2 | ∃ a b : Fin k, r_lo / 400 < dist (Y a) (Y b)} := by
    rw [show {Y : Fin k → Torus2 | ∃ a b : Fin k, r_lo / 400 < dist (Y a) (Y b)} =
        ⋃ a, ⋃ b, {Y : Fin k → Torus2 | r_lo / 400 < dist (Y a) (Y b)} by ext; simp]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      measurableSet_lt measurable_const (measurable_rgg_dist a b)
  rw [show {Y : Fin k → Torus2 | case3P r_lo j₀ Y} =
      {Y : Fin k → Torus2 | ∀ i : Fin k, dist (Y i) (Y j₀) ≤ 300 * r_lo} ∩
        {Y : Fin k → Torus2 | ∃ a b : Fin k, r_lo / 400 < dist (Y a) (Y b)} by ext Y; simp [case3P]]
  exact hm1.inter hm2

private lemma split_case3_pi_bound {n k : ℕ} (hk1 : 1 ≤ k) {r_lo : ℝ} (hr0 : 0 < r_lo)
    (hr_sm : r_lo < 1 / 2000) (j₀ : Fin k) (sw : Fin k ≃ Fin k) (hsw0 : sw ⟨0, hk1⟩ = j₀) :
    ∫⁻ Y : Fin k → Torus2, ({Y | case3P r_lo j₀ Y}).indicator
        (fun Y => (1 - torusMeas2 (case3U hk1 r_lo sw Y)) ^ (n - k)) Y
        ∂(Measure.pi fun _ : Fin k => torusMeas2) ≤
      ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
        (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) := by
  have hmP := measurableSet_case3P (k := k) r_lo j₀
  have hlo_nn : 0 ≤ (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2 := by positivity
  have hlo_le : (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2 ≤ 1 := by have := Real.pi_lt_d2; nlinarith [hr_sm]
  have hpt_le : ∀ Y : Fin k → Torus2,
      ({Y | case3P r_lo j₀ Y}).indicator (fun Y => (1 - torusMeas2 (case3U hk1 r_lo sw Y)) ^ (n - k)) Y ≤
      ({Y | case3P r_lo j₀ Y}).indicator
        (fun _ => ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k))) Y :=
    fun Y => by
      by_cases hY : Y ∈ {Y | case3P r_lo j₀ Y}
      · rw [Set.indicator_of_mem hY, Set.indicator_of_mem hY, ENNReal.ofReal_pow (by linarith)]
        refine pow_le_pow_left' ?_ (n - k)
        obtain ⟨a, b, hab⟩ := hY.2
        have hbox_le := (torus2_box_collar_area_ge hk1 (fun i => Y (sw i)) hr0 hr_sm
          (fun i => by change dist (Y (sw i)) (Y (sw ⟨0, hk1⟩)) ≤ 300 * r_lo; rw [hsw0]; exact hY.1 (sw i))
          ⟨sw.symm a, sw.symm b, by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab⟩).2.2
        calc 1 - torusMeas2 (case3U hk1 r_lo sw Y)
            ≤ 1 - ENNReal.ofReal ((1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) := tsub_le_tsub_left hbox_le 1
          _ = ENNReal.ofReal (1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) := by
              rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ hlo_nn]
      · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem hY]
  calc ∫⁻ Y, ({Y | case3P r_lo j₀ Y}).indicator
          (fun Y => (1 - torusMeas2 (case3U hk1 r_lo sw Y)) ^ (n - k)) Y
        ∂(Measure.pi fun _ : Fin k => torusMeas2)
      ≤ ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k)) *
          (Measure.pi fun _ : Fin k => torusMeas2) {Y | case3P r_lo j₀ Y} := by
          rw [← setLIntegral_const, ← lintegral_indicator hmP]; exact lintegral_mono hpt_le
    _ ≤ ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k)) *
          ENNReal.ofReal ((Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) := by
        gcongr; exact (measure_mono (fun _ h => h.1)).trans (pi_closedBall_star_le j₀ (by positivity))
    _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]

private lemma measurableSet_case3U {k : ℕ} (hk1 : 1 ≤ k) (r_lo : ℝ) (sw : Fin k ≃ Fin k) :
    MeasurableSet {p : (Fin k → Torus2) × Torus2 | p.2 ∈ case3U hk1 r_lo sw p.1} := by
  let φ : (Fin k → Torus2) × Torus2 → (Fin k → Torus2) × Torus2 := fun p => (fun i => p.1 (sw i), p.2)
  have hφ : Measurable φ :=
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply (sw i)).comp measurable_fst).prodMk measurable_snd
  have hm1 : MeasurableSet {q : (Fin k → Torus2) × Torus2 |
      q.2 ∈ ⋃ i : Fin k, Metric.closedBall (q.1 i) r_lo} := by
    rw [show {q : (Fin k → Torus2) × Torus2 | q.2 ∈ ⋃ i : Fin k, Metric.closedBall (q.1 i) r_lo} =
        ⋃ i, {q | dist q.2 (q.1 i) ≤ r_lo} by ext q; simp [Metric.mem_closedBall]]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le (measurable_snd.dist ((measurable_pi_apply i).comp measurable_fst)) measurable_const
  have hm_pre : MeasurableSet ({q : (Fin k → Torus2) × Torus2 |
      q.2 ∈ ⋃ i : Fin k, Metric.closedBall (q.1 i) r_lo} \
        {q : (Fin k → Torus2) × Torus2 | q.2 ∈ torusBox hk1 q.1}) :=
    hm1.diff (measurableSet_torusBox_prod hk1)
  have heq : {p : (Fin k → Torus2) × Torus2 | p.2 ∈ case3U hk1 r_lo sw p.1} =
      φ ⁻¹' ({q : (Fin k → Torus2) × Torus2 | q.2 ∈ ⋃ i : Fin k, Metric.closedBall (q.1 i) r_lo} \
        {q : (Fin k → Torus2) × Torus2 | q.2 ∈ torusBox hk1 q.1}) := by
    ext p; rfl
  rw [heq]; exact hm_pre.preimage hφ

private lemma split_case3_ev_sub {n k : ℕ} (hk1 : 1 ≤ k) (r_lo : ℝ) (E : Finset (Fin n)) (e : Fin k ≃ E)
    {u₀ : Fin n} (hu₀ : u₀ ∈ E) (j₀ : Fin k) (hj₀_val : (e j₀).1 = u₀) (sw : Fin k ≃ Fin k)
    (hbox_eq : ∀ X : Fin n → Torus2, torusBox hk1 (fun i => X (e (sw i)).1) = torusBoxFinset X u₀ E hu₀) :
    {X : Fin n → Torus2 | (∀ w ∈ E, dist (X w) (X u₀) ≤ 300 * r_lo) ∧
        (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧
        ∀ v ∉ E, X v ∉ (⋃ w ∈ E, Metric.closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀} ⊆
      {X : Fin n → Torus2 | case3P r_lo j₀ (fun a => X (e a).1) ∧
        ∀ v ∉ E, X v ∉ case3U hk1 r_lo sw (fun a => X (e a).1)} :=
  fun X ⟨h1, ⟨a, ha, b, hb, hdiam⟩, h4⟩ => by
    refine ⟨⟨fun i => by dsimp only; rw [hj₀_val]; exact h1 (e i).1 (e i).2,
      e.symm ⟨a, ha⟩, e.symm ⟨b, hb⟩, by
        dsimp only; rw [congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩),
          congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)]; exact hdiam⟩, fun v hv hmem => h4 v hv ?_⟩
    have hun : (⋃ i : Fin k, Metric.closedBall (X (e (sw i)).1) r_lo) =
        ⋃ w ∈ E, Metric.closedBall (X w) r_lo := by
      ext z; simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop]
      exact ⟨fun ⟨i, hi⟩ => ⟨(e (sw i)).1, (e (sw i)).2, hi⟩, fun ⟨w, hw, hwz⟩ => ⟨sw.symm (e.symm ⟨w, hw⟩), by
        rw [Equiv.apply_symm_apply, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)]; exact hwz⟩⟩
    rw [case3U, Set.mem_sdiff, hbox_eq X, hun] at hmem; exact hmem

private lemma split_case3_ev_aux {n k : ℕ} (hk1 : 1 ≤ k) {r_lo : ℝ} (hr0 : 0 < r_lo)
    (hr_sm : r_lo < 1 / 2000) (E : Finset (Fin n)) (e : Fin k ≃ E) {u₀ : Fin n} (hu₀ : u₀ ∈ E)
    (j₀ : Fin k) (hj₀_val : (e j₀).1 = u₀) (sw : Fin k ≃ Fin k) (hsw0 : sw ⟨0, hk1⟩ = j₀)
    (hbox_eq : ∀ X : Fin n → Torus2, torusBox hk1 (fun i => X (e (sw i)).1) = torusBoxFinset X u₀ E hu₀) :
    (rggMeasure n) {X : Fin n → Torus2 | (∀ w ∈ E, dist (X w) (X u₀) ≤ 300 * r_lo) ∧
        (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧
        ∀ v ∉ E, X v ∉ (⋃ w ∈ E, Metric.closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀} ≤
      ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
        (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) := by
  refine (measure_mono (split_case3_ev_sub hk1 r_lo E e hu₀ j₀ hj₀_val sw hbox_eq)).trans ?_
  rw [rgg_subset_with_avoid_prob_eq E e (case3P r_lo j₀) (measurableSet_case3P r_lo j₀)
    (case3U hk1 r_lo sw) (measurableSet_case3U hk1 r_lo sw)]
  exact split_case3_pi_bound hk1 hr0 hr_sm j₀ sw hsw0

private lemma split_case3_ev_core {n k : ℕ} (hk1 : 1 ≤ k) {r_lo : ℝ} (hr0 : 0 < r_lo) (hr_sm : r_lo < 1 / 2000)
    (E : Finset (Fin n)) (e : Fin k ≃ E) {u₀ : Fin n} (hu₀ : u₀ ∈ E) :
    (rggMeasure n) {X : Fin n → Torus2 | (∀ w ∈ E, dist (X w) (X u₀) ≤ 300 * r_lo) ∧
        (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧
        ∀ v ∉ E, X v ∉ (⋃ w ∈ E, Metric.closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀} ≤
      ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
        (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) :=
  split_case3_ev_aux hk1 hr0 hr_sm E e hu₀ (e.symm ⟨u₀, hu₀⟩)
    (congrArg Subtype.val (e.apply_symm_apply ⟨u₀, hu₀⟩))
    (Equiv.swap ⟨0, hk1⟩ (e.symm ⟨u₀, hu₀⟩)) (Equiv.swap_apply_left _ _)
    (fun X => torusBox_perm_eq hk1 X E e hu₀)

private lemma split_case3_ev_le {n k : ℕ} (hk : k ∈ Finset.Icc 2 6) {r_lo : ℝ}
    (hr0 : 0 < r_lo) (hr_sm : r_lo < 1 / 2000)
    (E : Finset (Fin n)) (hE : E ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    {u₀ : Fin n} (hu₀ : u₀ ∈ E) :
    (rggMeasure n) {X : Fin n → Torus2 | (∀ w ∈ E, dist (X w) (X u₀) ≤ 300 * r_lo) ∧
        (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧
        ∀ v ∉ E, X v ∉ (⋃ w ∈ E, Metric.closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀} ≤
      ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
        (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) :=
  split_case3_ev_core (by have := (Finset.mem_Icc.mp hk).1; omega) hr0 hr_sm E
    (Fintype.equivFinOfCardEq (by simpa using (Finset.mem_powersetCard.mp hE).2)).symm hu₀

private lemma split_case3_prob_le {n : ℕ} (_hn : 6 ≤ n) {r_lo : ℝ} (hr0 : 0 < r_lo) (hr_sm : r_lo < 1 / 2000) :
    ((rggMeasure n) {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      ∃ u₀ ∈ S, ∃ v₀ ∈ S, r_lo / 400 < dist (X u₀) (X v₀) ∧
      (∀ w ∈ S, dist (X w) (X u₀) ≤ 300 * r_lo) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)}).toReal ≤
      ∑ k ∈ Finset.Icc 2 6, 6 * (n : ℝ) ^ k * (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1) *
        (1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) := by
  let ev (E : Finset (Fin n)) (u₀ : Fin n) : Set (Fin n → Torus2) :=
    {X | (∀ w ∈ E, dist (X w) (X u₀) ≤ 300 * r_lo) ∧ (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧
      ∃ hu₀ : u₀ ∈ E, ∀ v ∉ E, X v ∉ (⋃ w ∈ E, Metric.closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀}
  have hsub : {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ∃ u₀ ∈ S, ∃ v₀ ∈ S, r_lo / 400 < dist (X u₀) (X v₀) ∧
        (∀ w ∈ S, dist (X w) (X u₀) ≤ 300 * r_lo) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)} ⊆
      ⋃ k ∈ Finset.Icc 2 6, ⋃ E ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ⋃ u₀ ∈ E, ev E u₀ := by
    rintro X ⟨S, _, _, u₀, hu₀, v₀, hv₀, hdiam, hclose, hsep⟩
    have hSne : S.Nonempty := ⟨u₀, hu₀⟩; let P_S : Fin n → Plane2 := fun w => liftPlane2 (X w - X u₀)
    obtain ⟨i0, hi0S, hi0⟩ := Finset.exists_mem_eq_inf' hSne (fun w => (P_S w) 0)
    obtain ⟨i1, hi1S, hi1⟩ := Finset.exists_mem_eq_sup' hSne (fun w => (P_S w) 0)
    obtain ⟨j0, hj0S, hj0⟩ := Finset.exists_mem_eq_inf' hSne (fun w => (P_S w) 1)
    obtain ⟨j1, hj1S, hj1⟩ := Finset.exists_mem_eq_sup' hSne (fun w => (P_S w) 1)
    let E : Finset (Fin n) := {u₀, v₀, i0, i1, j0, j1}
    have hES : E ⊆ S := by
      intro x hx; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hu₀E : u₀ ∈ E := Finset.mem_insert_self _ _
    have hE2 : 2 ≤ E.card := Finset.one_lt_card.mpr ⟨u₀, hu₀E, v₀,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun heq => by rw [heq, dist_self] at hdiam; linarith⟩
    have hE6 : E.card ≤ 6 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <| (Finset.card_insert_le _ _).trans <|
      Nat.succ_le_succ <| (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans (by simp)
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨E.card, Finset.mem_Icc.mpr ⟨hE2, hE6⟩, E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      u₀, hu₀E, fun w hw => hclose w (hES hw), ⟨u₀, hu₀E, v₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      hdiam⟩, hu₀E, fun v hv ⟨hU, hnBox⟩ => ?_⟩
    by_cases hvS : v ∈ S
    · apply hnBox; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (Finset.inf'_le (fun w => liftPlane2 (X w - X u₀) 0) (show i0 ∈ E by simp [E])).trans
          (hi0.symm ▸ Finset.inf'_le (fun w => P_S w 0) hvS)
      · exact (Finset.le_sup' (fun w => P_S w 0) hvS).trans
          (hi1.symm ▸ Finset.le_sup' (fun w => liftPlane2 (X w - X u₀) 0) (show i1 ∈ E by simp [E]))
      · exact (Finset.inf'_le (fun w => liftPlane2 (X w - X u₀) 1) (show j0 ∈ E by simp [E])).trans
          (hj0.symm ▸ Finset.inf'_le (fun w => P_S w 1) hvS)
      · exact (Finset.le_sup' (fun w => P_S w 1) hvS).trans
          (hj1.symm ▸ Finset.le_sup' (fun w => liftPlane2 (X w - X u₀) 1) (show j1 ∈ E by simp [E]))
    · simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hU; obtain ⟨w, hwE, hw⟩ := hU
      exact (hsep w (hES hwE) v hvS).not_ge (dist_comm (X w) (X v) ▸ hw)
  have hterm : ∀ k ∈ Finset.Icc 2 6, ∀ E ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∀ u₀ ∈ E,
      (rggMeasure n) (ev E u₀) ≤ ENNReal.ofReal ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
        (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) := fun k hk E hE u₀ hu₀ =>
    (split_case3_ev_le hk hr0 hr_sm E hE hu₀).trans' (measure_mono fun _ hX => ⟨hX.1, hX.2.1, hX.2.2.2⟩)
  have hsum_le := biUnion_powersetCard_u₀_le _ ev
    (fun k => (1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) * (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1))
    (fun _ _ => mul_nonneg (pow_nonneg (by have := Real.pi_lt_d2; nlinarith [hr_sm]) _) (pow_nonneg (by positivity) _))
    hsub hterm
  refine hsum_le.trans (Finset.sum_le_sum fun k hk => ?_)
  have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  calc (k : ℝ) * (n.choose k : ℝ) * ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
          (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1))
      ≤ 6 * (n : ℝ) ^ k * ((1 - (1 + 1 / 2000 : ℝ) * Real.pi * r_lo ^ 2) ^ (n - k) *
          (Real.pi * (300 * r_lo) ^ 2) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hk6 hch (by positivity) (by norm_num))
          (mul_nonneg (pow_nonneg (by have := Real.pi_lt_d2; nlinarith [hr_sm]) _) (pow_nonneg (by positivity) _))
    _ = _ := by ring
private noncomputable def gridC {n K : ℕ} (hK : 0 < K) (S : Finset (Fin n)) (X : Fin n → Torus2)
    (r_lo : ℝ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun q => ∃ w ∈ S, ∀ i : Fin 2, ‖gridCenter hK q i - X w i‖ ≤ (11 / 20 : ℝ) * r_lo

private lemma cellOf_mem_gridC {n K : ℕ} (hK : 0 < K) {S : Finset (Fin n)} {X : Fin n → Torus2}
    {r_lo : ℝ} (hr0 : 0 < r_lo) (hK_lo : 15 / r_lo ≤ (K : ℝ)) {w : Fin n} (hw : w ∈ S) :
    cellOf hK (X w) ∈ gridC hK S X r_lo := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1K : 1 / (K : ℝ) ≤ r_lo / 15 :=
    (div_le_div_iff₀ hK0 (by norm_num)).mpr (by linarith [(div_le_iff₀ hr0).mp hK_lo])
  have h12K : 1 / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (1 / (K : ℝ)) := by ring
  have h15 : 1 / (2 * (K : ℝ)) ≤ (11 / 20 : ℝ) * r_lo := by linarith
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, fun i => ?_⟩
  rw [norm_sub_rev]
  exact (mem_gridCell_dist_center_le hK (show X w ∈ gridCell hK (cellOf hK (X w)) from rfl) i).trans h15

private lemma gridC_adj_empty {n K : ℕ} (hK : 0 < K) {S : Finset (Fin n)} {X : Fin n → Torus2}
    {r_lo : ℝ} (hr0 : 0 < r_lo) (hK_lo : 15 / r_lo ≤ (K : ℝ))
    (hsep : ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v))
    {q f : Fin K × Fin K} (hq : q ∉ gridC hK S X r_lo) (hf : f ∈ gridC hK S X r_lo)
    (hadj : rookAdj hK q f) : ∀ v : Fin n, X v ∉ gridCell hK q := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1K : 1 / (K : ℝ) ≤ r_lo / 15 :=
    (div_le_div_iff₀ hK0 (by norm_num)).mpr (by linarith [(div_le_iff₀ hr0).mp hK_lo])
  have h12K : 1 / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (1 / (K : ℝ)) := by ring
  obtain ⟨w, hwS, hw⟩ := (Finset.mem_filter.mp hf).2
  intro v hv
  by_cases hvS : v ∈ S
  · exact hq (hv ▸ cellOf_mem_gridC hK hr0 hK_lo hvS)
  · have hcoord : ∀ i : Fin 2, ‖X v i - X w i‖ ≤ (13 / 20 : ℝ) * r_lo := fun i => by
      have h1 := mem_gridCell_dist_center_le hK hv i
      have h2 := gridCenter_rookAdj_dist_le hK hadj i
      have h3 := hw i
      calc ‖X v i - X w i‖ = ‖(X v i - gridCenter hK q i) + (gridCenter hK q i - gridCenter hK f i) +
            (gridCenter hK f i - X w i)‖ := by congr 1; abel
        _ ≤ ‖(X v i - gridCenter hK q i) + (gridCenter hK q i - gridCenter hK f i)‖ +
            ‖gridCenter hK f i - X w i‖ := norm_add_le _ _
        _ ≤ ‖X v i - gridCenter hK q i‖ + ‖gridCenter hK q i - gridCenter hK f i‖ +
            ‖gridCenter hK f i - X w i‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 1 / (2 * (K : ℝ)) + 1 / (K : ℝ) + (11 / 20 : ℝ) * r_lo := add_le_add (add_le_add h1 h2) h3
        _ ≤ (13 / 20 : ℝ) * r_lo := by linarith
    have hsq : dist (X v) (X w) ^ 2 < r_lo ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      have hs0 := pow_le_pow_left₀ (norm_nonneg _) (hcoord 0) 2
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) (hcoord 1) 2
      nlinarith [sq_pos_of_pos hr0]
    exact (hsep w hwS v hvS).not_ge ((le_of_sq_le_sq hsq.le hr0.le).trans' (by rw [dist_comm]))

private lemma gridC_rookAdj_connected {n K : ℕ} (hK : 0 < K) {S : Finset (Fin n)} {X : Fin n → Torus2}
    {r_lo r_hi : ℝ} (hr0 : 0 < r_lo) (hr_sm : r_lo < 1 / 2000) (hK_lo : 15 / r_lo ≤ (K : ℝ))
    (hr_rat : r_hi ≤ (101 / 100 : ℝ) * r_lo)
    (hconn : ((threshGraph X r_hi).induce (S : Set (Fin n))).Connected) :
    ∀ p ∈ gridC hK S X r_lo, ∀ q ∈ gridC hK S X r_lo,
      GridReach (rookAdj hK) (gridC hK S X r_lo) p q := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1K : 1 / (K : ℝ) ≤ r_lo / 15 :=
    (div_le_div_iff₀ hK0 (by norm_num)).mpr (by linarith [(div_le_iff₀ hr0).mp hK_lo])
  have h12K : 1 / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (1 / (K : ℝ)) := by ring
  have hslice : ∀ t : AddCircle (1 : ℝ),
      let A := Finset.univ.filter (fun a : Fin K => ‖gridCenter1 hK a - t‖ ≤ (11 / 20 : ℝ) * r_lo)
      ∀ a ∈ A, ∀ b ∈ A, GridReach (circAdj1 hK) A a b := fun t => by
    intro A
    let φ : Fin K → ℝ := fun x => ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (gridCenter1 hK x - t)).1)
    have hφ_mem : ∀ x, φ x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := fun x =>
      ⟨(AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (gridCenter1 hK x - t)).2.1,
        by linarith [(AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (gridCenter1 hK x - t)).2.2]⟩
    have hφ_coe : ∀ x, ((φ x : ℝ) : AddCircle (1 : ℝ)) = gridCenter1 hK x - t :=
      fun x => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ))).symm_apply_apply _
    have hφ_norm : ∀ x, |φ x| = ‖gridCenter1 hK x - t‖ := fun x => by
      rw [← hφ_coe x]; symm
      simpa [Real.norm_eq_abs] using (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by rw [abs_of_pos zero_lt_one]; exact abs_le.mpr ⟨(hφ_mem x).1.le, (hφ_mem x).2⟩)
    have hφ_inj : ∀ a b, φ a = φ b → a = b := fun a b hab => by
      have h0 : ‖(((a.1 : ℝ) - (b.1 : ℝ)) / (K : ℝ) : AddCircle (1 : ℝ))‖ = 0 := by
        have hc : (((a.1 : ℝ) - (b.1 : ℝ)) / (K : ℝ) : AddCircle (1 : ℝ)) =
            gridCenter1 hK a - gridCenter1 hK b := by
          dsimp [gridCenter1]; rw [← AddCircle.coe_sub]; congr 1; ring
        rw [hc, show gridCenter1 hK a - gridCenter1 hK b = (gridCenter1 hK a - t) - (gridCenter1 hK b - t) by abel,
          ← hφ_coe a, ← hφ_coe b, hab, sub_self, norm_zero]
      rw [AddCircle.norm_eq] at h0; simp only [inv_one, one_mul, mul_one, abs_eq_zero] at h0
      set rz := round (((a.1 : ℝ) - (b.1 : ℝ)) / (K : ℝ))
      have hrz : rz = 0 := by
        by_contra hnz
        have hlt : |((a.1 : ℝ) - (b.1 : ℝ)) / (K : ℝ)| < 1 := by
          rw [abs_div, abs_of_pos hK0, div_lt_one hK0, abs_lt]
          constructor <;> linarith [show (0 : ℝ) ≤ a.1 from Nat.cast_nonneg _,
            show (a.1 : ℝ) < K from Nat.cast_lt.mpr a.2, show (0 : ℝ) ≤ b.1 from Nat.cast_nonneg _,
            show (b.1 : ℝ) < K from Nat.cast_lt.mpr b.2]
        rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ hnz with hneg | hpos <;>
          linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2, h0]
      rw [hrz, Int.cast_zero, sub_zero, div_eq_zero_iff] at h0
      rcases h0 with hdiff | hKz
      · exact Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp hdiff))
      · exact absurd hKz hK0.ne'
    have h1K_pos : (0 : ℝ) < 1 / (K : ℝ) := one_div_pos.mpr hK0
    have hmono : ∀ m : ℕ, ∀ a ∈ A, ∀ b ∈ A, (K : ℝ) * (φ b - φ a) = (m : ℝ) →
        GridReach (circAdj1 hK) A a b := fun m => by
      induction m with
      | zero =>
        intro a _ b hb hm; rw [Nat.cast_zero, mul_eq_zero] at hm
        rw [hφ_inj a b (sub_eq_zero.mp (hm.resolve_left hK0.ne')).symm]; exact .refl hb
      | succ m ih =>
        intro a ha b hb hm
        have ha_bd : |φ a| ≤ (11 / 20 : ℝ) * r_lo := hφ_norm a ▸ (Finset.mem_filter.mp ha).2
        have hb_bd : |φ b| ≤ (11 / 20 : ℝ) * r_lo := hφ_norm b ▸ (Finset.mem_filter.mp hb).2
        have hdiff_pos : 1 / (K : ℝ) ≤ φ b - φ a := by
          have : (1 : ℝ) ≤ (K : ℝ) * (φ b - φ a) := by rw [hm, Nat.cast_succ]; linarith
          exact (div_le_iff₀ hK0).mpr (by linarith)
        have hmem_nxt : φ a + 1 / (K : ℝ) ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
          rcases abs_le.mp ha_bd with ⟨ha1, ha2⟩; rcases abs_le.mp hb_bd with ⟨hb1, hb2⟩
          exact ⟨by linarith, by linarith⟩
        have hφ_nxt : φ (circNext hK a) = φ a + 1 / (K : ℝ) := by
          dsimp [φ]
          have hcoe_nxt : (((φ a + 1 / (K : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
              gridCenter1 hK (circNext hK a) - t := by
            rw [AddCircle.coe_add, hφ_coe a, ← gridCenter1_circNext_eq hK a]; abel
          rw [← hcoe_nxt]
          exact congrArg Subtype.val ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ))).apply_symm_apply
            ⟨φ a + 1 / (K : ℝ), hmem_nxt⟩)
        have hn_mem : circNext hK a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hφ_norm (circNext hK a), hφ_nxt, abs_le]
          rcases abs_le.mp ha_bd with ⟨ha1, _⟩; rcases abs_le.mp hb_bd with ⟨_, hb2⟩
          exact ⟨by linarith, by linarith⟩⟩
        have hm' : (K : ℝ) * (φ b - φ (circNext hK a)) = (m : ℝ) := by
          rw [hφ_nxt, mul_sub, mul_add, mul_div_cancel₀ _ hK0.ne']
          rw [mul_sub, Nat.cast_succ] at hm; linarith
        exact .step ha hn_mem (Or.inl rfl) (ih (circNext hK a) hn_mem b hb hm')
    intro a ha b hb
    have hdiff_int : ∀ x y, ∃ z : ℤ, (K : ℝ) * (φ y - φ x) = (z : ℝ) := fun x y => by
      have h0 : ‖((φ y - φ x - ((y.1 : ℝ) - (x.1 : ℝ)) / (K : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ = 0 := by
        have hc : ((φ y - φ x - ((y.1 : ℝ) - (x.1 : ℝ)) / (K : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [AddCircle.coe_sub, AddCircle.coe_sub, hφ_coe y, hφ_coe x]
          have hd : (((y.1 : ℝ) - (x.1 : ℝ)) / (K : ℝ) : AddCircle (1 : ℝ)) =
              gridCenter1 hK y - gridCenter1 hK x := by
            dsimp [gridCenter1]; rw [← AddCircle.coe_sub]; congr 1; ring
          rw [hd]; abel
        rw [hc, norm_zero]
      rw [AddCircle.norm_eq] at h0; simp only [inv_one, one_mul, mul_one, abs_eq_zero] at h0
      refine ⟨(y.1 : ℤ) - x.1 + (K : ℤ) * round (φ y - φ x - ((y.1 : ℝ) - (x.1 : ℝ)) / (K : ℝ)), ?_⟩
      push_cast
      have hKeq := congrArg ((K : ℝ) * ·) (sub_eq_zero.mp h0)
      rw [mul_sub, mul_div_cancel₀ _ hK0.ne'] at hKeq; linarith
    rcases le_total (φ a) (φ b) with hle | hle
    · obtain ⟨z, hz⟩ := hdiff_int a b
      have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ mul_nonneg hK0.le (sub_nonneg.mpr hle) : (0 : ℝ) ≤ (z : ℝ))
      exact hmono z.toNat a ha b hb (hz.trans (by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]))
    · obtain ⟨z, hz⟩ := hdiff_int b a
      have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ mul_nonneg hK0.le (sub_nonneg.mpr hle) : (0 : ℝ) ≤ (z : ℝ))
      exact (hmono z.toNat b hb a ha (hz.trans (by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]))).symm
        (circAdj1_symm hK)
  let box : Fin n → Finset (Fin K × Fin K) := fun w =>
    Finset.univ.filter fun q => ∀ i : Fin 2, ‖gridCenter hK q i - X w i‖ ≤ (11 / 20 : ℝ) * r_lo
  have hbox_sub : ∀ {w}, w ∈ S → box w ⊆ gridC hK S X r_lo := fun {w} hw q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, (Finset.mem_filter.mp hq).2⟩
  have hbox_conn : ∀ w : Fin n, ∀ p ∈ box w, ∀ q ∈ box w, GridReach (rookAdj hK) (box w) p q := fun w p hp q hq => by
    have h0 := hslice (X w 0) p.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2 0⟩)
      q.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2 0⟩)
    have h1 := hslice (X w 1) p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2 1⟩)
      q.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2 1⟩)
    have mkBox0 : ∀ {a y}, ‖gridCenter1 hK a - X w 0‖ ≤ (11 / 20 : ℝ) * r_lo →
        ‖gridCenter1 hK y - X w 1‖ ≤ (11 / 20 : ℝ) * r_lo → (a, y) ∈ box w := fun ha hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by fin_cases i <;> assumption⟩
    have hp1 : ‖gridCenter1 hK p.2 - X w 1‖ ≤ (11 / 20 : ℝ) * r_lo := (Finset.mem_filter.mp hp).2 1
    have hq0 : ‖gridCenter1 hK q.1 - X w 0‖ ≤ (11 / 20 : ℝ) * r_lo := (Finset.mem_filter.mp hq).2 0
    have hW0 : ∀ a b, GridReach (circAdj1 hK) (Finset.univ.filter fun x => ‖gridCenter1 hK x - X w 0‖ ≤
        (11 / 20 : ℝ) * r_lo) a b → GridReach (rookAdj hK) (box w) (a, p.2) (b, p.2) := by
      intro a b hab; induction hab with
      | refl ha => exact .refl (mkBox0 (Finset.mem_filter.mp ha).2 hp1)
      | step ha hb hx _ ih =>
        exact .step (mkBox0 (Finset.mem_filter.mp ha).2 hp1) (mkBox0 (Finset.mem_filter.mp hb).2 hp1)
          (Or.inl ⟨hx, rfl⟩) ih
    have hW1 : ∀ a b, GridReach (circAdj1 hK) (Finset.univ.filter fun y => ‖gridCenter1 hK y - X w 1‖ ≤
        (11 / 20 : ℝ) * r_lo) a b → GridReach (rookAdj hK) (box w) (q.1, a) (q.1, b) := by
      intro a b hab; induction hab with
      | refl ha => exact .refl (mkBox0 hq0 (Finset.mem_filter.mp ha).2)
      | step ha hb hy _ ih =>
        exact .step (mkBox0 hq0 (Finset.mem_filter.mp ha).2) (mkBox0 hq0 (Finset.mem_filter.mp hb).2)
          (Or.inr ⟨rfl, hy⟩) ih
    exact (hW0 p.1 q.1 h0).trans (hW1 p.2 q.2 h1)
  have hedge : ∀ {u v : Fin n}, u ∈ S → v ∈ S → (threshGraph X r_hi).Adj u v →
      ∃ m ∈ gridC hK S X r_lo, m ∈ box u ∧ m ∈ box v := fun {u v} hu hv huv => by
    let pd : Plane2 := liftPlane2 (X v - X u)
    have hpd_norm : ‖pd‖ ≤ r_hi := by
      rw [← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2, ← dist_eq_norm, dist_comm]
      exact huv.2
    let m : Torus2 := X u + toTorus2 ((1 / 2 : ℝ) • pd)
    have hmu : dist m (X u) ≤ (1 / 2 : ℝ) * r_hi := by
      calc dist m (X u) = dist (toTorus2 ((1 / 2 : ℝ) • pd)) (toTorus2 0) := by
            simp [m, dist_eq_norm, show toTorus2 (0 : Plane2) = 0 from by ext i; simp [toTorus2]]
        _ ≤ dist ((1 / 2 : ℝ) • pd) (0 : Plane2) := dist_toTorus2_le _ _
        _ = (1 / 2 : ℝ) * ‖pd‖ := by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * r_hi := by linarith
    have hmv : dist m (X v) ≤ (1 / 2 : ℝ) * r_hi := by
      have hsub : m - X v = -toTorus2 ((1 / 2 : ℝ) • pd) := by
        have hto : toTorus2 pd = toTorus2 ((1 / 2 : ℝ) • pd) + toTorus2 ((1 / 2 : ℝ) • pd) := by
          have : pd = (1 / 2 : ℝ) • pd + (1 / 2 : ℝ) • pd := by module
          conv_lhs => rw [this]
          ext i; simp [toTorus2, PiLp.add_apply]
        have hXv : X v = X u + toTorus2 pd := by rw [toTorus2_liftPlane2]; abel
        rw [hXv, hto]; dsimp [m]; abel
      calc dist m (X v) = ‖m - X v‖ := dist_eq_norm _ _
        _ = ‖toTorus2 ((1 / 2 : ℝ) • pd)‖ := by rw [hsub, norm_neg]
        _ = dist (toTorus2 ((1 / 2 : ℝ) • pd)) (toTorus2 0) := by
            simp [dist_eq_norm, show toTorus2 (0 : Plane2) = 0 from by ext i; simp [toTorus2]]
        _ ≤ dist ((1 / 2 : ℝ) • pd) (0 : Plane2) := dist_toTorus2_le _ _
        _ = (1 / 2 : ℝ) * ‖pd‖ := by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * r_hi := by linarith
    have hq_mem : ∀ {w : Fin n}, dist m (X w) ≤ (1 / 2 : ℝ) * r_hi → cellOf hK m ∈ box w := fun {w} hmw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        have h1 := mem_gridCell_dist_center_le hK (show m ∈ gridCell hK (cellOf hK m) from rfl) i
        have h2 : ‖m i - X w i‖ ≤ dist m (X w) := by
          simpa [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (m - X w) i
        calc ‖gridCenter hK (cellOf hK m) i - X w i‖ ≤ ‖gridCenter hK (cellOf hK m) i - m i‖ + ‖m i - X w i‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖m i - gridCenter hK (cellOf hK m) i‖ + ‖m i - X w i‖ := by rw [norm_sub_rev]
          _ ≤ 1 / (2 * (K : ℝ)) + (1 / 2 : ℝ) * r_hi := add_le_add h1 (h2.trans hmw)
          _ ≤ (11 / 20 : ℝ) * r_lo := by linarith⟩
    exact ⟨cellOf hK m, hbox_sub hu (hq_mem hmu), hq_mem hmu, hq_mem hmv⟩
  intro p hp q hq
  obtain ⟨u, huS, hpu⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨v, hvS, hqv⟩ := (Finset.mem_filter.mp hq).2
  have hwalk_sub : ∀ a b : ↥(S : Set (Fin n)),
      GridReach (rookAdj hK) (gridC hK S X r_lo) (cellOf hK (X a.1)) (cellOf hK (X b.1)) := fun a b => by
    obtain ⟨w⟩ := hconn a b
    induction w with
    | @nil u => exact .refl (cellOf_mem_gridC hK hr0 hK_lo (Finset.mem_coe.mp u.2))
    | @cons x y z hxy _ ih =>
      obtain ⟨qm, _, hqm_x, hqm_y⟩ := hedge (Finset.mem_coe.mp x.2) (Finset.mem_coe.mp y.2) hxy
      have h1 := GridReach.mono (hbox_sub (Finset.mem_coe.mp x.2))
        (hbox_conn x.1 (cellOf hK (X x.1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          rw [norm_sub_rev]; exact (mem_gridCell_dist_center_le hK rfl i).trans (by linarith)⟩) qm hqm_x)
      have h2 := GridReach.mono (hbox_sub (Finset.mem_coe.mp y.2))
        (hbox_conn y.1 qm hqm_y (cellOf hK (X y.1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          rw [norm_sub_rev]; exact (mem_gridCell_dist_center_le hK rfl i).trans (by linarith)⟩))
      exact (h1.trans h2).trans ih
  have hpu_mem : p ∈ box u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩
  have hcu_mem : cellOf hK (X u) ∈ box u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
    rw [norm_sub_rev]; exact (mem_gridCell_dist_center_le hK rfl i).trans (by linarith)⟩
  have hcv_mem : cellOf hK (X v) ∈ box v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
    rw [norm_sub_rev]; exact (mem_gridCell_dist_center_le hK rfl i).trans (by linarith)⟩
  have hqv_mem : q ∈ box v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩
  exact (GridReach.mono (hbox_sub huS) (hbox_conn u p hpu_mem _ hcu_mem)).trans
    ((hwalk_sub ⟨u, huS⟩ ⟨v, hvS⟩).trans (GridReach.mono (hbox_sub hvS) (hbox_conn v _ hcv_mem q hqv_mem)))

private lemma split_case4_prob_le {n K : ℕ} (_hn : 6 ≤ n) {r_lo r_hi : ℝ} (hr0 : 0 < r_lo)
    (hr_sm : r_lo < 1 / 2000) (_hr_lh : r_lo ≤ r_hi) (hr_rat : r_hi ≤ (101 / 100 : ℝ) * r_lo)
    (hK_lo : 15 / r_lo ≤ (K : ℝ)) (hK_gt : 4000 < K) :
    ((rggMeasure n) {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      ((threshGraph X r_hi).induce (S : Set (Fin n))).Connected ∧
      (∃ u₀ ∈ S, ∃ w ∈ S, 300 * r_lo < dist (X u₀) (X w)) ∧
      ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)}).toReal ≤
      2 * (2 : ℝ) ^ K ^ 2 * (1 / 2 : ℝ) ^ (n / 2) +
      (2 : ℝ) ^ K ^ 2 * (1 - 1 / (8 * (1801 : ℝ) ^ 2)) ^ n +
      (K : ℝ) ^ 2 * ((1801 : ℝ) ^ 2) ^ 900 * (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n := by
  have := rggMeasure_isProbabilityMeasure n
  have hK : 0 < K := by omega
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1K : 1 / (K : ℝ) ≤ r_lo / 15 :=
    (div_le_div_iff₀ hK0 (by norm_num : (0 : ℝ) < 15)).mpr (by linarith [(div_le_iff₀ hr0).mp hK_lo])
  have h12K : 1 / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (1 / (K : ℝ)) := by ring
  let ev4a : Set (Fin n → Torus2) := ⋃ F' : Finset (Fin K × Fin K), ⋃ S' : Finset (Fin n),
    {X | (7 / 8 : ℝ) * (K : ℝ) ^ 2 < (F'.card : ℝ) ∧ S'.card ≤ n / 2 ∧
      ∀ v ∉ S', X v ∉ ⋃ q ∈ F', gridCell hK q}
  let ev4b : Set (Fin n → Torus2) := ⋃ E ∈ Finset.univ.filter (fun E : Finset (Fin K × Fin K) =>
      (K : ℝ) ^ 2 / (8 * (1801 : ℝ) ^ 2) ≤ (E.card : ℝ)),
    {X : Fin n → Torus2 | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q}
  let B900 : (Fin K × Fin K) → Finset (Fin K × Fin K) := fun e₀ =>
    Finset.univ.filter (fun q => lInfLift K e₀ q ≤ 900)
  let ev4c : Set (Fin n → Torus2) := ⋃ e₀ : Fin K × Fin K, ⋃ E ∈ (B900 e₀).powersetCard 900,
    {X : Fin n → Torus2 | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q}
  have hsub : {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X r_hi).induce (S : Set (Fin n))).Connected ∧
        (∃ u₀ ∈ S, ∃ w ∈ S, 300 * r_lo < dist (X u₀) (X w)) ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo < dist (X u) (X v)} ⊆ ev4a ∪ ev4b ∪ ev4c := by
    rintro X ⟨S, _, hSn, hconn, ⟨u₀, hu₀, w, hw, hfar⟩, hsep⟩
    let F := gridC hK S X r_lo
    have hF_conn := gridC_rookAdj_connected hK hr0 hr_sm hK_lo hr_rat hconn
    have hu₀F : cellOf hK (X u₀) ∈ F := cellOf_mem_gridC hK hr0 hK_lo hu₀
    have hwF : cellOf hK (X w) ∈ F := cellOf_mem_gridC hK hr0 hK_lo hw
    by_cases h78 : (7 / 8 : ℝ) * (K : ℝ) ^ 2 < (F.card : ℝ)
    · refine Or.inl (Or.inl ?_); simp only [ev4a, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨F, S, h78, hSn, fun v hv hmem => by
        obtain ⟨q, hqF, hvq⟩ := hmem
        obtain ⟨z, hzS, hz⟩ := (Finset.mem_filter.mp hqF).2
        have hdist : dist (X v) (X z) ^ 2 < r_lo ^ 2 := by
          have hc : ∀ i : Fin 2, ‖X v i - X z i‖ ≤ (13 / 20 : ℝ) * r_lo := fun i => calc
            ‖X v i - X z i‖ = ‖(X v i - gridCenter hK q i) + (gridCenter hK q i - X z i)‖ := by congr 1; abel
            _ ≤ ‖X v i - gridCenter hK q i‖ + ‖gridCenter hK q i - X z i‖ := norm_add_le _ _
            _ ≤ 1 / (2 * (K : ℝ)) + (11 / 20 : ℝ) * r_lo := add_le_add (mem_gridCell_dist_center_le hK hvq i) (hz i)
            _ ≤ (13 / 20 : ℝ) * r_lo := by linarith
          rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2, pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2,
            sq_pos_of_pos hr0]
        exact (hsep z hzS v hv).not_ge ((le_of_sq_le_sq hdist.le hr0.le).trans' (by rw [dist_comm]))⟩
    push Not at h78
    let compFc : (Fin K × Fin K) → Finset (Fin K × Fin K) :=
      fun q => Fᶜ.filter (fun z => GridReach (rookAdj hK) Fᶜ q z)
    let Ebnd : Finset (Fin K × Fin K) := Fᶜ.filter (fun q => ∃ f ∈ F, rookAdj hK q f)
    by_cases hbig : ∃ q₁ ∈ Fᶜ, 1801 ^ 2 < (compFc q₁).card
    · refine Or.inr ?_; obtain ⟨q₁, hq₁, hcard₁⟩ := hbig
      have hcross := GridReach.crosses (· ∈ compFc q₁) (Finset.mem_filter.mpr ⟨hq₁, .refl hq₁⟩)
        (fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hu₀F) (gridAll_rookReach hK q₁ (cellOf hK (X u₀)))
      obtain ⟨e₀, _, f₁, _, he₀f₁, he₀_mem, hf₁_n⟩ := hcross
      have he₀Fc : e₀ ∈ Fᶜ := (Finset.mem_filter.mp he₀_mem).1
      have hf₁F : f₁ ∈ F := by
        by_contra hf₁n
        have hf₁C : f₁ ∈ Fᶜ := Finset.mem_compl.mpr hf₁n
        exact hf₁_n (Finset.mem_filter.mpr ⟨hf₁C, (Finset.mem_filter.mp he₀_mem).2.trans
          (.step he₀Fc hf₁C he₀f₁ (.refl hf₁C))⟩)
      have hcomp_eq : compFc e₀ = compFc q₁ := by
        ext z; simp only [compFc, Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun hz => (Finset.mem_filter.mp he₀_mem).2.trans hz,
          fun hz => ((Finset.mem_filter.mp he₀_mem).2.symm (rookAdj_symm hK)).trans hz⟩
      have hcard_e₀ : (B900 e₀).card < (compFc e₀).card :=
        ((card_lInfLift_ball_le hK e₀ 900).trans (by norm_num)).trans_lt (hcomp_eq ▸ hcard₁)
      obtain ⟨q_out, hq_out_c, hq_out_n⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_e₀
      have hq_out_far : 900 < lInfLift K e₀ q_out := by
        by_contra hle; exact hq_out_n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
      have hfar_F : 900 < lInfLift K e₀ (cellOf hK (X u₀)) ∨ 900 < lInfLift K e₀ (cellOf hK (X w)) := by
        by_contra hboth; push Not at hboth
        have hdist_e0 : ∀ z : Fin n, lInfLift K e₀ (cellOf hK (X z)) ≤ 900 →
            dist (X z) (gridCenter hK e₀) ≤ 1 / (K : ℝ) + √2 * 900 / (K : ℝ) := fun z hz => by
          have ha : dist (X z) (gridCenter hK (cellOf hK (X z))) ≤ 1 / (K : ℝ) := by
            rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
            have h0 := pow_le_pow_left₀ (norm_nonneg _)
              (mem_gridCell_dist_center_le hK (show X z ∈ gridCell hK (cellOf hK (X z)) from rfl) 0) 2
            have h1' := pow_le_pow_left₀ (norm_nonneg _)
              (mem_gridCell_dist_center_le hK (show X z ∈ gridCell hK (cellOf hK (X z)) from rfl) 1) 2
            exact (Real.sqrt_le_sqrt (by nlinarith : ‖X z 0 - gridCenter hK (cellOf hK (X z)) 0‖ ^ 2 +
              ‖X z 1 - gridCenter hK (cellOf hK (X z)) 1‖ ^ 2 ≤ (1 / (K : ℝ)) ^ 2)).trans_eq
              (Real.sqrt_sq (by positivity))
          have hle_c : (lInfLift K e₀ (cellOf hK (X z)) : ℝ) ≤ 900 := by exact_mod_cast hz
          calc dist (X z) (gridCenter hK e₀)
              ≤ dist (X z) (gridCenter hK (cellOf hK (X z))) +
                dist (gridCenter hK (cellOf hK (X z))) (gridCenter hK e₀) := dist_triangle _ _ _
            _ ≤ 1 / (K : ℝ) + √2 * (lInfLift K e₀ (cellOf hK (X z)) : ℝ) / (K : ℝ) :=
                add_le_add ha (dist_gridCenter_le_lInfLift hK e₀ (cellOf hK (X z)))
            _ ≤ 1 / (K : ℝ) + √2 * 900 / (K : ℝ) := by gcongr
        have h1 := hdist_e0 u₀ hboth.1; have h2 := hdist_e0 w hboth.2
        have hsq2 : √2 < 1.42 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        have htr := (dist_triangle_right (X u₀) (X w) (gridCenter hK e₀)).trans (add_le_add h1 h2)
        have hbd : 2 * (1 / (K : ℝ) + √2 * 900 / (K : ℝ)) ≤ 2 * (1 + 1.42 * 900) * (1 / (K : ℝ)) := by
          have : √2 * 900 / (K : ℝ) ≤ 1.42 * 900 * (1 / (K : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hK0.le
          linarith
        linarith [htr, hbd, hfar, h1K]
      obtain ⟨c_far, hc_farF, hc_far_gt⟩ : ∃ c ∈ F, 900 < lInfLift K e₀ c :=
        hfar_F.elim (fun h => ⟨_, hu₀F, h⟩) (fun h => ⟨_, hwF, h⟩)
      have hl0 : lInfLift K e₀ e₀ = 0 := by
        dsimp [lInfLift, liftGrid1]; simp only [sub_self, Int.zero_emod, max_self]; split_ifs <;> omega
      have hf₁_step : lInfLift K e₀ f₁ ≤ 1 := by
        have hst := lInfLift_step_le hK_gt e₀ (by omega) he₀f₁; omega
      have hex_ring : ∀ s ∈ Finset.Icc 1 900, ∃ e_s, lInfLift K e₀ e_s = s ∧ e_s ∈ Fᶜ ∧ ∃ f ∈ F, rookAdj hK e_s f :=
        fun s hs => by
          obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
          let R_s := Finset.univ.filter (fun q : Fin K × Fin K => lInfLift K e₀ q = s)
          have hwalk_u := (Finset.mem_filter.mp hq_out_c).2
          obtain ⟨a, _, u_s, hu_c, hau, ha_lt, hu_ge⟩ := GridReach.crosses (fun q => lInfLift K e₀ q < s)
            (by rw [hl0]; omega) (not_lt.mpr (by omega)) hwalk_u
          have hu_eq : lInfLift K e₀ u_s = s := by
            have := lInfLift_step_le hK_gt e₀ (by omega : lInfLift K e₀ a ≤ 940) hau; omega
          have hv_ex : ∃ v_s ∈ F, lInfLift K e₀ v_s = s := by
            by_cases hlt : lInfLift K e₀ f₁ < s
            · obtain ⟨a', _, v_s, hv_F, hav', ha'_lt, hv_ge⟩ := GridReach.crosses (fun q => lInfLift K e₀ q < s)
                hlt (not_lt.mpr (by omega)) (hF_conn f₁ hf₁F c_far hc_farF)
              exact ⟨v_s, hv_F, by have := lInfLift_step_le hK_gt e₀ (by omega) hav'; omega⟩
            · exact ⟨f₁, hf₁F, by omega⟩
          obtain ⟨v_s, hv_F, hv_eq⟩ := hv_ex
          have hu_R : u_s ∈ R_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq⟩
          have hv_R : v_s ∈ R_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq⟩
          obtain ⟨e_s, he_R, f_s, hf_R, hef, he_Fc, hf_nFc⟩ := GridReach.crosses (· ∈ Fᶜ)
            hu_c (fun h => Finset.mem_compl.mp h hv_F) (lInfLift_ring_connected hK_gt e₀ hs1 hs2 u_s hu_R v_s hv_R)
          exact ⟨e_s, (Finset.mem_filter.mp he_R).2, he_Fc, f_s, by simpa [Finset.mem_compl] using hf_nFc, hef⟩
      choose e_fn he_lift he_Fc he_adj using hex_ring
      let Ering : Finset (Fin K × Fin K) := (Finset.Icc 1 900).attach.image (fun s => e_fn s.1 s.2)
      have hE_inj : Function.Injective (fun s : Finset.Icc 1 900 => e_fn s.1 s.2) := fun s₁ s₂ hEq => by
        dsimp only at hEq; apply Subtype.ext; rw [← he_lift s₁.1 s₁.2, ← he_lift s₂.1 s₂.2, hEq]
      have hE_card : Ering.card = 900 := by
        rw [Finset.card_image_of_injective _ hE_inj, Finset.card_attach, Nat.card_Icc]
      have hE_sub : Ering ⊆ B900 e₀ := fun q hq => by
        obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_lift s hs).le.trans (Finset.mem_Icc.mp hs).2⟩
      simp only [ev4c, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨e₀, Ering, Finset.mem_powersetCard.mpr ⟨hE_sub, hE_card⟩, fun v hv => ?_⟩
      obtain ⟨q, hq, hvq⟩ := hv
      obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨f_s, hf_s, hef⟩ := he_adj s hs
      exact gridC_adj_empty hK hr0 hK_lo hsep (Finset.mem_compl.mp (he_Fc s hs)) hf_s hef v hvq
    · push Not at hbig
      refine Or.inl (Or.inr ?_)
      have hcover : Fᶜ ⊆ Ebnd.biUnion compFc := fun q hq => by
        obtain ⟨a, _, b, _, hab, ha, hb⟩ := GridReach.crosses (· ∈ compFc q) (Finset.mem_filter.mpr ⟨hq, .refl hq⟩)
          (fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hu₀F) (gridAll_rookReach hK q (cellOf hK (X u₀)))
        have haFc : a ∈ Fᶜ := (Finset.mem_filter.mp ha).1
        have ha_reach : GridReach (rookAdj hK) Fᶜ q a := (Finset.mem_filter.mp ha).2
        have hbF : b ∈ F := by
          by_contra hbFc
          have hbC : b ∈ Fᶜ := Finset.mem_compl.mpr hbFc
          exact hb (Finset.mem_filter.mpr ⟨hbC, ha_reach.trans (.step haFc hbC hab (.refl hbC))⟩)
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haFc, b, hbF, hab⟩,
          Finset.mem_filter.mpr ⟨hq, ha_reach.symm (rookAdj_symm hK)⟩⟩
      have hFc_le : (Fᶜ).card ≤ Ebnd.card * 1801 ^ 2 := (Finset.card_le_card hcover).trans <|
        (Finset.card_biUnion_le).trans <| (Finset.sum_le_sum fun q hq =>
          hbig q (Finset.mem_filter.mp hq).1).trans (by rw [Finset.sum_const, smul_eq_mul])
      have hEbnd_ge : (K : ℝ) ^ 2 / (8 * (1801 : ℝ) ^ 2) ≤ (Ebnd.card : ℝ) := by
        have hF_c : (K : ℝ) ^ 2 / 8 ≤ ((Fᶜ).card : ℝ) := by
          have : (Fᶜ).card = K ^ 2 - F.card := by
            rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, sq]
          have hFle : F.card ≤ K ^ 2 := by
            simpa [Fintype.card_prod, Fintype.card_fin, sq] using Finset.card_le_univ F
          rw [this, Nat.cast_sub hFle, Nat.cast_pow]; linarith
        have h1 : (K : ℝ) ^ 2 / 8 ≤ (Ebnd.card : ℝ) * (1801 : ℝ) ^ 2 := by
          exact_mod_cast hF_c.trans (by exact_mod_cast hFc_le)
        rw [div_le_iff₀ (by norm_num)]; linarith
      simp only [ev4b, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨Ebnd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEbnd_ge⟩, fun v hv => by
        obtain ⟨q, hq, hvq⟩ := hv
        obtain ⟨hqFc, f_q, hf_q, hqf⟩ := Finset.mem_filter.mp hq
        exact gridC_adj_empty hK hr0 hK_lo hsep (Finset.mem_compl.mp hqFc) hf_q hqf v hvq⟩
  have hpow_decr : ∀ {p : ℝ} {i j : ℕ}, 0 ≤ p → p ≤ 1 → i ≤ j → p ^ j ≤ p ^ i := fun hp0 hp1 hij => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
  have hev4a : ((rggMeasure n) ev4a).toReal ≤ 2 * (2 : ℝ) ^ K ^ 2 * (1 / 2 : ℝ) ^ (n / 2) := by
    have hm1 : (rggMeasure n) ev4a ≤ ∑ F' : Finset (Fin K × Fin K), ∑ S' : Finset (Fin n),
        if (7 / 8 : ℝ) * (K : ℝ) ^ 2 < (F'.card : ℝ) ∧ S'.card ≤ n / 2
        then ENNReal.ofReal ((1 / 8 : ℝ) ^ (n - n / 2)) else 0 := by
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun F' _ =>
        (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun S' _ => ?_))
      split_ifs with hcond
      · refine (measure_mono (t := {X : Fin n → Torus2 | ∀ v ∉ S', X v ∉ ⋃ q ∈ F', gridCell hK q})
            (fun X hX => hX.2.2)).trans ?_
        rw [pi_avoid_grid_eq hK S' F']
        have hF1 : (F'.card : ℝ) / (K : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀
          (by exact_mod_cast (Finset.card_le_univ F').trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq]))
          (by positivity)
        have hF78 : (7 / 8 : ℝ) ≤ (F'.card : ℝ) / (K : ℝ) ^ 2 :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 2)).mpr (by linarith [hcond.1])
        exact ENNReal.ofReal_le_ofReal <| (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
          (hpow_decr (by norm_num) (by norm_num) (by omega))
      · rw [show {X : Fin n → Torus2 | (7 / 8 : ℝ) * (K : ℝ) ^ 2 < (F'.card : ℝ) ∧ S'.card ≤ n / 2 ∧
            ∀ v ∉ S', X v ∉ ⋃ q ∈ F', gridCell hK q} = ∅ from
            Set.eq_empty_iff_forall_notMem.mpr (fun X hX => hcond ⟨hX.1, hX.2.1⟩), measure_empty]
    have hm_real : ((rggMeasure n) ev4a).toReal ≤ (2 : ℝ) ^ K ^ 2 * (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - n / 2) := by
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
        by split_ifs <;> simp) hm1).trans ?_
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => by split_ifs <;> simp)]
      have hterm_le : ∀ F' : Finset (Fin K × Fin K), (∑ S' : Finset (Fin n),
            (if (7 / 8 : ℝ) * (K : ℝ) ^ 2 < (F'.card : ℝ) ∧ S'.card ≤ n / 2
            then ENNReal.ofReal ((1 / 8 : ℝ) ^ (n - n / 2)) else 0)).toReal ≤
          (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - n / 2) := fun F' => by
        rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
        refine (Finset.sum_le_sum fun S' _ => show (if (7 / 8 : ℝ) * (K : ℝ) ^ 2 < (F'.card : ℝ) ∧ S'.card ≤ n / 2
            then ENNReal.ofReal ((1 / 8 : ℝ) ^ (n - n / 2)) else 0).toReal ≤ (1 / 8 : ℝ) ^ (n - n / 2) by
          split_ifs
          · rw [ENNReal.toReal_ofReal (by positivity)]
          · simp).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      refine (Finset.sum_le_sum fun F' _ => hterm_le F').trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, ← sq,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    have hpow2 : (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - n / 2) ≤ 2 * (1 / 2 : ℝ) ^ (n / 2) := by
      have hn_le : n ≤ 2 * (n / 2) + 1 := by omega
      have h1 : (2 : ℝ) ^ n ≤ 2 * ((2 : ℝ) ^ 2) ^ (n / 2) := calc
        (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * (n / 2) + 1) := pow_le_pow_right₀ (by norm_num) hn_le
        _ = 2 * ((2 : ℝ) ^ 2) ^ (n / 2) := by rw [pow_add, pow_mul, pow_one, mul_comm]
      have h2 : (1 / 8 : ℝ) ^ (n - n / 2) ≤ (1 / 8 : ℝ) ^ (n / 2) :=
        hpow_decr (by norm_num) (by norm_num) (by omega)
      calc (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - n / 2)
          ≤ (2 * ((2 : ℝ) ^ 2) ^ (n / 2)) * (1 / 8 : ℝ) ^ (n / 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * ((2 : ℝ) ^ 2 * (1 / 8 : ℝ)) ^ (n / 2) := by rw [mul_assoc, ← mul_pow]
        _ = _ := by norm_num
    calc ((rggMeasure n) ev4a).toReal ≤ (2 : ℝ) ^ K ^ 2 * ((2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - n / 2)) := by linarith
      _ ≤ (2 : ℝ) ^ K ^ 2 * (2 * (1 / 2 : ℝ) ^ (n / 2)) := by gcongr
      _ = _ := by ring
  have hev4b : ((rggMeasure n) ev4b).toReal ≤ (2 : ℝ) ^ K ^ 2 * (1 - 1 / (8 * (1801 : ℝ) ^ 2)) ^ n := by
    let Fs := Finset.univ.filter (fun E : Finset (Fin K × Fin K) => (K : ℝ) ^ 2 / (8 * (1801 : ℝ) ^ 2) ≤ (E.card : ℝ))
    have hm1 : (rggMeasure n) ev4b ≤ ∑ E ∈ Fs, ENNReal.ofReal ((1 - 1 / (8 * (1801 : ℝ) ^ 2)) ^ n) := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun E hE => ?_)
      have hE_ge := (Finset.mem_filter.mp hE).2
      rw [show {X : Fin n → Torus2 | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q} =
          {X : Fin n → Torus2 | ∀ v ∉ (∅ : Finset (Fin n)), X v ∉ ⋃ q ∈ E, gridCell hK q} by
            ext X; simp only [Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, true_implies],
        pi_avoid_grid_eq hK ∅ E, Finset.card_empty, Nat.sub_zero]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sub_nonneg.mpr ?_) ?_ n)
      · exact div_le_one_of_le₀ (by exact_mod_cast (Finset.card_le_univ E).trans_eq (by simp [sq])) (by positivity)
      · have : 1 / (8 * (1801 : ℝ) ^ 2) ≤ (E.card : ℝ) / (K : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 8 * 1801 ^ 2)).mp hE_ge]
        linarith
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top) hm1).trans ?_
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)]
    have hcard : (Fs.card : ℝ) ≤ (2 : ℝ) ^ K ^ 2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, sq])
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (by norm_num) _)
  have hev4c : ((rggMeasure n) ev4c).toReal ≤
      (K : ℝ) ^ 2 * ((1801 : ℝ) ^ 2) ^ 900 * (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n := by
    have hm1 : (rggMeasure n) ev4c ≤ ∑ e₀ : Fin K × Fin K, ∑ E ∈ (B900 e₀).powersetCard 900,
        ENNReal.ofReal ((1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n) := by
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun e₀ _ =>
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun E hE => ?_))
      rw [show {X : Fin n → Torus2 | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q} =
          {X : Fin n → Torus2 | ∀ v ∉ (∅ : Finset (Fin n)), X v ∉ ⋃ q ∈ E, gridCell hK q} by
            ext X; simp only [Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, true_implies],
        pi_avoid_grid_eq hK ∅ E, Finset.card_empty, Nat.sub_zero, (Finset.mem_powersetCard.mp hE).2]
      rfl
    have hK900 : 0 ≤ 1 - (900 : ℝ) / (K : ℝ) ^ 2 := by
      have : (900 : ℝ) ≤ (K : ℝ) ^ 2 := by
        exact_mod_cast (calc 900 ≤ 4000 * 4000 := by decide
          _ ≤ K * K := Nat.mul_le_mul hK_gt.le hK_gt.le
          _ = K ^ 2 := (sq K).symm)
      exact sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < (K : ℝ) ^ 2)).mpr this)
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.ofReal_ne_top) hm1).trans ?_
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)]
    have hterm : ∀ e₀ : Fin K × Fin K, (∑ E ∈ (B900 e₀).powersetCard 900,
          ENNReal.ofReal ((1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n)).toReal ≤
        ((1801 : ℝ) ^ 2) ^ 900 * (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n := fun e₀ => by
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), Finset.sum_const, nsmul_eq_mul,
        ENNReal.toReal_ofReal (pow_nonneg hK900 _), Finset.card_powersetCard]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hK900 _)
      calc ((B900 e₀).card.choose 900 : ℝ) ≤ ((B900 e₀).card : ℝ) ^ 900 := by exact_mod_cast Nat.choose_le_pow _ _
        _ ≤ ((1801 : ℝ) ^ 2) ^ 900 := pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast (card_lInfLift_ball_le hK e₀ 900).trans (by norm_num)) _
    refine (Finset.sum_le_sum fun e₀ _ => hterm e₀).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, nsmul_eq_mul,
      Nat.cast_pow, mul_assoc]
  have htot := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨measure_ne_top (rggMeasure n) _, measure_ne_top (rggMeasure n) _⟩, measure_ne_top (rggMeasure n) _⟩)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top (rggMeasure n) _, measure_ne_top (rggMeasure n) _⟩)
      (measure_ne_top (rggMeasure n) _),
    ENNReal.toReal_add (measure_ne_top (rggMeasure n) _) (measure_ne_top (rggMeasure n) _)] at htot
  exact htot.trans (add_le_add (add_le_add hev4a hev4b) hev4c)

private noncomputable def splitM900 : ℝ := ((1801 : ℝ) ^ 2) ^ 900

private lemma splitM900_nonneg : 0 ≤ splitM900 := by unfold splitM900; positivity

private lemma rgg_split_component_tendsto_zero (α_lo α_hi : ℝ) (hle : α_lo ≤ α_hi)
    {r_lo r_hi : ℕ → ℝ}
    (hr_lo : ∀ᶠ n in atTop, 0 ≤ r_lo n ∧ Real.pi * (n : ℝ) * (r_lo n) ^ 2 = Real.log n + α_lo)
    (hr_hi : ∀ᶠ n in atTop, 0 ≤ r_hi n ∧ Real.pi * (n : ℝ) * (r_hi n) ^ 2 = Real.log n + α_hi) :
    Tendsto (fun n : ℕ => ((rggMeasure n) {X : Fin n → Torus2 |
      ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}).toReal) atTop (𝓝 0) := by
  let d₀ : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (Real.log (n : ℝ))) / ((n : ℝ) * r_lo n)
  let c4b : ℝ := 1 / (8 * (1801 : ℝ) ^ 2)
  have hc4b_pos : 0 < c4b := by positivity
  let C3 : ℝ := 6 * 5 * (90000 : ℝ) ^ 5
  let C4c : ℝ := 256 * Real.pi * splitM900 * Real.exp (-(11 / 10 : ℝ) * α_lo)
  let B : ℕ → ℝ := fun n =>
    32 * Real.exp (-α_lo) * (Real.pi ^ 2 * Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo)) +
    500000 * Real.exp (-α_lo) / Real.sqrt (Real.sqrt (Real.log (n : ℝ))) +
    C3 * Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * ((2 * Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ (1 / 4000 : ℝ)) +
    (4 * (1 / 2 : ℝ) ^ (n / 4) + (Real.exp (-(c4b / 2))) ^ n + C4c * (n : ℝ) ^ (-(1 / 10 : ℝ)))
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b =>
    ⟨max 0 b ^ 2, fun x hx => (le_max_right 0 b).trans <|
      (Real.sqrt_sq (le_max_left 0 b)).symm.le.trans (Real.sqrt_le_sqrt hx)⟩
  have hsqrt_log_top : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    hsqrt_top.comp hlog_top
  have hsq_div : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt_log_top).const_mul 2)
    · filter_upwards [hlog_top.eventually_ge_atTop (|α_lo| + 1)] with n hn
      have : 0 < Real.log (n : ℝ) + α_lo := by linarith [neg_abs_le α_lo]
      positivity
    · filter_upwards [hlog_top.eventually_ge_atTop (max (2 * |α_lo| + 1) 1)] with n hn
      have hl1 : 1 ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hn
      have hsq : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hden : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) + α_lo := by
        linarith [(le_max_left _ _).trans hn, neg_abs_le α_lo]
      calc Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo)
          ≤ Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hden
        _ = 2 / Real.sqrt (Real.log (n : ℝ)) := by
            rw [div_eq_div_iff (by linarith) hsq.ne']
            nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ))]
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h4th_top := hsqrt_top.comp hsqrt_log_top
    have h1 : Tendsto (fun n : ℕ =>
        32 * Real.exp (-α_lo) * (Real.pi ^ 2 * Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo)))
        atTop (𝓝 0) := by
      simpa using (hsq_div.const_mul (32 * Real.exp (-α_lo) * Real.pi ^ 2)).congr (fun n => by ring)
    have h2 : Tendsto (fun n : ℕ => 500000 * Real.exp (-α_lo) / Real.sqrt (Real.sqrt (Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h4th_top).const_mul (500000 * Real.exp (-α_lo))
    have h3 : Tendsto (fun n : ℕ =>
        C3 * Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * ((2 * Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ (1 / 4000 : ℝ)))
        atTop (𝓝 0) := by
      have hcore := (tendsto_log_pow_div_rpow_zero 5 (by norm_num : (0 : ℝ) < 1 / 4000)).const_mul
        (C3 * Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * 2 ^ 5)
      simpa [mul_pow, mul_div_assoc', mul_assoc] using hcore
    have h4a : Tendsto (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ (n / 4)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => n / 4) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun n hn => by omega⟩
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp hdiv).const_mul 4
    have h4b : Tendsto (fun n : ℕ => (Real.exp (-(c4b / 2))) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    have h4c : Tendsto (fun n : ℕ => C4c * (n : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
      simpa using (nat_rpow_neg_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 10)).const_mul C4c
    simpa [B] using ((h1.add h2).add h3).add ((h4a.add h4b).add h4c)
  have hlog_div_n : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [pow_one, Real.rpow_one] using tendsto_log_pow_div_rpow_zero 1 zero_lt_one
  have hratio : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + α_lo) / (n : ℝ)) atTop (𝓝 0) := by
    have hα : Tendsto (fun n : ℕ => α_lo / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul α_lo
    simpa [add_div] using hlog_div_n.add hα
  have hstep_lim : Tendsto (fun n : ℕ =>
      4 * Real.pi ^ 2 * Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo)) atTop (𝓝 0) := by
    simpa using (hsq_div.const_mul (4 * Real.pi ^ 2)).congr (fun n => by ring)
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hB_lim
  filter_upwards [eventually_ge_atTop 100000, hr_lo, hr_hi,
    hlog_top.eventually_ge_atTop (max (2 * |α_lo| + 100 * |α_hi - α_lo| + 512 * Real.pi / c4b + 10000) 10000),
    hratio.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2000 ^ 2)),
    hstep_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn ⟨hrl0, hrl_eq⟩ ⟨hrh0, hrh_eq⟩ hlog_big hrat_sm hstep_sm
  have := rggMeasure_isProbabilityMeasure n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : (10000 : ℝ) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog_big
  have hlog_big1 : 2 * |α_lo| + 100 * |α_hi - α_lo| + 512 * Real.pi / c4b + 10000 ≤ Real.log (n : ℝ) :=
    (le_max_left _ _).trans hlog_big
  have hlog_lo_ge : 512 * Real.pi / c4b + 10000 ≤ Real.log (n : ℝ) + α_lo := by
    linarith [neg_abs_le α_lo, abs_nonneg α_lo, abs_nonneg (α_hi - α_lo)]
  have hlog_lo_pos : 0 < Real.log (n : ℝ) + α_lo := by linarith [show (0 : ℝ) < 512 * Real.pi / c4b by positivity]
  have hrl_pos : 0 < r_lo n := by
    by_contra h0; have : r_lo n = 0 := le_antisymm (not_lt.mp h0) hrl0
    rw [this] at hrl_eq; simp at hrl_eq; linarith
  have hrl_sm : r_lo n < 1 / 2000 := by
    have hsq : (r_lo n) ^ 2 < (1 / 2000 : ℝ) ^ 2 := by
      have : Real.pi * (r_lo n) ^ 2 = (Real.log (n : ℝ) + α_lo) / (n : ℝ) := by
        rw [eq_div_iff hn_pos.ne']; linarith
      have : Real.pi * (r_lo n) ^ 2 < Real.pi * (1 / 2000 : ℝ) ^ 2 := by
        rw [this]; calc (Real.log (n : ℝ) + α_lo) / (n : ℝ) < Real.pi / 2000 ^ 2 := hrat_sm
          _ = Real.pi * (1 / 2000 : ℝ) ^ 2 := by ring
      nlinarith [Real.pi_pos]
    exact (sq_lt_sq₀ hrl0 (by norm_num)).mp hsq
  have hrl_le_rh : r_lo n ≤ r_hi n := (sq_le_sq₀ hrl0 hrh0).mp (by nlinarith [Real.pi_pos])
  have hrh_rat : r_hi n ≤ (101 / 100 : ℝ) * r_lo n := by
    refine (sq_le_sq₀ hrh0 (by positivity)).mp ?_
    have hdiff : Real.log (n : ℝ) + α_hi ≤ (101 / 100 : ℝ) ^ 2 * (Real.log (n : ℝ) + α_lo) := by
      have hab : α_hi - α_lo ≤ |α_hi - α_lo| := le_abs_self _
      linarith [hab, neg_abs_le α_lo, abs_nonneg α_lo, abs_nonneg (α_hi - α_lo), hlog_big1,
        show (0 : ℝ) < 512 * Real.pi / c4b by positivity]
    have hmul : Real.pi * (n : ℝ) * (r_hi n) ^ 2 ≤ Real.pi * (n : ℝ) * ((101 / 100 : ℝ) * r_lo n) ^ 2 := by
      calc Real.pi * (n : ℝ) * (r_hi n) ^ 2 = Real.log (n : ℝ) + α_hi := hrh_eq
        _ ≤ (101 / 100 : ℝ) ^ 2 * (Real.log (n : ℝ) + α_lo) := hdiff
        _ = (101 / 100 : ℝ) ^ 2 * (Real.pi * (n : ℝ) * (r_lo n) ^ 2) := by rw [hrl_eq]
        _ = Real.pi * (n : ℝ) * ((101 / 100 : ℝ) * r_lo n) ^ 2 := by ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hd0_pos : 0 < d₀ n := by
    dsimp [d₀]; positivity
  have hnr_exp : (n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * (r_lo n) ^ 2) = Real.exp (-α_lo) := by
    have harg : -(n : ℝ) * Real.pi * (r_lo n) ^ 2 = -Real.log (n : ℝ) + (-α_lo) := by linarith [hrl_eq]
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos]; field_simp
  have h4npid : 4 * (n : ℝ) * Real.pi * (d₀ n) ^ 2 =
      4 * Real.pi ^ 2 * Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo) := by
    have hsq_d : (d₀ n) ^ 2 = Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ 2 * (r_lo n) ^ 2) := by
      dsimp [d₀]; rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_pow]
    rw [hsq_d]
    have hrne : (r_lo n) ^ 2 ≠ 0 := by positivity
    have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [← hrl_eq]; field_simp
  let E1 : Set (Fin n → Torus2) := {X | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
    ∃ u₀ ∈ S, (∀ w ∈ S, dist (X w) (X u₀) ≤ d₀ n) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}
  let E2 : Set (Fin n → Torus2) := {X | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
    ∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ d₀ n < dist (X u₀) (X v₀) ∧ dist (X u₀) (X v₀) ≤ r_lo n / 400 ∧
    (∀ w ∈ S, dist (X w) (X u₀) ≤ dist (X u₀) (X v₀)) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}
  let E3 : Set (Fin n → Torus2) := {X | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
    ∃ u₀ ∈ S, ∃ v₀ ∈ S, r_lo n / 400 < dist (X u₀) (X v₀) ∧
    (∀ w ∈ S, dist (X w) (X u₀) ≤ 300 * r_lo n) ∧ ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}
  let E4 : Set (Fin n → Torus2) := {X | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
    ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
    (∃ u₀ ∈ S, ∃ w ∈ S, 300 * r_lo n < dist (X u₀) (X w)) ∧
    ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}
  have hsub4 : {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)} ⊆ (E1 ∪ E2) ∪ (E3 ∪ E4) := by
    rintro X ⟨S, hS2, hSn, hconn, hsep⟩
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v₀, hv₀, hvmax⟩ := Finset.exists_max_image S (fun w => dist (X u₀) (X w)) ⟨u₀, hu₀⟩
    have hmax' : ∀ w ∈ S, dist (X w) (X u₀) ≤ dist (X u₀) (X v₀) := fun w hw => by
      rw [dist_comm]; exact hvmax w hw
    by_cases h1 : dist (X u₀) (X v₀) ≤ d₀ n
    · exact Or.inl (Or.inl ⟨S, hS2, hSn, u₀, hu₀, fun w hw => (hmax' w hw).trans h1, hsep⟩)
    push Not at h1
    by_cases h2 : dist (X u₀) (X v₀) ≤ r_lo n / 400
    · refine Or.inl (Or.inr ⟨S, hS2, hSn, u₀, hu₀, v₀, hv₀, ?_, h1, h2, hmax', hsep⟩)
      intro heq; rw [heq, dist_self] at h1; linarith
    push Not at h2
    by_cases h3 : dist (X u₀) (X v₀) ≤ 300 * r_lo n
    · exact Or.inr (Or.inl ⟨S, hS2, hSn, u₀, hu₀, v₀, hv₀, h2, fun w hw => (hmax' w hw).trans h3, hsep⟩)
    push Not at h3
    exact Or.inr (Or.inr ⟨S, hS2, hSn, hconn, ⟨u₀, hu₀, v₀, hv₀, h3⟩, hsep⟩)
  have htot : ((rggMeasure n) {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}).toReal ≤
      ((rggMeasure n) E1).toReal + ((rggMeasure n) E2).toReal +
        (((rggMeasure n) E3).toReal + ((rggMeasure n) E4).toReal) := by
    have hμ := (measure_mono (μ := rggMeasure n) hsub4).trans <| (measure_union_le _ _).trans <|
      add_le_add (measure_union_le _ _) (measure_union_le _ _)
    have hne : ∀ A B : Set (Fin n → Torus2), (rggMeasure n) A + (rggMeasure n) B ≠ ⊤ := fun _ _ =>
      ENNReal.add_ne_top.mpr ⟨measure_ne_top (rggMeasure n) _, measure_ne_top (rggMeasure n) _⟩
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne _ _, hne _ _⟩) hμ
    rw [ENNReal.toReal_add (hne _ _) (hne _ _),
      ENNReal.toReal_add (measure_ne_top (rggMeasure n) _) (measure_ne_top (rggMeasure n) _),
      ENNReal.toReal_add (measure_ne_top (rggMeasure n) _) (measure_ne_top (rggMeasure n) _)] at htr
    exact htr
  have hc1 : ((rggMeasure n) E1).toReal ≤
      32 * Real.exp (-α_lo) * (Real.pi ^ 2 * Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ) + α_lo)) := by
    have hle1 := split_case1_prob_le (n := n) (by omega) hd0_pos.le hrl0 (by linarith)
      (by have := Real.pi_lt_d2; nlinarith [hrl_sm]) (h4npid ▸ hstep_sm.le)
    calc ((rggMeasure n) E1).toReal ≤ 8 * ((n : ℝ) * Real.exp (-(n : ℝ) * Real.pi * (r_lo n) ^ 2)) *
              (4 * (n : ℝ) * Real.pi * (d₀ n) ^ 2) := by linarith
      _ = _ := by rw [hnr_exp, h4npid]; ring
  have hc2 : ((rggMeasure n) E2).toReal ≤
      500000 * Real.exp (-α_lo) / Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
    have hcov : r_lo n / 400 < (5 / 4 : ℝ) ^ n * d₀ n := by
      have hbern : 1 + (n : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ n := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 4) n
        rwa [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num] at h
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
        have : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
      have hlog_n : Real.log (n : ℝ) + α_lo ≤ 2 * (n : ℝ) := by
        have hln : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
        linarith only [hln, hlog_big1, le_abs_self α_lo, abs_nonneg (α_hi - α_lo),
          show (0 : ℝ) < 512 * Real.pi / c4b by positivity]
      have hmul : (n : ℝ) * r_lo n * (r_lo n / 400) < (n : ℝ) * r_lo n * ((5 / 4 : ℝ) ^ n * d₀ n) := by
        have hlhs : (n : ℝ) * r_lo n * (r_lo n / 400) = (Real.log (n : ℝ) + α_lo) / (400 * Real.pi) := by
          have : (n : ℝ) * (r_lo n) ^ 2 = (Real.log (n : ℝ) + α_lo) / Real.pi := by
            rw [eq_div_iff Real.pi_pos.ne']; linarith only [hrl_eq]
          calc (n : ℝ) * r_lo n * (r_lo n / 400) = ((n : ℝ) * (r_lo n) ^ 2) / 400 := by ring
            _ = _ := by rw [this, div_div, mul_comm]
        have hrhs : (n : ℝ) * r_lo n * ((5 / 4 : ℝ) ^ n * d₀ n) =
            (5 / 4 : ℝ) ^ n * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
          dsimp [d₀]; field_simp
        rw [hlhs, hrhs]
        have h1 : (Real.log (n : ℝ) + α_lo) / (400 * Real.pi) ≤ 2 * (n : ℝ) / 400 := by
          calc (Real.log (n : ℝ) + α_lo) / (400 * Real.pi) ≤ (2 * (n : ℝ)) / (400 * 1) :=
                div_le_div₀ (by positivity) hlog_n (by positivity) (by linarith only [Real.pi_gt_three])
            _ = _ := by ring
        have h2 : 1 + (n : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ n * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) :=
          hbern.trans (le_mul_of_one_le_right (by positivity) hsq1)
        linarith only [h1, h2, hn_pos]
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have hle2 := split_case2_prob_le (n := n) (by omega) hd0_pos hrl_pos (by linarith only [hrl_sm])
      (by rw [mul_comm (n : ℝ) Real.pi, hrl_eq]
          linarith only [hlog_lo_ge, show (0 : ℝ) < 512 * Real.pi / c4b by positivity])
      (by have hpi := Real.pi_lt_d2; nlinarith only [hpi, hrl_sm, hrl0]) hcov
    have hden : (n : ℝ) * r_lo n * d₀ n = Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
      dsimp [d₀]; field_simp
    rwa [hnr_exp, hden] at hle2
  have hc3 : ((rggMeasure n) E3).toReal ≤
      C3 * Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * ((2 * Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ (1 / 4000 : ℝ)) := by
    have hle3 := split_case3_prob_le (n := n) (by omega) hrl_pos hrl_sm
    refine hle3.trans ?_
    have hterm : ∀ k ∈ Finset.Icc 2 6,
        6 * (n : ℝ) ^ k * (Real.pi * (300 * r_lo n) ^ 2) ^ (k - 1) *
          (1 - (1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2) ^ (n - k) ≤
        6 * (90000 : ℝ) ^ 5 * Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) *
          ((2 * Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ (1 / 4000 : ℝ)) := fun k hk => by
      obtain ⟨hk2, hk6⟩ := Finset.mem_Icc.mp hk
      have hpow_n : (n : ℝ) ^ k * (Real.pi * (300 * r_lo n) ^ 2) ^ (k - 1) =
          (n : ℝ) * (90000 : ℝ) ^ (k - 1) * (Real.log (n : ℝ) + α_lo) ^ (k - 1) := by
        rw [show (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        rw [mul_assoc, ← mul_pow]
        have : (n : ℝ) * (Real.pi * (300 * r_lo n) ^ 2) = 90000 * (Real.log (n : ℝ) + α_lo) := by
          linarith only [hrl_eq]
        rw [this, mul_pow, mul_assoc]
      have hexp_le : (1 - (1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2) ^ (n - k) ≤
          Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * (n : ℝ) ^ (-(1 + 1 / 4000 : ℝ)) := by
        have ha1 : (1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2 ≤ 1 := by
          have hpi := Real.pi_lt_d2; nlinarith only [hpi, hrl_sm, hrl0]
        refine (one_sub_pow_le_exp (by positivity) ha1 (n - k)).trans ?_
        have hnk : (1 + 1 / 4000 : ℝ) * (n : ℝ) ≤ (1 + 1 / 2000 : ℝ) * ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
          have hn' : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hk', hn']
        have hex : -(((n - k : ℕ) : ℝ) * ((1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2)) ≤
            -(1 + 1 / 4000 : ℝ) * (Real.log (n : ℝ) + α_lo) := by
          have h1 : (1 + 1 / 4000 : ℝ) * (Real.log (n : ℝ) + α_lo) ≤
              ((n - k : ℕ) : ℝ) * ((1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2) := by
            rw [← hrl_eq]
            have hpr : 0 ≤ Real.pi * (r_lo n) ^ 2 := by positivity
            have := mul_le_mul_of_nonneg_right hnk hpr
            linarith only [this]
          linarith only [h1]
        calc Real.exp (-(((n - k : ℕ) : ℝ) * ((1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2)))
            ≤ Real.exp (-(1 + 1 / 4000 : ℝ) * (Real.log (n : ℝ) + α_lo)) := Real.exp_le_exp.mpr hex
          _ = Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * Real.exp (-(1 + 1 / 4000 : ℝ) * Real.log (n : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * (n : ℝ) ^ (-(1 + 1 / 4000 : ℝ)) := by
              rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      have hlog_le2 : Real.log (n : ℝ) + α_lo ≤ 2 * Real.log (n : ℝ) := by
        linarith only [le_abs_self α_lo, abs_nonneg α_lo, hlog_big1, abs_nonneg (α_hi - α_lo),
          show (0 : ℝ) < 512 * Real.pi / c4b by positivity]
      have hlog_pow : (Real.log (n : ℝ) + α_lo) ^ (k - 1) ≤ (2 * Real.log (n : ℝ)) ^ 5 := calc
        (Real.log (n : ℝ) + α_lo) ^ (k - 1) ≤ (2 * Real.log (n : ℝ)) ^ (k - 1) :=
          pow_le_pow_left₀ hlog_lo_pos.le hlog_le2 (k - 1)
        _ ≤ (2 * Real.log (n : ℝ)) ^ 5 := pow_le_pow_right₀ (by linarith only [hlog_ge1]) (by omega)
      have h90 : (90000 : ℝ) ^ (k - 1) ≤ (90000 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-(1 + 1 / 4000 : ℝ)) = ((n : ℝ) ^ (1 / 4000 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; congr 1; ring
      have h1m : 0 ≤ 1 - (1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2 := by
        have hpi := Real.pi_lt_d2; nlinarith only [hpi, hrl_sm, hrl0]
      calc 6 * (n : ℝ) ^ k * (Real.pi * (300 * r_lo n) ^ 2) ^ (k - 1) *
              (1 - (1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2) ^ (n - k)
          = 6 * ((n : ℝ) * (90000 : ℝ) ^ (k - 1) * (Real.log (n : ℝ) + α_lo) ^ (k - 1)) *
              (1 - (1 + 1 / 2000 : ℝ) * Real.pi * (r_lo n) ^ 2) ^ (n - k) := by rw [mul_assoc 6, hpow_n]
        _ ≤ 6 * ((n : ℝ) * (90000 : ℝ) ^ 5 * (2 * Real.log (n : ℝ)) ^ 5) *
              (Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) * (n : ℝ) ^ (-(1 + 1 / 4000 : ℝ))) :=
            mul_le_mul (by gcongr) hexp_le (pow_nonneg h1m _) (by positivity)
        _ = 6 * (90000 : ℝ) ^ 5 * Real.exp (-(1 + 1 / 4000 : ℝ) * α_lo) *
              ((2 * Real.log (n : ℝ)) ^ 5 * ((n : ℝ) * (n : ℝ) ^ (-(1 + 1 / 4000 : ℝ)))) := by ring
        _ = _ := by rw [hn_rpow, ← div_eq_mul_inv ((2 * Real.log (n : ℝ)) ^ 5)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((6 + 1 - 2 : ℕ) : ℝ) = 5 := by norm_num
    rw [this]; dsimp [C3]; ring_nf; rfl
  have hc4 : ((rggMeasure n) E4).toReal ≤
      4 * (1 / 2 : ℝ) ^ (n / 4) + (Real.exp (-(c4b / 2))) ^ n + C4c * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
    set K := Nat.ceil (15 / r_lo n)
    have hK_lo : 15 / r_lo n ≤ (K : ℝ) := Nat.le_ceil _
    have hK_gt : 4000 < K := by
      have : (30000 : ℝ) < (K : ℝ) :=
        ((lt_div_iff₀ hrl_pos).mpr (by linarith only [hrl_sm])).trans_le hK_lo
      exact_mod_cast (by linarith only [this] : (4000 : ℝ) < (K : ℝ))
    have hK_le : (K : ℝ) ≤ 16 / r_lo n := by
      have hlt : (K : ℝ) < 15 / r_lo n + 1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 15 / r_lo n)
      have h1 : (1 : ℝ) ≤ 1 / r_lo n := (le_div_iff₀ hrl_pos).mpr (by linarith only [hrl_sm])
      have h15 : 15 / r_lo n + 1 / r_lo n = 16 / r_lo n := by ring
      linarith only [hlt, h1, h15]
    have hK2_le : (K : ℝ) ^ 2 ≤ 256 * Real.pi * (n : ℝ) / (Real.log (n : ℝ) + α_lo) := by
      have hr2 : (r_lo n) ^ 2 = (Real.log (n : ℝ) + α_lo) / (Real.pi * (n : ℝ)) := by
        rw [eq_div_iff (by positivity)]; linarith only [hrl_eq]
      calc (K : ℝ) ^ 2 ≤ (16 / r_lo n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
        _ = 256 / (r_lo n) ^ 2 := by rw [div_pow]; norm_num
        _ = 256 * Real.pi * (n : ℝ) / (Real.log (n : ℝ) + α_lo) := by rw [hr2]; field_simp
    have hK2_n4 : K ^ 2 ≤ n / 4 := by
      have h1 : (K : ℝ) ^ 2 ≤ (n : ℝ) / 10 := by
        refine hK2_le.trans ?_
        rw [div_le_div_iff₀ hlog_lo_pos (by norm_num)]
        have hpi := Real.pi_lt_d2
        nlinarith only [hpi, hlog_lo_ge, hn_pos, show (0 : ℝ) < 512 * Real.pi / c4b by positivity]
      have h2 : (K ^ 2 : ℕ) ≤ n / 4 := by
        have hlt : ((K ^ 2 : ℕ) : ℝ) < ((n / 4 + 1 : ℕ) : ℝ) := by
          have hdiv : (n : ℝ) / 4 ≤ ((n / 4 + 1 : ℕ) : ℝ) := by
            have : n ≤ 4 * (n / 4 + 1) := by omega
            have : (n : ℝ) ≤ 4 * ((n / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith only [this]
          push_cast at hdiv ⊢; linarith only [h1, hdiv, hn_pos]
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
      exact h2
    have h4a : 2 * (2 : ℝ) ^ K ^ 2 * (1 / 2 : ℝ) ^ (n / 2) ≤ 4 * (1 / 2 : ℝ) ^ (n / 4) := by
      have h2le : (2 : ℝ) ^ K ^ 2 ≤ (2 : ℝ) ^ (n / 4) := pow_le_pow_right₀ (by norm_num) hK2_n4
      have hsplit : n / 2 = n / 4 + (n / 2 - n / 4) := by omega
      have hsub_ge : n / 4 ≤ (n / 2 - n / 4) + 1 := by omega
      have hdec : (1 / 2 : ℝ) ^ (n / 2 - n / 4) ≤ 2 * (1 / 2 : ℝ) ^ (n / 4) := by
        have : (1 / 2 : ℝ) ^ (n / 4) ≥ (1 / 2 : ℝ) ^ ((n / 2 - n / 4) + 1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsub_ge; rw [hd, pow_add]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        rw [pow_succ] at this; linarith only [this]
      calc 2 * (2 : ℝ) ^ K ^ 2 * (1 / 2 : ℝ) ^ (n / 2)
          ≤ 2 * (2 : ℝ) ^ (n / 4) * (1 / 2 : ℝ) ^ (n / 2) := by gcongr
        _ = 2 * ((2 : ℝ) * (1 / 2 : ℝ)) ^ (n / 4) * (1 / 2 : ℝ) ^ (n / 2 - n / 4) := by
            conv_lhs => rw [hsplit, pow_add]
            rw [mul_pow]; ring
        _ = 2 * (1 / 2 : ℝ) ^ (n / 2 - n / 4) := by norm_num
        _ ≤ 4 * (1 / 2 : ℝ) ^ (n / 4) := by linarith only [hdec]
    have h4b : (2 : ℝ) ^ K ^ 2 * (1 - c4b) ^ n ≤ (Real.exp (-(c4b / 2))) ^ n := by
      have hK_c : (K : ℝ) ^ 2 ≤ (c4b / 2) * (n : ℝ) := by
        refine hK2_le.trans ?_; rw [div_le_iff₀ hlog_lo_pos]
        have hlo : 512 * Real.pi / c4b ≤ Real.log (n : ℝ) + α_lo := by linarith only [hlog_lo_ge]
        have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (c4b / 2) * (n : ℝ) by positivity)
        have hsimp : (c4b / 2) * (n : ℝ) * (512 * Real.pi / c4b) = 256 * Real.pi * (n : ℝ) := by
          field_simp; ring
        linarith only [hmul, hsimp]
      have h2exp : (2 : ℝ) ^ K ^ 2 ≤ Real.exp ((K : ℝ) ^ 2) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ K ^ 2 ≤ (Real.exp 1) ^ K ^ 2 := pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp ((K : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have h1c : (1 - c4b) ^ n ≤ Real.exp (-((n : ℝ) * c4b)) :=
        one_sub_pow_le_exp hc4b_pos.le (by dsimp [c4b]; norm_num) n
      calc (2 : ℝ) ^ K ^ 2 * (1 - c4b) ^ n ≤ Real.exp ((K : ℝ) ^ 2) * Real.exp (-((n : ℝ) * c4b)) :=
            mul_le_mul h2exp h1c (pow_nonneg (by dsimp [c4b]; norm_num) _) (Real.exp_nonneg _)
        _ = Real.exp ((K : ℝ) ^ 2 - (n : ℝ) * c4b) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(c4b / 2) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hK_c])
        _ = (Real.exp (-(c4b / 2))) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h4c : (K : ℝ) ^ 2 * ((1801 : ℝ) ^ 2) ^ 900 * (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n ≤
        C4c * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
      have hK_gt_r : (900 : ℝ) ≤ (K : ℝ) ^ 2 := by
        have h4 : (4000 : ℝ) < (K : ℝ) := by exact_mod_cast hK_gt
        nlinarith only [h4]
      have h900_ge : (11 / 10 : ℝ) * (Real.log (n : ℝ) + α_lo) ≤ (n : ℝ) * ((900 : ℝ) / (K : ℝ) ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        have h1 : (11 / 10 : ℝ) * (Real.log (n : ℝ) + α_lo) * (K : ℝ) ^ 2 ≤
            (11 / 10 : ℝ) * (256 * Real.pi * (n : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hK2_le (show 0 ≤ (11 / 10 : ℝ) * (Real.log (n : ℝ) + α_lo) by positivity)
          have hsimp : (11 / 10 : ℝ) * (Real.log (n : ℝ) + α_lo) *
              (256 * Real.pi * (n : ℝ) / (Real.log (n : ℝ) + α_lo)) = (11 / 10 : ℝ) * (256 * Real.pi * (n : ℝ)) := by
            field_simp
          linarith only [hm, hsimp]
        have hpi := Real.pi_lt_d2
        nlinarith only [h1, hpi, hn_pos]
      have hpow_le : (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n ≤
          Real.exp (-(11 / 10 : ℝ) * α_lo) * (n : ℝ) ^ (-(11 / 10 : ℝ)) := by
        refine (one_sub_pow_le_exp (by positivity) ((div_le_one (by positivity)).mpr hK_gt_r) n).trans ?_
        calc Real.exp (-((n : ℝ) * ((900 : ℝ) / (K : ℝ) ^ 2)))
            ≤ Real.exp (-(11 / 10 : ℝ) * (Real.log (n : ℝ) + α_lo)) :=
              Real.exp_le_exp.mpr (by linarith only [h900_ge])
          _ = Real.exp (-(11 / 10 : ℝ) * α_lo) * Real.exp (-(11 / 10 : ℝ) * Real.log (n : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp (-(11 / 10 : ℝ) * α_lo) * (n : ℝ) ^ (-(11 / 10 : ℝ)) := by
              rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      have hK2_n : (K : ℝ) ^ 2 ≤ 256 * Real.pi * (n : ℝ) := hK2_le.trans
        (div_le_self (by positivity) (by linarith only [hlog_lo_ge, show (0 : ℝ) < 512 * Real.pi / c4b by positivity]))
      have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-(11 / 10 : ℝ)) = (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; congr 1; norm_num
      calc (K : ℝ) ^ 2 * ((1801 : ℝ) ^ 2) ^ 900 * (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n
          = (K : ℝ) ^ 2 * splitM900 * (1 - (900 : ℝ) / (K : ℝ) ^ 2) ^ n := rfl
        _ ≤ (256 * Real.pi * (n : ℝ)) * splitM900 *
              (Real.exp (-(11 / 10 : ℝ) * α_lo) * (n : ℝ) ^ (-(11 / 10 : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hK2_n splitM900_nonneg) hpow_le
              (pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hK_gt_r)) _)
              (mul_nonneg (by positivity) splitM900_nonneg)
        _ = C4c * ((n : ℝ) * (n : ℝ) ^ (-(11 / 10 : ℝ))) := by dsimp [C4c]; ring
        _ = C4c * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by rw [hn_rpow]
    have hle4 := split_case4_prob_le (n := n) (K := K) (by omega) hrl_pos hrl_sm hrl_le_rh hrh_rat hK_lo hK_gt
    exact hle4.trans (add_le_add (add_le_add h4a h4b) h4c)
  exact (htot.trans (add_le_add (add_le_add hc1 hc2) (add_le_add hc3 hc4))).trans_eq (by dsimp [B]; abel)

private lemma measurableSet_rgg_minDeg_eq_conn {n : ℕ} (hn : 2 ≤ n) :
    MeasurableSet {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X} := by
  have heq : {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}ᶜ =
      ⋃ a : Fin n, ⋃ b ∈ (Finset.univ : Finset (Fin n)).erase a,
        ((⋂ u : Fin n, ⋃ v ∈ (Finset.univ : Finset (Fin n)).erase u,
            {X : Fin n → Torus2 | dist (X u) (X v) ≤ dist (X a) (X b)}) ∩
          (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.Nonempty ∧ S ≠ Finset.univ),
            ⋂ u ∈ S, ⋂ v ∈ Sᶜ, {X : Fin n → Torus2 | dist (X a) (X b) < dist (X u) (X v)})) := by
    ext X; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, Finset.mem_compl]
    have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
    constructor
    · intro hne
      have hlt : minDegOneThreshold X < connThreshold X :=
        lt_of_le_of_ne (minDegOneThreshold_le_connThreshold X hV) hne
      have hmem_pair : ∃ a b : Fin n, b ≠ a ∧ dist (X a) (X b) = minDegOneThreshold X := by
        classical
        have hneV : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hne_er : ∀ u : Fin n, ((Finset.univ : Finset (Fin n)).erase u).Nonempty := fun u => by
          have : 1 < (Finset.univ : Finset (Fin n)).card := by simpa using (by omega : 1 < n)
          exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega)
        obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' hneV
          (fun u => (Finset.univ.erase u).inf' (hne_er u) (fun v => dist (X u) (X v)))
        obtain ⟨v, hv_er, hv_eq⟩ := Finset.exists_mem_eq_inf' (hne_er u) (fun v => dist (X u) (X v))
        refine ⟨u, v, (Finset.mem_erase.mp hv_er).1, ?_⟩
        unfold minDegOneThreshold; simp only [hV, ↓reduceDIte]
        convert hv_eq.symm.trans hu_eq.symm using 2; congr 1; ext z; simp
      obtain ⟨a, b, hba, hab_eq⟩ := hmem_pair
      refine ⟨a, b, hba, fun u => ?_, ?_⟩
      · obtain ⟨v, hv⟩ := (threshGraph_minDeg_pos_iff_ge_minDegOneThreshold X hV (minDegOneThreshold X)).mpr le_rfl u
        exact ⟨v, hv.ne.symm, hab_eq.symm ▸ hv.2⟩
      · obtain ⟨S, hS2, hSn, _, hsep⟩ := penrose97_mst_ne_minDegOne_imp_component_ge_two hV le_rfl hlt
        refine ⟨S, ⟨Finset.card_pos.mp (by omega), fun hu => ?_⟩, fun u hu v hv => hab_eq.symm ▸ hsep u hu v hv⟩
        rw [hu, Finset.card_univ, Fintype.card_fin] at hSn; omega
    · rintro ⟨a, b, _, hdeg, S, ⟨⟨x, hx⟩, hSnu⟩, hcut⟩ heq
      have hmin_le : minDegOneThreshold X ≤ dist (X a) (X b) :=
        (threshGraph_minDeg_pos_iff_ge_minDegOneThreshold X hV _).mp fun u =>
          let ⟨v, hvu, huv⟩ := hdeg u; ⟨v, hvu.symm, huv⟩
      have hconn : (threshGraph X (dist (X a) (X b))).Connected :=
        (threshGraph_connected_iff_ge_connThreshold X hV _).mpr (heq ▸ hmin_le)
      obtain ⟨y, hy⟩ : ∃ y : Fin n, y ∉ S := by
        by_contra hall; push Not at hall; exact hSnu (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨w⟩ := hconn x y
      obtain ⟨u, v, huv, hu, hv⟩ := walk_crosses_partition (· ∈ S) hx hy w
      exact (hcut u hu v hv).not_ge huv.2
  rw [← MeasurableSet.compl_iff, heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.biUnion (Finset.countable_toSet _) fun b _ =>
    (MeasurableSet.iInter fun u => MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
      measurableSet_le (measurable_rgg_dist u v) (measurable_rgg_dist a b)).inter
    (MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ =>
      MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        MeasurableSet.biInter (Finset.countable_toSet _) fun v _ =>
          measurableSet_lt (measurable_rgg_dist a b) (measurable_rgg_dist u v))

/-- **Penrose '97 Threshold Coincidence (`ℙ(M_n = C_n) → 1`):** on the flat `2`-torus `𝕋^2`,
the minimum-degree-one threshold `minDegOneThreshold` and the connectivity threshold `connThreshold`
coincide with probability tending to `1` as `n → ∞`. -/
theorem penrose97_connThreshold_eq_minDegOne_tendsto_one :
    Tendsto (fun n : ℕ => ((rggMeasure n)
      {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}).toReal) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let α₁ : ℝ := -(Real.log (max 1 (Real.log (4 / ε)) + 1) + 1)
  let α₂ : ℝ := Real.log (4 / ε + 1) + 1
  have hα₁₂ : α₁ ≤ α₂ := by
    have h1 : 0 ≤ Real.log (max 1 (Real.log (4 / ε)) + 1) :=
      Real.log_nonneg (by linarith [le_max_left 1 (Real.log (4 / ε))])
    have h2 : 0 ≤ Real.log (4 / ε + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) < 4 / ε by positivity])
    dsimp [α₁, α₂]; linarith
  have hexp_lo : Real.exp (-Real.exp (-α₁)) < ε / 4 := by
    have h1 : Real.log (4 / ε) < Real.exp (-α₁) := by
      have harg : -α₁ = Real.log (max 1 (Real.log (4 / ε)) + 1) + 1 := by dsimp [α₁]; ring
      rw [harg, Real.exp_add, Real.exp_log (by linarith [le_max_left 1 (Real.log (4 / ε))])]
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hmax : Real.log (4 / ε) < max 1 (Real.log (4 / ε)) + 1 := by linarith [le_max_right 1 (Real.log (4 / ε))]
      nlinarith [le_max_left 1 (Real.log (4 / ε))]
    calc Real.exp (-Real.exp (-α₁)) < Real.exp (-Real.log (4 / ε)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (4 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 4 := by field_simp
  have hexp_hi : 1 - Real.exp (-Real.exp (-α₂)) < ε / 4 := by
    have h1 : Real.exp (-α₂) < ε / 4 := by
      have harg : -α₂ = -(Real.log (4 / ε + 1) + 1) := rfl
      rw [harg, Real.exp_neg, Real.exp_add, Real.exp_log (by positivity)]
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      calc (ε / 4)⁻¹ = 4 / ε := by field_simp
        _ < 4 / ε + 1 := by linarith
        _ ≤ (4 / ε + 1) * Real.exp 1 := le_mul_of_one_le_right (by positivity) he1
    have h2 := Real.add_one_le_exp (-Real.exp (-α₂))
    linarith
  let r_lo : ℕ → ℝ := fun n => Real.sqrt (max 0 ((Real.log (n : ℝ) + α₁) / (Real.pi * (n : ℝ))))
  let r_hi : ℕ → ℝ := fun n => Real.sqrt (max 0 ((Real.log (n : ℝ) + α₂) / (Real.pi * (n : ℝ))))
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrl : ∀ᶠ n in atTop, 0 ≤ r_lo n ∧ Real.pi * (n : ℝ) * (r_lo n) ^ 2 = Real.log n + α₁ := by
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (-α₁ + 1)] with n hn hln
    have hpos : 0 ≤ (Real.log (n : ℝ) + α₁) / (Real.pi * (n : ℝ)) := by
      have : (0 : ℝ) < Real.pi * (n : ℝ) := by positivity
      exact div_nonneg (by linarith) this.le
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    dsimp [r_lo]; rw [max_eq_right hpos, Real.sq_sqrt hpos]
    have : (Real.pi * (n : ℝ)) ≠ 0 := by positivity
    field_simp
  have hrh : ∀ᶠ n in atTop, 0 ≤ r_hi n ∧ Real.pi * (n : ℝ) * (r_hi n) ^ 2 = Real.log n + α₂ := by
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (-α₂ + 1)] with n hn hln
    have hpos : 0 ≤ (Real.log (n : ℝ) + α₂) / (Real.pi * (n : ℝ)) := by
      have : (0 : ℝ) < Real.pi * (n : ℝ) := by positivity
      exact div_nonneg (by linarith) this.le
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    dsimp [r_hi]; rw [max_eq_right hpos, Real.sq_sqrt hpos]
    have : (Real.pi * (n : ℝ)) ≠ 0 := by positivity
    field_simp
  have hlim_lo := rgg_isoCount_zero_tendsto_gumbel α₁ hrl
  have hlim_hi := rgg_isoCount_zero_tendsto_gumbel α₂ hrh
  have hlim_sp := rgg_split_component_tendsto_zero α₁ α₂ hα₁₂ hrl hrh
  have hev_lo : ∀ᶠ n in atTop, ((rggMeasure n) {X | isoCount X (r_lo n) = 0}).toReal < ε / 3 :=
    hlim_lo.eventually (gt_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ n in atTop, 1 - ((rggMeasure n) {X | isoCount X (r_hi n) = 0}).toReal < ε / 3 :=
    (tendsto_const_nhds.sub hlim_hi).eventually (gt_mem_nhds (by linarith))
  have hev_sp : ∀ᶠ n in atTop, ((rggMeasure n) {X : Fin n → Torus2 |
      ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}).toReal < ε / 3 :=
    hlim_sp.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := (eventually_ge_atTop 2 |>.and (hev_lo.and (hev_hi.and hev_sp))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn2, h1, h2, h3⟩ := hN n hn
  have := rggMeasure_isProbabilityMeasure n
  have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
  have hsub : {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}ᶜ ⊆
      ({X | isoCount X (r_lo n) = 0} ∪ {X | isoCount X (r_hi n) = 0}ᶜ) ∪
      {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)} := by
    intro X hX; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hX
    have hlt : minDegOneThreshold X < connThreshold X :=
      lt_of_le_of_ne (minDegOneThreshold_le_connThreshold X hV) hX
    by_cases hlo : minDegOneThreshold X ≤ r_lo n
    · exact Or.inl (Or.inl ((isoCount_eq_zero_iff_minDegOneThreshold_le hn2 X (r_lo n)).mpr hlo))
    by_cases hhi : r_hi n < minDegOneThreshold X
    · exact Or.inl (Or.inr fun h => hhi.not_ge ((isoCount_eq_zero_iff_minDegOneThreshold_le hn2 X (r_hi n)).mp h))
    push Not at hlo hhi
    obtain ⟨S, hS2, hSn, hconn, hsep⟩ := penrose97_mst_ne_minDegOne_imp_component_ge_two hV le_rfl hlt
    refine Or.inr ⟨S, hS2, by simpa [Fintype.card_fin] using hSn, hconn.mono ?_,
      fun u hu v hv => hlo.trans (hsep u hu v hv)⟩
    intro a b hab; exact ⟨hab.1, hab.2.trans hhi⟩
  have hm_iso : MeasurableSet {X : Fin n → Torus2 | isoCount X (r_hi n) = 0} := by
    have : {X : Fin n → Torus2 | isoCount X (r_hi n) = 0} =
        ⋂ u : Fin n, ⋃ v ∈ (Finset.univ : Finset (Fin n)).erase u,
          {X : Fin n → Torus2 | dist (X u) (X v) ≤ r_hi n} := by
      ext X; rw [Set.mem_ofPred_eq, isoCount_eq_zero_iff_minDegOneThreshold_le hn2,
        ← threshGraph_minDeg_pos_iff_ge_minDegOneThreshold X hV]
      simp only [Set.mem_iInter, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq, threshGraph]
      exact ⟨fun h u => let ⟨v, hne, hd⟩ := h u; ⟨v, hne.symm, hd⟩,
        fun h u => let ⟨v, hne, hd⟩ := h u; ⟨v, hne.symm, hd⟩⟩
    rw [this]
    exact MeasurableSet.iInter fun u => MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
      measurableSet_le (measurable_rgg_dist u v) measurable_const
  have hcompl_hi : ((rggMeasure n) {X | isoCount X (r_hi n) = 0}ᶜ).toReal =
      1 - ((rggMeasure n) {X | isoCount X (r_hi n) = 0}).toReal := by
    rw [measure_compl hm_iso (measure_ne_top (rggMeasure n) _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hcompl_eq : 1 - ((rggMeasure n) {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}).toReal =
      ((rggMeasure n) {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}ᶜ).toReal := by
    rw [measure_compl (measurableSet_rgg_minDeg_eq_conn hn2) (measure_ne_top (rggMeasure n) _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hne1 : (rggMeasure n) {X | isoCount X (r_lo n) = 0} +
      (rggMeasure n) {X | isoCount X (r_hi n) = 0}ᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top (rggMeasure n) _, measure_ne_top (rggMeasure n) _⟩
  have hbound : ((rggMeasure n) {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}ᶜ).toReal ≤
      ((rggMeasure n) {X | isoCount X (r_lo n) = 0}).toReal +
      ((rggMeasure n) {X | isoCount X (r_hi n) = 0}ᶜ).toReal +
      ((rggMeasure n) {X : Fin n → Torus2 | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        ((threshGraph X (r_hi n)).induce (S : Set (Fin n))).Connected ∧
        ∀ u ∈ S, ∀ v ∉ S, r_lo n < dist (X u) (X v)}).toReal := by
    have hμ := (measure_mono (μ := rggMeasure n) hsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, measure_ne_top (rggMeasure n) _⟩) hμ
    rw [ENNReal.toReal_add hne1 (measure_ne_top (rggMeasure n) _),
      ENNReal.toReal_add (measure_ne_top (rggMeasure n) _) (measure_ne_top (rggMeasure n) _)] at htr
    exact htr
  have hp_le1 : ((rggMeasure n) {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := rggMeasure n)
      (s := {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith [hcompl_eq, hbound, hcompl_hi, h1, h2, h3]

/-- **Penrose '97 Longest MST Edge = Minimum-Isolated Threshold & Exact Gumbel Limit:**
for any measurable-free choice of Minimum Spanning Trees `T X` (`IsMST X (T X)`) on `n` i.i.d.
uniform points in the flat `2`-torus `𝕋^2`, and any scaling `π n r_n^2 = log n + α`:
1. `ℙ(maxEdgeWeight X (T X) = minDegOneThreshold X) → 1` as `n → ∞`, and
2. `ℙ(maxEdgeWeight X (T X) ≤ r_n) → exp (-exp (-α))` as `n → ∞`. -/
theorem penrose97_mst_longest_edge_gumbel_limit (α : ℝ) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log n + α)
    (T : ∀ n : ℕ, (Fin n → Torus2) → SimpleGraph (Fin n))
    (hT : ∀ n : ℕ, 2 ≤ n → ∀ X : Fin n → Torus2, IsMST X (T n X)) :
    Tendsto (fun n : ℕ => ((rggMeasure n)
      {X : Fin n → Torus2 | maxEdgeWeight X (T n X) = minDegOneThreshold X}).toReal) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((rggMeasure n)
      {X : Fin n → Torus2 | maxEdgeWeight X (T n X) ≤ r n}).toReal) atTop
        (𝓝 (Real.exp (-Real.exp (-α)))) := by
  have heq_prob : Tendsto (fun n : ℕ => ((rggMeasure n)
      {X : Fin n → Torus2 | maxEdgeWeight X (T n X) = minDegOneThreshold X}).toReal) atTop (𝓝 1) := by
    refine penrose97_connThreshold_eq_minDegOne_tendsto_one.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
    congr 2; ext X; simp only [Set.mem_ofPred_eq]
    rw [penrose97_mst_longest_edge_eq_conn_threshold hV (hT n hn X), eq_comm]
  refine ⟨heq_prob, ?_⟩
  have hdiff_zero : Tendsto (fun n : ℕ =>
      ((rggMeasure n) {X : Fin n → Torus2 | isoCount X (r n) = 0}).toReal -
      ((rggMeasure n) {X : Fin n → Torus2 | maxEdgeWeight X (T n X) ≤ r n}).toReal) atTop (𝓝 0) := by
    have hcomp_zero : Tendsto (fun n : ℕ =>
        1 - ((rggMeasure n) {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}).toReal) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub penrose97_connThreshold_eq_minDegOne_tendsto_one
    refine squeeze_zero' ?_ ?_ hcomp_zero
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have := rggMeasure_isProbabilityMeasure n
      have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
      have hsub : {X : Fin n → Torus2 | maxEdgeWeight X (T n X) ≤ r n} ⊆
          {X : Fin n → Torus2 | isoCount X (r n) = 0} := fun X hX => by
        rw [Set.mem_ofPred_eq, isoCount_eq_zero_iff_minDegOneThreshold_le hn]
        exact (minDegOneThreshold_le_connThreshold X hV).trans
          ((penrose97_mst_longest_edge_eq_conn_threshold hV (hT n hn X)) ▸ hX)
      exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top (rggMeasure n) _) (measure_mono hsub))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have := rggMeasure_isProbabilityMeasure n
      have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
      have hsub : {X : Fin n → Torus2 | isoCount X (r n) = 0} ⊆
          {X : Fin n → Torus2 | maxEdgeWeight X (T n X) ≤ r n} ∪
          {X : Fin n → Torus2 | minDegOneThreshold X = connThreshold X}ᶜ := fun X hX => by
        by_cases heq : minDegOneThreshold X = connThreshold X
        · refine Or.inl ?_
          rw [Set.mem_ofPred_eq, penrose97_mst_longest_edge_eq_conn_threshold hV (hT n hn X), ← heq]
          exact (isoCount_eq_zero_iff_minDegOneThreshold_le hn X (r n)).mp hX
        · exact Or.inr heq
      have hμ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨measure_ne_top (rggMeasure n) _, measure_ne_top (rggMeasure n) _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
      rw [ENNReal.toReal_add (measure_ne_top (rggMeasure n) _) (measure_ne_top (rggMeasure n) _),
        measure_compl (measurableSet_rgg_minDeg_eq_conn hn) (measure_ne_top (rggMeasure n) _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hμ
      linarith
  have hg := (rgg_isoCount_zero_tendsto_gumbel α hr).sub hdiff_zero
  simpa using hg

end Penrose97GumbelAndMST

/-! ## Section 4: Gupta–Kumar '99 Critical Connectivity `0`-`1` Law in `d = 2` -/

section GuptaKumar99

/-- **Gupta–Kumar '99 Critical Connectivity `0`-`1` Law (`d = 2`):**
for `n` i.i.d. uniform vertices on `𝕋^2` and connection radius `r_n ≥ 0` satisfying
`π r_n^2 = (log n + c_n) / n`:
1. If `c_n → +∞`, then `ℙ((threshGraph X (r_n)).Connected) → 1`.
2. If `c_n → -∞`, then `ℙ((threshGraph X (r_n)).Connected) → 0`. -/
theorem gk99_critical_connectivity_zero_one_law {r c : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ Real.pi * (r n) ^ 2 = (Real.log (n : ℝ) + c n) / (n : ℝ)) :
    (Tendsto c atTop atTop →
      Tendsto (fun n : ℕ => ((rggMeasure n) {X : Fin n → Torus2 | (threshGraph X (r n)).Connected}).toReal)
        atTop (𝓝 1)) ∧
    (Tendsto c atTop atBot →
      Tendsto (fun n : ℕ => ((rggMeasure n) {X : Fin n → Torus2 | (threshGraph X (r n)).Connected}).toReal)
        atTop (𝓝 0)) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · intro hc_top
    rw [Metric.tendsto_atTop]; intro ε hε
    let α : ℝ := Real.log (2 / ε + 1) + 1
    have hα_close : 1 - Real.exp (-Real.exp (-α)) < ε / 2 := by
      have h1 : Real.exp (-α) < ε / 2 := by
        have harg : -α = -(Real.log (2 / ε + 1) + 1) := rfl
        rw [harg, Real.exp_neg, Real.exp_add, Real.exp_log (by positivity)]
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [inv_lt_comm₀ (by positivity) (by positivity)]
        calc (ε / 2)⁻¹ = 2 / ε := by field_simp
          _ < 2 / ε + 1 := by linarith
          _ ≤ (2 / ε + 1) * Real.exp 1 := le_mul_of_one_le_right (by positivity) he1
      linarith [Real.add_one_le_exp (-Real.exp (-α))]
    let rα : ℕ → ℝ := fun n => Real.sqrt (max 0 ((Real.log (n : ℝ) + α) / (Real.pi * (n : ℝ))))
    have hrα : ∀ᶠ n in atTop, 0 ≤ rα n ∧ Real.pi * (n : ℝ) * (rα n) ^ 2 = Real.log n + α := by
      filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (-α + 1)] with n hn hln
      have hpos : 0 ≤ (Real.log (n : ℝ) + α) / (Real.pi * (n : ℝ)) :=
        div_nonneg (by linarith) (by positivity)
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      dsimp [rα]; rw [max_eq_right hpos, Real.sq_sqrt hpos]
      have : Real.pi * (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hconn_α : Tendsto (fun n : ℕ => ((rggMeasure n)
        {X : Fin n → Torus2 | (threshGraph X (rα n)).Connected}).toReal) atTop
          (𝓝 (Real.exp (-Real.exp (-α)))) := by
      have hT : ∀ n : ℕ, 2 ≤ n → ∀ X : Fin n → Torus2, ∃ T, IsMST X T := fun n hn X => by
        have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
        have hne : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.IsTree)).Nonempty := by
          have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          obtain ⟨T, hT⟩ := SimpleGraph.connected_top.exists_isTree_le (G := (⊤ : SimpleGraph (Fin n)))
          exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2⟩⟩
        obtain ⟨T, hTm, hTmin⟩ := Finset.exists_min_image _ (weightSum X) hne
        exact ⟨T, (Finset.mem_filter.mp hTm).2, fun T' hT' => hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩
      let Tfn : ∀ n : ℕ, (Fin n → Torus2) → SimpleGraph (Fin n) := fun n X =>
        if h : 2 ≤ n then (hT n h X).choose else ⊥
      have hTfn : ∀ n : ℕ, 2 ≤ n → ∀ X : Fin n → Torus2, IsMST X (Tfn n X) := fun n hn X => by
        dsimp [Tfn]; split_ifs; exact (hT n hn X).choose_spec
      have hlim := (penrose97_mst_longest_edge_gumbel_limit α hrα Tfn hTfn).2
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
      congr 2; ext X; simp only [Set.mem_ofPred_eq]
      rw [penrose97_mst_longest_edge_eq_conn_threshold hV (hTfn n hn X),
        threshGraph_connected_iff_ge_connThreshold X hV]
    have hev_lim : ∀ᶠ n in atTop, Real.exp (-Real.exp (-α)) - ε / 2 <
        ((rggMeasure n) {X : Fin n → Torus2 | (threshGraph X (rα n)).Connected}).toReal :=
      hconn_α.eventually (lt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (eventually_ge_atTop 2 |>.and (hr.and (hrα.and
      ((hc_top.eventually_ge_atTop α).and hev_lim)))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn2, ⟨hr0, hreq⟩, ⟨hrα0, hrαeq⟩, hc_ge, hlim_n⟩ := hN n hn
    have := rggMeasure_isProbabilityMeasure n
    have hr_ge : rα n ≤ r n := by
      refine (sq_le_sq₀ hrα0 hr0).mp ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpin : (0 : ℝ) < Real.pi * (n : ℝ) := by positivity
      have h1 : Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log (n : ℝ) + c n := by
        have := congrArg ((n : ℝ) * ·) hreq
        rw [mul_div_cancel₀ _ hn_pos.ne'] at this; linarith
      nlinarith [h1, hrαeq, hc_ge, hpin]
    have hsub : {X : Fin n → Torus2 | (threshGraph X (rα n)).Connected} ⊆
        {X : Fin n → Torus2 | (threshGraph X (r n)).Connected} := fun X hX =>
      hX.mono (threshGraph_mono X hr_ge)
    have hmono := ENNReal.toReal_mono (measure_ne_top (rggMeasure n) _) (measure_mono hsub)
    have hle1 : ((rggMeasure n) {X : Fin n → Torus2 | (threshGraph X (r n)).Connected}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := rggMeasure n) (s := {X : Fin n → Torus2 | (threshGraph X (r n)).Connected}))
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · intro hc_bot
    rw [Metric.tendsto_atTop]; intro ε hε
    let α : ℝ := -(Real.log (max 1 (Real.log (2 / ε)) + 1) + 1)
    have hα_sm : Real.exp (-Real.exp (-α)) < ε / 2 := by
      have h1 : Real.log (2 / ε) < Real.exp (-α) := by
        have harg : -α = Real.log (max 1 (Real.log (2 / ε)) + 1) + 1 := by dsimp [α]; ring
        rw [harg, Real.exp_add, Real.exp_log (by linarith [le_max_left 1 (Real.log (2 / ε))])]
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hmax : Real.log (2 / ε) < max 1 (Real.log (2 / ε)) + 1 := by linarith [le_max_right 1 (Real.log (2 / ε))]
        nlinarith [le_max_left 1 (Real.log (2 / ε))]
      calc Real.exp (-Real.exp (-α)) < Real.exp (-Real.log (2 / ε)) := Real.exp_lt_exp.mpr (by linarith)
        _ = (2 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp
    let rα : ℕ → ℝ := fun n => Real.sqrt (max 0 ((Real.log (n : ℝ) + α) / (Real.pi * (n : ℝ))))
    have hrα : ∀ᶠ n in atTop, 0 ≤ rα n ∧ Real.pi * (n : ℝ) * (rα n) ^ 2 = Real.log n + α := by
      filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (-α + 1)] with n hn hln
      have hpos : 0 ≤ (Real.log (n : ℝ) + α) / (Real.pi * (n : ℝ)) :=
        div_nonneg (by linarith) (by positivity)
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      dsimp [rα]; rw [max_eq_right hpos, Real.sq_sqrt hpos]
      have : Real.pi * (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hev_lim : ∀ᶠ n in atTop, ((rggMeasure n) {X | isoCount X (rα n) = 0}).toReal < ε :=
      (rgg_isoCount_zero_tendsto_gumbel α hrα).eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (eventually_ge_atTop 2 |>.and (hr.and (hrα.and
      ((hc_bot.eventually_le_atBot α).and hev_lim)))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn2, ⟨hr0, hreq⟩, ⟨hrα0, hrαeq⟩, hc_le, hlim_n⟩ := hN n hn
    have := rggMeasure_isProbabilityMeasure n
    have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
    have hr_le : r n ≤ rα n := by
      refine (sq_le_sq₀ hr0 hrα0).mp ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpin : (0 : ℝ) < Real.pi * (n : ℝ) := by positivity
      have h1 : Real.pi * (n : ℝ) * (r n) ^ 2 = Real.log (n : ℝ) + c n := by
        have := congrArg ((n : ℝ) * ·) hreq
        rw [mul_div_cancel₀ _ hn_pos.ne'] at this; linarith
      nlinarith [h1, hrαeq, hc_le, hpin]
    have hsub : {X : Fin n → Torus2 | (threshGraph X (r n)).Connected} ⊆
        {X : Fin n → Torus2 | isoCount X (rα n) = 0} := fun X hX => by
      rw [Set.mem_ofPred_eq, isoCount_eq_zero_iff_minDegOneThreshold_le hn2]
      exact (minDegOneThreshold_le_connThreshold X hV).trans
        (((threshGraph_connected_iff_ge_connThreshold X hV (r n)).mp hX).trans hr_le)
    have hmono := ENNReal.toReal_mono (measure_ne_top (rggMeasure n) _) (measure_mono hsub)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hmono.trans_lt hlim_n

end GuptaKumar99

end PNP.PenroseMSTLongestEdgeAndConnectivityCore

