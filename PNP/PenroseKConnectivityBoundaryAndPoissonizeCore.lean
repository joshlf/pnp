/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RGGCliqueChromaticAndERSeparationCore
/-!
# Penrose '99/`'03` `k`-Connectivity Threshold, De-Poissonization, & `[0, 1]^d` Boundary Shifts
Formalizes the flat-torus/grid-lifting foundation, Poissonization & monotone de-Poissonization,
`[0, 1]^d` boundary shifts (`2^{-m} θ_d r^d`, `2^{d-1}/d`, `d = 2` shift `log n + (2k - 3) log log n`),
and the Penrose '99 coincidence `ℙ(ρ_{n,k} = σ_{n,k}) → 1`.
- Mathew D. Penrose (1999), *Random Structures & Algorithms* 15(2):145–164,
  `doi:10.1002/(SICI)1098-2418(199909)15:2<145::AID-RSA2>3.0.CO;2-G`.
- Mathew D. Penrose (2003), *Random Geometric Graphs*, Oxford University Press,
  `doi:10.1093/acprof:oso/9780198506263.001.0001`.
-/
set_option autoImplicit false
namespace PNP.PenroseKConnectivityBoundaryAndPoissonizeCore
open scoped BigOperators Classical ENNReal NNReal Topology PNP.RGGCliqueChromaticAndERSeparationCore
open Filter Finset MeasureTheory ProbabilityTheory Set PNP.RGGCliqueChromaticAndERSeparationCore
open SimpleGraph (Walk Connected IsTree Adj Reachable IsBridge)
open Real (log exp sqrt exp_add exp_neg exp_le_exp exp_nonneg exp_log exp_zero log_pow log_nonneg rpow_add rpow_neg
  rpow_nonneg rpow_pos_of_pos rpow_def_of_pos rpow_one sq_sqrt sqrt_nonneg sqrt_sq sqrt_le_sqrt tendsto_log_atTop
  norm_eq_abs volume_Icc volume_Ioc pi_lt_d2 pi_gt_three pi_pos rpow_natCast continuous_sqrt volume_singleton
  exp_nat_mul add_one_le_exp sqrt_div sqrt_eq_rpow sqrt_ne_zero' tendsto_exp_neg_atTop_nhds_zero mul_self_sqrt
  one_le_exp_iff log_le_sub_one_of_pos log_div log_pos log_one exp_sum sqrt_one sqrt_mul rpow_zero sqrt_pos
  log_two_gt_d9 log_two_lt_d9 exp_lt_exp one_le_rpow)
open Metric (closedBall mem_closedBall)
open ENNReal (ofReal ofReal_le_ofReal ofReal_mul ofReal_add ofReal_pow ofReal_sub ofReal_sum_of_nonneg
  toReal_le_of_le_ofReal ofReal_one toReal_mono ofReal_natCast add_ne_top toReal_add ofReal_zero inv_mul_cancel
  ofReal_le_one one_ne_top toReal_one ofReal_ne_top toReal_ofReal toReal_nonneg)
open Nat (cast_nonneg cast_sub cast_pos cast_le cast_one cast_mul cast_add cast_ne_zero succ_le_succ factorial_pos
  choose_le_pow choose_le_choose add_lt_add_right le_mul_self)
open Int (add_emod emod_emod emod_nonneg sub_emod emod_eq_of_lt zero_emod toNat_of_nonneg sub_emod_right
  dvd_iff_emod_eq_zero natAbs_add_le natAbs_zero abs_eq_natAbs ofNat_lt natCast_ne_zero)
open PiLp (norm_eq_of_L2 norm_sq_eq_of_L2 norm_apply_le)
open AddCircle (norm_eq)
open Fintype (card_prod card_coe card_finset equivFinOfCardEq)
local notation "π" => Real.pi
private abbrev Cfg (n : ℕ) := Fin n → Torus2
private abbrev Cell (K : ℕ) := Fin K × Fin K
/-- Definitional unfolding of adjacency in `threshGraph`. -/
@[simp] theorem threshGraph_adj {V X : Type*} [PseudoMetricSpace X] (Ψ : V → X) (r : ℝ) (u v : V) : (threshGraph Ψ
    r).Adj u v ↔ u ≠ v ∧ dist (Ψ u) (Ψ v) ≤ r := Iff.rfl
/-- Threshold graphs are monotone in the radius parameter `r`. -/
theorem threshGraph_mono {V X : Type*} [PseudoMetricSpace X] (Ψ : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : threshGraph Ψ
    r₁ ≤ threshGraph Ψ r₂ := fun _ _ h => ⟨h.1, h.2.trans hr⟩
/-- Any walk starting in `P` and ending in `¬ P` crosses an edge from `P` to `¬ P`. -/
lemma walk_crosses_partition {V : Type*} {G : SimpleGraph V} {u v : V} (P : V → Prop) (hu : P u) (hv : ¬ P
    v) (w : G.Walk u v) : ∃ a b : V, G.Adj a b ∧ P a ∧ ¬ P b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih => by_cases hy : P y; exact ih hy hv; exact ⟨x, y, hxy, hu, hy⟩
private lemma plane2_toProd_mp : MeasurePreserving (fun v : Plane2 => (v 0, v 1)) volume (volume.prod (volume : Measure
    ℝ)) := by
  let e1 := (MeasurableEquiv.toLp (2 : ℝ≥0∞) (Fin 2 → ℝ)).symm
  have h1 : MeasurePreserving e1 volume volume := (PiLp.volume_preserving_toLp (Fin 2)).symm
  exact (by rw [← Measure.volume_eq_prod]; exact volume_preserving_finTwoArrow ℝ :
    MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume (volume.prod (volume : Measure ℝ))).comp h1
private lemma shearedStrip_prod_area_ge {w0 w1 r : ℝ} (hw1 : 0 ≤ w1) (hw01 : w1 ≤ w0) (hr : 0 < r) : ofReal ((1 /
    8 : ℝ) * r * min r √(w0 ^ 2 + w1 ^ 2)) ≤ (volume.prod (volume : Measure ℝ)) {p : ℝ × ℝ | (p.1 - w0) ^ 2 + (p.2 - w1)
    ^ 2 ≤ r ^ 2 ∧ ¬ (p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2)} := by
  let I := Icc w1 (w1 + r / 4); let a : ℝ → ℝ := fun t1 => max w0 (sqrt (max 0 (r ^ 2 - t1 ^ 2)))
  let b := fun t1 : ℝ => w0 + sqrt (r ^ 2 - (t1 - w1) ^ 2); let R := {p : ℝ × ℝ | p.2 ∈ I ∧ p.1 ∈ Ioc (a p.2) (b p.2)}
  have ma : Measurable a := measurable_const.max (continuous_sqrt.measurable.comp (measurable_const.max
    (measurable_const.sub (measurable_id.pow_const 2))))
  have mb : Measurable b := measurable_const.add (continuous_sqrt.measurable.comp (measurable_const.sub
    ((measurable_id.sub measurable_const).pow_const 2)))
  have mR : MeasurableSet R := (measurable_snd measurableSet_Icc).inter ((measurableSet_lt (ma.comp measurable_snd)
    measurable_fst).inter (measurableSet_le measurable_fst (mb.comp measurable_snd)))
  have hsub : R ⊆ {p | (p.1 - w0) ^ 2 + (p.2 - w1) ^ 2 ≤ r ^ 2 ∧ ¬ (p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2)} := by
    rintro ⟨t0, t1⟩ ⟨⟨ht1_lo, ht1_hi⟩, ht0_lo, ht0_hi⟩
    have hrs : 0 ≤ r ^ 2 - (t1 - w1) ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ht1_lo) (by linarith) 2)
    refine ⟨(by
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (lt_of_le_of_lt (le_max_left _ _) ht0_lo).le)
        (by dsimp [b] at ht0_hi; linarith : t0 - w0 ≤ sqrt (r ^ 2 - (t1 - w1) ^ 2)) 2; rw [sq_sqrt hrs]
          at h2; linarith), (by
      have hsq : max 0 (r ^ 2 - t1 ^ 2) < t0 ^ 2 := (sq_sqrt (le_max_left _ _)).symm.trans_lt (sq_lt_sq'
        (by linarith [sqrt_nonneg (max 0 (r ^ 2 - t1 ^ 2)),
            (lt_of_le_of_lt (le_max_right _ _) ht0_lo : √(max 0 (r ^ 2 - t1 ^ 2)) < t0)])
        (lt_of_le_of_lt (le_max_right _ _) ht0_lo : √(max 0 (r ^ 2 - t1 ^ 2)) < t0))
      linarith [le_max_right (0 : ℝ) (r ^ 2 - t1 ^ 2)])⟩
  let d := sqrt (w0 ^ 2 + w1 ^ 2); have hw0_ge : d / 2 ≤ w0 := by
    have hd2 : d ^ 2 ≤ (2 * w0) ^ 2 := by
      dsimp [d]; rw [sq_sqrt (add_nonneg (sq_nonneg w0) (sq_nonneg w1))]
      linarith [pow_le_pow_left₀ hw1 hw01 2, sq_nonneg w0]
    linarith [(le_abs_self d).trans (abs_le_of_sq_le_sq hd2 (by linarith only [hw1.trans hw01]))]
  have hsw : ∀ t1 ∈ I, ofReal ((1 / 2 : ℝ) * min r d) ≤ volume (Ioc (a t1) (b t1)) := fun t1 ⟨hl, hh⟩ => by
    have hdt0 := sub_nonneg.mpr hl; have hdt_sq : (t1 - w1) ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ hdt0 (by linarith) 2
    have h34_sq : (3 / 4 * r) ^ 2 ≤ r ^ 2 - (t1 - w1) ^ 2 := by
      linarith [(by ring : (3 / 4 * r) ^ 2 + (r / 4) ^ 2 = 10 / 16 * r ^ 2), sq_nonneg r]
    have hsc : sqrt (max 0 (r ^ 2 - t1 ^ 2)) ≤ sqrt (r ^ 2 - (t1 - w1) ^ 2) := sqrt_le_sqrt (max_le
      (by linarith [sq_nonneg (3 / 4 * r)])
      (by linarith [pow_le_pow_left₀ hdt0 (by linarith only [hw1] : t1 - w1 ≤ t1) 2]))
    rw [volume_Ioc]; refine ofReal_le_ofReal ?_; dsimp [a, b]
    rcases le_total w0 (sqrt (max 0 (r ^ 2 - t1 ^ 2))) with hmax | hmax
    · rw [max_eq_right hmax]; linarith [min_le_right r d]
    · have hr34 := (sqrt_sq (by linarith : 0 ≤ 3 / 4 * r)).symm.trans_le (sqrt_le_sqrt h34_sq)
      rw [max_eq_left hmax]; linarith [min_le_left r d]
  have hprod : (volume.prod (volume : Measure ℝ)) R = ∫⁻ t1 in I, volume (Ioc (a t1) (b t1)) := by
    rw [Measure.prod_apply_symm mR, ← lintegral_indicator measurableSet_Icc]; refine lintegral_congr fun t1 => ?_
    by_cases ht1 : t1 ∈ I
    · rw [indicator_of_mem ht1]; congr 1; ext t0; simp only [Set.mem_preimage, R, mem_ofPred_eq, ht1, true_and]
    · rw [indicator_of_notMem ht1, show (fun x => (x, t1)) ⁻¹' R = ∅ by ext t0; simp only [Set.mem_preimage, R,
        mem_ofPred_eq, ht1, false_and, mem_empty_iff_false], measure_empty]
  exact ((by rw [volume_Icc, add_sub_cancel_left, ← ofReal_mul (by linarith)]; congr 1; ring :
      ofReal (1 / 8 * r * min r d) = volume I * ofReal ((1 / 2 : ℝ) * min r d)).trans_le
    ((by rw [setLIntegral_const, mul_comm] : ∫⁻ _ in I,
         ofReal ((1 / 2 : ℝ) * min r d) = volume I * ofReal ((1 / 2 : ℝ) * min r d)).symm.trans_le
      (setLIntegral_mono' measurableSet_Icc hsw))).trans (hprod.symm.trans_le (measure_mono hsub))
private lemma plane2_shearedStrip_diff_area_ge {x y : Plane2} {r : ℝ} (hr : 0 ≤ r) : ofReal ((1 / 8 : ℝ) * r * min
    r (dist x y)) ≤ volume (closedBall y r \ closedBall x r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos; · simp only [zero_mul, mul_zero, ofReal_zero, zero_le]
  let v := y - x
  have htr : (x + ·) ⁻¹' (closedBall y r \ closedBall x r) = closedBall v r \ closedBall 0 r := by
    ext z; simp only [Set.mem_preimage, Set.mem_sdiff, mem_closedBall, dist_eq_norm, sub_zero, v,
      show x + z - y = z - (y - x) by abel, add_sub_cancel_left]
  rw [← (measurePreserving_add_left volume x).measure_preimage (measurableSet_closedBall.diff
    measurableSet_closedBall).nullMeasurableSet, htr, show dist x y = ‖v‖ by rw [dist_comm, dist_eq_norm]]
  let μ2 : Measure (ℝ × ℝ) := volume.prod volume; let mkS : ℝ → ℝ → Set (ℝ × ℝ) := fun a b =>
    {p | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 ≤ r ^ 2 ∧ ¬ (p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2)}
  have hmS : ∀ a b : ℝ, MeasurableSet (mkS a b) := fun _ _ => (measurableSet_le (((measurable_fst.sub
    measurable_const).pow_const 2).add ((measurable_snd.sub measurable_const).pow_const 2))
    measurable_const).diff (measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    measurable_const)
  have hpre : closedBall v r \ closedBall 0 r = (fun z : Plane2 => (z 0, z 1)) ⁻¹' mkS (v 0) (v 1) := by
    ext z; simp only [Set.mem_sdiff, mem_closedBall, dist_eq_norm, Set.mem_preimage, mkS, mem_ofPred_eq]
    have hb : ∀ c : Plane2, ‖z - c‖ ≤ r ↔ (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 ≤ r ^ 2 := fun c => by
      rw [← sq_le_sq₀ (norm_nonneg _) hr_pos.le, norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, norm_eq_abs, sq_abs]
    exact and_congr (hb v) (not_congr (by simpa only [PiLp.zero_apply, sub_zero] using hb 0))
  rw [hpre, plane2_toProd_mp.measure_preimage (hmS _ _).nullMeasurableSet]
  have hinv : ∀ {a b a' b' : ℝ} (f : ℝ × ℝ → ℝ × ℝ), MeasurePreserving f μ2 μ2 → (∀ p, f p ∈ mkS a b ↔ p ∈ mkS a' b') →
    μ2 (mkS a' b') = μ2 (mkS a b) := fun {a b _ _} f hmp h => by
    rw [← hmp.measure_preimage (hmS a b).nullMeasurableSet]; congr 1; ext p; exact (h p).symm
  have hf0 : ∀ a b, μ2 (mkS (-a) b) = μ2 (mkS a b) := fun a b => hinv _ ((Measure.measurePreserving_neg
    volume).prod (MeasurePreserving.id _)) fun ⟨p, q⟩ => by
    simp only [mkS, mem_ofPred_eq, Prod.map_apply, id_eq, show (-p - a) ^ 2 = (p - -a) ^ 2 by ring, neg_sq]
  have hf1 : ∀ a b, μ2 (mkS a (-b)) = μ2 (mkS a b) := fun a b => hinv _ ((MeasurePreserving.id _).prod
    (Measure.measurePreserving_neg volume)) fun ⟨p, q⟩ => by
      simp only [mkS, mem_ofPred_eq, Prod.map_apply, id_eq, show (-q - b) ^ 2 = (q - -b) ^ 2 by ring, neg_sq]
  have hva : μ2 (mkS |v 0| |v 1|) = μ2 (mkS (v 0) (v 1)) := by
    rcases le_total 0 (v 0) with h0 | h0 <;> rcases le_total 0 (v 1) with h1 | h1 <;> simp only [abs_of_nonneg,
      abs_of_nonpos, h0, h1] <;> [exact hf1 _ _; exact hf0 _ _; exact (hf0 _ _).trans (hf1 _ _)]
  have hnv : ‖v‖ = √(|v 0| ^ 2 + |v 1| ^ 2) := by rw [norm_eq_of_L2, Fin.sum_univ_two]; simp only [norm_eq_abs]
  rw [← hva, hnv]; rcases le_total |v 1| |v 0| with hle | hle
  · exact shearedStrip_prod_area_ge (abs_nonneg _) hle hr_pos
  · have hswap : μ2 (mkS |v 1| |v 0|) = μ2 (mkS |v 0| |v 1|) := hinv Prod.swap Measure.measurePreserving_swap fun ⟨p,
      q⟩ => by
        simp only [mkS, mem_ofPred_eq, Prod.swap_prod_mk]
        exact and_congr (by rw [add_comm ((q - _) ^ 2)]) (not_congr (by rw [add_comm (q ^ 2)]))
    rw [← hswap, add_comm (|v 0| ^ 2)]; exact shearedStrip_prod_area_ge (abs_nonneg _) hle hr_pos
private lemma torus_lift_ball_diff_eq (u : Torus2) {r : ℝ} (hr : r < 1 / 4) : toTorus2 ⁻¹' (closedBall (0 : Torus2) r \
    closedBall u r) ∩ centeredSq2 = closedBall (0 : Plane2) r \ closedBall (liftPlane2 u) r := by
  ext z; simp only [mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨⟨hz0, hzu⟩, hzsq⟩ => ⟨norm_toTorus2_eq_of_mem hzsq ▸ hz0, fun hzl => hzu <| (show dist (toTorus2 z) u =
    dist (toTorus2 z) (toTorus2 (liftPlane2 u)) by rw [toTorus2_liftPlane2]) ▸ (dist_toTorus2_le z (liftPlane2
    u)).trans hzl⟩, fun ⟨hz0, hzu⟩ => ?_⟩
  have hz_sq : z ∈ centeredSq2 := closedBall_zero_subset_centeredSq2 (r := r) (by linarith)
    (by simpa only [mem_closedBall, dist_zero_right] using hz0)
  refine ⟨⟨(norm_toTorus2_eq_of_mem hz_sq).symm ▸ hz0, fun htor => hzu ?_⟩, hz_sq⟩
  let v := liftPlane2 u; have hv_sq := liftPlane2_mem_centeredSq2 u
  have hr0 : ∀ i : Fin 2, round (z i - v i) = 0 := fun i => by
    have hcomp : ((z i - v i : ℝ) : AddCircle (1 : ℝ)) = (toTorus2 z - u) i := by
      conv_rhs => rw [← toTorus2_liftPlane2 u]
      simp only [toTorus2, PiLp.sub_apply, v]; rfl
    have hti : |z i - v i - round (z i - v i)| ≤ r := by
      have h := (norm_apply_le (toTorus2 z - u) i).trans (by simpa only [dist_eq_norm] using htor)
      rw [← hcomp, norm_eq] at h; simpa only [inv_one, one_mul, mul_one] using h
    have hzi : |z i| ≤ r := (norm_apply_le z i).trans hz0; have hbd : |v i + (round (z i - v i) : ℝ)| < 1 / 2 := by
      have := abs_sub (z i) (z i - v i - round (z i - v i))
      rw [show z i - (z i - v i - round (z i - v i)) = v i + round (z i - v i) by ring] at this; linarith [this]
    have hvm : v i ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by fin_cases i <;> [exact hv_sq.1; exact hv_sq.2]
    by_contra hk; rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ hk with h | h <;>
      linarith [(abs_lt.mp hbd).1, (abs_lt.mp hbd).2, hvm.1, hvm.2]
  rw [dist_eq_norm, norm_eq_of_L2]; have hneq : √(∑ i : Fin 2, ‖(z - v) i‖ ^ 2) = dist (toTorus2 z) u := by
    conv_rhs => rw [← toTorus2_liftPlane2 u, dist_eq_norm, norm_eq_of_L2]
    refine congrArg sqrt <| sum_congr rfl fun i _ => ?_
    have hs : (toTorus2 z - toTorus2 v) i = ((z i - v i : ℝ) : AddCircle (1 : ℝ)) := by
      simp only [toTorus2, PiLp.sub_apply]; rfl
    rw [hs, norm_eq, inv_one, one_mul, mul_one, hr0 i, Int.cast_zero, sub_zero, PiLp.sub_apply, norm_eq_abs, sq_abs]
  exact hneq ▸ htor
/-- Shared `torusMeas2_closedBall_diff_eq` helper used across core threshold modules. -/
lemma torusMeas2_closedBall_diff_eq (x y : Torus2) {r : ℝ} (hr : r < 1 / 4) : torusMeas2 (closedBall y r \ closedBall x
    r) = volume (closedBall (0 : Plane2) r \ closedBall (liftPlane2 (x - y)) r) := by
  have htr : (-y + ·) ⁻¹' (closedBall (0 : Torus2) r \ closedBall (x - y) r) = closedBall y r \ closedBall x r := by
    ext z; simp only [Set.mem_preimage, Set.mem_sdiff, mem_closedBall, dist_eq_norm, sub_zero]
    rw [show -y + z - (x - y) = z - x by abel, show -y + z = z - y by abel]
  rw [← htr, (torusMeas2_measurePreserving_add_left (-y)).measure_preimage
      (measurableSet_closedBall.diff measurableSet_closedBall).nullMeasurableSet,
    ← measurePreserving_toTorus2.measure_preimage
      (measurableSet_closedBall.diff measurableSet_closedBall).nullMeasurableSet,
    Measure.restrict_apply (measurable_toTorus2 (measurableSet_closedBall.diff measurableSet_closedBall)),
    torus_lift_ball_diff_eq (x - y) hr]
/-- Torus crescent bound: `torusMeas2 (closedBall x r ∪ closedBall y r) ≥ π r² + (1 / 8) r min(r, dist x y)`. -/
theorem torusMeas2_two_balls_union_ge_crescent (x y : Torus2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 4) : ofReal (π * r ^
    2 + (1 / 8 : ℝ) * r * min r (dist x y)) ≤ torusMeas2 (closedBall x r ∪ closedBall y r) := by
  have hd : dist (liftPlane2 (x - y)) (0 : Plane2) = dist x y := by
    rw [dist_zero_right, ← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2, dist_eq_norm]
  rw [show closedBall x r ∪ closedBall y r = closedBall x r ∪ (closedBall y r \ closedBall x
    r) from (Set.union_sdiff_self (s := closedBall x r)).symm, measure_union
    disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall), torusMeas2_closedBall_eq x
    hr0 (by linarith), torusMeas2_closedBall_diff_eq x y hr, ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl (hd ▸ plane2_shearedStrip_diff_area_ge (x := liftPlane2 (x - y)) (y := (0 : Plane2)) hr0)
private lemma plane2_halfDisk_left_right (p : Plane2) {r : ℝ} (hr : 0 < r) : volume (closedBall p r ∩ {z : Plane2 | z
    0 < p 0}) = ofReal ((1 / 2 : ℝ) * π * r ^ 2) ∧ volume (closedBall p r ∩ {z : Plane2 | p 0 < z 0}) = ofReal ((1 /
    2 : ℝ) * π * r ^ 2) := by
  let L : Set Plane2 := closedBall p r ∩ {z | z 0 < p 0}; let R : Set Plane2 := closedBall p r ∩ {z | p 0 < z 0}
  have m0 : Measurable fun z : Plane2 => z 0 := (EuclideanSpace.proj 0).continuous.measurable
  have mR : MeasurableSet R := measurableSet_closedBall.inter (measurableSet_lt measurable_const m0)
  have hZ : volume {z : Plane2 | z 0 = p 0} = 0 := by
    rw [show {z : Plane2 | z 0 = p 0} = (fun z : Plane2 => (z 0, z 1)) ⁻¹' ({p 0} ×ˢ Set.univ) by
        ext z; simp only [mem_ofPred_eq, Set.mem_preimage, mem_prod, mem_singleton_iff, Set.mem_univ, and_true],
      plane2_toProd_mp.measure_preimage ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, volume_singleton, zero_mul]
  have hLR : volume R = volume L := by
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume (volume.prod (volume : Measure ℝ)) := (show (e : Plane2 → ℝ × ℝ) = fun v =>
      (v 0, v 1) from rfl) ▸ plane2_toProd_mp
    have h1 : MeasurePreserving (fun t : ℝ => 2 * p 0 - t) volume volume := by
      convert (measurePreserving_add_left volume (2 * p 0)).comp (Measure.measurePreserving_neg volume) using 1
      ext t; simp only [Function.comp_apply, sub_eq_add_neg]
    let refl0 : Plane2 → Plane2 := fun z => WithLp.toLp 2 ![2 * p 0 - z 0, z 1]
    have hpres : MeasurePreserving refl0 volume volume := by
      rw [show refl0 = e.symm ∘ (fun q : ℝ × ℝ => (2 * p 0 - q.1, q.2)) ∘ e by ext z i; fin_cases i <;> rfl]
      exact he.symm.comp ((h1.prod (MeasurePreserving.id _)).comp he)
    have hpre : refl0 ⁻¹' L = R := by
      ext z; simp only [Set.mem_preimage, L, R, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_ofPred_eq, refl0]
      constructor <;> rintro ⟨hd, hlt⟩ <;> refine ⟨?_, ?_⟩ <;> first
        | (have h0 : (WithLp.toLp 2 ![2 * p 0 - z 0, z 1]).ofLp 0 = 2 * p 0 - z 0 := rfl; linarith)
        | (rw [← sq_le_sq₀ (norm_nonneg _) hr.le, norm_sq_eq_of_L2, Fin.sum_univ_two] at hd ⊢
           simp only [PiLp.sub_apply, norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one] at hd ⊢
           linarith [show (2 * p 0 - z 0 - p 0) ^ 2 = (z 0 - p 0) ^ 2 by ring])
    rw [← hpre, hpres.measure_preimage (measurableSet_closedBall.inter (measurableSet_lt m0
      measurable_const)).nullMeasurableSet]
  have hdisj : Disjoint L R := Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (show _ < p 0 from h1.2) h2.2
  have hball : volume (closedBall p r) = ofReal (π * r ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ofReal_pow hr.le, ← ofReal_mul (by positivity), mul_comm]
  have h2eq : 2 * volume L = 2 * ofReal (1 / 2 * π * r ^ 2) := by
    have hle : volume (closedBall p r) ≤ 2 * volume L := ((measure_mono (t := L ∪ R ∪ {z | z 0 = p 0}) fun z hz
      => (lt_trichotomy (z 0) (p 0)).elim (fun h => Or.inl (Or.inl ⟨hz, h⟩)) fun h => h.elim Or.inr fun h => Or.inl
      (Or.inr ⟨hz, h⟩)).trans (measure_union_le _ _)).trans_eq
      (by rw [hZ, add_zero, measure_union hdisj mR, hLR, two_mul])
    have hge : 2 * volume L ≤ volume (closedBall p r) := by
      rw [two_mul, show volume L + volume L = volume L + volume R by rw [hLR], ← measure_union hdisj mR]
      exact measure_mono (union_subset inter_subset_left inter_subset_left)
    rw [le_antisymm hge hle, hball, show (2 : ℝ≥0∞) = ofReal 2 by norm_num, ← ofReal_mul (by positivity)]; congr 1; ring
  have hL : volume L = ofReal (1 / 2 * π * r ^ 2) := by
    simpa only [← mul_assoc, inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num),
      one_mul] using congrArg ((2 : ℝ≥0∞)⁻¹ * ·) h2eq
  exact ⟨hL, hLR.trans hL⟩
private lemma mem_closedBall_of_coord_le {z c : Plane2} {r : ℝ} (hr : 0 ≤ r) (hx : |z 0 - c 0| ≤ r / 2) (hy : |z 1 - c
    1| ≤ 3 * r / 4) : z ∈ closedBall c r := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    only [PiLp.sub_apply, norm_eq_abs, sq_abs]
  linarith [(sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hx, (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hy,
    sq_abs (z 0 - c 0), sq_abs (z 1 - c 1), (by ring : (r / 2) ^ 2 + (3 * r / 4) ^ 2 = 13 / 16 * r ^ 2), sq_nonneg r]
private abbrev pInf {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Plane2) (c : Fin 2) : ℝ :=
  (Finset.univ : Finset (Fin k)).inf' (@univ_nonempty (Fin k) _ ⟨⟨0, hk⟩⟩) (fun i => P i c)
private abbrev pSup {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Plane2) (c : Fin 2) : ℝ :=
  (Finset.univ : Finset (Fin k)).sup' (@univ_nonempty (Fin k) _ ⟨⟨0, hk⟩⟩) (fun i => P i c)
private lemma plane2_box_collar_area_ge_of_le {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Plane2)
    {r : ℝ} (hr : 0 < r) (hw_ge_h : pSup hk P 1 - pInf hk P 1 ≤ pSup hk P 0 - pInf hk P 0) (hw : r / 600 ≤ pSup hk P 0 -
    pInf hk P 0) : ofReal ((1 + 1 / 2000 : ℝ) * π * r ^ 2) ≤ volume ((⋃ i : Fin k, closedBall (P i) r) \ {z | z 0 ∈
    Icc (pInf hk P 0) (pSup hk P 0) ∧ z 1 ∈ Icc (pInf hk P 1) (pSup hk P 1)}) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set a0 := pInf hk P 0; set b0 := pSup hk P 0; set a1 := pInf hk P 1; set b1 := pSup hk P 1
  let Box : Set Plane2 := {z | z 0 ∈ Icc a0 b0 ∧ z 1 ∈ Icc a1 b1}; let U : Set Plane2 := ⋃ i : Fin k, closedBall (P i) r
  have m0 : Measurable fun z : Plane2 => z 0 := (EuclideanSpace.proj 0).continuous.measurable
  have m1 : Measurable fun z : Plane2 => z 1 := (EuclideanSpace.proj 1).continuous.measurable
  obtain ⟨iL, -, hiL⟩ := exists_mem_eq_inf' univ_nonempty (fun i : Fin k => P i 0)
  obtain ⟨iR, -, hiR⟩ := exists_mem_eq_sup' univ_nonempty (fun i : Fin k => P i 0)
  obtain ⟨iT, -, hiT⟩ := exists_mem_eq_sup' univ_nonempty (fun i : Fin k => P i 1)
  let PL := closedBall (P iL) r ∩ {z | z 0 < P iL 0}; let PR := closedBall (P iR) r ∩ {z | P iR 0 < z 0}
  have mPR : MeasurableSet PR := measurableSet_closedBall.inter (measurableSet_lt measurable_const m0)
  have hLs : PL ⊆ U \ Box := fun z ⟨hB, hz0⟩ => ⟨mem_iUnion.mpr ⟨iL, hB⟩, fun hz =>
    by linarith [hz.1.1, show z 0 < P iL 0 from hz0]⟩
  have hRs : PR ⊆ U \ Box := fun z ⟨hB, hz0⟩ => ⟨mem_iUnion.mpr ⟨iR, hB⟩, fun hz =>
    by linarith [hz.1.2, show P iR 0 < z 0 from hz0]⟩
  have pBnd : ∀ c i, pInf hk P c ≤ P i c ∧ P i c ≤ pSup hk P c :=
    fun c i => ⟨inf'_le (fun j => P j c) (Finset.mem_univ i), le_sup' (fun j => P j c) (Finset.mem_univ i)⟩
  have ha1b1 := (pBnd 1 iL).1.trans (pBnd 1 iL).2; have hdLR : Disjoint PL PR := Set.disjoint_left.mpr fun z hL hR =>
    not_lt.mpr (hiL ▸ inf'_le (fun i => P i 0) (Finset.mem_univ iR)) ((hR.2 : P iR 0 < z 0).trans hL.2)
  have ⟨hLv, _⟩ := plane2_halfDisk_left_right (P iL) hr; have hRv := (plane2_halfDisk_left_right (P iR) hr).2
  have hadd : ∀ {S : Set Plane2} {v : ℝ}, 0 ≤ v → MeasurableSet S → Disjoint PL S → Disjoint PR S → S ⊆ U \ Box →
      ofReal v ≤ volume S → ofReal (π * r ^ 2 + v) ≤ volume (U \ Box) := fun {S v} hv0 mS dL dR hS hSv =>
    ((by rw [hLv, hRv, ← ofReal_add (by positivity) (by positivity), ← ofReal_add (by positivity) hv0]; congr 1; ring :
      ofReal (π * r ^ 2 + v) = volume PL + volume PR + ofReal v).trans_le (by
      rw [measure_union (Disjoint.union_left dL dR) mS, measure_union hdLR mPR]; exact add_le_add le_rfl hSv)).trans
      (measure_mono (union_subset (union_subset hLs hRs) hS))
  have hpi2 := pi_lt_d2; by_cases hh : b1 - a1 ≤ r / 2
  · let w_s := min (b0 - a0) (r / 2)
    have hw_s : 0 ≤ w_s := le_min (sub_nonneg.mpr ((pBnd 0 iL).1.trans (pBnd 0 iL).2)) (by linarith)
    let I0 := Icc a0 (a0 + w_s); let I1 := Icc (P iL 1 - 3 * r / 4) (P iL 1 + 3 * r / 4)
    let Strip : Set Plane2 := {z | z 0 ∈ I0 ∧ z 1 ∈ I1 \ Icc a1 b1}; have hPiL1 := pBnd 1 iL
    have hSs : Strip ⊆ U \ Box := fun z ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩, hn1⟩ => ⟨mem_iUnion.mpr ⟨iL,
      mem_closedBall_of_coord_le hr.le (abs_le.mpr ⟨by linarith,
        by linarith [min_le_right (b0 - a0) (r / 2)]⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)⟩, fun h => hn1 h.2⟩
    have hSp : ofReal (w_s * r) ≤ volume Strip := by
      rw [show Strip = (fun z : Plane2 => (z 0, z 1)) ⁻¹' (I0 ×ˢ (I1 \ Icc a1 b1)) from rfl,
        plane2_toProd_mp.measure_preimage (measurableSet_Icc.prod (measurableSet_Icc.diff
        measurableSet_Icc)).nullMeasurableSet, Measure.prod_prod]
      have hI1v : ofReal r ≤ volume (I1 \ Icc a1 b1) := by
        have hle : volume I1 ≤ volume (I1 \ Icc a1 b1) + volume (Icc a1 b1) := (measure_mono (subset_sdiff_union I1
          (Icc a1 b1))).trans (measure_union_le (I1 \ Icc a1 b1) (Icc a1 b1))
        rw [show volume I1 = ofReal (3 * r / 2) by rw [volume_Icc]; congr 1; ring, volume_Icc] at hle
        exact (ENNReal.add_le_add_iff_right ofReal_ne_top).mp (((ofReal_add hr.le (sub_nonneg.mpr
          ha1b1)).symm.trans_le (ofReal_le_ofReal (by linarith))).trans hle)
      rw [volume_Icc, add_sub_cancel_left, ofReal_mul hw_s]; gcongr
    have hmul : (1 / 2000 * π * r) * r ≤ w_s * r := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (by linarith : 1 / 2000 * π ≤ 1 / 600) hr.le).trans
        (by linarith [le_min hw (by linarith : r / 600 ≤ r / 2)] : 1 / 600 * r ≤ w_s)) hr.le
    refine (ofReal_le_ofReal (by linarith [(by ring : (1 + 1 / 2000) * π * r ^ 2 = π * r ^ 2 +
      (1 / 2000 * π * r) * r)])).trans (hadd (mul_nonneg hw_s hr.le) ((m0 measurableSet_Icc).inter
      (m1 (measurableSet_Icc.diff measurableSet_Icc))) (Set.disjoint_left.mpr fun _ hL hS =>
        by linarith [show _ < P iL 0 from hL.2, show a0 ≤ _ from hS.1.1]) (Set.disjoint_left.mpr fun _ hR hS
        => by linarith [show P iR 0 < _ from hR.2, show _ ≤ a0 + w_s from hS.1.2,
              min_le_left (b0 - a0) (r / 2)]) hSs hSp)
  · have hwh : r / 2 ≤ b0 - a0 := by linarith
    let Rtop := {z : Plane2 | z 0 ∈ Icc (max a0 (P iT 0 - r / 2)) (min b0 (P iT 0 + r / 2)) ∧ z 1 ∈ Ioc b1 (b1 + 3 * r /
      4)}
    have hTs : Rtop ⊆ U \ Box := fun z ⟨hz0, hz1⟩ => ⟨mem_iUnion.mpr ⟨iT, mem_closedBall_of_coord_le hr.le (abs_le.mpr
      ⟨by linarith [le_max_right a0 (P iT 0 - r / 2), hz0.1],
       by linarith [min_le_right b0 (P iT 0 + r / 2), hz0.2]⟩)
      (abs_le.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩)⟩,
      fun hzB => by linarith [hz1.1, hzB.2.2]⟩
    have hTv : ofReal (3 / 8 * r ^ 2) ≤ volume Rtop := by
      obtain ⟨hx1, hx2⟩ := pBnd 0 iT
      have hwi : r / 2 ≤ min b0 (P iT 0 + r / 2) - max a0 (P iT 0 - r / 2) := by
        rcases le_total a0 (P iT 0 - r / 2) with h1 | h1 <;> rcases le_total b0 (P iT 0 + r / 2) with h2 | h2 <;>
          simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h1, h2] <;> linarith
      rw [show Rtop = (fun z : Plane2 => (z 0, z 1)) ⁻¹' (Icc (max a0 (P iT 0 - r / 2)) (min b0 (P iT 0 + r / 2)) ×ˢ Ioc
        b1 (b1 + 3 * r / 4)) from rfl, plane2_toProd_mp.measure_preimage (measurableSet_Icc.prod
        measurableSet_Ioc).nullMeasurableSet, Measure.prod_prod, volume_Icc, volume_Ioc, add_sub_cancel_left,
        ← ofReal_mul (by linarith)]
      exact ofReal_le_ofReal ((show 3 / 8 * r ^ 2 = (r / 2) * (3 * r / 4) by ring) ▸
        mul_le_mul_of_nonneg_right hwi (by linarith))
    refine (ofReal_le_ofReal (by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r))).trans
      (hadd (S := Rtop) (by positivity) ((m0 measurableSet_Icc).inter (m1 measurableSet_Ioc)) (Set.disjoint_left.mpr fun
        z hL hS => (hL.2 : z 0 < P iL 0).not_ge ((hiL.symm.trans_le (le_max_left a0 (P iT 0 - r / 2))).trans
        hS.1.1)) (Set.disjoint_left.mpr fun z hR hS => (hR.2 : P iR 0 < z 0).not_ge (hS.1.2.trans ((min_le_left b0 (P iT
        0 + r / 2)).trans_eq hiR))) hTs hTv)
private lemma plane2_box_collar_area_ge {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Plane2) {r : ℝ} (hr : 0 < r) (hdiam : ∃ i j :
    Fin k, r / 600 ≤ max |P i 0 - P j 0| |P i 1 - P j 1|) : ofReal ((1 + 1 / 2000 : ℝ) * π * r ^ 2) ≤ volume ((⋃ i : Fin
    k, closedBall (P i) r) \ {z | z 0 ∈ Icc (pInf hk P 0) (pSup hk P 0) ∧ z 1 ∈ Icc (pInf hk P 1) (pSup hk P 1)}) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set a0 := pInf hk P 0; set b0 := pSup hk P 0; set a1 := pInf hk P 1; set b1 := pSup hk P 1
  obtain ⟨i₀, j₀, hd⟩ := hdiam
  have hb : ∀ c : Fin 2, |P i₀ c - P j₀ c| ≤ pSup hk P c - pInf hk P c := fun c => abs_sub_le_iff.mpr
    ⟨by linarith [inf'_le (f := fun i => P i c) (Finset.mem_univ j₀),
        le_sup' (f := fun i => P i c) (Finset.mem_univ i₀)],
     by linarith [inf'_le (f := fun i => P i c) (Finset.mem_univ i₀),
        le_sup' (f := fun i => P i c) (Finset.mem_univ j₀)]⟩
  have hmax := max_le ((hb 0).trans (le_max_left _ _)) ((hb 1).trans (le_max_right _ _))
  rcases le_total (b1 - a1) (b0 - a0) with hle | hge
  · exact plane2_box_collar_area_ge_of_le hk P hr hle (hd.trans (hmax.trans (max_eq_left hle).le))
  · let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume (volume.prod (volume : Measure ℝ)) := (show (e : Plane2 → ℝ × ℝ) = fun v =>
      (v 0, v 1) from rfl) ▸ plane2_toProd_mp
    let sw := fun z : Plane2 => WithLp.toLp 2 ![z 1, z 0]; have hpres : MeasurePreserving sw volume volume := by
      rw [show sw = e.symm ∘ Prod.swap ∘ e by ext z i; fin_cases i <;> rfl]
      exact he.symm.comp (Measure.measurePreserving_swap.comp he)
    let P' : Fin k → Plane2 := sw ∘ P; let Box' : Set Plane2 := {z | z 0 ∈ Icc a1 b1 ∧ z 1 ∈ Icc a0 b0}
    have hds : ∀ z i, ‖sw z - P' i‖ = ‖z - P i‖ := fun z i => by
      rw [norm_eq_of_L2, norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [sw, P', Pi.sub_apply]; exact congrArg sqrt (add_comm _ _)
    have hpre : sw ⁻¹' ((⋃ i, closedBall (P' i) r) \ Box') = (⋃ i, closedBall (P i) r) \ {z | z 0 ∈ Icc a0 b0 ∧ z 1 ∈
      Icc a1 b1} := by
      ext z; constructor <;> rintro ⟨hzU, hzB⟩ <;> refine ⟨?_, fun h => hzB ⟨h.2, h.1⟩⟩ <;> obtain ⟨i, hi⟩ :=
        mem_iUnion.mp hzU <;> refine mem_iUnion.mpr ⟨i, ?_⟩
      · simpa only [mem_closedBall, dist_eq_norm, ← hds z i] using hi
      · simpa only [mem_closedBall, dist_eq_norm, hds z i] using hi
    have hm' : MeasurableSet ((⋃ i, closedBall (P' i) r) \ Box') := (MeasurableSet.iUnion fun _ =>
      measurableSet_closedBall).diff (((EuclideanSpace.proj 0).continuous.measurable measurableSet_Icc).inter
      ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Icc))
    dsimp only; rw [← hpre, hpres.measure_preimage hm'.nullMeasurableSet]
    exact plane2_box_collar_area_ge_of_le hk P' hr hge (hd.trans (hmax.trans (max_eq_right hge).le))
/-- Measurable torus coordinate bounding box lifted around a root vertex `u₀`. -/
noncomputable def torusBoxFinset {n : ℕ} (X : Fin n → Torus2) (u₀ : Fin n) (E : Finset (Fin n)) (hE : u₀ ∈ E) : Set
    Torus2 :=
  let hne : E.Nonempty := ⟨u₀, hE⟩; let P : Fin n → Plane2 := fun w => liftPlane2 (X w - X u₀)
  (fun y : Torus2 => liftPlane2 (y - X u₀)) ⁻¹' {z | z 0 ∈ Icc (E.inf' hne fun w => P w 0) (E.sup' hne fun w => P w 0) ∧
    z 1 ∈ Icc (E.inf' hne fun w => P w 1) (E.sup' hne fun w => P w 1)}
/-- Measurable torus coordinate bounding box lifted around `Q ⟨0, _⟩`. -/
noncomputable def torusBox {k : ℕ} (hk : 1 ≤ k) (Q : Fin k → Torus2) : Set Torus2 :=
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩; let P : Fin k → Plane2 := fun i => liftPlane2 (Q i - Q ⟨0, by omega⟩)
  (fun y : Torus2 => liftPlane2 (y - Q ⟨0, by omega⟩)) ⁻¹' {z | z 0 ∈ Icc (Finset.univ.inf' univ_nonempty fun i
    => P i 0) (Finset.univ.sup' univ_nonempty fun i => P i 0) ∧ z 1 ∈ Icc (Finset.univ.inf' univ_nonempty
    fun i => P i 1) (Finset.univ.sup' univ_nonempty fun i => P i 1)}
/-- `torusBox` is invariant under coordinate permutation keeping the root vertex at `0`. -/
lemma torusBox_perm_eq {n k : ℕ} (hk : 1 ≤ k) (X : Fin n → Torus2) (E : Finset (Fin n)) (e : Fin k ≃ E) {u₀ : Fin
    n} (hE : u₀ ∈ E) : torusBox hk (fun i => X (e (Equiv.swap ⟨0, by omega⟩ (e.symm ⟨u₀, hE⟩) i)).1) = torusBoxFinset X
    u₀ E hE := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; ext y; dsimp only [torusBox, torusBoxFinset, Set.mem_preimage, mem_ofPred_eq]
  set sw : Fin k ≃ Fin k := Equiv.swap ⟨0, hk⟩ (e.symm ⟨u₀, hE⟩)
  have hroot : X (e (sw ⟨0, hk⟩)).1 = X u₀ := by simp only [sw, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have hmap : ∀ c : Fin 2, (Finset.univ.inf' univ_nonempty fun i => liftPlane2 (X (e (sw i)).1 - X u₀) c) =
    E.inf' ⟨u₀, hE⟩ (fun w => liftPlane2 (X w - X u₀) c) ∧ (Finset.univ.sup' univ_nonempty fun i => liftPlane2 (X (e (sw
      i)).1 - X u₀) c) = E.sup' ⟨u₀, hE⟩ (fun w => liftPlane2 (X w - X u₀) c) := fun c => ⟨le_antisymm (Finset.le_inf' _
      _ fun w hw => (inf'_le (fun i => liftPlane2 (X (e (sw i)).1 - X u₀) c) (Finset.mem_univ (sw.symm (e.symm ⟨w,
      hw⟩)))).trans_eq (by simp only [Equiv.apply_symm_apply])) (Finset.le_inf' _ _ fun i _ => inf'_le (fun w =>
      liftPlane2 (X w - X u₀) c) (e (sw i)).2), le_antisymm (sup'_le _ _ fun i _ => le_sup' (fun w => liftPlane2 (X w -
      X u₀) c) (e (sw i)).2) (sup'_le _ _ fun w hw => (le_sup' (fun i => liftPlane2 (X (e (sw i)).1 - X u₀)
      c) (Finset.mem_univ (sw.symm (e.symm ⟨w, hw⟩)))).trans_eq' (by simp only [Equiv.apply_symm_apply]))⟩
  simp_rw [hroot]; rw [(hmap 0).1, (hmap 0).2, (hmap 1).1, (hmap 1).2]
/-- Jointly measurable membership relation `(Q, y) ↦ y ∈ torusBox hk Q`. -/
lemma measurableSet_torusBox_prod {k : ℕ} (hk : 1 ≤ k) : MeasurableSet {p : (Fin k → Torus2) × Torus2 | p.2 ∈ torusBox
    hk p.1} := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; let ld (p : Cfg k × Torus2) (x : Torus2) := liftPlane2 (x - p.1 ⟨0, hk⟩)
  have hm_pt : ∀ (c : Fin 2) (i : Fin k), Measurable fun p : (Cfg k) × Torus2 => ld p (p.1 i) c := fun c i =>
    (EuclideanSpace.proj c).continuous.measurable.comp <| measurable_liftPlane2.comp <| ((measurable_pi_apply i).comp
    measurable_fst).sub ((measurable_pi_apply (⟨0, hk⟩ : Fin k)).comp measurable_fst)
  have hm_y : ∀ c : Fin 2, Measurable fun p : (Cfg k) × Torus2 => ld p p.2 c := fun c => (EuclideanSpace.proj
    c).continuous.measurable.comp <| measurable_liftPlane2.comp <| measurable_snd.sub ((measurable_pi_apply
    (⟨0, hk⟩ : Fin k)).comp measurable_fst)
  have hc : ∀ c : Fin 2, MeasurableSet {p : (Cfg k) × Torus2 | ld p p.2 c ∈ Icc (Finset.univ.inf' univ_nonempty
    fun i => ld p (p.1 i) c) (Finset.univ.sup' univ_nonempty fun i => ld p (p.1 i) c)} := fun c => by
    have heq : {p : (Cfg k) × Torus2 | ld p p.2 c ∈ Icc (Finset.univ.inf' univ_nonempty fun i => ld p (p.1 i) c)
      (Finset.univ.sup' univ_nonempty fun i => ld p (p.1 i) c)} = (⋃ i : Fin k, {p | ld p (p.1 i) c ≤ ld p p.2
      c}) ∩ (⋃ i : Fin k, {p | ld p p.2 c ≤ ld p (p.1 i) c}) := by
      ext p; simp only [mem_ofPred_eq, Set.mem_Icc, mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨hl, hr⟩ => by
          obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => ld p (p.1 i) c)
          obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => ld p (p.1 i) c)
          exact ⟨⟨i, hi ▸ hl⟩, ⟨j, hj ▸ hr⟩⟩,
        fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨(inf'_le (fun l => ld p (p.1 l) c) (Finset.mem_univ i)).trans hi, hj.trans (le_sup'
          (fun l => ld p (p.1 l) c) (Finset.mem_univ j))⟩⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun i => measurableSet_le (hm_pt c i) (hm_y c)).inter (MeasurableSet.iUnion fun i =>
      measurableSet_le (hm_y c) (hm_pt c i))
  exact (hc 0).inter (hc 1)
/-- **Torus Lifting of Bounding-Box Collar Bound (`Torus2`, general radius `R * r`):** for `0 < r`
with `(2 * R + 1) * r < 1 / 2`, any tuple localized within `R * r` with `r / 400 < diam` satisfies
`torusMeas2 (⋃ balls \ torusBox) ≥ (1 + 1/2000) π r²`. -/
theorem torus2_box_collar_area_ge_of_rad {k : ℕ} (hk : 1 ≤ k) (Q : Fin k → Torus2) {r R : ℝ} (hr : 0 < r) (hR0 : 0 ≤ R)
    (hr_small : (2 * R + 1) * r < 1 / 2) (hclose : ∀ i : Fin k, dist (Q i) (Q ⟨0, by omega⟩) ≤ R * r) (hdiam : ∃ i
    j : Fin k, r / 400 < dist (Q i) (Q j)) : MeasurableSet (torusBox hk Q) ∧ (∀ i : Fin k, Q i ∈ torusBox hk Q) ∧ ofReal
    ((1 + 1 / 2000 : ℝ) * π * r ^ 2) ≤ torusMeas2 ((⋃ i : Fin k, closedBall (Q i) r) \ torusBox hk Q) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; let q0 := Q ⟨0, hk⟩; let P : Fin k → Plane2 := fun i => liftPlane2 (Q i - q0)
  have hRr12 : (2 * R + 1) * r = 2 * (R * r) + r := by ring
  have hPc : ∀ (i : Fin k) (c : Fin 2), |P i c| ≤ R * r := fun i c => (norm_apply_le (P i) c).trans <| by
    rw [← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2, ← dist_eq_norm]; exact hclose i
  have hdl : ∀ i j : Fin k, dist (P i) (P j) = dist (Q i) (Q j) := fun i j => by
    have hsq : P i - P j ∈ centeredSq2 := by
      have hc : ∀ c : Fin 2, |P i c - P j c| < 1 / 2 := fun c => by
        have hs := abs_sub_le (P i c) 0 (P j c); rw [sub_zero, zero_sub, abs_neg] at hs; linarith [hs, hPc i c, hPc j c]
      exact ⟨⟨(abs_lt.mp (hc 0)).1, (abs_lt.mp (hc 0)).2.le⟩, ⟨(abs_lt.mp (hc 1)).1, (abs_lt.mp (hc 1)).2.le⟩⟩
    exact (dist_eq_norm _ _).trans ((norm_toTorus2_eq_of_mem hsq).symm.trans (by
      rw [dist_eq_norm]; congr 1; ext c; change (toTorus2 (P i)) c - (toTorus2 (P j)) c = _
      rw [toTorus2_liftPlane2, toTorus2_liftPlane2]; simp only [PiLp.sub_apply]; abel))
  obtain ⟨i₀, j₀, hd⟩ := hdiam; have hdiam_P : ∃ i j : Fin k, r / 600 ≤ max |P i 0 - P j 0| |P i 1 - P j 1| := by
    refine ⟨i₀, j₀, ?_⟩; set m := max |P i₀ 0 - P j₀ 0| |P i₀ 1 - P j₀ 1|
    have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _); have hlt : (r / 400) ^ 2 < dist (P i₀) (P j₀) ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := P i₀) (y := P j₀)]) (hdl i₀ j₀ ▸ hd)
    rw [dist_eq_norm, norm_sq_eq_of_L2, Fin.sum_univ_two] at hlt; simp only [PiLp.sub_apply, norm_eq_abs, sq_abs] at hlt
    have h0 := (sq_le_sq₀ (abs_nonneg _) hm0).mpr (le_max_left _ _)
    have h1 := (sq_le_sq₀ (abs_nonneg _) hm0).mpr (le_max_right _ _); rw [sq_abs] at h0 h1
    exact (sq_le_sq₀ (by linarith) hm0).mp (by
      linarith [(by ring : (r / 400) ^ 2 - 2 * (r / 600) ^ 2 = 1 / 1440000 * r ^ 2), sq_nonneg r])
  let BoxP : Set Plane2 := {z | z 0 ∈ Icc (pInf hk P 0) (pSup hk P 0) ∧ z 1 ∈ Icc (pInf hk P 1) (pSup hk P 1)}
  let A : Set Plane2 := (⋃ i : Fin k, closedBall (P i) r) \ BoxP
  have mBoxP : MeasurableSet BoxP := ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Icc).inter
    ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Icc)
  have mBoxT : MeasurableSet (torusBox hk Q) := mBoxP.preimage (measurable_liftPlane2.comp (measurable_id.sub
    measurable_const))
  have mA : MeasurableSet A := (MeasurableSet.iUnion fun _ => measurableSet_closedBall).diff mBoxP
  have hAsub : A ⊆ centeredSq2 := fun z ⟨hzU, _⟩ => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzU; have hc : ∀ c : Fin 2, |z c| < 1 / 2 := fun c => calc
      |z c| ≤ |z c - P i c| + |P i c| := by simpa only [sub_add_cancel] using abs_add_le (z c - P i c) (P i c)
      _ ≤ r + R * r :=
        add_le_add ((norm_apply_le (z - P i) c).trans (by rw [mem_closedBall, dist_eq_norm] at hi; exact hi)) (hPc i c)
      _ < 1 / 2 := by linarith [mul_nonneg hR0 hr.le]
    exact ⟨⟨(abs_lt.mp (hc 0)).1, (abs_lt.mp (hc 0)).2.le⟩, ⟨(abs_lt.mp (hc 1)).1, (abs_lt.mp (hc 1)).2.le⟩⟩
  let B0 : Set Torus2 := (q0 + ·) ⁻¹' ((⋃ i : Fin k, closedBall (Q i) r) \ torusBox hk Q)
  have hmap : ∀ z ∈ A, toTorus2 z ∈ B0 := fun z hzA => by
    have hz_sq := hAsub hzA; rcases hzA with ⟨hzU, hnBox⟩; obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
    refine ⟨mem_iUnion.mpr ⟨i, (show dist (q0 + toTorus2 z) (Q i) = dist (toTorus2 z) (toTorus2 (P i)) by
      rw [toTorus2_liftPlane2, dist_eq_norm, dist_eq_norm]; congr 1; abel).trans_le ((dist_toTorus2_le z (P i)).trans
        hi)⟩, fun hbox => hnBox ?_⟩
    rw [torusBox, Set.mem_preimage, show q0 + toTorus2 z - q0 = toTorus2 z by abel] at hbox
    rwa [show liftPlane2 (toTorus2 z) = z by
      ext c; have hzc : z c ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by fin_cases c <;> [exact hz_sq.1; exact hz_sq.2]
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ))
        (a := -(1 / 2 : ℝ)) ⟨hzc.1, by linarith [hzc.2]⟩)] at hbox
  refine ⟨mBoxT, fun i => ⟨⟨inf'_le (fun j => P j 0) (Finset.mem_univ i), le_sup' (fun j => P j 0) (Finset.mem_univ
    i)⟩, ⟨inf'_le (fun j => P j 1) (Finset.mem_univ i), le_sup' (fun j => P j 1) (Finset.mem_univ i)⟩⟩, ?_⟩
  exact (plane2_box_collar_area_ge hk P hr hdiam_P).trans <| (volume_le_torusMeas2_of_toTorus2_mapsTo hAsub mA
    hmap).trans_eq <| (torusMeas2_measurePreserving_add_left q0).measure_preimage ((MeasurableSet.iUnion fun _ =>
    measurableSet_closedBall).diff mBoxT).nullMeasurableSet
/-- Pairwise distance `X ↦ dist (X i) (X j)` on `Fin n → Torus2` is measurable. -/
lemma measurable_rgg_dist {n : ℕ} (i j : Fin n) : Measurable (fun X : Fin n → Torus2 => dist (X i) (X j)) :=
  ((continuous_apply i).dist (continuous_apply j)).measurable
private lemma measurable_rgg_avoid_ind {n : ℕ} (avoid : (Cfg n) → Set Torus2) (hm : MeasurableSet {p : (Cfg n) × Torus2
    | p.2 ∈ avoid p.1}) (i : Fin n) : Measurable (fun X : Cfg n => indicator (avoid X)ᶜ (fun _ => (1 : ℝ≥0∞)) (X
    i)) := by
  have heq : (fun X : Cfg n => indicator (avoid X)ᶜ (fun _ => (1 : ℝ≥0∞)) (X i)) =
      indicator {X | X i ∉ avoid X} (fun _ => 1) := by
    ext X; by_cases h : X i ∈ avoid X <;> simp only [indicator_apply, mem_compl_iff, mem_ofPred_eq, h,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]
  exact heq ▸ measurable_const.indicator ((hm.preimage (measurable_id.prodMk (measurable_pi_apply i))).compl)
private lemma lmarginal_rgg_avoid_eq {n : ℕ} (s : Finset (Fin n)) (avoid : (Cfg n) → Set Torus2) (havoid : ∀ X Y : Cfg
    n, (∀ j ∉ s, X j = Y j) → avoid X = avoid Y) (hm : MeasurableSet {p : (Cfg n) × Torus2 | p.2 ∈ avoid p.1}) (g : (Cfg
    n) → ℝ≥0∞) (hg : ∀ X Y : Cfg n, (∀ j ∉ s, X j = Y j) → g X = g Y) (hg_m : Measurable g) : ∫⋯∫⁻_s, (fun X => (∏ i ∈
    s, indicator (avoid X)ᶜ (fun _ => (1 : ℝ≥0∞)) (X i)) * g X) ∂(fun _ => torusMeas2) = fun X => (1 - torusMeas2 (avoid
    X)) ^ s.card * g X := by
  induction s using Finset.induction generalizing g with
  | empty => ext X; simp only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero, lmarginal_empty]
  | @insert a s' ha ih =>
    have ha' : ∀ X Y, (∀ j ∉ s', X j = Y j) → avoid X = avoid Y := fun X Y h => havoid X Y fun j hj => h j fun hm' =>
      hj (mem_insert_of_mem hm')
    have hg' : ∀ X Y, (∀ j ∉ s', X j = Y j) → g X = g Y := fun X Y h => hg X Y fun j hj => h j fun hm' =>
      hj (mem_insert_of_mem hm')
    have hm_a := measurable_rgg_avoid_ind avoid hm a
    have hm_f : Measurable (fun X => (∏ i ∈ insert a s', indicator (avoid X)ᶜ (fun _ => (1 : ℝ≥0∞)) (X i)) * g X) :=
      (measurable_prod _ fun i _ => measurable_rgg_avoid_ind avoid hm i).mul hg_m
    ext X; rw [lmarginal_insert _ hm_f ha X]
    have hupd : ∀ xₐ : Torus2, ∀ j ∉ insert a s', Function.update X a xₐ j = X j := fun xₐ j hj => by
      have hja : j ≠ a := fun h => hj (h ▸ mem_insert_self a s'); exact Function.update_of_ne hja xₐ X
    let g' : (Cfg n) → ℝ≥0∞ := fun Z => indicator (avoid Z)ᶜ (fun _ => 1) (Z a) * g Z
    have hinner : ∀ xₐ : Torus2, (∫⋯∫⁻_s', (fun Y => (∏ i ∈ insert a s', indicator (avoid Y)ᶜ (fun _ => (1 : ℝ≥0∞))
      (Y i)) * g Y) ∂(fun _ => torusMeas2)) (Function.update X a xₐ) = indicator (avoid X)ᶜ (fun _ => 1) xₐ *
      ((1 - torusMeas2 (avoid X)) ^ s'.card * g X) := fun xₐ => by
      have hsub : (fun Y => (∏ i ∈ insert a s', indicator (avoid Y)ᶜ (fun _ => (1 : ℝ≥0∞)) (Y i)) * g Y) = fun Z =>
        (∏ i ∈ s', indicator (avoid Z)ᶜ (fun _ => 1) (Z i)) * g' Z := by
        ext Z; simp only [g', prod_insert ha, mul_assoc]; rw [mul_left_comm]
      rw [hsub, congrFun (ih ha' g' (fun Y₁ Y₂ hY => by simp only [g', hY a ha, ha' Y₁ Y₂ hY, hg' Y₁ Y₂ hY]) (hm_a.mul
        hg_m)) (Function.update X a xₐ)]
      simp only [g', havoid _ X (hupd xₐ), hg _ X (hupd xₐ), Function.update_self]; rw [mul_left_comm]
    simp_rw [hinner]; have hm_av : MeasurableSet (avoid X) := hm.preimage (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ (measurable_const.indicator hm_av.compl), lintegral_indicator hm_av.compl,
      setLIntegral_const, one_mul, card_insert_of_notMem ha, measure_compl hm_av (measure_ne_top torusMeas2 _),
      measure_univ, pow_succ', mul_assoc]
private lemma lintegral_rgg_avoid_eq {n : ℕ} (s : Finset (Fin n)) (avoid : (Cfg n) → Set Torus2) (havoid : ∀ X Y : Cfg
    n, (∀ j ∉ s, X j = Y j) → avoid X = avoid Y) (hm : MeasurableSet {p : (Cfg n) × Torus2 | p.2 ∈ avoid p.1}) (g : (Cfg
    n) → ℝ≥0∞) (hg : ∀ X Y : Cfg n, (∀ j ∉ s, X j = Y j) → g X = g Y) (hg_m : Measurable g) : ∫⁻ X, (∏ i ∈ s,
    indicator (avoid X)ᶜ (fun _ => (1 : ℝ≥0∞)) (X i)) * g X ∂rggMeasure n = ∫⁻ X, (1 - torusMeas2 (avoid X)) ^ s.card *
    g X ∂rggMeasure n := by
  have hm_t : Measurable (fun X : Cfg n => torusMeas2 (avoid X)) := by
    have heq : (fun X => torusMeas2 (avoid X)) = fun X => ∫⁻ y : Torus2, indicator {p : (Cfg n) × Torus2 | p.2 ∈
      avoid p.1} (fun _ => 1) (X, y) ∂torusMeas2 := by
      ext X; have hm_av : MeasurableSet (avoid X) := hm.preimage (measurable_const.prodMk measurable_id)
      rw [← setLIntegral_one (avoid X), ← lintegral_indicator hm_av]; rfl
    exact heq ▸ Measurable.lintegral_prod_right (measurable_const.indicator hm)
  refine MeasureTheory.lintegral_eq_of_lmarginal_eq s ((measurable_prod _ fun i _ => measurable_rgg_avoid_ind
    avoid hm i).mul hg_m) (((measurable_const.sub hm_t).pow_const _).mul hg_m) ?_
  rw [lmarginal_rgg_avoid_eq s avoid havoid hm g hg hg_m]; ext X
  have heq' : ∀ y : ↥s → Torus2, (1 - torusMeas2 (avoid (Function.updateFinset X s y))) ^ s.card *
    g (Function.updateFinset X s y) = (1 - torusMeas2 (avoid X)) ^ s.card * g X := fun y => by
    have hYX : ∀ j ∉ s, Function.updateFinset X s y j = X j := fun j hj => by
      simp only [Function.updateFinset, hj, ↓reduceDIte]
    simp only [havoid _ X hYX, hg _ X hYX]
  simp only [lmarginal, heq', lintegral_const, measure_univ, mul_one]
/-- Shared `lintegral_rgg_proj_eq` helper used across core threshold modules. -/
lemma lintegral_rgg_proj_eq {n m : ℕ} (ι : Fin m ↪ Fin n) {f : (Fin m → Torus2) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ X : Fin
    n → Torus2, f (fun k => X (ι k)) ∂rggMeasure n = ∫⁻ Y : Fin m → Torus2, f Y ∂(Measure.pi fun _ : Fin m =>
    torusMeas2) := by
  let S : Finset (Fin n) := Finset.univ.image ι; let T : Finset (Fin n) := Finset.univ \ S
  have hcm := hf.comp (measurable_pi_iff.mpr fun k => (measurable_pi_apply (ι k) : Measurable fun X : Cfg n => X (ι k)))
  have hmT : ∫⋯∫⁻_T, (f ∘ fun X : Cfg n => fun k => X (ι k)) ∂(fun _ => torusMeas2) = f ∘ fun X : Cfg n => fun k =>
    X (ι k) := by
    ext X; have hf' : ∀ y : ↥T → Torus2, f (fun k => Function.updateFinset X T y (ι k)) = f (fun k => X (ι k)) :=
      fun y => by
        congr 1; funext k; simp
          only [Function.updateFinset, T, S, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        exists_apply_eq_apply, not_true_eq_false, and_false, ↓reduceDIte]
    simp only [lmarginal, Function.comp_apply, hf', lintegral_const, measure_univ, mul_one]
  have hu : (Finset.univ : Finset (Fin n)) = S ∪ T := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, T, Finset.mem_sdiff, true_and, em]
  let X₀ : Cfg n := fun _ => 0
  calc ∫⁻ X, f (fun k => X (ι k)) ∂rggMeasure n = (∫⋯∫⁻_Finset.univ, (f ∘ fun Z : Cfg n => fun k => Z (ι k)) ∂(fun _ =>
        torusMeas2)) X₀ := by rw [lmarginal_univ]; rfl
    _ = (∫⋯∫⁻_S, ∫⋯∫⁻_T, (f ∘ fun Z : Cfg n => fun k => Z (ι k)) ∂(fun _ => torusMeas2) ∂(fun _ => torusMeas2)) X₀ := by
        rw [hu, MeasureTheory.lmarginal_union _ _ hcm disjoint_sdiff_self_right]
    _ = (∫⋯∫⁻_Finset.univ, f ∂(fun _ : Fin m => torusMeas2)) (fun k => X₀ (ι k)) := by
        rw [hmT]; exact lmarginal_image ι.injective Finset.univ hf X₀
    _ = _ := by rw [lmarginal_univ]
/-- Exact conditional-avoidance factorization under `rggMeasure n` for a vertex subset `S`. -/
lemma rgg_subset_with_avoid_prob_eq {n k : ℕ} (S : Finset (Fin n)) (e : Fin k ≃ S) (P : (Fin k → Torus2) →
    Prop) (hmP : MeasurableSet {Y : Fin k → Torus2 | P Y}) (U : (Fin k → Torus2) → Set Torus2) (hmU : MeasurableSet
    {p : (Fin k → Torus2) × Torus2 | p.2 ∈ U p.1}) : (rggMeasure n) {X : Fin n → Torus2 | P (fun a => X (e a).1) ∧ ∀ v ∉
    S, X v ∉ U (fun a => X (e a).1)} = ∫⁻ Y : Fin k → Torus2, ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U Y))
    ^ (n - k)) Y ∂(Measure.pi fun _ : Fin k => torusMeas2) := by
  have hS : S.card = k := by simpa only [Fintype.card_fin, card_coe] using Fintype.card_congr e.symm
  let ι : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let T : Finset (Fin n) := Finset.univ \ S; let proj : (Cfg n) → (Cfg k) := fun X a => X (e a).1
  let avoid := fun X => U (proj X); let gSet := {Z | P (proj Z)}; let g := gSet.indicator (fun _ => (1 : ℝ≥0∞))
  have hm_proj : Measurable proj := measurable_pi_iff.mpr fun a => measurable_pi_apply (e a).1
  have hm_pred : MeasurableSet {p : (Cfg n) × Torus2 | p.2 ∈ avoid p.1} := hmU.preimage (hm_proj.prodMap measurable_id)
  let evSet : Set (Cfg n) := {X' | P (proj X') ∧ ∀ v ∉ S, X' v ∉ avoid X'}
  have hp_ind : ∀ X Y : Cfg n, (∀ i ∉ T, X i = Y i) → proj X = proj Y := fun X Y hXY => funext fun a => hXY (e a).1
    (by simp only [T, Finset.mem_sdiff, Finset.mem_univ, (e a).2, not_true_eq_false, and_false, not_false_eq_true])
  have hm_gSet : MeasurableSet gSet := hmP.preimage hm_proj
  have hg_ind : ∀ X Y, (∀ i ∉ T, X i = Y i) → g X = g Y := fun X Y hXY => by
    have hP : (X ∈ gSet) = (Y ∈ gSet) := congrArg P (hp_ind X Y hXY)
    by_cases h : X ∈ gSet <;> simp only [g, h, hP ▸ h, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
  have hm_ev : MeasurableSet evSet := hm_gSet.inter <| by
    have hS2 : {X' : Cfg n | ∀ v ∉ S, X' v ∉ avoid X'} = ⋂ v ∈ T, ((fun X : Cfg n => (proj X, X v)) ⁻¹' {p | p.2 ∈ U
      p.1})ᶜ := by ext X; simp only [T, avoid, mem_ofPred_eq, mem_iInter, mem_compl_iff, Set.mem_preimage,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
    change MeasurableSet {X' : Cfg n | ∀ v ∉ S, X' v ∉ avoid X'}; rw [hS2]
    exact MeasurableSet.biInter T.countable_toSet fun v _ => (hmU.preimage (hm_proj.prodMk (measurable_pi_apply
      v))).compl
  have hset : ∀ X, evSet.indicator (fun _ => (1 : ℝ≥0∞)) X = (∏ i ∈ T, indicator (avoid X)ᶜ (fun _ => 1) (X i)) *
    g X := fun X => by
    by_cases hX : X ∈ evSet
    · have h1 : X ∈ gSet := hX.1
      rw [indicator_of_mem hX, prod_eq_one fun i hi => by
        simp only [indicator_apply, mem_compl_iff, hX.2 i (Finset.mem_sdiff.mp hi).2, not_false_eq_true,
          ↓reduceIte], one_mul]
      simp only [g, indicator_of_mem h1]
    · by_cases h1 : ∀ i ∈ T, X i ∉ avoid X
      · have hn : X ∉ gSet := fun hP => hX ⟨hP, fun v hv => h1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)⟩
        rw [indicator_of_notMem hX, show g X = 0 from indicator_of_notMem hn _, mul_zero]
      · push Not at h1; obtain ⟨i₀, hi₀, hin⟩ := h1
        rw [indicator_of_notMem hX, prod_eq_zero hi₀ (by
          simp only [indicator_apply, mem_compl_iff, hin, not_true_eq_false, ↓reduceIte]), zero_mul]
  have hm_u : Measurable (fun Y : Cfg k => torusMeas2 (U Y)) := by
    have hfun : (fun Y => torusMeas2 (U Y)) = fun Y => ∫⁻ y : Torus2, indicator {p : (Cfg k) × Torus2 | p.2 ∈ U p.1}
      (fun _ => 1) (Y, y) ∂torusMeas2 := by
      ext Y; have hmUY : MeasurableSet (U Y) := hmU.preimage (measurable_const.prodMk measurable_id)
      rw [← setLIntegral_one (U Y), ← lintegral_indicator hmUY]; rfl
    exact hfun ▸ Measurable.lintegral_prod_right (measurable_const.indicator hmU)
  have hcardT : T.card = n - k := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS]
  rw [← setLIntegral_one _, ← lintegral_indicator hm_ev (fun _ => 1)]
  calc ∫⁻ X, evSet.indicator (fun _ => 1) X ∂rggMeasure n = ∫⁻ X, (∏ i ∈ T, indicator (avoid X)ᶜ (fun _ => 1)
        (X i)) * g X ∂rggMeasure n := by congr 1; ext X; exact hset X
    _ = ∫⁻ X, (1 - torusMeas2 (U (proj X))) ^ (n - k) * g X ∂rggMeasure n := hcardT ▸ lintegral_rgg_avoid_eq T avoid
          (fun X Y h => by simp only [avoid, hp_ind X Y h]) hm_pred g hg_ind (measurable_const.indicator hm_gSet)
    _ = ∫⁻ X, ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U Y)) ^ (n - k)) (proj X) ∂rggMeasure n := by
        congr 1; ext X; by_cases hX : P (proj X) <;> simp only [g, gSet, mem_ofPred_eq, hX, indicator_of_mem,
          indicator_of_notMem, not_false_eq_true, mul_one, mul_zero]
    _ = _ := lintegral_rgg_proj_eq ι (((measurable_const.sub hm_u).pow_const _).indicator hmP)
private noncomputable def lift01 (t : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 t : _).1
private lemma lift01_mem (t : AddCircle (1 : ℝ)) : lift01 t ∈ Ioc (0 : ℝ) 1 := by
  have h := (AddCircle.equivIoc (1 : ℝ) 0 t).2; dsimp [lift01]; exact ⟨h.1, by linarith [h.2]⟩
private lemma coe_int_addCircle (m : ℤ) : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  norm_eq_zero.mp (by rw [norm_eq, inv_one, one_mul, mul_one, round_intCast, sub_self, abs_zero])
private noncomputable def cellIdx1 {K : ℕ} (hK : 0 < K) (t : AddCircle (1 : ℝ)) : Fin K :=
  ⟨Nat.ceil (↑K * lift01 t) - 1, by
    have hK0 : (0 : ℝ) < K := cast_pos.mpr hK; have ht := lift01_mem t
    have := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left ht.2 hK0.le)
    have := Nat.ceil_pos.mpr (mul_pos hK0 ht.1); omega⟩
private lemma cellIdx1_eq_iff {K : ℕ} (hK : 0 < K) (t : AddCircle (1 : ℝ)) (a : Fin K) : cellIdx1 hK t = a ↔ lift01 t ∈
    Ioc ((a : ℝ) / K) (((a : ℝ) + 1) / K) := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK
  have h1 := Nat.ceil_pos.mpr (mul_pos hK0 (lift01_mem t).1); rw [Fin.ext_iff]; dsimp [cellIdx1]
  rw [show Nat.ceil (↑K * lift01 t) - 1 = a.1 ↔ a.1 < Nat.ceil (↑K * lift01 t) ∧ Nat.ceil (↑K * lift01 t)
    ≤ a.1 + 1 by omega,
    Nat.lt_ceil, Nat.ceil_le, cast_add, cast_one, Set.mem_Ioc, div_lt_iff₀ hK0, le_div_iff₀ hK0]
  exact and_congr (by rw [mul_comm (lift01 t)]) (by rw [mul_comm (lift01 t)])
/-- Center of the `a`-th `1/K`-subinterval on the unit circle `AddCircle 1`. -/
noncomputable def gridCenter1 {K : ℕ} (_hK : 0 < K) (a : Fin K) : AddCircle (1 : ℝ) :=
  ((((a : ℝ) + 1 / 2) / (K : ℝ) : ℝ) : AddCircle (1 : ℝ))
private lemma cellIdx1_dist_center_le {K : ℕ} (hK : 0 < K) {t : AddCircle (1 : ℝ)} {a : Fin K} (h : cellIdx1 hK
    t = a) : ‖t - gridCenter1 hK a‖ ≤ 1 / (2 * ↑K) := by
  obtain ⟨hlo, hhi⟩ := (cellIdx1_eq_iff hK t a).mp h
  have hcoe : ((lift01 t : ℝ) : AddCircle (1 : ℝ)) = t := (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply t
  have heq : t - gridCenter1 hK a = ((lift01 t - ((a : ℝ) + 1 / 2) / K : ℝ) : AddCircle (1 : ℝ)) := by
    conv_lhs => rw [← hcoe, gridCenter1, ← AddCircle.coe_sub]
  have hle := round_le (lift01 t - ((a : ℝ) + 1 / 2) / K) 0
  rw [heq, norm_eq]; simp only [inv_one, one_mul, mul_one, Int.cast_zero, sub_zero] at hle ⊢
  exact hle.trans (abs_le.mpr ⟨by
       rw [neg_le_sub_iff_le_add]; linarith [show ((a : ℝ) + 1 / 2) / K = (a : ℝ) / K + 1 / (2 * K) by ring],
     by
       rw [sub_le_iff_le_add]
       linarith [show ((a : ℝ) + 1) / K = 1 / (2 * K) + ((a : ℝ) + 1 / 2) / K by ring]⟩)
/-- Maps a point `x : Torus2` to its `K × K` grid cell index in `Fin K × Fin K`. -/
noncomputable def cellOf {K : ℕ} (hK : 0 < K) (x : Torus2) : Fin K × Fin K := (cellIdx1 hK (x 0), cellIdx1 hK (x 1))
/-- The `q`-th `1/K × 1/K` grid cell on `Torus2`. -/
def gridCell {K : ℕ} (hK : 0 < K) (q : Fin K × Fin K) : Set Torus2 := {x | cellOf hK x = q}
/-- Center point of grid cell `q` on `Torus2`. -/
noncomputable def gridCenter {K : ℕ} (hK : 0 < K) (q : Fin K × Fin K) : Torus2 :=
  WithLp.toLp 2 (fun i => if i = 0 then gridCenter1 hK q.1 else gridCenter1 hK q.2)
/-- Every point in `gridCell hK q` lies within `1 / (2K)` of `gridCenter hK q` per coordinate. -/
lemma mem_gridCell_dist_center_le {K : ℕ} (hK : 0 < K) {x : Torus2} {q : Fin K × Fin K} (hx : x ∈ gridCell hK
    q) (i : Fin 2) : ‖x i - gridCenter hK q i‖ ≤ 1 / (2 * ↑K) := by
  have hx' := Prod.ext_iff.mp hx
  fin_cases i <;> [exact cellIdx1_dist_center_le hK hx'.1; exact cellIdx1_dist_center_le hK hx'.2]
private lemma measurableSet_gridCell {K : ℕ} (hK : 0 < K) (q : Cell K) : MeasurableSet (gridCell hK q) := by
  have hm1 : ∀ a : Fin K, MeasurableSet {t : AddCircle (1 : ℝ) | cellIdx1 hK t = a} := fun a => (show {t | cellIdx1 hK t
    = a} = lift01 ⁻¹' Ioc ((a : ℝ) / K) (((a : ℝ) + 1) / K) from Set.ext fun t => cellIdx1_eq_iff hK t a) ▸
    measurableSet_Ioc.preimage (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)
  rw [show gridCell hK q = (fun x : Torus2 => x 0) ⁻¹' {t | cellIdx1 hK t = q.1} ∩ (fun x : Torus2 => x 1) ⁻¹' {t |
    cellIdx1 hK t = q.2} by ext x; simp only [gridCell, cellOf, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage,
    Prod.ext_iff]]
  exact ((hm1 q.1).preimage (PiLp.continuous_apply 2 _ 0).measurable).inter ((hm1 q.2).preimage (PiLp.continuous_apply 2
    _ 1).measurable)
private lemma torusMeas2_biUnion_gridCell_eq {K : ℕ} (hK : 0 < K) (E : Finset (Cell K)) : torusMeas2 (⋃ q ∈ E, gridCell
    hK q) = ofReal (↑E.card / (K : ℝ) ^ 2) := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK
  have hcell : ∀ q : Cell K, torusMeas2 (gridCell hK q) = ofReal (1 / ↑K ^ 2) := fun q => by
    have hm1 : ∀ a : Fin K, (volume : Measure (AddCircle (1 : ℝ))) {t | cellIdx1 hK t = a} = ofReal (1 / K) := fun a =>
      by
      have hmp := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b :=
        (0 : ℝ) + 1))).comp (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0))
      have heq : {t | cellIdx1 hK t = a} = (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) ⁻¹' Ioc ((a : ℝ) / K) (((a : ℝ)
        + 1) / K) := Set.ext fun t => cellIdx1_eq_iff hK t a
      have hsub : Ioc ((a : ℝ) / K) (((a : ℝ) + 1) / K) ⊆ Ioc (0 : ℝ) (0 + 1) := fun y ⟨h1, h2⟩ => ⟨lt_of_le_of_lt
        (by positivity) h1, h2.trans ((div_le_one_of_le₀ (by exact_mod_cast a.2) hK0.le).trans_eq (zero_add 1).symm)⟩
      rw [heq, hmp.measure_preimage measurableSet_Ioc.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr hsub, volume_Ioc]; congr 1; field_simp; ring
    let s0 := {t | cellIdx1 hK t = q.1}; let s1 := {t | cellIdx1 hK t = q.2}
    have hpre : (WithLp.toLp 2 : (Fin 2 → AddCircle (1 : ℝ)) → Torus2) ⁻¹' gridCell hK q = Set.univ.pi (fun i : Fin 2 =>
      if i = 0 then s0 else s1) := by
      ext x; simp only [Set.mem_preimage, gridCell, cellOf, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        Prod.ext_iff]
      exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i <;> assumption, fun h => ⟨h 0, h 1⟩⟩
    unfold torusMeas2
    rw [Measure.map_apply (WithLp.measurable_toLp 2 _) (measurableSet_gridCell hK q), hpre, Measure.pi_pi,
      Fin.prod_univ_two, show (if (0 : Fin 2) = 0 then s0 else s1) = s0 from rfl,
      show (if (1 : Fin 2) = 0 then s0 else s1) = s1 by simp only [Fin.reduceEq, ↓reduceIte],
      hm1 q.1, hm1 q.2, ← ofReal_mul (by positivity), one_div_mul_one_div, sq]
  rw [measure_biUnion_finset (fun p _ q _ hpq => Set.disjoint_left.mpr fun x h1 h2 => hpq (h1.symm.trans h2)) (fun q _
    => measurableSet_gridCell hK q)]
  simp_rw [hcell, sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (cast_nonneg _), mul_one_div]
/-- Exact probability that all vertices outside `S'` avoid grid cells `E`. -/
lemma pi_avoid_grid_eq {n K : ℕ} (hK : 0 < K) (S' : Finset (Fin n)) (E : Finset (Fin K × Fin K)) : (rggMeasure n)
    {X : Fin n → Torus2 | ∀ v ∉ S', X v ∉ ⋃ q ∈ E, gridCell hK q} = ofReal ((1 - ↑E.card / (K : ℝ) ^ 2) ^ (n -
    S'.card)) := by
  let U : Set Torus2 := ⋃ q ∈ E, gridCell hK q
  have hmU : MeasurableSet U := MeasurableSet.biUnion E.countable_toSet fun q _ => measurableSet_gridCell hK q
  have hpre : {X : Cfg n | ∀ v ∉ S', X v ∉ U} = Set.univ.pi (fun v => if v ∈ S' then Set.univ else Uᶜ) := by
    ext X; simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h v => by split_ifs with hv; exact trivial; exact h v hv,
      fun h v hv => by simpa only [hv, ↓reduceIte, mem_compl_iff] using h v⟩
  have hsub1 : ↑E.card / (K : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (card_le_univ E).trans_eq (by simp only [card_prod, Fintype.card_fin, sq]))
    (by positivity)
  have hmc : torusMeas2 Uᶜ = ofReal (1 - ↑E.card / ↑K ^ 2) := by
    rw [measure_compl hmU (measure_ne_top _ _), measure_univ, torusMeas2_biUnion_gridCell_eq hK E, show (1 : ℝ≥0∞) =
      ofReal 1 from ofReal_one.symm, ← ofReal_sub _ (by positivity)]
  change (rggMeasure n) {X | ∀ v ∉ S', X v ∉ U} = _
  rw [hpre]; unfold rggMeasure; rw [Measure.pi_pi, ← prod_filter_mul_prod_filter_not Finset.univ (· ∈ S')]
  have hp1 : ∏ v ∈ Finset.univ.filter (· ∈ S'), torusMeas2 (if v ∈ S' then Set.univ else Uᶜ) = 1 :=
    prod_eq_one fun v hv => by simp only [(mem_filter.mp hv).2, ↓reduceIte, measure_univ]
  have hcard : (Finset.univ.filter (· ∉ S')).card = n - S'.card := by
    rw [show Finset.univ.filter (· ∉ S') = Finset.univ \ S' by ext x; simp only [mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff], card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [hp1, one_mul, prod_congr rfl fun v hv => by
      split_ifs with h; exact False.elim ((mem_filter.mp hv).2 h); exact hmc,
    prod_const, hcard, ofReal_pow (sub_nonneg.mpr hsub1)]
/-- Monotonicity of `GridReach` under subset inclusion `S ⊆ T`. -/
lemma GridReach.mono {α : Type*} {adj : α → α → Prop} {S T : Finset α} (hST : S ⊆ T) {a b : α} (hab : GridReach adj S a
    b) : GridReach adj T a b := by
  induction hab with
  | refl ha => exact .refl (hST ha)
  | step ha hb h _ ih => exact .step (hST ha) (hST hb) h ih
/-- Any `GridReach` path from `P` to `¬ P` crosses an adjacent edge `(u, v)`. -/
lemma GridReach.crosses {α : Type*} {adj : α → α → Prop} {S : Finset α} {a b : α} (P : α → Prop) (ha : P a) (hb : ¬ P
    b) (w : GridReach adj S a b) : ∃ u ∈ S, ∃ v ∈ S, adj u v ∧ P u ∧ ¬ P v := by
  induction w with
  | refl _ => exact absurd ha hb
  | @step x y _ hx hy hxy _ ih => by_cases hyP : P y; exact ih hyP hb; exact ⟨x, hx, y, hy, hxy, ha, hyP⟩
/-- Cyclic successor `(a + 1) mod K` on `Fin K`. -/
def circNext {K : ℕ} (hK : 0 < K) (a : Fin K) : Fin K := ⟨(a.1 + 1) % K, Nat.mod_lt _ hK⟩
/-- Cyclic `1`-dimensional grid adjacency on `Fin K`. -/
def circAdj1 {K : ℕ} (hK : 0 < K) (a b : Fin K) : Prop := b = circNext hK a ∨ a = circNext hK b
/-- Symmetry of `circAdj1`. -/
lemma circAdj1_symm {K : ℕ} (hK : 0 < K) {a b : Fin K} (h : circAdj1 hK a b) : circAdj1 hK b a := h.elim Or.inr Or.inl
/-- Cyclic step shifts `gridCenter1` by `1 / K` on `AddCircle 1`. -/
lemma gridCenter1_circNext_eq {K : ℕ} (hK : 0 < K) (a : Fin K) : gridCenter1 hK (circNext hK a) - gridCenter1 hK
    a = ((1 / (K : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := cast_ne_zero.mpr hK.ne'; dsimp [gridCenter1, circNext]; rw [← AddCircle.coe_sub]
  rcases lt_or_eq_of_le (show a.1 + 1 ≤ K from a.2) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; push_cast; congr 1; field_simp; ring
  · rw [heq, Nat.mod_self, Nat.cast_zero, show ((0 : ℝ) + 1 / 2) / K - ((a : ℝ) + 1 / 2) / K = 1 / K - 1 by
        have : (a : ℝ) + 1 = K := by exact_mod_cast heq
        field_simp; linarith [this],
      sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg,
      show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℤ) : ℝ) by rw [Int.cast_one], coe_int_addCircle, neg_zero, add_zero]
/-- `4`-neighbor rook adjacency on the discrete `K × K` torus `Fin K × Fin K`. -/
def rookAdj {K : ℕ} (hK : 0 < K) (p q : Fin K × Fin K) : Prop :=
  (circAdj1 hK p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ circAdj1 hK p.2 q.2)
/-- Symmetry of `rookAdj`. -/
lemma rookAdj_symm {K : ℕ} (hK : 0 < K) {p q : Fin K × Fin K} (h : rookAdj hK p q) : rookAdj hK q p :=
  h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨circAdj1_symm hK h1, h2.symm⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, circAdj1_symm hK h2⟩)
/-- Rook-adjacent grid centers differ by at most `1 / K` in each coordinate. -/
lemma gridCenter_rookAdj_dist_le {K : ℕ} (hK : 0 < K) {p q : Fin K × Fin K} (h : rookAdj hK p q) (i : Fin
    2) : ‖gridCenter hK p i - gridCenter hK q i‖ ≤ 1 / (K : ℝ) := by
  have h1 : ∀ {a b : Fin K}, circAdj1 hK a b → ‖gridCenter1 hK a - gridCenter1 hK b‖ ≤ 1 / (K : ℝ) := fun {a b} hab =>
    by
    have hs : ∀ x : Fin K, ‖gridCenter1 hK (circNext hK x) - gridCenter1 hK x‖ ≤ 1 / (K : ℝ) := fun x => by
      rw [gridCenter1_circNext_eq hK x, norm_eq]; simp only [inv_one, one_mul, mul_one]
      simpa only [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / (K : ℝ))] using
        round_le (1 / (K : ℝ)) 0
    rcases hab with rfl | rfl; rw [norm_sub_rev]; exact hs a; exact hs b
  fin_cases i <;> rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h1 h1'
  · change ‖gridCenter1 hK p.1 - gridCenter1 hK q.1‖ ≤ _; rw [h1', sub_self, norm_zero]; positivity
  · change ‖gridCenter1 hK p.2 - gridCenter1 hK q.2‖ ≤ _; rw [h2', sub_self, norm_zero]; positivity
  · exact h1 h2'
/-- The full `K × K` discrete torus is rook-connected. -/
lemma gridAll_rookReach {K : ℕ} (hK : 0 < K) (p q : Fin K × Fin K) : GridReach (rookAdj hK) Finset.univ p q := by
  have hstep : ∀ (f : Fin K → Cell K), (∀ a, rookAdj hK (f a) (f (circNext hK a))) → ∀ (d : ℕ) (a : Fin K), GridReach
    (rookAdj hK) Finset.univ (f a) (f ⟨(a.1 + d) % K, Nat.mod_lt _ hK⟩) := fun f hf d => by
      induction d with
      | zero => intro a; simp only [add_zero, Nat.mod_eq_of_lt a.2, Fin.eta]; exact .refl (Finset.mem_univ _)
      | succ d ih =>
        intro a
        have heq : (⟨((a.1 + 1) % K + d) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨(a.1 + (d + 1)) % K, Nat.mod_lt _ hK⟩ :=
          Fin.ext (by dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 d])
        exact .step (Finset.mem_univ _) (Finset.mem_univ _) (hf a) (heq ▸ ih (circNext hK a))
  have hmod : ∀ a b : Fin K, (⟨(a.1 + ((b.1 + K - a.1) % K)) % K, Nat.mod_lt _ hK⟩ : Fin K) = b := fun a b => Fin.ext <|
    by dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.1 + (b.1 + K - a.1) = b.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  exact (hmod p.1 q.1 ▸ hstep (·, p.2) (fun _ => Or.inl ⟨Or.inl rfl, rfl⟩) ((q.1.1 + K - p.1.1) % K) p.1).trans
    (show GridReach (rookAdj hK) Finset.univ (q.1, p.2) (q.1, q.2) from hmod p.2 q.2 ▸ hstep (q.1, ·) (fun _ => Or.inr
    ⟨rfl, Or.inl rfl⟩) ((q.2.1 + K - p.2.1) % K) p.2)
/-- Centered integer lift of `a - a₀` into `(-K/2, K/2]` on `Fin K`. -/
def liftGrid1 (K : ℕ) (a₀ a : Fin K) : ℤ :=
  let d : ℤ := ((a.1 : ℤ) - (a₀.1 : ℤ)) % (K : ℤ)
  if d ≤ (K : ℤ) / 2 then d else d - (K : ℤ)
private def unliftGrid1 {K : ℕ} (hK : 0 < K) (a₀ : Fin K) (z : ℤ) : Fin K := ⟨(((a₀.1 : ℤ) + z) % (K : ℤ)).toNat, by
    have := emod_nonneg ((a₀.1 : ℤ) + z) (by omega : (K : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos ((a₀.1 : ℤ) + z) (by omega : (0 : ℤ) < K); omega⟩
private def unliftGrid {K : ℕ} (hK : 0 < K) (e₀ : Cell K) (p : ℤ × ℤ) : Cell K := (unliftGrid1 hK e₀.1 p.1, unliftGrid1
    hK e₀.2 p.2)
/-- Toroidal `ℓ_∞` grid distance `max |liftGrid1 a.1| |liftGrid1 a.2|` from `e₀`. -/
def lInfLift (K : ℕ) (e₀ q : Fin K × Fin K) : ℕ := max (liftGrid1 K e₀.1 q.1).natAbs (liftGrid1 K e₀.2 q.2).natAbs
private lemma unliftGrid1_liftGrid1 {K : ℕ} (hK : 0 < K) (a₀ a : Fin K) : unliftGrid1 hK a₀ (liftGrid1 K a₀ a) = a := by
  apply Fin.ext; dsimp [unliftGrid1]; have hadd : ((a₀.1 : ℤ) + ((a.1 : ℤ) - a₀.1) % K) % K = (a.1 : ℤ) := by
    rw [add_emod, emod_emod, ← add_emod, add_sub_cancel, emod_eq_of_lt (Int.natCast_nonneg _) (ofNat_lt.mpr a.2)]
  have hmod : ((a₀.1 : ℤ) + liftGrid1 K a₀ a) % K = (a.1 : ℤ) := by
    dsimp [liftGrid1]; split_ifs; · exact hadd
    · rw [← add_sub_assoc, sub_emod_right]; exact hadd
  exact Nat.cast_inj.mp (by rw [toNat_of_nonneg (emod_nonneg _ (natCast_ne_zero.mpr hK.ne')), hmod])
private lemma liftGrid1_unliftGrid1 {K : ℕ} (a₀ : Fin K) {z : ℤ} (hz : 2 * z.natAbs + 1 < K) : liftGrid1 K
    a₀ (unliftGrid1 (by omega) a₀ z) = z := by
  dsimp [liftGrid1, unliftGrid1]; have h0 : 0 ≤ ((a₀.1 : ℤ) + z) % K := emod_nonneg _ (by omega)
  rw [show ((((((a₀.1 : ℤ) + z) % K).toNat : ℤ) - a₀.1) % K) = z % K by
    rw [toNat_of_nonneg h0, sub_emod, emod_emod, ← sub_emod, add_sub_cancel_left]]
  by_cases hz0 : 0 ≤ z
  · rw [emod_eq_of_lt hz0 (by omega)]; split_ifs <;> omega
  · rw [show z % (K : ℤ) = z + K by
      conv_lhs => rw [show z = (z + K) - K by ring]
      rw [sub_emod_right, emod_eq_of_lt (by omega) (by omega)]]; split_ifs <;> omega
private lemma unliftGrid1_add_one {K : ℕ} (hK : 0 < K) (a₀ : Fin K) (z : ℤ) : unliftGrid1 hK a₀ (z + 1) = circNext
    hK (unliftGrid1 hK a₀ z) := by
  apply Fin.ext; dsimp [unliftGrid1, circNext]; have h0 : 0 ≤ ((a₀.1 : ℤ) + z) % K := emod_nonneg _ (by omega)
  have h0' : 0 ≤ ((a₀.1 : ℤ) + (z + 1)) % K := emod_nonneg _ (by omega)
  have h1 : (((((a₀.1 : ℤ) + z) % K).toNat + 1 : ℕ) : ℤ) % K = ((a₀.1 : ℤ) + (z + 1)) % K := by
    rw [cast_add, cast_one, toNat_of_nonneg h0, add_emod, emod_emod, ← add_emod, add_assoc]
  exact Nat.cast_inj.mp (by rw [toNat_of_nonneg h0', ← h1, Int.natCast_mod])
/-- A single rook step changes `lInfLift` by at most `1` whenever `2 * lInfLift + 3 < K`. -/
lemma lInfLift_step_le_gen {K : ℕ} (hK : 0 < K) (e₀ : Fin K × Fin K) {p q : Fin K × Fin K} (hp : 2 * lInfLift K e₀ p +
    3 < K) (hpq : rookAdj hK p q) : lInfLift K e₀ q ≤ lInfLift K e₀ p + 1 := by
  have h1D : ∀ (a₀ a b : Fin K), 2 * (liftGrid1 K a₀ a).natAbs + 3 < K → circAdj1 hK a b → (liftGrid1 K a₀ b).natAbs ≤
    (liftGrid1 K a₀ a).natAbs + 1 := fun a₀ a b ha hab => by
    set z := liftGrid1 K a₀ a; have hae : a = unliftGrid1 hK a₀ z := (unliftGrid1_liftGrid1 hK a₀ a).symm
    rcases hab with rfl | hba
    · rw [hae, ← unliftGrid1_add_one hK, liftGrid1_unliftGrid1 a₀ (by clear hae; omega)]; exact natAbs_add_le z 1
    · have hinj : ∀ {x y : Fin K}, circNext hK x = circNext hK y → x = y := fun {x y} h => by
        apply Fin.ext; have h' := congrArg Fin.val h; dsimp [circNext] at h'
        rcases lt_or_eq_of_le (show x.1 + 1 ≤ K from x.2) with hx | hx <;> rcases lt_or_eq_of_le (show y.1 + 1 ≤
          K from y.2) with hy | hy <;> simp only [Nat.mod_eq_of_lt, Nat.mod_self, hx, hy] at h' <;> omega
      have hbe : b = unliftGrid1 hK a₀ (z - 1) := hinj <| by rw [← hba, hae, ← unliftGrid1_add_one hK]; congr 1; ring
      rw [hbe, liftGrid1_unliftGrid1 a₀ (by clear hae hbe; omega)]; exact Int.natAbs_sub_le z 1
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h1D e₀.1 _ _ (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (le_max_left _ _)) 3) hp) h1
    dsimp [lInfLift] at *; rw [← h2]; exact max_le (this.trans (Nat.add_le_add_right (le_max_left _ _) 1))
      ((le_max_right _ _).trans (Nat.le_add_right _ 1))
  · have := h1D e₀.2 _ _ (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (le_max_right _ _)) 3) hp) h2
    dsimp [lInfLift] at *; rw [← h1]; exact max_le ((le_max_left _ _).trans (Nat.le_add_right _ 1))
      (this.trans (Nat.add_le_add_right (le_max_right _ _) 1))
private lemma gridCenter1_sub_norm_eq_liftGrid1 {K : ℕ} (hK : 0 < K) (c a : Fin K) : ((liftGrid1 K c a).natAbs : ℝ) /
    ↑K = ‖gridCenter1 hK a - gridCenter1 hK c‖ := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK; have hmod : ((a.1 : ℤ) - c.1 - liftGrid1 K c a) % K = 0 := by
    dsimp [liftGrid1]; split_ifs
    · rw [sub_emod, emod_emod, sub_self, zero_emod]
    · rw [← sub_add, Int.add_emod_right, sub_emod, emod_emod, sub_self, zero_emod]
  obtain ⟨m, hm⟩ := dvd_iff_emod_eq_zero.mpr hmod
  have hcoe : gridCenter1 hK a - gridCenter1 hK c = (((liftGrid1 K c a : ℝ) / (K : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    have hmR : ((a.1 : ℝ) - c.1) - (liftGrid1 K c a : ℝ) = ↑K * ↑m := (by exact_mod_cast hm); dsimp [gridCenter1]
    rw [← AddCircle.coe_sub, show ((a.1 : ℝ) + 1 / 2) / K - ((c.1 : ℝ) + 1 / 2) / K = (liftGrid1 K c a : ℝ) / K +
      (m : ℝ) by field_simp; linarith, AddCircle.coe_add, coe_int_addCircle, add_zero]
  have hle : (liftGrid1 K c a).natAbs ≤ K / 2 := by
    dsimp [liftGrid1]; have := emod_nonneg ((a.1 : ℤ) - c.1) (natCast_ne_zero.mpr hK.ne')
    have := Int.emod_lt_of_pos ((a.1 : ℤ) - c.1) (Int.natCast_pos.mpr hK); split_ifs <;> omega
  have hhalf : |(liftGrid1 K c a : ℝ) / ↑K| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hK0, div_le_iff₀ hK0, ← Int.cast_abs, abs_eq_natAbs, Int.cast_natCast]
    have : (2 : ℝ) * ((liftGrid1 K c a).natAbs : ℝ) ≤ K := by
      exact_mod_cast (show 2 * (liftGrid1 K c a).natAbs ≤ K by omega)
    linarith [this]
  rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa only [abs_one, one_div] using hhalf),
    abs_div, abs_of_pos hK0, ← Int.cast_abs, abs_eq_natAbs, Int.cast_natCast]
/-- Torus distance between grid centers is at most `√2 * lInfLift / K`. -/
lemma dist_gridCenter_le_lInfLift {K : ℕ} (hK : 0 < K) (e₀ q : Fin K × Fin K) : dist (gridCenter hK q) (gridCenter hK
    e₀) ≤ √2 * (lInfLift K e₀ q : ℝ) / (K : ℝ) := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK
  have hc0 : ‖gridCenter1 hK q.1 - gridCenter1 hK e₀.1‖ ≤ (lInfLift K e₀ q : ℝ) / K :=
    (gridCenter1_sub_norm_eq_liftGrid1 hK e₀.1 q.1).ge.trans (div_le_div_of_nonneg_right (cast_le.mpr (le_max_left _ _))
    hK0.le)
  have hc1 : ‖gridCenter1 hK q.2 - gridCenter1 hK e₀.2‖ ≤ (lInfLift K e₀ q : ℝ) / K :=
    (gridCenter1_sub_norm_eq_liftGrid1 hK e₀.2 q.2).ge.trans (div_le_div_of_nonneg_right (cast_le.mpr (le_max_right _
    _)) hK0.le)
  rw [dist_eq_norm, norm_eq_of_L2, Fin.sum_univ_two]
  have hsq : ‖(gridCenter hK q - gridCenter hK e₀) 0‖ ^ 2 + ‖(gridCenter hK q - gridCenter hK e₀) 1‖ ^ 2 ≤
    (√2 * (lInfLift K e₀ q : ℝ) / K) ^ 2 := (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hc0 2) (pow_le_pow_left₀
    (norm_nonneg _) hc1 2)).trans_eq (by rw [mul_div_assoc, mul_pow, sq_sqrt (by norm_num)]; ring)
  exact (sqrt_le_sqrt hsq).trans_eq (sqrt_sq (by positivity))
private lemma mem_Icc_of_natAbs_le {z : ℤ} {M : ℕ} (h : z.natAbs ≤ M) : z ∈ Finset.Icc (-(M : ℤ)) M :=
  Finset.mem_Icc.mpr ⟨by omega, by omega⟩
private lemma natAbs_le_of_mem_Icc {z : ℤ} {M : ℕ} (h : z ∈ Finset.Icc (-(M : ℤ)) M) : z.natAbs ≤ M := by
  have := Finset.mem_Icc.mp h; omega
/-- Cardinality of the `lInfLift`-ball of radius `M` is at most `(2M + 1)^2`. -/
lemma card_lInfLift_ball_le {K : ℕ} (hK : 0 < K) (e₀ : Fin K × Fin K) (M : ℕ) : (Finset.univ.filter (fun q : Fin K × Fin
    K => lInfLift K e₀ q ≤ M)).card ≤ (2 * M + 1) ^ 2 := by
  let B := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  have hB : B.card = (2 * M + 1) ^ 2 := by simp only [B, card_product, Int.card_Icc, sq]; congr 1 <;> omega
  refine le_trans (card_le_card_of_injOn (fun q => (liftGrid1 K e₀.1 q.1, liftGrid1 K e₀.2 q.2)) (fun q hq => by
      have hq' := (mem_filter.mp hq).2; dsimp [lInfLift] at hq'
      exact mem_product.mpr ⟨mem_Icc_of_natAbs_le ((le_max_left _ _).trans hq'),
        mem_Icc_of_natAbs_le ((le_max_right _ _).trans hq')⟩)
    (fun p _ q _ hpq => Prod.ext
      (by simpa [unliftGrid1_liftGrid1] using congrArg (unliftGrid1 hK e₀.1) (Prod.ext_iff.mp hpq).1)
      (by simpa [unliftGrid1_liftGrid1] using congrArg (unliftGrid1 hK e₀.2) (Prod.ext_iff.mp hpq).2))) hB.le
private def zRing (s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(s : ℤ)) s ×ˢ Finset.Icc (-(s : ℤ)) s).filter (fun p => max p.1.natAbs p.2.natAbs = s)
private def zAdj (p q : ℤ × ℤ) : Prop :=
  (q = (p.1 + 1, p.2) ∨ p = (q.1 + 1, q.2)) ∨ (q = (p.1, p.2 + 1) ∨ p = (q.1, q.2 + 1))
private lemma zRing_connected (s : ℕ) : ∀ u ∈ zRing s, ∀ v ∈ zRing s, GridReach zAdj (zRing s) u v := by
  have hm {x y : ℤ} (h : max x.natAbs y.natAbs = s) : (x, y) ∈ zRing s := mem_filter.mpr ⟨mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h⟩
  have hwalk (f : ℤ → ℤ × ℤ) (hf : ∀ t, -(s : ℤ) ≤ t → t ≤ s → f t ∈ zRing s) (ha : ∀ t, zAdj (f t) (f (t + 1)))
      (d : ℕ) : ∀ t : ℤ, -(s : ℤ) ≤ t → t + d = s → GridReach zAdj (zRing s) (f t) (f s) := by
    induction d with
    | zero => intro t _ ht; rw [show t = s by omega]; exact .refl (hf s (by omega) le_rfl)
    | succ d ih => intro t h1 h2; exact .step (hf t h1 (by omega)) (hf _ (by omega) (by omega)) (ha t) (ih (t + 1)
      (by omega) (by omega))
  have hrow (c : ℤ) (hc : c = s ∨ c = -s) (x : ℤ) (h1 : -(s : ℤ) ≤ x) (_ : x ≤ s) :=
    hwalk (·, c) (fun _ _ _ => hm (by omega)) (fun _ => Or.inl (Or.inl rfl)) ((s : ℤ) - x).toNat x h1 (by omega)
  have hcol (c : ℤ) (hc : c = s ∨ c = -s) (y : ℤ) (h1 : -(s : ℤ) ≤ y) (_ : y ≤ s) :=
    hwalk (c, ·) (fun _ _ _ => hm (by omega)) (fun _ => Or.inr (Or.inl rfl)) ((s : ℤ) - y).toNat y h1 (by omega)
  have hto : ∀ p ∈ zRing s, GridReach zAdj (zRing s) p (s, s) := fun ⟨x, y⟩ hp => by
    simp only [zRing, mem_filter, mem_product, Finset.mem_Icc] at hp
    rcases (by omega : y = (s : ℤ) ∨ x = (s : ℤ) ∨ y = -(s : ℤ) ∨ x = -(s : ℤ)) with rfl | rfl | rfl | rfl
    · exact hrow s (Or.inl rfl) x hp.1.1.1 hp.1.1.2
    · exact hcol s (Or.inl rfl) y hp.1.2.1 hp.1.2.2
    · exact (hrow (-s) (Or.inr rfl) x hp.1.1.1 hp.1.1.2).trans (hcol s (Or.inl rfl) (-s) le_rfl (by omega))
    · exact (hcol (-s) (Or.inr rfl) y hp.1.2.1 hp.1.2.2).trans (hrow s (Or.inl rfl) (-s) le_rfl (by omega))
  exact fun u hu v hv => (hto u hu).trans ((hto v hv).symm (fun h => h.elim (Or.inl ·.symm) (Or.inr ·.symm)))
/-- Each `lInfLift`-sphere of radius `s ≥ 1` with `2 * s + 1 < K` is rook-connected on the `K × K` torus. -/
lemma lInfLift_ring_connected_gen {K : ℕ} (e₀ : Fin K × Fin K) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : 2 * s + 1 < K) :
    let R := Finset.univ.filter (fun q : Fin K × Fin K => lInfLift K e₀ q = s)
    ∀ u ∈ R, ∀ v ∈ R, GridReach (rookAdj (by omega : 0 < K)) R u v := by
  intro R; let _ := hs1; have hK0 : 0 < K := by omega
  have hmap : ∀ {p q : ℤ × ℤ}, GridReach zAdj (zRing s) p q → GridReach (rookAdj hK0) R (unliftGrid hK0 e₀ p)
      (unliftGrid hK0 e₀ q) := fun hw => by
    have hmu : ∀ z ∈ zRing s, unliftGrid hK0 e₀ z ∈ R := fun z hz => by
      obtain ⟨hZ, hmax⟩ := mem_filter.mp hz; obtain ⟨hx, hy⟩ := mem_product.mp hZ
      have hx' := natAbs_le_of_mem_Icc hx; have hy' := natAbs_le_of_mem_Icc hy
      rw [mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; dsimp [lInfLift, unliftGrid]
      rw [liftGrid1_unliftGrid1 e₀.1 (by omega), liftGrid1_unliftGrid1 e₀.2 (by omega)]; exact hmax
    induction hw with
    | refl hz => exact .refl (hmu _ hz)
    | @step a b _ ha hb hab _ ih =>
      refine .step (hmu _ ha) (hmu _ hb) ?_ ih
      rcases hab with (rfl | rfl) | (rfl | rfl) <;> [exact Or.inl ⟨Or.inl (unliftGrid1_add_one hK0 e₀.1 a.1), rfl⟩;
        exact Or.inl ⟨Or.inr (unliftGrid1_add_one hK0 e₀.1 b.1), rfl⟩; exact Or.inr ⟨rfl, Or.inl (unliftGrid1_add_one
        hK0 e₀.2 a.2)⟩; exact Or.inr ⟨rfl, Or.inr (unliftGrid1_add_one hK0 e₀.2 b.2)⟩]
  have hok : ∀ w ∈ R, unliftGrid hK0 e₀ (liftGrid1 K e₀.1 w.1, liftGrid1 K e₀.2 w.2) = w ∧ (liftGrid1 K e₀.1 w.1,
    liftGrid1 K e₀.2 w.2) ∈ zRing s := fun w hw =>
    ⟨Prod.ext (unliftGrid1_liftGrid1 hK0 e₀.1 w.1) (unliftGrid1_liftGrid1 hK0 e₀.2 w.2), by
      have hl := (mem_filter.mp hw).2; dsimp [lInfLift] at hl
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc_of_natAbs_le ((le_max_left _ _).trans hl.le),
        mem_Icc_of_natAbs_le ((le_max_right _ _).trans hl.le)⟩, hl⟩⟩
  intro u hu v hv; rw [← (hok u hu).1, ← (hok v hv).1]; exact hmap (zRing_connected s _ (hok u hu).2 _ (hok v hv).2)
/-! ## Section 1: Penrose '03 Poissonization, Thinning, Chernoff Tails, & De-Poissonization -/
/-- Poisson probability weight `e^{-λ} λ^k / k!` for rate `λ ≥ 0` and count `k : ℕ`. -/
noncomputable def poissonWeight (lam : ℝ) (k : ℕ) : ℝ := exp (-lam) * lam ^ k / ↑k.factorial
/-- Every Poisson weight `poissonWeight lam k` is nonnegative when `0 ≤ lam`. -/
lemma poissonWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poissonWeight lam k := by
  unfold poissonWeight; positivity
/-- The Poisson weights `poissonWeight lam k` sum to `1` over `k : ℕ`. -/
theorem hasSum_poissonWeight (lam : ℝ) : HasSum (poissonWeight lam) 1 := by
  have hmul := (show HasSum (fun k : ℕ => lam ^ k / ↑k.factorial) (exp lam) by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using NormedSpace.expSeries_div_hasSum_exp lam).mul_left
      (exp (-lam))
  rw [← exp_add, neg_add_cancel, exp_zero] at hmul; exact hmul.congr_fun fun k => by unfold poissonWeight; ring
/-- The Poisson weights `poissonWeight lam` are summable. -/
lemma summable_poissonWeight (lam : ℝ) : Summable (poissonWeight lam) := (hasSum_poissonWeight lam).summable
/-- Exact Poisson MGF identity `∑' k, poissonWeight lam k * exp (t * k) = exp (lam * (exp t - 1))`. -/
theorem hasSum_poissonWeight_mul_exp (lam t : ℝ) : HasSum (fun k : ℕ => poissonWeight lam k * exp (t *
    ↑k)) (exp (lam * (exp t - 1))) := by
  have h := (hasSum_poissonWeight (lam * exp t)).mul_left (exp (lam * (exp t - 1)))
  rw [mul_one] at h; refine h.congr_fun fun k => ?_; unfold poissonWeight
  have he : exp (lam * (exp t - 1)) * exp (-(lam * exp t)) = exp (-lam) := by rw [← exp_add]; congr 1; ring
  have hk : (lam * exp t) ^ k = lam ^ k * exp (t * ↑k) := by rw [mul_pow, ← exp_nat_mul]; congr 2; ring
  rw [mul_div_assoc', ← mul_assoc, he, hk]; ring
private lemma poisson_chernoff_aux {lam s a : ℝ} (hlam : 0 ≤ lam) (P : ℕ → Prop) (hP : ∀ k, P k → 0 ≤ a + s * ↑k) : (∑'
    k : ℕ, if P k then poissonWeight lam k else 0) ≤ exp (a + lam * (exp s - 1)) := by
  let pw := poissonWeight lam; have hmgf := (hasSum_poissonWeight_mul_exp lam s).mul_left (exp a)
  have hdom : ∀ k : ℕ, (if P k then pw k else 0) ≤ exp a * (pw k * exp (s * ↑k)) := fun k => by
    split_ifs with hk
    · have h1 : (1 : ℝ) ≤ exp a * exp (s * ↑k) := by rw [← exp_add, one_le_exp_iff]; exact hP k hk
      exact (le_mul_of_one_le_right (poissonWeight_nonneg hlam k) h1).trans_eq (mul_left_comm _ _ _)
    · exact mul_nonneg (exp_nonneg _) (mul_nonneg (poissonWeight_nonneg hlam k) (exp_nonneg _))
  have hs := Summable.of_nonneg_of_le
    (fun k => by split_ifs; exact poissonWeight_nonneg hlam k; exact le_rfl) hdom hmgf.summable
  exact (hs.tsum_le_tsum hdom hmgf.summable).trans_eq (by rw [hmgf.tsum_eq, ← exp_add])
/-- **Poisson Upper Chernoff Bound:** for `0 ≤ lam`, `0 < t`, and threshold `m : ℝ`,
`∑' k, [m ≤ k] * pw k ≤ exp (-t * m + lam * (exp t - 1))`. -/
theorem poisson_chernoff_upper {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (m : ℝ) : (∑' k : ℕ, if m ≤ ↑k then
    poissonWeight lam k else 0) ≤ exp (-t * m + lam * (exp t - 1)) :=
  poisson_chernoff_aux hlam _ fun _ h => (mul_nonneg ht.le (sub_nonneg.mpr h)).trans_eq (by ring)
/-- **Poisson Lower Chernoff Bound:** for `0 ≤ lam`, `0 < t`, and threshold `m : ℝ`,
`∑' k, [k ≤ m] * poissonWeight lam k ≤ exp (t * m + lam * (exp (-t) - 1))`. -/
theorem poisson_chernoff_lower {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (m : ℝ) : (∑' k : ℕ, if ↑k ≤ m then
    poissonWeight lam k else 0) ≤ exp (t * m + lam * (exp (-t) - 1)) :=
  poisson_chernoff_aux hlam _ fun _ h => (mul_nonneg ht.le (sub_nonneg.mpr h)).trans_eq (by ring)
private lemma log_step_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (b - a) / b ≤ log b - log a := by
  have h := log_le_sub_one_of_pos (div_pos ha hb); rw [log_div ha.ne' hb.ne'] at h
  linarith [show a / b - 1 = -((b - a) / b) by field_simp; ring]
/-- **Two-Sided Exponential Poisson Tail Concentration (`Penrose '03`):** for `0 < lam` and
`0 < δ < 1`, both upper and lower deviations `|Po(lam) - lam| ≥ δ * lam` decay exponentially. -/
theorem poisson_two_sided_chernoff {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) : (∑' k : ℕ, if (1 + δ) *
    lam ≤ ↑k then poissonWeight lam k else 0) ≤ exp (-lam * (δ ^ 2 / (4 + 2 * δ))) ∧ (∑' k : ℕ, if ↑k ≤ (1 - δ) * lam
    then poissonWeight lam k else 0) ≤ exp (-lam * (δ ^ 2 / 4)) := by
  let _ := hδ1; constructor
  · refine (poisson_chernoff_upper hlam (log_pos (by linarith [hδ0] : 1 < 1 + δ)) ((1 + δ) * lam)).trans
      (exp_le_exp.mpr ?_)
    rw [exp_log (by linarith [hδ0] : 0 < 1 + δ), add_sub_cancel_left 1 δ]
    have h1 := log_step_lower zero_lt_one (by linarith [hδ0] : 0 < 1 + δ / 2);
    have h2 := log_step_lower (by linarith [hδ0] : 0 < 1 + δ / 2) (by linarith [hδ0] : 0 < 1 + δ)
    rw [log_one, sub_zero, add_sub_cancel_left 1 _] at h1; rw [show 1 + δ - (1 + δ / 2) = δ / 2 by ring] at h2
    have hlog : δ / 2 / (1 + δ / 2) + δ / 2 / (1 + δ) ≤ log (1 + δ) := by linarith
    have heq : (1 + δ) * (δ / 2 / (1 + δ / 2) + δ / 2 / (1 + δ)) - δ = δ ^ 2 / (4 + 2 * δ) := by
      field_simp [show (1 + δ / 2 : ℝ) ≠ 0 by linarith [hδ0], show (1 + δ : ℝ) ≠ 0 by linarith [hδ0],
        show (4 + 2 * δ : ℝ) ≠ 0 by linarith [hδ0]]; ring
    exact ((by ring : -log (1 + δ) * ((1 + δ) * lam) + lam * δ = -(lam * ((1 + δ) * log (1 + δ) - δ))).trans_le
      (neg_le_neg
      (mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left hlog (by linarith [hδ0] : 0 ≤ 1 + δ)]) hlam))).trans_eq (by ring)
  · refine (poisson_chernoff_lower hlam hδ0 ((1 - δ) * lam)).trans (exp_le_exp.mpr ?_)
    have heg : 1 + δ + δ ^ 2 / 4 ≤ exp δ := by
      have hsq := pow_le_pow_left₀ (by linarith [hδ0])
        (show 1 + δ / 2 ≤ exp (δ / 2) by linarith [add_one_le_exp (δ / 2)]) 2
      have he2 : (exp (δ / 2)) ^ 2 = exp δ := by rw [← exp_nat_mul]; congr 1; ring
      linarith [(by ring : (1 + δ / 2) ^ 2 = 1 + δ + δ ^ 2 / 4)]
    have hneg : exp (-δ) ≤ 1 - δ + 3 / 4 * δ ^ 2 := by
      rw [exp_neg]; have hpos : (0 : ℝ) < 1 + δ + δ ^ 2 / 4 := by positivity
      refine (inv_anti₀ hpos heg).trans ((inv_le_iff_one_le_mul₀' hpos).mpr ?_)
      linarith [show (1 + δ + δ ^ 2 / 4) * (1 - δ + 3 / 4 * δ ^ 2) =
        1 + 1 / 2 * δ ^ 3 + 3 / 16 * δ ^ 4 by ring, show (0 : ℝ) ≤ 1 / 2 * δ ^ 3 + 3 / 16 * δ ^ 4 by positivity]
    exact ((by ring : δ * ((1 - δ) * lam) + lam * (exp (-δ) - 1) = lam * (exp (-δ) - (1 - δ + δ ^ 2))).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hneg _) hlam)).trans_eq (by ring)
/-- **Poisson Thinning & Disjoint-Cell Independence (`Penrose '03`):**
summing the multinomial cell probability against `poissonWeight lam N` yields exact independent
Poisson weights `∏ i, poissonWeight (lam * p i) (k i)` across disjoint cells. -/
theorem poisson_thinning_disjoint_cells {m : ℕ} {lam : ℝ} {p : Fin m → ℝ} {k : Fin m → ℕ}
    (_hlam : 0 ≤ lam) (_hp : ∀ i, 0 ≤ p i) (_hpsum : ∑ i : Fin m, p i ≤ 1) :
    let K := ∑ i : Fin m, k i
    HasSum (fun r : ℕ => poissonWeight lam (K + r) * (↑((K + r).factorial) / ((∏ i : Fin m, ↑((k i).factorial)) *
      ↑r.factorial)) * (∏ i : Fin m, (p i) ^ (k i)) * (1 - ∑ i : Fin m, p i) ^ r) (∏ i : Fin m, poissonWeight (lam
      * p i) (k i)) := by
  intro K
  have hrem := (hasSum_poissonWeight (lam * (1 - ∑ i : Fin m, p i))).mul_left (∏ i : Fin m, poissonWeight (lam * p i)
    (k i))
  rw [mul_one] at hrem; refine hrem.congr_fun fun r => ?_; unfold poissonWeight
  have hexp : (∏ i : Fin m, exp (-(lam * p i))) * exp (-(lam * (1 - ∑ i : Fin m, p i))) = exp (-lam) := by
    rw [← exp_sum, ← exp_add]; congr 1; rw [sum_neg_distrib, ← mul_sum]; ring
  have hpl : ∏ i : Fin m, exp (-(lam * p i)) * (lam * p i) ^ (k i) / ↑((k i).factorial) = (∏ i : Fin m, exp (-(lam *
    p i))) * lam ^ K * (∏ i : Fin m, (p i) ^ (k i)) / (∏ i : Fin m, ↑((k i).factorial)) := by
    rw [prod_div_distrib, prod_mul_distrib]; simp_rw [mul_pow]; rw [prod_mul_distrib, prod_pow_eq_pow_sum]; ring
  have : (↑((K + r).factorial)) ≠ 0 := (by positivity); have : ↑r.factorial ≠ 0 := by positivity
  have : (∏ i : Fin m, ↑((k i).factorial)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by positivity
  rw [hpl, pow_add, mul_pow]; symm
  rw [show ((∏ i : Fin m, exp (-(lam * p i))) * lam ^ K * (∏ i : Fin m, p i ^ k i) / ∏ i : Fin m, ↑((k i).factorial)) *
    (exp (-(lam * (1 - ∑ i : Fin m, p i))) * (lam ^ r * (1 - ∑ i : Fin m, p i) ^ r) / ↑r.factorial) = ((∏ i : Fin m,
    exp (-(lam * p i))) * exp (-(lam * (1 - ∑ i : Fin m, p i)))) * (lam ^ K * lam ^ r) * (∏ i : Fin m, p i ^ k i) *
    (1 - ∑ i : Fin m, p i) ^ r / ((∏ i : Fin m, ↑((k i).factorial)) * ↑r.factorial) by ring, hexp]; field_simp
/-- **Monotone-Event De-Poissonization Sandwich (`Penrose '03`):**
for any increasing event probability sequence `P : ℕ → ℝ` in `[0, 1]` and bracket `nLo ≤ nHi`,
the Poissonized probability `∑' m, poissonWeight lam m * P m` is sandwiched between `P nLo`
and `P nHi` up to the Poisson tail probabilities outside `[nLo, nHi]`. -/
theorem depoissonize_monotone_sandwich {lam : ℝ} (hlam : 0 ≤ lam) {P : ℕ → ℝ} (hP0 : ∀ m, 0 ≤ P m) (hP1 : ∀ m, P
    m ≤ 1) (hmono : Monotone P) {nLo nHi : ℕ} : P nLo * (1 - ∑' m : ℕ, if m < nLo then poissonWeight lam m else 0) ≤ (∑'
    m : ℕ, poissonWeight lam m * P m) ∧ (∑' m : ℕ, poissonWeight lam m * P m) ≤ P nHi + (∑' m : ℕ, if nHi < m then
    poissonWeight lam m else 0) := by
  let pw := poissonWeight lam
  have hsI : ∀ (Q : ℕ → Prop) [DecidablePred Q], Summable (fun m => if Q m then pw m else 0) := fun _ _ =>
    Summable.of_nonneg_of_le (fun m => by split_ifs; exact poissonWeight_nonneg hlam m; exact le_rfl)
      (fun m => by split_ifs; exact le_rfl; exact poissonWeight_nonneg hlam m) (summable_poissonWeight lam)
  have hsumP : Summable (fun m => pw m * P m) := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (poissonWeight_nonneg hlam m) (hP0 m))
    (fun m => mul_le_of_le_one_right (poissonWeight_nonneg hlam m) (hP1 m)) (summable_poissonWeight lam)
  have hsumLo := hsI (· < nLo); have hge := hsI (nLo ≤ ·); have hsumHi := hsI (nHi < ·); constructor
  · have hsp : (∑' m, if m < nLo then pw m else 0) + (∑' m, if nLo ≤ m then pw m else 0) = 1 := by
      rw [← hsumLo.tsum_add hge, ← (hasSum_poissonWeight lam).tsum_eq]
      congr 1; ext m; simp only [show ∀ a b : ℕ, (a ≤ b) ↔ ¬(b < a) from fun _ _ => not_lt.symm]
      split_ifs <;> simp only [pw, add_zero, zero_add]
    calc P nLo * (1 - ∑' m, if m < nLo then pw m else 0) = P nLo * (∑' m, if nLo ≤ m then pw m else 0) := by
          congr 1; linarith
      _ = ∑' m, P nLo * (if nLo ≤ m then pw m else 0) := tsum_mul_left.symm
      _ ≤ _ := (hge.mul_left _).tsum_le_tsum (fun m => by
          split_ifs with hm
          · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmono hm) (poissonWeight_nonneg hlam m)
          · rw [mul_zero]; exact mul_nonneg (poissonWeight_nonneg hlam m) (hP0 m)) hsumP
  · have hdom : ∀ m, pw m * P m ≤ P nHi * pw m + (if nHi < m then pw m else 0) := fun m => by
      split_ifs with hm
      · linarith [mul_le_of_le_one_right (poissonWeight_nonneg hlam m) (hP1 m), mul_nonneg (hP0
          nHi) (poissonWeight_nonneg hlam m)]
      · rw [add_zero, mul_comm (pw m)]; exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hm)) (poissonWeight_nonneg
          hlam m)
    exact (hsumP.tsum_le_tsum hdom (((summable_poissonWeight lam).mul_left _).add hsumHi)).trans_eq (by
      rw [((summable_poissonWeight lam).mul_left _).tsum_add hsumHi, tsum_mul_left, (hasSum_poissonWeight lam).tsum_eq,
        mul_one])
/-! ## Section 3: Penrose '03 `[0, 1]^d` vs `𝕋^d` Boundary Shifts (`d = 2, k ≥ 3` & `d ≥ 3`) -/
/-- Unit hypercube `[0, 1]^d` in `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
/-- **Penrose '03 Orthant-Reflection Boundary Ball Volume (`[0, 1]^d`):**
if `x ∈ [0, 1]^d` lies on `m = F.card` boundary hyperplanes (`x i ∈ {0, 1}` for `i ∈ F`) and at
distance `≥ r` from all remaining faces (`r ≤ x i ≤ 1 - r` for `i ∉ F`) with `0 < r ≤ 1`, then
`volume (closedBall x r ∩ [0, 1]^d) = 2^{-m} * volume (closedBall 0 r)`. -/
theorem penrose03_cube_face_ball_volume {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (F : Finset (Fin d)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hF : ∀ i ∈ F, x i = 0 ∨ x i = 1) (hint : ∀ i ∉ F, r ≤ x i ∧ x i ≤ 1 - r) : volume
    (closedBall x r ∩ unitCube d) = (2 : ℝ≥0∞)⁻¹ ^ F.card * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  let orth (S : Finset (Fin d)) := {z : EuclideanSpace ℝ (Fin d) | ∀ i ∈ S, (x i = 0 → 0 ≤ z i) ∧ (x i = 1 → z i ≤ 1)}
  have hbeq : closedBall x r ∩ unitCube d = closedBall x r ∩ orth F := by
    ext z; simp only [mem_inter_iff, mem_closedBall, unitCube, orth, mem_ofPred_eq, Set.mem_Icc]
    refine and_congr_right fun hz => ⟨fun h i _ => ⟨fun _ => (h i).1, fun _ => (h i).2⟩, fun h i => ?_⟩
    have hnx : |z i - x i| ≤ r := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (norm_apply_le (z - x) i).trans (by rwa [← dist_eq_norm])
    obtain ⟨hc1, hc2⟩ := abs_le.mp hnx
    by_cases hi : i ∈ F
    · rcases hF i hi with h0 | h1
      · exact ⟨(h i hi).1 h0, by linarith⟩
      · exact ⟨by linarith, (h i hi).2 h1⟩
    · obtain ⟨h1, h2⟩ := hint i hi; exact ⟨by linarith, by linarith⟩
  have hmc : ∀ i : Fin d, Measurable fun z : EuclideanSpace ℝ (Fin d) => z i :=
    fun i => (EuclideanSpace.proj i).continuous.measurable
  have hm_imp : ∀ {p : Prop} {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s → MeasurableSet {z | p → z ∈ s} :=
    fun {p _} hs => by
      by_cases h : p <;> simp only [h, true_implies, false_implies, ofPred_mem_eq, ofPred_true, hs, MeasurableSet.univ]
  have hm_orth : ∀ T : Finset (Fin d), MeasurableSet (orth T) := fun T =>
    (show orth T = ⋂ i ∈ T, ({z | x i = 0 → z ∈ {w | (0 : ℝ) ≤ w i}} ∩ {z | x i = 1 → z ∈ {w | w i ≤ 1}}) by
      ext; simp only [orth, mem_ofPred_eq, mem_iInter, mem_inter_iff]) ▸
    MeasurableSet.biInter T.countable_toSet fun i _ =>
      (hm_imp (measurableSet_le measurable_const (hmc i))).inter (hm_imp (measurableSet_le (hmc i) measurable_const))
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume := (PiLp.volume_preserving_toLp (Fin d)).symm
  have hind : ∀ S : Finset (Fin d), S ⊆ F → volume (closedBall x r ∩ orth S) = (2 : ℝ≥0∞)⁻¹ ^ S.card * volume
    (closedBall x r) := fun S => by
    induction S using Finset.induction with
    | empty =>
      intro _; simp only [orth, Finset.notMem_empty, false_implies, implies_true, ofPred_true, Set.inter_univ,
        Finset.card_empty, pow_zero, one_mul]
    | @insert a S' ha ih =>
      intro hsub; have hS' := (Finset.subset_insert a S').trans hsub; have haF := hsub (mem_insert_self a S')
      let A := closedBall x r ∩ orth S'; let posA := A ∩ {z | (x a = 0 → 0 ≤ z a) ∧ (x a = 1 → z a ≤ 1)}
      let negA := A ∩ {z | (x a = 0 → z a ≤ 0) ∧ (x a = 1 → 1 ≤ z a)}
      have hpeq : closedBall x r ∩ orth (insert a S') = posA := by
        ext z; simp only [mem_inter_iff, orth, posA, A, mem_ofPred_eq, Finset.mem_insert]
        exact ⟨fun ⟨hb, h⟩ => ⟨⟨hb, fun i hi => h i (Or.inr hi)⟩, h a (Or.inl rfl)⟩,
          fun ⟨⟨hb, hS⟩, ha'⟩ => ⟨hb, fun i hi => hi.elim (fun hia => hia ▸ ha') (hS i)⟩⟩
      let refl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => WithLp.toLp 2 (Function.update
        (WithLp.ofLp z) a (2 * x a - z a))
      have hmp : MeasurePreserving refl volume volume := by
        have h1 : MeasurePreserving (fun t : ℝ => 2 * x a - t) volume volume := by
          convert (measurePreserving_add_left volume (2 * x a)).comp (Measure.measurePreserving_neg volume) using 1
          ext t; exact sub_eq_add_neg (2 * x a) t
        have hupd : MeasurePreserving (fun f : Fin d → ℝ => Function.update f a (2 * x a - f a)) (Measure.pi fun _ =>
            (volume : Measure ℝ)) (Measure.pi fun _ => (volume : Measure ℝ)) := by
          rw [show (fun f : Fin d → ℝ => Function.update f a (2 * x a - f a)) = fun f i => (if h : i = a then (fun t =>
              2 * x a - t) else id) (f i) by
            ext f i; by_cases h : i = a <;> simp [h]]
          exact MeasureTheory.measurePreserving_pi _ _ fun i => by
            by_cases h : i = a <;> simp only [h, ↓reduceDIte]
            · exact h1
            · exact MeasurePreserving.id _
        exact he.symm.comp (hupd.comp he)
      have hrb : ∀ z, refl z ∈ closedBall x r ↔ z ∈ closedBall x r := fun z => by
        simp only [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr0.le, norm_sq_eq_of_L2, PiLp.sub_apply,
          norm_eq_abs, sq_abs]
        refine Eq.to_iff (congrArg (· ≤ r ^ 2) (sum_congr rfl fun i _ => ?_))
        by_cases h : i = a <;> simp [h, refl]; ring
      have hpre : refl ⁻¹' posA = negA := by
        ext z; simp only [Set.mem_preimage, posA, negA, A, mem_inter_iff, hrb, orth, mem_ofPred_eq]
        refine and_congr (and_congr_right fun _ => forall₂_congr fun i hi => by
          have hia : i ≠ a := fun h => ha (h ▸ hi); simp only [refl, Function.update_of_ne hia]) (by
          simp only [refl, Function.update_self]
          constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨fun hx => by linarith [h0 hx], fun hx => by linarith [h1 hx]⟩)
      have hm_pos : MeasurableSet posA := hpeq ▸ measurableSet_closedBall.inter (hm_orth _)
      have hm_neg : MeasurableSet negA := (show negA = A ∩ ({z | x a = 0 → z ∈ {w | w a ≤ 0}} ∩ {z | x a = 1 → z ∈ {w |
          1 ≤ w a}}) by ext; simp only [negA, mem_inter_iff, mem_ofPred_eq]) ▸ (measurableSet_closedBall.inter
          (hm_orth S')).inter ((hm_imp (measurableSet_le (hmc a) measurable_const)).inter (hm_imp (measurableSet_le
          measurable_const (hmc a))))
      have hmid0 : volume {z : EuclideanSpace ℝ (Fin d) | z a = x a} = 0 := by
        have hpm : {z : EuclideanSpace ℝ (Fin d) | z a = x a} = e ⁻¹' (Set.univ.pi fun i => if i = a then {x a} else
            Set.univ) := by
          ext z; simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
          exact ⟨fun h i => by split_ifs with hi; exact hi ▸ h; exact trivial,
            fun h => by have ha' := h a; simp only [↓reduceIte, mem_singleton_iff] at ha'; exact ha'⟩
        rw [hpm, he.measure_preimage (MeasurableSet.univ_pi fun _ => (by
          split_ifs; exact measurableSet_singleton _; exact MeasurableSet.univ)).nullMeasurableSet]
        change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = 0
        rw [Measure.pi_pi]; exact prod_eq_zero (Finset.mem_univ a) (by simp only [↓reduceIte, volume_singleton])
      have hun : A = posA ∪ negA := by
        ext z; simp only [Set.mem_union, posA, negA, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun hz => ?_, fun h => h.elim And.left And.left⟩; rcases hF a haF with h0 | h1
        · rcases le_total 0 (z a) with h | h <;> [left; right] <;> exact ⟨hz, fun _ => h, fun hx =>
            absurd (h0.symm.trans hx) zero_ne_one⟩
        · rcases le_total (z a) 1 with h | h <;> [left; right] <;> exact ⟨hz, fun hx => absurd (h1.symm.trans hx)
            one_ne_zero, fun _ => h⟩
      have hvi : volume (posA ∩ negA) = 0 := measure_mono_null (fun z ⟨⟨_, hp⟩, ⟨_, hn⟩⟩ => (hF a haF).elim
        (fun h0 => (le_antisymm (hn.1 h0) (hp.1 h0)).trans h0.symm) (fun h1 => (le_antisymm (hp.2 h1) (hn.2 h1)).trans
          h1.symm)) hmid0
      have h2eq : (2 : ℝ≥0∞) * volume posA = volume A := by
        rw [two_mul, show volume posA + volume posA = volume posA + volume negA by rw [← hpre,
          hmp.measure_preimage hm_pos.nullMeasurableSet],
          ← measure_union_add_inter posA hm_neg, ← hun, hvi, add_zero]
      rw [hpeq, show volume posA = (2 : ℝ≥0∞)⁻¹ * volume A by rw [← h2eq, ← mul_assoc,
        inv_mul_cancel (by norm_num) (by norm_num), one_mul],
        ih hS', card_insert_of_notMem ha, pow_succ', mul_assoc]
  have htr : volume (closedBall x r) = volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [← (measurePreserving_add_left volume x).measure_preimage measurableSet_closedBall.nullMeasurableSet]
    congr 1; ext z; simp only [Set.mem_preimage, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  rw [hbeq, hind F Finset.Subset.rfl, htr]
/-- Penrose '03 boundary-face exponent `2^m * (1 - m / d)` for codimension-`m` faces of `[0, 1]^d`. -/
noncomputable def boundaryExponent (d m : ℕ) : ℝ := (2 : ℝ) ^ m * (1 - (m : ℝ) / (d : ℝ))
/-- **Penrose '03 `d ≥ 3` Boundary Exponent Maximizer:**
for `d ≥ 3`, `max_{0 ≤ m ≤ d - 1} 2^m (1 - m / d) = 2^{d - 1} / d`, attained at `m = d - 1`
(and `m = d - 2`), strictly exceeding the interior/torus exponent `1` (`d = 2` has `2^1 / 2 = 1`). -/
theorem penrose03_max_boundary_exponent (d : ℕ) (hd : 3 ≤ d) : (∀ m : ℕ, m ≤ d - 1 → boundaryExponent d m ≤ (2 : ℝ)
    ^ (d - 1) / (d : ℝ)) ∧ boundaryExponent d (d - 1) = (2 : ℝ) ^ (d - 1) / (d : ℝ) ∧ 1 < (2 : ℝ) ^ (d - 1) / (d : ℝ) :=
    by
  have hd0 : (0 : ℝ) < d := by positivity
  have hval : ∀ m, m ≤ d - 1 → boundaryExponent d m = (2 : ℝ) ^ m * ↑(d - m) / d := fun m hm => by
    unfold boundaryExponent; rw [cast_sub (by omega)]; field_simp
  have hstep : ∀ m, m + 1 ≤ d - 1 → boundaryExponent d m ≤ boundaryExponent d (m + 1) := fun m hm => by
    rw [hval m (by omega), hval (m + 1) hm]; refine div_le_div_of_nonneg_right ?_ hd0.le
    rw [pow_succ, cast_sub (by omega), cast_sub (by omega), cast_add, cast_one]
    have hmd : (m : ℝ) + 2 ≤ d := by exact_mod_cast (by omega : m + 2 ≤ d)
    have hlin : (d : ℝ) - m ≤ 2 * (d - (m + 1)) := by linarith
    exact (mul_le_mul_of_nonneg_left hlin (pow_nonneg zero_le_two m)).trans_eq (by ring)
  have hat : boundaryExponent d (d - 1) = (2 : ℝ) ^ (d - 1) / d := by
    rw [hval (d - 1) le_rfl, show d - (d - 1) = 1 by omega, cast_one, mul_one]
  refine ⟨fun m hm => hat ▸ ?_, hat, (one_lt_div hd0).mpr ?_⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have hind : ∀ j, m + j ≤ d - 1 → boundaryExponent d m ≤ boundaryExponent d (m + j) := fun j => by
      induction j with | zero => exact fun _ => le_rfl | succ j ih => exact fun h => (ih (by omega)).trans (hstep
        (m + j) (by omega))
    simpa [← hk] using hind k (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    exact_mod_cast (show ∀ j, 3 + j < 2 ^ (3 + j - 1) from fun j => by
      induction j with | zero => omega | succ j ih =>
        rw [show 3 + (j + 1) - 1 = (3 + j - 1) + 1 by omega, pow_succ];
        linarith [Nat.one_le_two_pow (n := 3 + j - 1)]) k
/-- **Penrose '03 `d = 2, k ≥ 3` Boundary Shift Dominance (`log n + (2k - 3) log log n`):**
for `k ≥ 3` and `α : ℝ`, under the `[0, 1]^2` critical scaling `π n r_n^2 = log n + (2k - 3) log log n + α`:
1. Interior degree-`(k - 1)` intensity `n * poissonWeight λ_n (k - 1) → 0`.
2. Boundary-edge Laplace intensity `(2 / r_n) * poissonWeight (λ_n / 2) (k - 1)` converges to the
   strictly positive constant `2 √π * (1/2)^{k-1} / (k-1)! * exp (-α / 2)`.
3. Corner intensity `(4 / (n r_n^2)) * poissonWeight (λ_n / 4) (k - 1) → 0`.
4. Contrast on the boundaryless torus `𝕋^2`: under `π n r_T^2 = log n + (k - 1) log log n + α`,
   `n * poissonWeight (π n r_T^2) (k - 1) → exp (-α) / (k - 1)!`. -/
theorem penrose03_d2_boundary_shift_dominance {k : ℕ} (hk : 3 ≤ k) (α : ℝ) {r rT : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n ∧
    π * ↑n * (r n) ^ 2 = log n + (2 * (k : ℝ) - 3) * log (log n) + α) (hrT : ∀ᶠ n in atTop, 0 < rT n ∧ π * ↑n * (rT n) ^
    2 = log n + ((k : ℝ) - 1) * log (log n) + α) : Tendsto (fun n : ℕ => ↑n * poissonWeight (π * ↑n * (r n) ^ 2) (k -
    1)) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (2 / r n) * poissonWeight ((1 / 2 : ℝ) * (π * ↑n * (r n) ^ 2)) (k - 1))
    atTop (𝓝 ((2 * sqrt π) * (1 / 2 : ℝ) ^ (k - 1) / ↑((k - 1).factorial) * exp (-α / 2))) ∧ Tendsto (fun n : ℕ => (4 /
    (↑n * (r n) ^ 2)) * poissonWeight ((1 / 4 : ℝ) * (π * ↑n * (r n) ^ 2)) (k - 1)) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ =>
    ↑n * poissonWeight (π * ↑n * (rT n) ^ 2) (k - 1)) atTop (𝓝 (exp (-α) / ((k - 1).factorial : ℝ))) := by
  let lamF (c : ℝ) (n : ℕ) : ℝ := log ↑n + c * log (log ↑n) + α
  have hlog_top : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_div : Tendsto (fun n : ℕ => log (log ↑n) / log ↑n) atTop (𝓝 0) :=
    (by simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero :
      Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0)).comp hlog_top
  have hrat : ∀ c : ℝ, Tendsto (fun n : ℕ => lamF c n / log n) atTop (𝓝 1) := fun c => by
    have h1 : Tendsto (fun n : ℕ => 1 + c * (log (log ↑n) / log ↑n) + α * (log ↑n)⁻¹) atTop (𝓝 (1 + c * 0 + α * 0)) :=
      (tendsto_const_nhds.add (hll_div.const_mul c)).add ((tendsto_inv_atTop_zero.comp hlog_top).const_mul α)
    rw [mul_zero, add_zero, mul_zero, add_zero] at h1
    refine h1.congr' (by filter_upwards [hlog_top.eventually_ge_atTop 1] with n hn
                         dsimp only [lamF]; field_simp [show log ↑n ≠ 0 by linarith])
  have hklog_bd : ∀ {L : ℝ}, |α| + 2 ≤ L → 0 ≤ (2 * (k : ℝ) - 3) * log L := fun {L} hL =>
    mul_nonneg (by have : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); linarith) (log_nonneg
      (by linarith [abs_nonneg α]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : Tendsto (fun n : ℕ => exp (-α) / ↑((k - 1).factorial) * (lamF (2 * (k : ℝ) - 3) n / log n) ^ (k - 1) *
      (log ↑n)⁻¹ ^ (k - 2)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : k - 2 ≠ 0)] using (((hrat (2 * (k : ℝ) - 3)).pow (k - 1)).const_mul (exp (-α) /
        ↑((k - 1).factorial))).mul ((tendsto_inv_atTop_zero.comp hlog_top).pow (k - 2))
    refine hb.congr' ?_
    filter_upwards [hr, eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1] with n ⟨_, hreq⟩ _ hln
    dsimp only [lamF]; set L := log ↑n; have hn0 : (0 : ℝ) < n := by positivity
    have hln0 : 0 < L := (by linarith); unfold poissonWeight; rw [hreq]
    have hexp : exp (-(L + (2 * (k : ℝ) - 3) * log L + α)) = (↑n)⁻¹ * L ^ (-(2 * (k : ℝ) - 3)) * exp (-α) := by
      rw [show -(L + (2 * (k : ℝ) - 3) * log L + α) = -L + log L * (-(2 * (k : ℝ) - 3)) + (-α) by ring,
        exp_add, exp_add, exp_neg, exp_log hn0, ← rpow_def_of_pos hln0]
    have hrp : L ^ (-(2 * (k : ℝ) - 3)) * L ^ (k - 1) = L⁻¹ ^ (k - 2) := by
      rw [← rpow_natCast _ (k - 1), ← rpow_add hln0, inv_pow, ← rpow_natCast _ (k - 2), ← rpow_neg hln0.le]
      congr 1; rw [cast_sub (by omega), cast_sub (by omega)]; push_cast; ring
    rw [hexp, div_pow, ← hrp]; field_simp [hn0.ne', (pow_pos hln0 _).ne']
  · have hb : Tendsto (fun n : ℕ => (2 * sqrt π) * (1 / 2 : ℝ) ^ (k - 1) / ↑((k - 1).factorial) * exp (-α / 2) *
      (lamF (2 * (k : ℝ) - 3) n / log n) ^ (k - 1) * (sqrt (lamF (2 * (k : ℝ) - 3) n / log n))⁻¹) atTop
        (𝓝 ((2 * sqrt π) * (1 / 2 : ℝ) ^ (k - 1) / ↑((k - 1).factorial) * exp (-α / 2))) := by
      simpa using ((((hrat (2 * (k : ℝ) - 3)).pow (k - 1)).const_mul _).mul (((continuous_sqrt.tendsto
        1).comp (hrat (2 * (k : ℝ) - 3))).inv₀ (by rw [sqrt_one]; exact one_ne_zero)))
    refine hb.congr' ?_
    filter_upwards [hr, eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (|α| + 2)] with n ⟨hr0, hreq⟩ _ hln
    dsimp only [lamF]; set L := log ↑n; have hn0 : (0 : ℝ) < n := by positivity
    have hln0 : 0 < L := (by linarith [abs_nonneg α]); have hklog := hklog_bd hln
    set lam := L + (2 * (k : ℝ) - 3) * log L + α; have hlam0 : 0 < lam := by dsimp [lam]; linarith [neg_abs_le α]
    have hr_inv : (r n)⁻¹ = sqrt π * sqrt n * (sqrt lam)⁻¹ := by
      have hr2 : (r n) ^ 2 = lam / (π * n) := by rw [eq_div_iff (by positivity)]; linarith
      rw [← sqrt_sq hr0.le, hr2, sqrt_div hlam0.le, sqrt_mul pi_pos.le, inv_div, div_eq_mul_inv]
    have hexp : exp (-(1 / 2 * lam)) = (sqrt n)⁻¹ * L ^ (-((2 * (k : ℝ) - 3) / 2)) * exp (-α / 2) := by
      rw [show -(1 / 2 * lam) = -(L * (1 / 2)) + log L * (-((2 * (k : ℝ) - 3) / 2)) + (-α / 2)
        by dsimp [lam]; ring,
        exp_add, exp_add, exp_neg, ← rpow_def_of_pos hn0, ← sqrt_eq_rpow, ← rpow_def_of_pos hln0]
    have hpl : (sqrt L)⁻¹ * L ^ (-((2 * (k : ℝ) - 3) / 2)) * L ^ (k - 1) = 1 := by
      rw [sqrt_eq_rpow, ← rpow_neg hln0.le, ← rpow_natCast _ (k - 1), ← rpow_add hln0, ← rpow_add hln0,
        show -(1 / 2 : ℝ) + -((2 * (k : ℝ) - 3) / 2) + ↑(k - 1) =
        0 by rw [cast_sub (by omega)]; push_cast; ring, rpow_zero]
    have hsd : (sqrt lam)⁻¹ = (sqrt (lam / L))⁻¹ * (sqrt L)⁻¹ := by
      rw [sqrt_div hlam0.le, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hln0), one_div]
    unfold poissonWeight; rw [hreq, div_eq_mul_inv 2, hr_inv, hexp, hsd, mul_pow, div_pow lam]; symm
    have hne_sn := Real.sqrt_ne_zero'.mpr hn0
    calc _ = (2 * sqrt π) * (1 / 2 : ℝ) ^ (k - 1) / ↑((k - 1).factorial) * exp (-α / 2) *
            (lam ^ (k - 1) / L ^ (k - 1)) * (sqrt (lam / L))⁻¹ * (sqrt n * (sqrt n)⁻¹) *
            ((sqrt L)⁻¹ * L ^ (-((2 * (k : ℝ) - 3) / 2)) * L ^ (k - 1)) := by field_simp [(pow_pos hln0 _).ne']
      _ = _ := by rw [mul_inv_cancel₀ hne_sn, mul_one, hpl, mul_one]
  · have hlim : Tendsto (fun n : ℕ => (4 * π * (1 / 4 : ℝ) ^ (k - 1) / ↑((k - 1).factorial) * exp (-α / 4)) *
      ((2 * log ↑n) ^ (k - 1) / (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_pow, mul_div_assoc', mul_assoc] using (tendsto_log_pow_div_rpow_zero (k - 1)
        (by positivity : (0 : ℝ) < 1 / 4)).const_mul
        (4 * π * (1 / 4 : ℝ) ^ (k - 1) / ↑((k - 1).factorial) * exp (-α / 4) * 2 ^ (k - 1))
    refine squeeze_zero' (by
      filter_upwards [hr, eventually_ge_atTop 2] with n _ _;
      exact mul_nonneg (by positivity) (poissonWeight_nonneg (by positivity) _)) ?_ hlim
    filter_upwards [hr, eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (|α| + 2),
      (hrat (2 * (k : ℝ) - 3)).eventually (gt_mem_nhds one_lt_two)] with n ⟨hr0, hreq⟩ _ hln hrat2
    dsimp only [lamF] at hrat2; set L := log ↑n; have hn0 : (0 : ℝ) < n := by positivity
    have hln0 : 0 < L := (by linarith [abs_nonneg α]); have hklog := hklog_bd hln
    set lam := L + (2 * (k : ℝ) - 3) * log L + α; have hlam1 : 1 ≤ lam := by dsimp [lam]; linarith [neg_abs_le α]
    have hlam2 := ((div_lt_iff₀ hln0).mp hrat2).le
    have hnr2 : 4 / (↑n * (r n) ^ 2) = 4 * π / lam := by rw [div_eq_div_iff (by positivity) (by linarith)]; linarith
    have hexp : exp (-(1 / 4 * lam)) ≤ exp (-α / 4) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← rpow_neg hn0.le, rpow_def_of_pos hn0, ← exp_add]; exact exp_le_exp.mpr (by dsimp [lam]; linarith)
    unfold poissonWeight; rw [hreq, hnr2, mul_pow]
    exact (by gcongr : _ ≤ 4 * π / 1 * ((exp (-α / 4) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) *
      ((1 / 4 : ℝ) ^ (k - 1) * (2 * log n) ^ (k - 1)) / ↑((k - 1).factorial))).trans_eq
      (by rw [div_one, div_eq_mul_inv ((2 * log n) ^ (k - 1))]; ring)
  · have hb : Tendsto (fun n : ℕ => exp (-α) / ↑((k - 1).factorial) * (lamF ((k : ℝ) - 1) n / log n) ^ (k - 1))
      atTop (𝓝 (exp (-α) / ↑((k - 1).factorial))) :=
      by simpa using ((hrat ((k : ℝ) - 1)).pow (k - 1)).const_mul (exp (-α) / ↑((k - 1).factorial))
    refine hb.congr' ?_
    filter_upwards [hrT, eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1] with n ⟨_, hreq⟩ _ hln
    dsimp only [lamF]; set L := log ↑n; have hn0 : (0 : ℝ) < n := by positivity
    have hln0 : 0 < L := (by linarith); unfold poissonWeight
    rw [hreq, show exp (-(L + ((k : ℝ) - 1) * log L + α)) = (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (-α) by
      rw [show -(L + ((k : ℝ) - 1) * log L + α) = -L + (-(↑(k - 1) * log L)) + (-α)
        by rw [cast_sub (by omega)]; push_cast; ring,
        exp_add, exp_add, exp_neg, exp_log hn0, exp_neg, exp_nat_mul, exp_log hln0], div_pow]
    field_simp [hn0.ne', (pow_pos hln0 _).ne']
/-! ## Section 4: Penrose '99 `k`-Connectivity Threshold Coincidence (`ℙ(ρ_{n,k} = σ_{n,k}) → 1`) -/
/-- Vertex `k`-connectivity of a finite simple graph (Penrose '99). -/
def IsKConnected {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < Fintype.card V ∧ ∀ K : Finset V, K.card < k → (G.induce {v : V | v ∉ K}).Connected
/-- Monotonicity of `k`-connectivity under edge inclusion. -/
theorem IsKConnected.mono {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G H : SimpleGraph
    V} (hGH : G ≤ H) (hG : IsKConnected k G) : IsKConnected k H := by
  refine ⟨hG.1, fun K hK => ?_⟩; have hsub := hG.2 K hK; have : Nonempty {v : V | v ∉ K} := hsub.nonempty
  let f : G.induce {v : V | v ∉ K} →g H.induce {v : V | v ∉ K} := ⟨id, fun h => hGH h⟩
  exact ⟨fun u v => let ⟨w⟩ := hsub u v; ⟨w.map f⟩⟩
/-- Any `k`-connected graph has minimum degree at least `k`. -/
theorem IsKConnected.minDeg_ge {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph
    V} [DecidableRel G.Adj] (hG : IsKConnected k G) (v : V) : k ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra hlt; push Not at hlt
  let N : Finset V := Finset.univ.filter (G.Adj v); have hvN : v ∉ N := fun h => (mem_filter.mp h).2.ne rfl
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card (show (insert v N).card < (Finset.univ : Finset V).card by
      rw [card_insert_of_notMem hvN, card_univ]; exact lt_of_le_of_lt hlt hG.1)
  obtain ⟨walk⟩ := (hG.2 N hlt) ⟨v, hvN⟩ ⟨w, fun h => hw (mem_insert_of_mem h)⟩; cases walk with
  | nil => exact hw (mem_insert_self v N)
  | @cons _ y _ hvy _ => exact y.2 (mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩)
/-- Finite set of all pairwise distances of a point configuration `X : Fin n → α`. -/
noncomputable def pairDists {n : ℕ} {α : Type*} [PseudoMetricSpace α] (X : Fin n → α) : Finset ℝ :=
  Finset.univ.image (fun p : Fin n × Fin n => dist (X p.1) (X p.2))
private lemma zero_mem_pairDists {n : ℕ} (hn : 0 < n) {α : Type*} [PseudoMetricSpace α] (X : Fin n → α) : (0 : ℝ) ∈
    pairDists X := Finset.mem_image.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _, dist_self _⟩
private lemma pairDists_nonneg {n : ℕ} {α : Type*} [PseudoMetricSpace α] (X : Fin n → α) {r : ℝ} (hr : r ∈ pairDists
    X) : 0 ≤ r := by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr; exact dist_nonneg
private lemma threshGraph_eq_top_of_ge_max {n : ℕ} {α : Type*} [PseudoMetricSpace α] (X : Fin n → α) {r : ℝ} (hr : ∀ d ∈
    pairDists X, d ≤ r) : threshGraph X r = ⊤ := by
  ext u v; simp only [threshGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact fun _ => hr _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
private lemma top_isKConnected {n k : ℕ} (hk : k < n) : IsKConnected k (⊤ : SimpleGraph (Fin n)) := by
  refine ⟨by rw [Fintype.card_fin]; exact hk, fun K hK => ?_⟩; obtain ⟨v₀, _, hv₀⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ, Fintype.card_fin]; exact lt_trans hK hk : K.card < Finset.univ.card)
  have : Nonempty {v : Fin n | v ∉ K} := ⟨⟨v₀, hv₀⟩⟩; refine ⟨fun u v => ?_⟩
  by_cases huv : u = v <;> [exact ⟨huv ▸ .nil⟩; exact ⟨.cons (show (⊤ : SimpleGraph (Fin n)).Adj u.1 v.1 from
    Subtype.coe_ne_coe.mpr huv) .nil⟩]
private lemma exists_pairDist_le_eq_graph {n : ℕ} (hn : 0 < n) {α : Type*} [PseudoMetricSpace α] (X : Fin n → α)
    {r : ℝ} (hr0 : 0 ≤ r) : ∃ r₀ ∈ pairDists X, r₀ ≤ r ∧ threshGraph X r₀ = threshGraph X r := by
  let S := (pairDists X).filter (· ≤ r); have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨zero_mem_pairDists hn X, hr0⟩⟩
  refine ⟨S.max' hSne, (mem_filter.mp (max'_mem S hSne)).1, (mem_filter.mp (max'_mem S hSne)).2, ?_⟩
  ext u v; simp only [threshGraph_adj, and_congr_right_iff]
  exact fun _ => ⟨fun h => h.trans (mem_filter.mp (max'_mem S hSne)).2, fun h => Finset.le_max' S _
    (mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩, h⟩)⟩
private lemma minDegK_filter_nonempty {n k : ℕ} (hkn : k < n) {α : Type*} [PseudoMetricSpace α] (X : Fin n → α) :
    ((pairDists X).filter (fun r => ∀ v : Fin n, k ≤ (Finset.univ.filter ((threshGraph X r).Adj v)).card)).Nonempty :=
    by
  have hne : (pairDists X).Nonempty := ⟨0, zero_mem_pairDists (Nat.zero_lt_of_lt hkn) X⟩
  let rmax := (pairDists X).max' hne; refine ⟨rmax, mem_filter.mpr ⟨max'_mem _ hne, fun v => ?_⟩⟩
  rw [show Finset.univ.filter ((threshGraph X rmax).Adj v) = Finset.univ.erase v by
    ext w; simp only [mem_filter, Finset.mem_univ, true_and, threshGraph_eq_top_of_ge_max X (r := rmax) fun d hd =>
      Finset.le_max' _ d hd, SimpleGraph.top_adj, mem_erase, ne_comm, and_true], card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]; omega
/-- Minimum-degree-`k` threshold `σ_{n,k}(X)` on a threshold graph: smallest `r ≥ 0` at which every
vertex has degree at least `k` (or `0` when `n ≤ k`). -/
noncomputable def minDegKThreshold {n : ℕ} {α : Type*} [PseudoMetricSpace α] (k : ℕ) (X : Fin n → α) : ℝ := by
  classical
  exact if hkn : k < n then ((pairDists X).filter (fun r => ∀ v : Fin n, k ≤ (Finset.univ.filter ((threshGraph X r).Adj
    v)).card)).min' (minDegK_filter_nonempty hkn X)
  else 0
/-- Vertex `k`-connectivity threshold `ρ_{n,k}(X)` on a threshold graph: smallest `r ≥ 0` at which
`threshGraph X r` is `k`-connected (or `0` when `n ≤ k`). -/
noncomputable def kConnThreshold {n : ℕ} {α : Type*} [PseudoMetricSpace α] (k : ℕ) (X : Fin n → α) : ℝ := by
  classical
  exact if hkn : k < n then let S := (pairDists X).filter (fun r => IsKConnected k (threshGraph X r))
    have hSne : S.Nonempty := by
      have hne : (pairDists X).Nonempty := ⟨0, zero_mem_pairDists (Nat.zero_lt_of_lt hkn) X⟩
      let rmax := (pairDists X).max' hne; refine ⟨rmax, mem_filter.mpr ⟨max'_mem _ hne, ?_⟩⟩
      rw [threshGraph_eq_top_of_ge_max X (r := rmax) (fun d hd => Finset.le_max' _ d hd)]; exact top_isKConnected hkn
    S.min' hSne
  else 0
/-- `minDegKThreshold k X` is nonnegative. -/
lemma minDegKThreshold_nonneg {n : ℕ} {α : Type*} [PseudoMetricSpace α] (k : ℕ) (X : Fin n → α) : 0 ≤ minDegKThreshold k
    X := by
  classical
  unfold minDegKThreshold; split_ifs <;> [exact pairDists_nonneg X (mem_filter.mp (min'_mem _ _)).1; exact le_rfl]
/-- Exact threshold characterization of minimum degree `≥ k` for `threshGraph X r`. -/
theorem threshGraph_minDeg_ge_iff_ge_minDegKThreshold {n k : ℕ} (hkn : k < n) {α : Type*} [PseudoMetricSpace α] (X : Fin
    n → α) {r : ℝ} (hr0 : 0 ≤ r) : (∀ v : Fin n, k ≤ (Finset.univ.filter fun w => (threshGraph X r).Adj v w).card) ↔
    minDegKThreshold k X ≤ r := by
  classical
  unfold minDegKThreshold; simp only [hkn, ↓reduceDIte]
  set S := (pairDists X).filter (fun s => ∀ v : Fin n, k ≤ (Finset.univ.filter ((threshGraph X s).Adj v)).card)
  constructor
  · intro hdeg; obtain ⟨r₀, hr₀_m, hr₀_le, hGeq⟩ := exists_pairDist_le_eq_graph (Nat.zero_lt_of_lt hkn) X hr0
    exact (min'_le S r₀ (mem_filter.mpr ⟨hr₀_m, fun v =>
      by convert hdeg v using 2; ext w; simp only [hGeq]⟩)).trans hr₀_le
  · intro hle v
    exact ((mem_filter.mp (min'_mem S (minDegK_filter_nonempty hkn X))).2 v).trans (Finset.card_le_card fun w hw
      => mem_filter.mpr ⟨Finset.mem_univ _, threshGraph_mono X hle (mem_filter.mp hw).2⟩)
/-- Exact threshold characterization of `k`-connectivity for `threshGraph X r`. -/
theorem threshGraph_kConnected_iff_ge_kConnThreshold {n k : ℕ} (hkn : k < n) {α : Type*} [PseudoMetricSpace α] (X : Fin
    n → α) {r : ℝ} (hr0 : 0 ≤ r) : IsKConnected k (threshGraph X r) ↔ kConnThreshold k X ≤ r := by
  classical
  unfold kConnThreshold; simp only [hkn, ↓reduceDIte]
  set S := (pairDists X).filter (fun s => IsKConnected k (threshGraph X s))
  exact ⟨fun hkc => let ⟨r₀, hm, hle, hG⟩ := exists_pairDist_le_eq_graph (Nat.zero_lt_of_lt hkn) X hr0
      (min'_le S r₀ (mem_filter.mpr ⟨hm, hG ▸ hkc⟩)).trans hle,
    fun hle => (mem_filter.mp (min'_mem S _)).2.mono (threshGraph_mono X hle)⟩
/-- Deterministic inequality `σ_{n,k}(X) ≤ ρ_{n,k}(X)`. -/
theorem minDegKThreshold_le_kConnThreshold {n k : ℕ} {α : Type*} [PseudoMetricSpace α] (X : Fin n →
    α) : minDegKThreshold k X ≤ kConnThreshold k X := by
  classical
  by_cases hkn : k < n
  · set S := (pairDists X).filter (fun s => IsKConnected k (threshGraph X s))
    have hkc : IsKConnected k (threshGraph X (kConnThreshold k X)) := by
      unfold kConnThreshold; simp only [hkn, ↓reduceDIte]; exact (mem_filter.mp (min'_mem S _)).2
    exact (threshGraph_minDeg_ge_iff_ge_minDegKThreshold hkn X (by
      unfold kConnThreshold; simp only [hkn, ↓reduceDIte]; exact pairDists_nonneg X (mem_filter.mp (min'_mem S
        _)).1)).mp fun v => hkc.minDeg_ge v
  · unfold minDegKThreshold kConnThreshold; simp only [hkn, ↓reduceDIte, le_rfl]
/-- **Penrose '99 Deterministic Cut-Halo Reduction:**
whenever `r_lo < σ_{n,k}(X) ≤ r_hi` and `σ_{n,k}(X) ≠ ρ_{n,k}(X)`, there exist a cut `K'` of size `< k`
and a connected component `S` in `threshGraph X r_hi` (`2 ≤ |S| ≤ (n - |K'|)/2`, `Disjoint S K'`)
such that every vertex outside `S ∪ K'` lies at distance `> r_lo` from `S`, and every vertex of `K'`
lies within distance `r_hi` of `S`. -/
theorem penrose99_kConn_ne_minDegK_imp_cut_halo {n k : ℕ} (_hk : 1 ≤ k) (hkn : k < n) {α : Type*} [PseudoMetricSpace α]
    (X : Fin n → α) {r_lo r_hi : ℝ} (hr0 : 0 ≤ r_lo) (hlo : r_lo < minDegKThreshold k X) (hhi : minDegKThreshold k X ≤
    r_hi) (hne : minDegKThreshold k X ≠ kConnThreshold k X) : ∃ K' S : Finset (Fin n), K'.card < k ∧ Disjoint S K' ∧ 2 ≤
    S.card ∧ S.card ≤ (n - K'.card) / 2 ∧ ((threshGraph X r_hi).induce (S : Set (Fin n))).Connected ∧ (∀ u ∈ S, ∀ v ∉ S
    ∪ K', r_lo < dist (X u) (X v)) ∧ (∀ w ∈ K', ∃ u ∈ S, dist (X w) (X u) ≤ r_hi) := by
  classical
  set r := minDegKThreshold k X; have hr_nn : 0 ≤ r := le_trans hr0 hlo.le
  have hdeg := (threshGraph_minDeg_ge_iff_ge_minDegKThreshold hkn X hr_nn).mpr le_rfl
  have hnkc : ¬ IsKConnected k (threshGraph X r) := fun hkc => hne (le_antisymm (minDegKThreshold_le_kConnThreshold X)
    ((threshGraph_kConnected_iff_ge_kConnThreshold hkn X hr_nn).mp hkc))
  obtain ⟨K, hK_lt, hnc⟩ : ∃ K : Finset (Fin n), K.card < k ∧ ¬ ((threshGraph X r).induce {v : Fin n | v ∉
    K}).Connected := by
    by_contra hall; push Not at hall; exact hnkc ⟨by rw [Fintype.card_fin]; exact hkn, hall⟩
  let V' := {v : Fin n | v ∉ K}; let H : SimpleGraph V' := (threshGraph X r).induce V'
  obtain ⟨v₀, _, hv₀⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ, Fintype.card_fin]; exact lt_trans hK_lt hkn : K.card < Finset.univ.card)
  have : Nonempty V' := ⟨⟨v₀, hv₀⟩⟩
  obtain ⟨u₁, u₂, hnr⟩ : ∃ u₁ u₂ : V', ¬ H.Reachable u₁ u₂ := by by_contra hall; push Not at hall; exact hnc ⟨hall⟩
  let comp (a : V') : Finset (Fin n) := Finset.univ.filter fun v => ∃ hv : v ∉ K, H.Reachable a ⟨v, hv⟩
  have hcd : Disjoint (comp u₁) (comp u₂) := Finset.disjoint_left.mpr fun _ h1 h2 => hnr ((mem_filter.mp h1).2.2.trans
    (mem_filter.mp h2).2.2.symm)
  have hsum : (comp u₁).card + (comp u₂).card ≤ n - K.card := by
    have hu : comp u₁ ∪ comp u₂ ⊆ Finset.univ \ K := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (Finset.mem_union.mp hv).elim (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1)⟩
    rw [← card_union_of_disjoint hcd]; exact (Finset.card_le_card hu).trans_eq
      (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin])
  obtain ⟨a₀, ha₀_le⟩ : ∃ a₀ : V', (comp a₀).card ≤ (n - K.card) / 2 := (le_total (comp u₁).card (comp u₂).card).elim
    (fun h => ⟨u₁, by omega⟩) (fun h => ⟨u₂, by omega⟩)
  let S := comp a₀; let K' := K.filter (fun w => ∃ u ∈ S, dist (X w) (X u) ≤ r_hi)
  have hK's : K' ⊆ K := Finset.filter_subset _ _
  have ha₀S : a₀.1 ∈ S := mem_filter.mpr ⟨Finset.mem_univ _, a₀.2, .refl a₀⟩
  refine ⟨K', S, lt_of_le_of_lt (Finset.card_le_card hK's) hK_lt, (Finset.disjoint_left.mpr fun _ hv hvK =>
    (mem_filter.mp hv).2.1 hvK).mono_right hK's, ?_, ha₀_le.trans (Nat.div_le_div_right (Nat.sub_le_sub_left
    (Finset.card_le_card hK's) n)), ?_, ?_, fun _ hw => (mem_filter.mp hw).2⟩
  · obtain ⟨w, hw_adj, hwK⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hK_lt (hdeg a₀.1))
    have hadj := (mem_filter.mp hw_adj).2
    exact one_lt_card.mpr ⟨a₀.1, ha₀S, w, mem_filter.mpr ⟨Finset.mem_univ _, hwK, ⟨.cons (show H.Adj a₀ ⟨w, hwK⟩
      from hadj) .nil⟩⟩, hadj.1⟩
  · have : Nonempty (S : Set (Fin n)) := ⟨⟨a₀.1, ha₀S⟩⟩; refine ⟨fun x y => ?_⟩
    obtain ⟨_, hrx⟩ := (mem_filter.mp (mem_coe.mp x.2)).2; obtain ⟨_, hry⟩ := (mem_filter.mp (mem_coe.mp y.2)).2
    obtain ⟨w⟩ := hrx.symm.trans hry; let G' := (threshGraph X r_hi).induce (S : Set (Fin n))
    have hlift : ∀ {p q : V'} (hrp : H.Reachable a₀ p) (walk : H.Walk p q), G'.Reachable ⟨p.1, mem_filter.mpr
      ⟨Finset.mem_univ _, p.2, hrp⟩⟩ ⟨q.1, mem_filter.mpr ⟨Finset.mem_univ _, q.2, hrp.trans ⟨walk⟩⟩⟩ :=
      fun {p q} hrp walk => by
      induction walk with
      | nil => exact .refl _
      | @cons p' q' _ hpq _ ih =>
        exact SimpleGraph.Reachable.trans ⟨.cons (show G'.Adj ⟨p'.1, mem_filter.mpr ⟨Finset.mem_univ _, p'.2, hrp⟩⟩
          ⟨q'.1, mem_filter.mpr ⟨Finset.mem_univ _, q'.2, hrp.trans ⟨.cons hpq
          .nil⟩⟩⟩ from threshGraph_mono X hhi hpq) .nil⟩ (ih (hrp.trans ⟨.cons hpq .nil⟩))
    exact hlift hrx w
  · intro u huS v hv; have hvS : v ∉ S := fun h => hv (mem_union_left K' h)
    have hvK' : v ∉ K' := fun h => hv (mem_union_right S h); by_cases hvK : v ∈ K
    · rw [dist_comm]; exact lt_of_lt_of_le hlo (hhi.trans (not_le.mp fun hle => hvK' (mem_filter.mpr ⟨hvK, u, huS,
        hle⟩)).le)
    · by_contra hle; push Not at hle; obtain ⟨huK, hru⟩ := (mem_filter.mp huS).2
      exact hvS (mem_filter.mpr ⟨Finset.mem_univ _, hvK, hru.trans ⟨.cons (show H.Adj ⟨u, huK⟩ ⟨v, hvK⟩ from ⟨fun h =>
        hvS ((show u = v from h) ▸ huS), hle.trans hlo.le⟩) .nil⟩⟩)
/-- Measurability of `{X | minDegKThreshold k X = kConnThreshold k X}`. -/
lemma measurableSet_rgg_minDegK_eq_kConn (n k : ℕ) : MeasurableSet {X : Fin n → Torus2 | minDegKThreshold k
    X = kConnThreshold k X} := by
  classical
  by_cases hkn : k < n
  · have hset : {X : Cfg n | minDegKThreshold k X = kConnThreshold k X} = ⋂ a : Fin n, ⋂ b : Fin n, ({X | ∀ v : Fin n,
      k ≤ (Finset.univ.filter fun w => (threshGraph X (dist (X a) (X b))).Adj v w).card})ᶜ ∪ {X | IsKConnected k
      (threshGraph X (dist (X a) (X b)))} := by
      ext X; simp only [mem_ofPred_eq, mem_iInter, Set.mem_union, mem_compl_iff]
      refine ⟨fun heq a b => ?_, fun hall => le_antisymm (minDegKThreshold_le_kConnThreshold X) ?_⟩
      · by_cases hd : ∀ v : Fin n, k ≤ (Finset.univ.filter fun w => (threshGraph X (dist (X a) (X b))).Adj v w).card
        · exact Or.inr ((threshGraph_kConnected_iff_ge_kConnThreshold hkn X dist_nonneg).mpr (heq ▸
            (threshGraph_minDeg_ge_iff_ge_minDegKThreshold hkn X dist_nonneg).mp hd))
        · exact Or.inl hd
      · obtain ⟨⟨a, b⟩, _, hab⟩ := Finset.mem_image.mp (show minDegKThreshold k X ∈ pairDists X by
          unfold minDegKThreshold; simp only [hkn, ↓reduceDIte]; exact (mem_filter.mp (min'_mem _ _)).1)
        have hd := (threshGraph_minDeg_ge_iff_ge_minDegKThreshold hkn X (minDegKThreshold_nonneg k X)).mpr le_rfl
        rw [← hab] at hd; exact (hall a b).elim (absurd hd) fun hkc =>
          by rw [← hab]; exact (threshGraph_kConnected_iff_ge_kConnThreshold hkn X dist_nonneg).mp hkc
    rw [hset]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => (measurableSet_threshGraph_fun_pred
      (measurable_rgg_dist a b) (fun G => ∀ v : Fin n, k ≤ (Finset.univ.filter (G.Adj v)).card)).compl.union
      (measurableSet_threshGraph_fun_pred (measurable_rgg_dist a b) (IsKConnected k))
  · exact (show {X : Cfg n | minDegKThreshold k X = kConnThreshold k X} = Set.univ by
      ext X; simp only [mem_ofPred_eq, Set.mem_univ, iff_true]; unfold minDegKThreshold kConnThreshold; simp only [hkn,
        ↓reduceDIte]).symm ▸ MeasurableSet.univ
private lemma sum_const_ofReal_eq {α : Type*} (s : Finset α) (x : ℝ) : ∑ _ ∈ s, ofReal x = ofReal (↑s.card * x) := by
  rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (cast_nonneg _)]
private lemma card_sdiff_choose_le {n : ℕ} (s : Finset (Fin n)) (j : ℕ) : ((Finset.univ \ s).card.choose
    j : ℝ) ≤ (n : ℝ) ^ j := by
  exact_mod_cast (choose_le_choose j ((card_le_univ _).trans_eq (Fintype.card_fin n))).trans (choose_le_pow n j)
private lemma measurableSet_ball2_prod (i : Fin 2) (r : ℝ) : MeasurableSet {p : (Cfg 2) × Torus2 | p.2 ∈ closedBall (p.1
    i) r} := measurableSet_le (measurable_snd.dist ((measurable_pi_apply i).comp measurable_fst)) measurable_const
private lemma pi_mul_sq_le_quarter {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) : π * r ^ 2 ≤ 1 / 4 := by
  linarith [mul_le_mul (by linarith [pi_lt_d2] : π ≤ 4) ((sq_le_sq₀ hr0 (by norm_num)).mpr hr)
    (sq_nonneg r) zero_le_four]
private noncomputable def equivFinUnion {n a b : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) (eA : Fin a ≃ A) (eB :
    Fin b ≃ B) : Fin (a + b) ≃ (A ∪ B : Finset (Fin n)) := Equiv.ofBijective (fun i => if h : i.1 < a then ⟨(eA ⟨i.1,
    h⟩).1, mem_union_left B (eA _).2⟩ else ⟨(eB ⟨i.1 - a, by omega⟩).1, mem_union_right A (eB _).2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h => by
      have h' := congrArg Subtype.val h; apply Fin.ext; dsimp at h'; split_ifs at h' with h1 h2 h2'
      · have := congrArg Fin.val (eA.injective (Subtype.ext h')); dsimp at this; exact this
      · exact absurd (h' ▸ (eA ⟨i₁.1, h1⟩).2) (Finset.disjoint_right.mp hAB (eB _).2)
      · exact absurd (h'.symm ▸ (eB ⟨i₁.1 - a, by omega⟩).2) (Finset.disjoint_left.mp hAB (eA _).2)
      · have := congrArg Fin.val (eB.injective (Subtype.ext h')); dsimp at this; omega, by
      have hA : A.card = a := by rw [← Fintype.card_coe]; exact (Fintype.card_congr eA.symm).trans (Fintype.card_fin a)
      have hB : B.card = b := by rw [← Fintype.card_coe]; exact (Fintype.card_congr eB.symm).trans (Fintype.card_fin b)
      simp only [Fintype.card_fin, card_coe, card_union_of_disjoint hAB, hA, hB]⟩)
private lemma equivFinUnion_lt {n a b : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) (eA : Fin a ≃ A) (eB : Fin b ≃ B)
    {i : Fin (a + b)} (h : i.1 < a) : (equivFinUnion hAB eA eB i).1 = (eA ⟨i.1, h⟩).1 := by
  dsimp [equivFinUnion]; simp only [h, ↓reduceDIte]
private lemma equivFinUnion_ge {n a b : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) (eA : Fin a ≃ A) (eB : Fin b ≃ B)
    {i : Fin (a + b)} (h : a ≤ i.1) : (equivFinUnion hAB eA eB i).1 = (eB ⟨i.1 - a, by omega⟩).1 := by
  dsimp [equivFinUnion]; simp only [Nat.not_lt.mpr h, ↓reduceDIte]
private lemma rgg_ball_cluster_prob {m : ℕ} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 / 2) : (Measure.pi fun _ : Fin (m + 1) =>
    torusMeas2) {Y | ∀ i : Fin m, dist (Y i.succ) (Y 0) ≤ R} = ofReal ((π * R ^ 2) ^ m) := by
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Torus2) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => torusMeas2) 0
  let Q : Set (Torus2 × (Cfg m)) := {p | ∀ a : Fin m, p.2 a ∈ closedBall p.1 R}
  have hmQ : MeasurableSet Q := (show Q = ⋂ a : Fin m, {p : Torus2 × (Cfg m) | dist (p.2 a) p.1 ≤ R}
    by ext; simp only [Q, mem_ofPred_eq, mem_iInter, mem_closedBall]) ▸
    MeasurableSet.iInter fun a => measurableSet_le (((measurable_pi_apply a).comp measurable_snd).dist measurable_fst)
      measurable_const
  have hpre : {Y : Cfg (m + 1) | ∀ i : Fin m, dist (Y i.succ) (Y 0) ≤ R} = eqv ⁻¹' Q := by
    ext Y; simp only [Q, eqv, mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply, mem_closedBall]
    exact forall_congr' fun _ => Iff.rfl
  rw [hpre, hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
  have hsec : ∀ x : Torus2, (Measure.pi fun _ : Fin m => torusMeas2) (Prod.mk x ⁻¹' Q) = ofReal ((π * R ^ 2) ^ m) :=
    fun x => by
    rw [show Prod.mk x ⁻¹' Q = Set.univ.pi (fun _ : Fin m => closedBall x R) by
        ext z; simp only [Set.mem_preimage, Q, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies],
      Measure.pi_pi, prod_const, card_univ, Fintype.card_fin,
      torusMeas2_closedBall_eq x hR0 hR, ofReal_pow (by positivity)]
  simp_rw [hsec]; rw [lintegral_const, measure_univ, mul_one]
private lemma torusMeas2_pair_dist_le {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 / 2) : (Measure.pi fun _ : Fin 2 => torusMeas2)
    {Y : Cfg 2 | dist (Y 0) (Y 1) ≤ R} = ofReal (π * R ^ 2) := by
  rw [show {Y : Cfg 2 | dist (Y 0) (Y 1) ≤ R} = {Y | ∀ i : Fin 1, dist (Y i.succ) (Y 0) ≤ R} by
    ext Y; simp only [mem_ofPred_eq, Fin.forall_fin_one];
    exact ⟨fun h => by rwa [dist_comm], fun h => by rwa [dist_comm]⟩, rgg_ball_cluster_prob hR0 hR, pow_one]
private noncomputable def finCardEquiv {α : Type*} [Fintype α] {s : Finset α} {k : ℕ} (h : s.card = k) : Fin k ≃ s :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h)).symm
private lemma mem_cb_comm {x y : Torus2} {r : ℝ} (h : dist x y ≤ r) : y ∈ closedBall x r := by
  rw [mem_closedBall, dist_comm]; exact h
private lemma rgg_two_anchor_avoid_le {n j : ℕ} {u v : Fin n} (huv : u ≠ v) (A : Finset (Fin n)) (hA_disj : Disjoint
    ({u, v} : Finset (Fin n)) A) (_hA_card : A.card = j) (eA : Fin j ≃ A) (P₀ : Torus2 → Torus2 → Prop) (hmP₀ :
    MeasurableSet {Y : Cfg 2 | P₀ (Y 0) (Y 1)}) (B : Fin j → Torus2 → Torus2 → Set Torus2) (hmB : ∀ a : Fin j,
    MeasurableSet {p : (Cfg 2) × Torus2 | p.2 ∈ B a (p.1 0) (p.1 1)}) (U : Torus2 → Torus2 → Set Torus2) (hmU :
    MeasurableSet {p : (Cfg 2) × Torus2 | p.2 ∈ U (p.1 0) (p.1 1)}) {q_uv q_B q_U : ℝ} (_hq_uv : 0 ≤ q_uv) (hq_B : 0 ≤
    q_B) (hq_U0 : 0 ≤ q_U) (hq_U1 : q_U ≤ 1) (hP₀_le : (Measure.pi fun _ : Fin 2 => torusMeas2) {Y | P₀ (Y 0) (Y 1)} ≤
    ofReal q_uv) (hB_le : ∀ a x y, P₀ x y → torusMeas2 (B a x y) ≤ ofReal q_B) (hU_ge : ∀ x y, P₀ x y → ofReal q_U ≤
    torusMeas2 (U x y)) : (rggMeasure n) {X | P₀ (X u) (X v) ∧ (∀ a : Fin j, X (eA a).1 ∈ B a (X u) (X v)) ∧
    ∀ z ∉ ({u, v} ∪ A : Finset (Fin n)), X z ∉ U (X u) (X v)} ≤ ofReal (q_uv * q_B ^ j * (1 - q_U) ^ (n - (j + 2))) :=
    by
  let uv : Finset (Fin n) := {u, v}; let e2 : Fin 2 ≃ uv := Equiv.ofBijective
    (fun i => if i.1 = 0 then ⟨u, mem_insert_self _ _⟩ else ⟨v, mem_insert_of_mem (mem_singleton_self _)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (congrArg Subtype.val h) huv |
        exact absurd (congrArg Subtype.val h.symm) huv,
      by rw [Fintype.card_fin, card_coe, card_pair huv]⟩)
  let S := uv ∪ A; let e : Fin (j + 2) ≃ S := (finCongr (add_comm j 2)).trans (equivFinUnion hA_disj e2 eA)
  let i0 : Fin (j + 2) := ⟨0, Nat.zero_lt_succ _⟩; let i1 : Fin (j + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  let proj2 : (Cfg (j + 2)) → (Cfg 2) := fun Y i => Y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left 2 j)⟩
  have hm_p2 : Measurable proj2 := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let P : (Cfg (j + 2)) → Prop := fun Y => P₀ (Y i0) (Y i1) ∧ ∀ a : Fin j, Y ⟨2 + a.1, by omega⟩ ∈ B a (Y i0) (Y i1)
  have hmP : MeasurableSet {Y : Cfg (j + 2) | P Y} :=
    (show {Y | P Y} = (proj2 ⁻¹' {Y : Cfg 2 | P₀ (Y 0) (Y 1)}) ∩ ⋂ a : Fin j, (fun Y : Cfg (j + 2) => (proj2 Y, Y ⟨2 +
      a.1, by omega⟩)) ⁻¹' {p | p.2 ∈ B a (p.1 0) (p.1 1)} by
      ext; simp only [P, proj2, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, mem_iInter, Fin.val_zero,
        Fin.val_one]; rfl) ▸
    (hmP₀.preimage hm_p2).inter (MeasurableSet.iInter fun a => (hmB a).preimage (hm_p2.prodMk (measurable_pi_apply _)))
  let U' : (Cfg (j + 2)) → Set Torus2 := fun Y => U (Y i0) (Y i1); have he0 : (e i0).1 = u := by
    simpa [e, e2, i0] using equivFinUnion_lt hA_disj e2 eA (i := (⟨0, Nat.add_pos_left Nat.zero_lt_two j⟩ : Fin (2 +
      j))) (Nat.zero_lt_succ 1)
  have he1 : (e i1).1 = v := by
    simpa [e, e2, i1] using equivFinUnion_lt hA_disj e2 eA (i := finCongr (add_comm j 2) i1) Nat.one_lt_two
  have hea : ∀ a : Fin j, (e ⟨2 + a.1, by omega⟩).1 = (eA a).1 := fun a => by
    simpa [e, Nat.add_sub_cancel_left] using equivFinUnion_ge hA_disj e2 eA (i := (⟨2 + a.1, by omega⟩ : Fin (2 + j)))
      (Nat.le_add_right 2 a.1)
  have hev : {X : Cfg n | P₀ (X u) (X v) ∧ (∀ a : Fin j, X (eA a).1 ∈ B a (X u) (X v)) ∧ ∀ z ∉ S, X z ∉ U (X u) (X v)} =
    {X | P (fun i => X (e i).1) ∧ ∀ z ∉ S, X z ∉ U' (fun i => X (e i).1)} := by
    ext X; simp only [P, U', he0, he1, hea, mem_ofPred_eq, and_assoc]
  rw [hev, rgg_subset_with_avoid_prob_eq S e P hmP U' (hmU.preimage (hm_p2.prodMap measurable_id))]
  have hle : ∫⁻ Y : Cfg (j + 2), ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U' Y)) ^ (n - (j + 2))) Y
      ∂(Measure.pi fun _ => torusMeas2) ≤
      ∫⁻ Y : Cfg (j + 2), ({Y | P Y}).indicator (fun _ => ofReal ((1 - q_U) ^ (n - (j + 2)))) Y
        ∂(Measure.pi fun _ => torusMeas2) := lintegral_mono fun Y => by
    by_cases hY : P Y
    · rw [indicator_of_mem (s := {Y | P Y}) hY, indicator_of_mem (s := {Y | P Y}) hY, ofReal_pow (sub_nonneg.mpr hq_U1)]
      refine pow_le_pow_left' ?_ _; rw [← ofReal_one, ofReal_sub _ hq_U0]; exact tsub_le_tsub_left (hU_ge _ _ hY.1) _
    · rw [indicator_of_notMem (s := {Y | P Y}) hY, indicator_of_notMem (s := {Y | P Y}) hY]
  refine hle.trans ?_; rw [lintegral_indicator hmP, setLIntegral_const]
  let eSum := finSumFinEquiv.trans (finCongr (add_comm 2 j))
  let eqv := (MeasurableEquiv.piCongrLeft (fun _ : Fin (j + 2) => Torus2) eSum).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin j => Torus2))
  have hmp : MeasurePreserving eqv (Measure.pi fun _ => torusMeas2) ((Measure.pi fun _ : Fin 2 => torusMeas2).prod
    (Measure.pi fun _ : Fin j => torusMeas2)) := (measurePreserving_sumPiEquivProdPi _).comp
    (measurePreserving_piCongrLeft _ eSum).symm
  let Q : Set ((Cfg 2) × (Cfg j)) := {p | P₀ (p.1 0) (p.1 1) ∧ ∀ a : Fin j, p.2 a ∈ B a (p.1 0) (p.1 1)}
  have hmQ : MeasurableSet Q := (show Q = (Prod.fst ⁻¹' {Y : Cfg 2 | P₀ (Y 0) (Y 1)}) ∩ ⋂ a : Fin j,
        (fun p : (Cfg 2) × (Cfg j) => (p.1, p.2 a)) ⁻¹' {q | q.2 ∈ B a (q.1 0) (q.1 1)} by
      ext; simp only [Q, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, mem_iInter]) ▸
    (hmP₀.preimage measurable_fst).inter (MeasurableSet.iInter fun a => (hmB a).preimage
        (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)))
  have hpre : {Y : Cfg (j + 2) | P Y} = eqv ⁻¹' Q := by ext Y; rfl
  have hP_le : (Measure.pi fun _ : Fin (j + 2) => torusMeas2) {Y | P Y} ≤ ofReal (q_uv * q_B ^ j) := by
    rw [hpre, hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
    let A0 : Set (Cfg 2) := {p1 | P₀ (p1 0) (p1 1)}
    refine (lintegral_mono fun p1 => ?_).trans (by
      rw [lintegral_indicator hmP₀, setLIntegral_const]
      exact (mul_le_mul_right hP₀_le _).trans_eq (by rw [← ofReal_mul (pow_nonneg hq_B _), mul_comm]))
    by_cases hp1 : p1 ∈ A0
    · rw [indicator_of_mem hp1, show Prod.mk p1 ⁻¹' Q = Set.univ.pi (fun a => B a (p1 0) (p1 1)) by
          ext z; simp only [Set.mem_preimage, Q, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
            show P₀ (p1 0) (p1 1) from hp1, true_and],
        Measure.pi_pi]
      exact (Finset.prod_le_prod fun a _ => hB_le a _ _ hp1).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin, ofReal_pow hq_B])
    · rw [indicator_of_notMem hp1, show Prod.mk p1 ⁻¹' Q = ∅ from eq_empty_iff_forall_notMem.mpr fun _ hz => hp1 hz.1,
        measure_empty]
  exact (mul_le_mul_right hP_le _).trans_eq (by rw [← ofReal_mul (pow_nonneg (sub_nonneg.mpr hq_U1) _), mul_comm])
private noncomputable abbrev rggDeg {n : ℕ} (X : Cfg n) (r : ℝ) (u : Fin n) : ℕ := (Finset.univ.filter fun w =>
    (threshGraph X r).Adj u w).card
private lemma rgg_deg_eq_prob {n j : ℕ} (hj : j + 1 ≤ n) (u : Fin n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 /
    2) : (rggMeasure n) {X | rggDeg X r u = j} = ofReal (((n - 1).choose j : ℝ) * (π * r ^ 2) ^ j * (1 - π * r ^ 2)
    ^ (n - 1 - j)) := by
  classical
  let p := π * r ^ 2; let Eu := (Finset.univ.erase u : Finset (Fin n)).powersetCard j; have hpi_le : p ≤ 1 := by
    have hle : torusMeas2 (closedBall (0 : Torus2) r) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rwa [torusMeas2_closedBall_eq (0 : Torus2) hr0 hr, ofReal_le_one] at hle
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  let evA (A : Finset (Fin n)) : Set (Cfg n) := {X | (∀ w ∈ A, dist (X u) (X w) ≤ r) ∧ ∀ v ∉ insert u A, X v ∉
    closedBall (X u) r}
  have hrec : ∀ X C, C ∈ Eu → X ∈ evA C → C = Finset.univ.filter (fun w => (threshGraph X r).Adj u w) :=
    fun X C hC hXC => by
    ext w; simp only [mem_filter, Finset.mem_univ, true_and, threshGraph_adj]
    exact ⟨fun hw => ⟨(mem_erase.mp ((mem_powersetCard.mp hC).1 hw)).1.symm, hXC.1 w hw⟩, fun ⟨huw, hd⟩ => by_contra fun
      hwC => hXC.2 w (fun hw => (Finset.mem_insert.mp hw).elim (fun h => huw h.symm) hwC) (mem_cb_comm hd)⟩
  have hunion : {X : Cfg n | rggDeg X r u = j} = ⋃ A ∈ Eu, evA A := by
    ext X; simp only [mem_ofPred_eq, mem_iUnion, Eu, mem_powersetCard, exists_prop]
    refine ⟨fun hc => ⟨Finset.univ.filter fun w => (threshGraph X r).Adj u w, ⟨fun w hw => mem_erase.mpr ⟨(mem_filter.mp
      hw).2.1.symm, Finset.mem_univ _⟩, hc⟩,
      fun w hw => (mem_filter.mp hw).2.2, fun v hv hb => by
        have hvu : v ≠ u := fun h => hv (by rw [h]; exact mem_insert_self u _)
        exact hv (mem_insert_of_mem (mem_filter.mpr ⟨Finset.mem_univ _, hvu.symm, by rw [dist_comm]; exact hb⟩))⟩,
      fun ⟨A, hA, hXA⟩ => by dsimp [rggDeg]; rw [← hrec X A (mem_powersetCard.mpr hA) hXA, hA.2]⟩
  have hdisj : PairwiseDisjoint (Eu : Set (Finset (Fin n))) evA := fun A hA B hB hAB =>
    Set.disjoint_left.mpr fun X h1 h2 => hAB ((hrec X A hA h1).trans (hrec X B hB h2).symm)
  have hm_ev : ∀ A ∈ Eu, MeasurableSet (evA A) := fun A _ =>
    (show evA A = (⋂ w ∈ A, {X | dist (X u) (X w) ≤ r}) ∩ (⋂ v ∈ Finset.univ \ insert u A, {X | dist (X v) (X u) ≤ r}ᶜ)
      by ext X; simp only [evA, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, mem_compl_iff, mem_closedBall]) ▸
    (MeasurableSet.biInter A.countable_toSet fun w _ => measurableSet_le (measurable_rgg_dist u w)
      measurable_const).inter (MeasurableSet.biInter (Finset.univ \ insert u A).countable_toSet fun v _ =>
      (measurableSet_le (measurable_rgg_dist v u) measurable_const).compl)
  have heach : ∀ A ∈ Eu, (rggMeasure n) (evA A) = ofReal (p ^ j * (1 - p) ^ (n - 1 - j)) := by
    intro A hA; obtain ⟨hAer, hAc⟩ := mem_powersetCard.mp hA; have huA : u ∉ A := fun h => (mem_erase.mp (hAer h)).1 rfl
    let e1 : Fin 1 ≃ ({u} : Finset (Fin n)) :=
      ⟨fun _ => ⟨u, mem_singleton_self u⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, fun x =>
        Subtype.ext (mem_singleton.mp x.2).symm⟩
    let eA := finCardEquiv hAc
    let e : Fin (j + 1) ≃ (insert u A : Finset (Fin n)) := ((finCongr (add_comm j 1)).trans
      (equivFinUnion (disjoint_singleton_left.mpr huA) e1 eA)).trans
      (Equiv.subtypeEquivRight fun _ => by simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert])
    let P : (Cfg (j + 1)) → Prop := fun Y => ∀ a : Fin j, dist (Y a.succ) (Y 0) ≤ r
    have hmP : MeasurableSet {Y : Cfg (j + 1) | P Y} :=
      (show {Y | P Y} = ⋂ a : Fin j, {Y : Cfg (j + 1) | dist (Y a.succ) (Y 0) ≤ r}
        by ext; simp only [P, mem_ofPred_eq, mem_iInter]) ▸
      MeasurableSet.iInter fun a => measurableSet_le ((measurable_pi_apply a.succ).dist (measurable_pi_apply 0))
        measurable_const
    let U : (Cfg (j + 1)) → Set Torus2 := fun Y => closedBall (Y 0) r; have he0 : (e 0).1 = u := by
      change (equivFinUnion (disjoint_singleton_left.mpr huA) e1 eA (finCongr (add_comm j 1) 0)).1 = u
      simpa [e1] using equivFinUnion_lt (disjoint_singleton_left.mpr huA) e1 eA
        (i := finCongr (add_comm j 1) 0) Nat.zero_lt_one
    have hea : ∀ a : Fin j, (e a.succ).1 = (eA a).1 := fun a => by
      change (equivFinUnion (disjoint_singleton_left.mpr huA) e1 eA (finCongr (add_comm j 1) a.succ)).1 = (eA a).1
      simpa [Fin.succ] using equivFinUnion_ge (disjoint_singleton_left.mpr huA) e1 eA
        (i := finCongr (add_comm j 1) a.succ) (Nat.succ_le_succ (Nat.zero_le _))
    have hevq : evA A = {X | P (fun i => X (e i).1) ∧ ∀ v ∉ insert u A, X v ∉ U (fun i => X (e i).1)} := by
      ext X; simp only [evA, P, U, he0, hea, mem_ofPred_eq, and_congr_left_iff]
      exact fun _ => ⟨fun h a => by rw [dist_comm]; exact h (eA a).1 (eA a).2,
        fun h w hw => by rw [dist_comm]; simpa using h (eA.symm ⟨w, hw⟩)⟩
    rw [hevq, rgg_subset_with_avoid_prob_eq (insert u A) e P hmP U (measurableSet_le (measurable_snd.dist
      ((measurable_pi_apply 0).comp measurable_fst)) measurable_const)]
    simp_rw [show ∀ Y : Cfg (j + 1), (1 - torusMeas2 (U Y)) ^ (n - (j + 1)) = ofReal ((1 - p) ^ (n - 1 - j)) from fun
      Y => by
      rw [torusMeas2_closedBall_eq _ hr0 hr, ← ofReal_one, ← ofReal_sub _ hp0, ← ofReal_pow
        (sub_nonneg.mpr hpi_le), show n - (j + 1) = n - 1 - j by omega]]
    rw [lintegral_indicator hmP, setLIntegral_const, rgg_ball_cluster_prob hr0 hr, ←
      ofReal_mul (pow_nonneg (sub_nonneg.mpr hpi_le) _), mul_comm]
  rw [hunion, measure_biUnion_finset hdisj hm_ev, sum_congr rfl heach, sum_const_ofReal_eq, card_powersetCard,
    card_erase_of_mem (Finset.mem_univ u), card_univ, Fintype.card_fin, mul_assoc]
private lemma rgg_minDegK_gt_prob_le {n k : ℕ} (hkn : k < n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) : ((rggMeasure n) {X
    | r < minDegKThreshold k X}).toReal ≤ ↑n * ∑ j ∈ Finset.range k, ((n - 1).choose j : ℝ) * (π * r ^ 2) ^ j * (1 - π *
    r ^ 2) ^ (n - 1 - j) := by
  have hpi_le : π * r ^ 2 ≤ 1 := ofReal_le_one.mp <| (torusMeas2_closedBall_eq (0 : Torus2) hr0 hr).symm.trans_le
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  have hsub : {X : Cfg n | r < minDegKThreshold k X} ⊆ ⋃ u : Fin n, ⋃ j ∈ Finset.range k, {X | rggDeg X r u = j} := fun
    X hX => by
    have hnd : ¬ ∀ v, k ≤ rggDeg X r v := fun h => hX.not_ge ((threshGraph_minDeg_ge_iff_ge_minDegKThreshold hkn X
      hr0).mp h)
    push Not at hnd; obtain ⟨u, hu⟩ := hnd; exact mem_iUnion.mpr ⟨u, mem_biUnion (mem_range.mpr hu) rfl⟩
  have hnn : ∀ j ∈ Finset.range k, 0 ≤ ↑((n - 1).choose j) * (π * r ^ 2) ^ j * (1 - π * r ^ 2) ^ (n - 1 - j) :=
    fun _ _ => mul_nonneg (mul_nonneg (cast_nonneg _) (by positivity)) (pow_nonneg (sub_nonneg.mpr hpi_le) _)
  refine toReal_le_of_le_ofReal (mul_nonneg (cast_nonneg _) (sum_nonneg hnn)) ?_
  exact ((measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun _ _ =>
    measure_biUnion_finset_le _ _))).trans_eq
    (by rw [sum_congr rfl fun u _ =>
        sum_congr rfl fun j hj => rgg_deg_eq_prob (by have := mem_range.mp hj; omega) u hr0 hr,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ofReal_sum_of_nonneg hnn, ← ofReal_natCast, ←
        ofReal_mul (cast_nonneg _)])
private lemma toReal_union3_ofReal_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {E A B C : Set α} {a b
    c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsub : E ⊆ A ∪ B ∪ C) (hA : μ A ≤ ofReal a) (hB : μ B ≤ ofReal
    b) (hC : μ C ≤ ofReal c) : (μ E).toReal ≤ a + b + c := by
  refine toReal_le_of_le_ofReal (add_nonneg (add_nonneg ha hb) hc) ?_
  rw [ofReal_add (add_nonneg ha hb) hc, ofReal_add ha hb]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hA
    hB)) hC))
private lemma rgg_pair_deg_prob_le {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ n) {u v : Fin n} (huv : u ≠ v) {r
    δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ r) (hr : r < 1 / 4) : ((rggMeasure n) {X | rggDeg X r u = k - 1 ∧ rggDeg X r v = k -
    1}).toReal ≤ (((n - 1).choose (k - 1) : ℝ) * (π * r ^ 2) ^ (k - 1)) ^ 2 * (1 - 2 * π * r ^ 2) ^ (n - 2 * k) + (if
    k = 1 then 0 else (π * δ ^ 2) * (((n - 2).choose (k - 2) : ℝ) * (π * r ^ 2) ^ (k - 2) * (1 - π * r ^ 2) ^ (n -
    k))) + (4 * π * r ^ 2) * (∑ j ∈ Finset.range (2 * k - 1), ((n - 2).choose j : ℝ) * (2 * π * r ^ 2) ^ j) * (1 - (π *
    r ^ 2 + (1 / 8 : ℝ) * r * δ)) ^ (n - 2 * k) := by
  classical
  have hr0 := lt_of_lt_of_le hδ0 hδr
  let pr := π * r ^ 2; let pcr := pr + 1 / 8 * r * δ; let uv : Finset (Fin n) := {u, v}
  let U2 (x y : Torus2) := closedBall x r ∪ closedBall y r
  have hcb : ∀ x, torusMeas2 (closedBall x r) = ofReal pr := fun x =>
    torusMeas2_closedBall_eq x hr0.le (by linarith only [hr])
  have hmd01 : Measurable fun Y : Cfg 2 => dist (Y 0) (Y 1) := (measurable_pi_apply 0).dist (measurable_pi_apply 1)
  have hpr0 : 0 ≤ pr := (by dsimp [pr]; positivity); have hpr4 := pi_mul_sq_le_quarter hr0.le hr.le
  have h2p : 2 * pr ≤ 1 := by linarith only [hpr4]
  have hrδ_le : r * δ ≤ r ^ 2 := (mul_le_mul_of_nonneg_left hδr hr0.le).trans_eq (sq r).symm
  have hr_sq_le : r ^ 2 ≤ 1 / 16 := ((sq_le_sq₀ hr0.le (by norm_num)).mpr hr.le).trans_eq (by norm_num)
  have hcr : pcr ≤ 1 := by dsimp [pcr]; linarith only [hpr4, hrδ_le, hr_sq_le]
  have hpcr0 : 0 ≤ pcr := by dsimp [pcr, pr]; positivity
  let E01 : Set (Cfg n) := {X | rggDeg X r u = k - 1 ∧ rggDeg X r v = k - 1}
  let Efar := E01 ∩ {X | 2 * r < dist (X u) (X v)}; let Eclose := E01 ∩ {X | dist (X u) (X v) ≤ δ}
  let Ecresc := E01 ∩ {X | δ < dist (X u) (X v) ∧ dist (X u) (X v) ≤ 2 * r}; let W : Finset (Fin n) := Finset.univ \ uv
  have hWc : W.card = n - 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huv]
  have hmU2 : MeasurableSet {p : (Cfg 2) × Torus2 | p.2 ∈ U2 (p.1 0) (p.1 1)} := (measurableSet_ball2_prod 0 r).union
    (measurableSet_ball2_prod 1 r)
  have hb2 : ∀ x y : Torus2, torusMeas2 (U2 x y) ≤ ofReal (2 * pr) := fun x y => (measure_union_le _ _).trans_eq (by
    rw [hcb x, hcb y, ← ofReal_add hpr0 hpr0]; congr 1; ring)
  have hdisjW : ∀ {A : Finset (Fin n)}, A ⊆ W → Disjoint uv A := fun hAW => Finset.disjoint_left.mpr fun _ hx hxa =>
    (Finset.mem_sdiff.mp (hAW hxa)).2 hx
  have hk1pr : 0 ≤ 1 - pr := (by linarith only [hpr4]); rw [mul_assoc 2 π, mul_assoc 4 π]
  refine toReal_union3_ofReal_le (rggMeasure n) (E := E01) (A := Efar) (B := Eclose) (C := Ecresc)
    (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr h2p) _)) (by split_ifs <;> positivity)
    (mul_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)) (pow_nonneg (sub_nonneg.mpr hcr) _))
    (fun X hX => if h1 : 2 * r < dist (X u) (X v) then Or.inl (Or.inl ⟨hX, h1⟩) else if h2 : dist (X u) (X v) ≤ δ
      then Or.inl (Or.inr ⟨hX, h2⟩) else Or.inr ⟨hX, not_le.mp h2, not_lt.mp h1⟩) ?_ ?_ ?_
  · let pairs := (W.powersetCard (k - 1) ×ˢ W.powersetCard (k - 1)).filter fun p => Disjoint p.1 p.2
    let evF (A B : Finset (Fin n)) : Set (Cfg n) := {X | 2 * r < dist (X u) (X v) ∧
      (∀ w ∈ A, dist (X u) (X w) ≤ r) ∧ (∀ w ∈ B, dist (X v) (X w) ≤ r) ∧ ∀ z ∉ uv ∪ (A ∪ B), X z ∉ U2 (X u) (X v)}
    have hcp : ↑pairs.card ≤ ((n - 1).choose (k - 1) : ℝ) ^ 2 := by
      have h1 := (card_filter_le (W.powersetCard (k - 1) ×ˢ W.powersetCard (k - 1)) (fun p => Disjoint p.1
        p.2)).trans_eq (card_product _ _)
      rw [card_powersetCard, hWc] at h1; have h2 := choose_le_choose (k - 1) (show n - 2 ≤ n - 1 by omega)
      exact_mod_cast (h1.trans (Nat.mul_le_mul h2 h2)).trans_eq (sq _).symm
    refine ((measure_mono (by
      rintro X ⟨⟨hu, hv⟩, hfd⟩; have hfd' : 2 * r < dist (X u) (X v) := hfd
      let A := Finset.univ.filter fun w => (threshGraph X r).Adj u w
      let B := Finset.univ.filter fun w => (threshGraph X r).Adj v w
      have hAW : A ⊆ W := fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        rcases Finset.mem_insert.mp h with hwu | h'; · exact (mem_filter.mp hw).2.1 hwu.symm
        · rw [Finset.mem_singleton.mp h'] at hw; linarith only [hfd', (mem_filter.mp hw).2.2, hr0]⟩
      have hBW : B ⊆ W := fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        rcases Finset.mem_insert.mp h with hwu | h'
        · rw [hwu] at hw; have hvw := (mem_filter.mp hw).2.2; rw [dist_comm] at hvw; linarith only [hfd', hvw, hr0]
        · rw [Finset.mem_singleton.mp h'] at hw; exact (mem_filter.mp hw).2.1 rfl⟩
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w h1 h2 => by
        linarith only [hfd', dist_triangle_right (X u) (X v) (X w), (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2]
      refine mem_iUnion₂.mpr ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hAW, hu⟩,
        mem_powersetCard.mpr ⟨hBW, hv⟩⟩, hAB⟩, ⟨hfd, fun w hw => (mem_filter.mp hw).2.2, fun w hw => (mem_filter.mp
        hw).2.2, fun z hz hm => ?_⟩⟩
      exact hm.elim (fun h1 => hz (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hz (mem_union_left _ (h.symm ▸ mem_insert_self u _)), mem_cb_comm h1⟩))))
        (fun h2 => hz (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hz (mem_union_left _ (h.symm ▸ mem_insert_of_mem (mem_singleton_self v))), mem_cb_comm h2⟩))))
    )).trans ((measure_biUnion_finset_le pairs (fun p => evF p.1 p.2)).trans (sum_le_sum (g := fun _ => ofReal (pr
      ^ (2 * (k - 1)) * (1 - 2 * pr) ^ (n - 2 * k))) (by
      intro ⟨A, B⟩ hp; obtain ⟨hp', hAB⟩ := mem_filter.mp hp; obtain ⟨hA, hB⟩ := mem_product.mp hp'
      obtain ⟨hAW, hAc⟩ := mem_powersetCard.mp hA; obtain ⟨hBW, hBc⟩ := mem_powersetCard.mp hB
      let eA := finCardEquiv hAc; let eB := finCardEquiv hBc
      let eAB : Fin (2 * (k - 1)) ≃ (A ∪ B : Finset (Fin n)) := (finCongr (two_mul _)).trans (equivFinUnion hAB eA eB)
      have hsub : evF A B ⊆ {X | (2 * r < dist (X u) (X v)) ∧ (∀ a : Fin (2 * (k - 1)), X (eAB a).1 ∈ closedBall (if a.1
          < k - 1 then X u else X v) r) ∧ ∀ z ∉ uv ∪ (A ∪ B), X z ∉ U2 (X u) (X v)} := by
        rintro X ⟨h1, h2, h3, h4⟩; refine ⟨h1, fun a => ?_, h4⟩; by_cases ha : a.1 < k - 1
        · dsimp only [eAB, Equiv.trans_apply]; rw [equivFinUnion_lt hAB eA eB (i := finCongr (two_mul _) a) ha]
          simp only [ha, ↓reduceIte, mem_closedBall]; rw [dist_comm]; exact h2 _ (eA ⟨a.1, ha⟩).2
        · dsimp only [eAB, Equiv.trans_apply]
          rw [equivFinUnion_ge hAB eA eB (i := finCongr (two_mul _) a) (Nat.le_of_not_lt ha)]
          simp only [ha, ↓reduceIte, mem_closedBall]; rw [dist_comm]; exact h3 _ (eB ⟨a.1 - (k - 1), by omega⟩).2
      have hbd := rgg_two_anchor_avoid_le huv (A ∪ B) (disjoint_union_right.mpr ⟨hdisjW hAW, hdisjW hBW⟩)
        (by rw [card_union_of_disjoint hAB, hAc, hBc, two_mul]) eAB (fun x y => 2 * r < dist x y)
        (measurableSet_lt measurable_const hmd01) (fun a x y => closedBall (if a.1 < k - 1 then x else y) r)
        (fun a : Fin (2 * (k - 1)) => (by
          by_cases ha : a.1 < k - 1 <;> simp only [ha, ↓reduceIte]
          · exact measurableSet_ball2_prod 0 r
          · exact measurableSet_ball2_prod 1 r)) (fun x y => U2 x y) hmU2 (q_uv := 1) (q_B := pr) (q_U := 2 * pr)
        zero_le_one (by positivity) (by positivity) h2p
        (by rw [ofReal_one]; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        (fun _ _ _ _ => (hcb _).le) (fun x y hxy => by
          rw [measure_union (Set.disjoint_left.mpr fun z h1 h2 => by linarith only [hxy, dist_triangle_left x y z,
            (mem_closedBall.mp h1 : dist z x ≤ r), (mem_closedBall.mp h2 : dist z y ≤ r)]) measurableSet_closedBall,
            hcb x, hcb y, ← ofReal_add hpr0 hpr0]
          exact ofReal_le_ofReal (by linarith only))
      rw [one_mul, show n - (2 * (k - 1) + 2) = n - 2 * k by omega] at hbd; exact (measure_mono hsub).trans hbd
    )))).trans (by
      rw [sum_const_ofReal_eq]; refine ofReal_le_ofReal ?_
      rw [mul_pow ((n - 1).choose (k - 1) : ℝ), ← pow_mul, mul_comm (k - 1) 2, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcp (mul_nonneg (pow_nonneg hpr0 _) (pow_nonneg (sub_nonneg.mpr h2p) _)))
  · split_ifs with hk1
    · have hEc : Eclose = ∅ := eq_empty_iff_forall_notMem.mpr fun X ⟨⟨hu, _⟩, hd⟩ => by
        have hpos : 0 < rggDeg X r u := card_pos.mpr ⟨v, mem_filter.mpr ⟨Finset.mem_univ _, huv, hd.trans hδr⟩⟩; omega
      rw [ofReal_zero, hEc, measure_empty]
    · let evC (A : Finset (Fin n)) : Set (Cfg n) := {X | dist (X u) (X v) ≤ δ ∧
        (∀ w ∈ A, dist (X u) (X w) ≤ r) ∧ ∀ z ∉ uv ∪ A, X z ∉ closedBall (X u) r}
      refine ((measure_mono (by
        rintro X ⟨⟨hu, _⟩, hd⟩; let N := Finset.univ.filter fun w => (threshGraph X r).Adj u w
        have hvN : v ∈ N := mem_filter.mpr ⟨Finset.mem_univ _, huv, hd.trans hδr⟩
        have hAW : N.erase v ⊆ W := fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact (mem_filter.mp (mem_of_mem_erase hw)).2.1 rfl
          · exact (mem_erase.mp hw).1 (Finset.mem_singleton.mp h')⟩
        refine mem_biUnion (mem_powersetCard.mpr ⟨hAW, by dsimp [rggDeg] at hu; rw [card_erase_of_mem hvN, hu]; omega⟩)
          ⟨hd, fun w hw => (mem_filter.mp (mem_of_mem_erase hw)).2.2, fun z hz hb => ?_⟩
        exact hz (mem_union_right _ (mem_erase.mpr ⟨fun h => hz (mem_union_left _ (h ▸ mem_insert_of_mem
          (mem_singleton_self v))), mem_filter.mpr ⟨Finset.mem_univ _, fun h => hz (mem_union_left _ (h.symm ▸
          mem_insert_self u _)), mem_cb_comm hb⟩⟩))
      )).trans ((measure_biUnion_finset_le (W.powersetCard (k - 2)) evC).trans (sum_le_sum (g := fun _ => ofReal ((π * δ
        ^ 2) * pr ^ (k - 2) * (1 - pr) ^ (n - k))) (by
        intro A hA; obtain ⟨hAW, hAc⟩ := mem_powersetCard.mp hA; let eA := finCardEquiv hAc
        have hbd := rgg_two_anchor_avoid_le huv A (hdisjW hAW) hAc eA (fun x y => dist x y ≤ δ) (measurableSet_le hmd01
          measurable_const) (fun _ x _ => closedBall x r) (fun _ => measurableSet_ball2_prod 0 r) (fun x _ => closedBall
          x r) (measurableSet_ball2_prod 0 r) (q_uv := π * δ ^ 2) (q_B := pr) (q_U := pr) (by positivity)
          (by positivity) (by positivity) (by linarith only [hpr4])
          (torusMeas2_pair_dist_le hδ0.le (by linarith only [hδr, hr])).le (fun _ x _ _ => (hcb x).le)
          (fun x _ _ => (hcb x).ge)
        rw [show n - (k - 2 + 2) = n - k by omega] at hbd; refine (measure_mono ?_).trans hbd
        rintro X ⟨h1, h2, h3⟩; exact ⟨h1, fun a => mem_cb_comm (h2 _ (eA a).2), h3⟩
      )))).trans_eq
        (by rw [sum_const_ofReal_eq, card_powersetCard, hWc]; congr 1; ring)
  · let evR (A : Finset (Fin n)) : Set (Cfg n) := {X | (δ < dist (X u) (X v) ∧ dist (X u) (X v) ≤ 2 * r) ∧
      (∀ w ∈ A, X w ∈ U2 (X u) (X v)) ∧ ∀ z ∉ uv ∪ A, X z ∉ U2 (X u) (X v)}
    calc (rggMeasure n) Ecresc ≤ ∑ j ∈ Finset.range (2 * k - 1), ∑ A ∈ W.powersetCard j, (rggMeasure n) (evR
      A) := ((measure_mono (by
      rintro X ⟨⟨hu, hv⟩, hδl, h2r⟩; let Nu := Finset.univ.filter fun w => (threshGraph X r).Adj u w
      let Nv := Finset.univ.filter fun w => (threshGraph X r).Adj v w; have hAc : ((Nu ∪ Nv) ∩ W).card < 2 * k - 1 := by
        have hNu : Nu.card = k - 1 := hu; have hNv : Nv.card = k - 1 := hv
        have := (Finset.card_le_card (inter_subset_left (s₂ := W))).trans (card_union_le Nu Nv); omega
      refine mem_biUnion (mem_range.mpr hAc) (mem_biUnion (mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩) ⟨⟨hδl, h2r⟩,
        fun w hw => (Finset.mem_union.mp (mem_inter.mp hw).1).elim (fun h1 => Or.inl (mem_cb_comm (mem_filter.mp
        h1).2.2)) (fun h2 => Or.inr (mem_cb_comm (mem_filter.mp h2).2.2)), fun z hz hm => ?_⟩)
      have hzu : z ≠ u := fun h => hz (mem_union_left _ (h ▸ mem_insert_self u _))
      have hzv : z ≠ v := fun h => hz (mem_union_left _ (h ▸ mem_insert_of_mem (mem_singleton_self v)))
      have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_insert.mp h).elim hzu (fun h' => hzv (Finset.mem_singleton.mp h'))⟩
      rcases hm with h1 | h2
      · exact hz (mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨Finset.mem_univ _,
          hzu.symm, mem_cb_comm h1⟩), hzW⟩))
      · exact hz (mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨Finset.mem_univ _,
          hzv.symm, mem_cb_comm h2⟩), hzW⟩))
    )).trans ((measure_biUnion_finset_le (Finset.range (2 * k - 1)) _).trans (sum_le_sum fun j _ =>
      measure_biUnion_finset_le (W.powersetCard j) evR)))
      _ ≤ _ := (sum_le_sum fun j hj => (sum_le_sum (g := fun _ => ofReal ((4 * pr) * (2 * pr) ^ j * (1 - pcr) ^ (n - 2 *
        k))) fun A hA => (by
      have hj_lt := mem_range.mp hj; obtain ⟨hAW, hAc⟩ := mem_powersetCard.mp hA; let eA := finCardEquiv hAc
      have hbd := rgg_two_anchor_avoid_le huv A (hdisjW hAW) hAc eA (fun x y => δ < dist x y ∧ dist x y ≤ 2 * r)
        ((measurableSet_lt measurable_const hmd01).inter (measurableSet_le hmd01 measurable_const)) (fun _ x y =>
        U2 x y) (fun _ => hmU2) (fun x y => U2 x y) hmU2 (q_uv := 4 * pr) (q_B := 2 * pr) (q_U := pcr) (by positivity)
        (by positivity) hpcr0 hcr ((measure_mono (t := {Y | dist (Y 0) (Y 1) ≤ 2 * r}) fun _ h =>
        h.2).trans_eq
          (by rw [torusMeas2_pair_dist_le (by positivity) (by linarith only [hr])]; dsimp [pr]; congr 1; ring))
        (fun _ x y _ => hb2 x y) (fun x y hxy => (ofReal_le_ofReal (by
          dsimp [pcr]
          linarith only [mul_le_mul_of_nonneg_left (le_min hδr hxy.1.le)
            (by linarith only [hr0] : 0 ≤ 1 / 8 * r)])).trans (torusMeas2_two_balls_union_ge_crescent x y hr0.le hr))
      have hm : (rggMeasure n) (evR A) ≤ _ := (measure_mono
        (by rintro X ⟨h1, h2, h3⟩; exact ⟨h1, fun a => h2 _ (eA a).2, h3⟩)).trans hbd
      refine hm.trans (ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hcr) (by linarith only [hpcr0]) (by omega))
        (by positivity)
    )).trans_eq (by rw [sum_const_ofReal_eq, card_powersetCard, hWc])).trans_eq (by
          rw [← ofReal_sum_of_nonneg fun _ _ => mul_nonneg (cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg
            (sub_nonneg.mpr hcr) _))]; congr 1; rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring)
private lemma rgg_pairsUV_cut_sum_le {n k : ℕ} (A : Set (Cfg n)) (ev : Fin n → Fin n → Finset (Fin n) → Set (Cfg
    n)) (f : ℕ → ℝ) (hf : ∀ j ∈ Finset.range k, 0 ≤ f j) (hsub : A ⊆ ⋃ j ∈ Finset.range k, ⋃ p ∈ (Finset.univ ×ˢ
    Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2), ⋃ K' ∈ (Finset.univ \ ({p.1, p.2} : Finset (Fin
    n))).powersetCard j, ev p.1 p.2 K') (heach : ∀ j ∈ Finset.range k, ∀ u v : Fin n, u ≠ v → ∀ K' ∈ (Finset.univ \ ({u,
    v} : Finset (Fin n))).powersetCard j, (rggMeasure n) (ev u v K') ≤ ofReal (f j)) : ((rggMeasure n) A).toReal ≤ ∑ j ∈
    Finset.range k, (n : ℝ) ^ (j + 2) * f j := by
  classical
  let pairsUV := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
  have hnn : ∀ j ∈ Finset.range k, 0 ≤ (n : ℝ) ^ (j + 2) * f j := fun j hj => mul_nonneg (by positivity) (hf j hj)
  refine toReal_le_of_le_ofReal (sum_nonneg hnn) ?_
  calc (rggMeasure n) A ≤ ∑ j ∈ Finset.range k, ∑ p ∈ pairsUV,
          ∑ K' ∈ (Finset.univ \ ({p.1, p.2} : Finset (Fin n))).powersetCard j, (rggMeasure n) (ev p.1 p.2 K') :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ =>
          (measure_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)))
    _ ≤ ∑ j ∈ Finset.range k, ofReal ((n : ℝ) ^ (j + 2) * f j) := sum_le_sum fun j hj => by
        have hinner : ∀ p ∈ pairsUV, ∑ K' ∈ (Finset.univ \ ({p.1, p.2} : Finset (Fin n))).powersetCard j, (rggMeasure n)
          (ev p.1 p.2 K') ≤ ofReal ((n : ℝ) ^ j * f j) := fun p hp => (sum_le_sum fun K' hK' => heach j hj p.1 p.2
          (mem_filter.mp hp).2 K' hK').trans <| by
            rw [sum_const_ofReal_eq, card_powersetCard]
            exact ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_sdiff_choose_le _ j) (hf j hj))
        refine (sum_le_sum hinner).trans ?_; rw [sum_const_ofReal_eq]; refine ofReal_le_ofReal ?_
        have hpc : ↑pairsUV.card ≤ (n : ℝ) ^ 2 := by
          have := card_filter_le (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)) (fun p => p.1 ≠ p.2)
          simp only [card_product, card_univ, Fintype.card_fin, ← sq] at this; exact_mod_cast this
        calc ↑pairsUV.card * ((n : ℝ) ^ j * f j) ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ j * f j) :=
              mul_le_mul_of_nonneg_right hpc (mul_nonneg (by positivity) (hf j hj))
          _ = (n : ℝ) ^ (j + 2) * f j := by rw [pow_add]; ring
    _ = _ := (ofReal_sum_of_nonneg hnn).symm
private abbrev cutCase1Pred {n : ℕ} (k : ℕ) (d₁ r_lo r_hi : ℝ) (X : Cfg n) : Prop := ∃ K' S : Finset (Fin n), K'.card <
    k ∧ Disjoint S K' ∧ (∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ dist (X u₀) (X v₀) ≤ d₁ ∧ ∀ w ∈ S, dist (X u₀) (X w) ≤ d₁) ∧
    (∀ u ∈ S, ∀ v ∉ S ∪ K', r_lo < dist (X u) (X v)) ∧ (∀ w ∈ K', ∃ u ∈ S, dist (X w) (X u) ≤ r_hi)
private abbrev cutCase2Pred {n : ℕ} (k : ℕ) (d₁ r_lo r_hi : ℝ) (X : Cfg n) : Prop := ∃ K' S : Finset (Fin n), K'.card <
    k ∧ Disjoint S K' ∧ (∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ d₁ < dist (X u₀) (X v₀) ∧ dist (X u₀) (X v₀) ≤ r_lo / 400 ∧ ∀ w ∈
    S, dist (X u₀) (X w) ≤ dist (X u₀) (X v₀)) ∧ (∀ u ∈ S, ∀ v ∉ S ∪ K', r_lo < dist (X u) (X v)) ∧ (∀ w ∈ K', ∃ u ∈ S,
    dist (X w) (X u) ≤ r_hi)
private abbrev cutCase3Pred {n : ℕ} (k : ℕ) (R r_lo r_hi : ℝ) (X : Cfg n) : Prop := ∃ K' S : Finset (Fin n), K'.card <
    k ∧ Disjoint S K' ∧ (∃ u₀ ∈ S, ∃ v₀ ∈ S, r_lo / 400 < dist (X u₀) (X v₀) ∧ ∀ w ∈ S, dist (X w) (X u₀) ≤ R * r_lo) ∧
    (∀ u ∈ S, ∀ v ∉ S ∪ K', r_lo < dist (X u) (X v)) ∧ (∀ w ∈ K', ∃ u ∈ S, dist (X w) (X u) ≤ r_hi)
private lemma cutHalo_K'_sdiff_uv {n : ℕ} {S K' : Finset (Fin n)} {u₀ v₀ : Fin n} (hSK' : Disjoint S K') (hu₀ : u₀ ∈
    S) (hv₀ : v₀ ∈ S) : K' ⊆ Finset.univ \ ({u₀, v₀} : Finset (Fin n)) := fun _ hw =>
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_insert.mp h).elim (fun e => Finset.disjoint_left.mp
    hSK' (e ▸ hu₀) hw) (fun e => Finset.disjoint_left.mp hSK' (Finset.mem_singleton.mp e ▸ hv₀) hw)⟩
private lemma rgg_cutHalo_case1_prob_le {n k : ℕ} (_hk : 1 ≤ k) {d₁ r_lo
    r_hi : ℝ} (hd₁0 : 0 < d₁) (hd₁_lt : d₁ < r_lo) (hr_lh : r_lo ≤ r_hi) (hr_sm : r_hi < 1 / 4) : ((rggMeasure n) {X |
    cutCase1Pred k d₁ r_lo r_hi X}).toReal ≤ ∑ j ∈ Finset.range k, (n : ℝ) ^ (j + 2) * ((π * d₁ ^ 2) * (4 * π * r_hi ^
    2) ^ j * (1 - (π * r_lo ^ 2 - π * d₁ ^ 2)) ^ (n - (j + 2))) := by
  classical
  have hr0 := lt_trans hd₁0 hd₁_lt; have hrhi0 : 0 < r_hi := lt_of_lt_of_le hr0 hr_lh
  have hd₁_sq : d₁ ^ 2 ≤ r_lo ^ 2 := (sq_le_sq₀ hd₁0.le hr0.le).mpr hd₁_lt.le
  have hpi0 := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hd₁_sq pi_pos.le)
  have hpi_r := pi_mul_sq_le_quarter hr0.le (hr_lh.trans hr_sm.le)
  have hpi1 : π * r_lo ^ 2 - π * d₁ ^ 2 ≤ 1 := by linarith [mul_nonneg pi_pos.le (sq_nonneg d₁)]
  let ev (u v : Fin n) (K' : Finset (Fin n)) : Set (Cfg n) := {X | dist (X u) (X v) ≤ d₁ ∧ (∀ w ∈ K', dist (X u) (X
    w) ≤ 2 * r_hi) ∧ ∀ z ∉ ({u, v} ∪ K' : Finset (Fin n)), X z ∉ closedBall (X u) r_lo \ closedBall (X u) d₁}
  refine rgg_pairsUV_cut_sum_le _ ev _ (fun _ _ => mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hpi1)
    _)) ?_ ?_
  · rintro X ⟨K', S, hK', hSK', ⟨u₀, hu₀, v₀, hv₀, huv, hd, hall⟩, hsep, hhalo⟩
    have hKW := cutHalo_K'_sdiff_uv hSK' hu₀ hv₀
    refine mem_iUnion₂.mpr ⟨K'.card, mem_range.mpr hK', mem_iUnion₂.mpr ⟨(u₀, v₀), mem_filter.mpr ⟨Finset.mem_univ _,
      huv⟩, mem_iUnion₂.mpr ⟨K', mem_powersetCard.mpr ⟨hKW, rfl⟩, ⟨hd, fun w hw => ?_, fun z hz ⟨hin, hout⟩ => ?_⟩⟩⟩⟩
    · obtain ⟨u, huS, hwu⟩ := hhalo w hw; rw [dist_comm] at hwu
      linarith [hall u huS, hd₁_lt, dist_triangle (X u₀) (X u) (X w)]
    · by_cases hzS : z ∈ S
      · exact hout (by rw [mem_closedBall, dist_comm]; exact hall z hzS)
      · exact (hsep u₀ hu₀ z (fun h => (Finset.mem_union.mp h).elim hzS (fun h' => hz (mem_union_right _ h')))).not_ge
          (mem_cb_comm hin)
  · intro j _ u v huv K' hK'; obtain ⟨hKW, hKc⟩ := mem_powersetCard.mp hK'; let eK := finCardEquiv hKc
    have hbd := rgg_two_anchor_avoid_le huv K' (Finset.disjoint_left.mpr fun _ hx hxk => (Finset.mem_sdiff.mp (hKW
      hxk)).2 hx) hKc eK (fun x y => dist x y ≤ d₁) (measurableSet_le ((measurable_pi_apply 0).dist (measurable_pi_apply
      1)) measurable_const) (fun _ x _ => closedBall x (2 * r_hi)) (fun _ => measurableSet_ball2_prod 0 (2 * r_hi))
      (fun x _ => closedBall x r_lo \ closedBall x d₁) ((measurableSet_ball2_prod 0 r_lo).diff (measurableSet_ball2_prod
      0 d₁)) (q_uv := π * d₁ ^ 2) (q_B := 4 * π * r_hi ^ 2) (q_U := π * r_lo ^ 2 - π * d₁ ^ 2) (by positivity)
      (by positivity) hpi0 hpi1 (torusMeas2_pair_dist_le hd₁0.le (by linarith [hd₁_lt])).le
      (fun _ x _ _ => (torusMeas2_closedBall_eq x (by positivity) (by linarith)).le.trans_eq (by congr 1; ring))
      (fun x _ _ => by
        rw [measure_sdiff (Metric.closedBall_subset_closedBall hd₁_lt.le) measurableSet_closedBall.nullMeasurableSet
          (measure_ne_top _ _), torusMeas2_closedBall_eq x hr0.le (by linarith),
          torusMeas2_closedBall_eq x hd₁0.le (by linarith [hd₁_lt]), ofReal_sub _ (by positivity)])
    refine (measure_mono ?_).trans hbd; rintro X ⟨h1, h2, h3⟩; exact ⟨h1, fun a => mem_cb_comm (h2 _ (eK a).2), h3⟩
private lemma rgg_cutHalo_case2_prob_le {n k : ℕ} (_hk : 1 ≤ k) {d₁ r_lo r_hi : ℝ} (hd₁0 : 0 < d₁) (hd₁_le : d₁ ≤ r_lo /
    400) (hr_lh : r_lo ≤ r_hi) (hr_sm : r_hi < 1 / 4) : ((rggMeasure n) {X | cutCase2Pred k d₁ r_lo r_hi X}).toReal ≤ ∑
    j ∈ Finset.range k, (n : ℝ) ^ (j + 2) * ((π * r_lo ^ 2) * (4 * π * r_hi ^ 2) ^ j * (1 - (π * r_lo ^ 2 + (1 /
    10 : ℝ) * r_lo * d₁)) ^ (n - (j + 2))) := by
  classical
  have hr0 : 0 < r_lo := (by linarith [hd₁0, hd₁_le]); have hrhi0 : 0 < r_hi := lt_of_lt_of_le hr0 hr_lh
  have hpi_r := pi_mul_sq_le_quarter hr0.le (hr_lh.trans hr_sm.le)
  have hrl_d1 : r_lo * d₁ ≤ r_lo ^ 2 := (mul_le_mul_of_nonneg_left (by linarith [hd₁_le]) hr0.le).trans_eq
    (sq r_lo).symm
  have hrl_sq : r_lo ^ 2 ≤ 1 / 16 := ((sq_le_sq₀ hr0.le (by norm_num)).mpr (hr_lh.trans hr_sm.le)).trans_eq
    (by norm_num)
  have hpic : π * r_lo ^ 2 + 1 / 10 * r_lo * d₁ ≤ 1 := by linarith
  let ev (u v : Fin n) (K' : Finset (Fin n)) : Set (Cfg n) := {X | (d₁ < dist (X u) (X v) ∧ dist (X u) (X v) ≤ r_lo /
    400) ∧ (∀ w ∈ K', dist (X u) (X w) ≤ 2 * r_hi) ∧ ∀ z ∉ ({u, v} ∪ K' : Finset (Fin n)), X z ∉ (closedBall (X u) r_lo
    ∪ closedBall (X v) r_lo) \ closedBall (X u) (dist (X u) (X v))}
  refine rgg_pairsUV_cut_sum_le _ ev _ (fun _ _ => mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hpic)
    _)) ?_ ?_
  · rintro X ⟨K', S, hK', hSK', ⟨u₀, hu₀, v₀, hv₀, huv, hd1, hd2, hall⟩, hsep, hhalo⟩
    have hKW := cutHalo_K'_sdiff_uv hSK' hu₀ hv₀
    refine mem_iUnion₂.mpr ⟨K'.card, mem_range.mpr hK', mem_iUnion₂.mpr ⟨(u₀, v₀), mem_filter.mpr ⟨Finset.mem_univ _,
      huv⟩, mem_iUnion₂.mpr ⟨K', mem_powersetCard.mpr ⟨hKW, rfl⟩, ⟨⟨hd1, hd2⟩, fun w hw => ?_, fun z hz ⟨hin, hout⟩ =>
      ?_⟩⟩⟩⟩
    · obtain ⟨u, huS, hwu⟩ := hhalo w hw; rw [dist_comm] at hwu; linarith [hall u huS, dist_triangle (X u₀) (X u) (X w)]
    · by_cases hzS : z ∈ S
      · exact hout (by rw [mem_closedBall, dist_comm]; exact hall z hzS)
      · have hnot : z ∉ S ∪ K' := fun h => (Finset.mem_union.mp h).elim hzS (fun h' => hz (mem_union_right _ h'))
        exact hin.elim (fun h1 => (hsep u₀ hu₀ z hnot).not_ge (mem_cb_comm h1))
          (fun h2 => (hsep v₀ hv₀ z hnot).not_ge (mem_cb_comm h2))
  · intro j _ u v huv K' hK'; obtain ⟨hKW, hKc⟩ := mem_powersetCard.mp hK'; let eK := finCardEquiv hKc
    have hbd := rgg_two_anchor_avoid_le huv K' (Finset.disjoint_left.mpr fun _ hx hxk => (Finset.mem_sdiff.mp (hKW
      hxk)).2 hx) hKc eK
      (fun x y => d₁ < dist x y ∧ dist x y ≤ r_lo / 400) ((measurableSet_lt measurable_const ((measurable_pi_apply
        0).dist (measurable_pi_apply 1))).inter (measurableSet_le ((measurable_pi_apply 0).dist (measurable_pi_apply 1))
        measurable_const)) (fun _ x _ => closedBall x (2 * r_hi))
      (fun _ => measurableSet_ball2_prod 0 (2 * r_hi)) (fun x y => (closedBall x r_lo ∪ closedBall y r_lo) \ closedBall
        x (dist x y))
      (((measurableSet_ball2_prod 0 r_lo).union (measurableSet_ball2_prod 1 r_lo)).diff (measurableSet_le
      (measurable_snd.dist ((measurable_pi_apply 0).comp measurable_fst)) (((measurable_pi_apply 0).comp
        measurable_fst).dist ((measurable_pi_apply 1).comp measurable_fst))))
      (q_uv := π * r_lo ^ 2) (q_B := 4 * π * r_hi ^ 2) (q_U := π * r_lo ^ 2 + 1 / 10 * r_lo * d₁)
      (by positivity) (by positivity) (by positivity) hpic ((measure_mono (t := {Y | dist (Y 0) (Y 1) ≤ r_lo}) fun _
        h => h.2.trans (by linarith)).trans_eq (torusMeas2_pair_dist_le hr0.le (by linarith)))
      (fun _ x _ _ => (torusMeas2_closedBall_eq x (by positivity) (by linarith)).le.trans_eq (by congr 1; ring))
      (fun x y ⟨h1, h2⟩ => by
        set D := dist x y; have hD0 : 0 ≤ D := dist_nonneg
        rw [measure_sdiff ((Metric.closedBall_subset_closedBall (by linarith)).trans subset_union_left)
          measurableSet_closedBall.nullMeasurableSet (measure_ne_top _ _), torusMeas2_closedBall_eq x hD0 (by linarith)]
        have hcres := torusMeas2_two_balls_union_ge_crescent x y hr0.le (by linarith);
        rw [min_eq_right (by linarith : D ≤ r_lo)] at hcres
        have hpiD2 : π * D ^ 2 ≤ 1 / 100 * r_lo * D := (show π * D ^ 2 = (π * D) * D by ring).trans_le
          (mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith [pi_lt_d2] : π ≤ 4) h2 hD0 zero_le_four).trans_eq
            (by ring)) hD0)
        exact (ofReal_le_ofReal <| by
          linarith [mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 1 / 10 * r_lo), mul_nonneg hr0.le hD0]).trans
          ((ofReal_sub _ (by positivity)).trans_le (tsub_le_tsub_right hcres _)))
    exact (measure_mono (by rintro X ⟨h1, h2, h3⟩; exact ⟨h1, fun a => mem_cb_comm (h2 _ (eK a).2), h3⟩)).trans hbd
private lemma case3_bounds {R r_lo r_hi : ℝ} (hR0 : 1 ≤ R) (hr0 : 0 < r_lo) (hr_lh : r_lo ≤ r_hi) (hr_sm : (2 * R + 5) *
    r_hi < 1 / 2) : (1 + 1 / 2000 : ℝ) * π * r_lo ^ 2 ≤ 1 ∧ r_lo < 1 / 2 ∧ (R + 2) * r_hi < 1 / 2 ∧ r_hi < 1 / 4 := by
  have hrhi0 := hr0.trans_le hr_lh
  have hrhi4 : r_hi < 1 / 4 := by linarith [mul_le_mul_of_nonneg_right (by linarith : (7 : ℝ) ≤ 2 * R + 5) hrhi0.le]
  have hpir := pi_mul_sq_le_quarter hr0.le (hr_lh.trans hrhi4.le)
  exact ⟨by linarith, by linarith, (mul_lt_mul_of_pos_right (by linarith) hrhi0).trans hr_sm, hrhi4⟩
private lemma rgg_cutHalo_case3_ev_le {n m j : ℕ} (hm1 : 1 ≤ m) {R r_lo r_hi : ℝ} (hR0 : 1 ≤ R) (hr0 : 0 < r_lo) (hr_lh
    : r_lo ≤ r_hi) (hr_sm : (2 * R + 5) * r_hi < 1 / 2) (E K' : Finset (Fin n)) (hEK' : Disjoint E K') (hEm : E.card =
    m) (hKj : K'.card = j) (u₀ : Fin n) (hu₀ : u₀ ∈ E) : (rggMeasure n) {X | (∀ w ∈ E, dist (X w) (X u₀) ≤ R *
    r_lo) ∧ (∀ w ∈ K', dist (X w) (X u₀) ≤ (R + 2) * r_hi) ∧ (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧
    ∀ z ∉ E ∪ K', X z ∉ (⋃ w ∈ E, closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀} ≤ ofReal ((π * ((R + 2) * r_hi) ^
    2) ^ (m + j - 1) * (1 - (1 + 1 / 2000 : ℝ) * π * r_lo ^ 2) ^ (n - (m + j))) := by
  classical
  let q3 := π * ((R + 2) * r_hi) ^ 2; let c3 := (1 + 1 / 2000 : ℝ) * π * r_lo ^ 2
  have hc30 : 0 ≤ c3 := by dsimp [c3]; positivity
  obtain ⟨hcol, hr_half, hR2_half, hrhi4⟩ := case3_bounds hR0 hr0 hr_lh hr_sm
  let eE0 := finCardEquiv hEm; let eE : Fin m ≃ E := (Equiv.swap ⟨0, hm1⟩ (eE0.symm ⟨u₀, hu₀⟩)).trans eE0
  let eK := finCardEquiv hKj; let eF : Fin (m + j) ≃ (E ∪ K' : Finset (Fin n)) := equivFinUnion hEK' eE eK
  let i0 : Fin (m + j) := ⟨0, Nat.lt_of_lt_of_le hm1 (Nat.le_add_right m j)⟩
  let incl : Fin m → Fin (m + j) := fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m j)⟩
  let projE : (Cfg (m + j)) → (Cfg m) := fun Y i => Y (incl i)
  have hm_pE : Measurable projE := measurable_pi_iff.mpr fun i => measurable_pi_apply (incl i)
  let P : (Cfg (m + j)) → Prop := fun Y => (∀ i : Fin m, dist (Y (incl i)) (Y i0) ≤ R * r_lo) ∧ (∀ i : Fin (m + j),
    dist (Y i) (Y i0) ≤ (R + 2) * r_hi) ∧ (∃ a b : Fin m, r_lo / 400 < dist (Y (incl a)) (Y (incl b)))
  have hmP : MeasurableSet {Y : Cfg (m + j) | P Y} := by
    rw [show {Y : Cfg (m + j) | P Y} = (⋂ i : Fin m, {Y | dist (Y (incl i)) (Y i0) ≤ R * r_lo}) ∩ ((⋂ i : Fin (m + j),
      {Y | dist (Y i) (Y i0) ≤ (R + 2) * r_hi}) ∩ (⋃ a : Fin m, ⋃ b : Fin m, {Y | r_lo / 400 < dist (Y (incl a)) (Y
      (incl b))})) by ext; simp only [P, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]]
    exact (MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply (incl i)).dist (measurable_pi_apply i0))
      measurable_const).inter ((MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).dist
      (measurable_pi_apply i0)) measurable_const).inter (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      measurableSet_lt measurable_const ((measurable_pi_apply (incl a)).dist (measurable_pi_apply (incl b)))))
  let U : (Cfg (m + j)) → Set Torus2 := fun Y => (⋃ i : Fin m, closedBall (Y (incl i)) r_lo) \ torusBox hm1 (projE Y)
  have hmU : MeasurableSet {p : (Cfg (m + j)) × Torus2 | p.2 ∈ U p.1} := by
    rw [show {p : (Cfg (m + j)) × Torus2 | p.2 ∈ U p.1} = (⋃ i : Fin m, {p : (Cfg (m + j)) × Torus2 | dist p.2 (p.1
      (incl i)) ≤ r_lo}) \ (Prod.map projE id ⁻¹' {q : (Cfg m) × Torus2 | q.2 ∈ torusBox hm1
      q.1}) by ext; simp only [U, Set.mem_sdiff, mem_iUnion, mem_closedBall, mem_ofPred_eq, Set.mem_preimage,
        Prod.map_fst, Prod.map_snd, id_eq, projE]]
    exact (MeasurableSet.iUnion fun i => measurableSet_le (measurable_snd.dist ((measurable_pi_apply (incl i)).comp
      measurable_fst)) measurable_const).diff ((measurableSet_torusBox_prod hm1).preimage (hm_pE.prodMap measurable_id))
  have heFi : ∀ i : Fin m, (eF (incl i)).1 = (eE i).1 := fun i => equivFinUnion_lt hEK' eE eK (i := incl i) i.2
  have heF0 : (eF i0).1 = u₀ := by
    rw [show i0 = incl ⟨0, hm1⟩ from rfl, heFi]
    simp only [eE, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have hsub : {X : Cfg n | (∀ w ∈ E, dist (X w) (X u₀) ≤ R * r_lo) ∧ (∀ w ∈ K', dist (X w) (X u₀) ≤ (R + 2) * r_hi) ∧
    (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧ ∀ z ∉ E ∪ K', X z ∉ (⋃ w ∈ E, closedBall (X w)
    r_lo) \ torusBoxFinset X u₀ E hu₀} ⊆ {X | P (fun i => X (eF i).1) ∧ ∀ z ∉ E ∪ K', X z ∉ U (fun i => X (eF i).1)} :=
    by
    rintro X ⟨hEcl, hKcl, ⟨a, haE, b, hbE, hab⟩, hfree⟩
    refine ⟨⟨fun i => by dsimp only; rw [heF0, heFi]; exact hEcl _ (eE i).2, fun i => ?_,
      ⟨eE.symm ⟨a, haE⟩, eE.symm ⟨b, hbE⟩, by simpa [heFi] using hab⟩⟩, fun z hz ⟨hU1, hnBox⟩ => hfree z hz ⟨?_,
        fun hbox => hnBox ?_⟩⟩
    · dsimp only; rw [heF0]; by_cases hi : i.1 < m
      · rw [equivFinUnion_lt hEK' eE eK hi]
        have hmul : R * r_lo ≤ (R + 2) * r_hi := mul_le_mul (by linarith) hr_lh hr0.le (by linarith)
        exact (hEcl _ (eE ⟨i.1, hi⟩).2).trans hmul
      · rw [equivFinUnion_ge hEK' eE eK (Nat.not_lt.mp hi)]; exact hKcl _ (eK ⟨i.1 - m, by omega⟩).2
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hU1; exact mem_iUnion₂.mpr ⟨(eE i).1, (eE i).2, by simpa [heFi] using hi⟩
    · rw [show projE (fun i => X (eF i).1) = fun i => X (eE i).1 from funext fun i => by dsimp [projE]; rw [heFi]]
      exact (torusBox_perm_eq hm1 X E eE0 hu₀).symm ▸ hbox
  refine (measure_mono hsub).trans ?_; rw [rgg_subset_with_avoid_prob_eq (E ∪ K') eF P hmP U hmU]
  have hle : ∫⁻ Y : Cfg (m + j), ({Y | P Y}).indicator (fun Y => (1 - torusMeas2 (U Y)) ^ (n - (m + j))) Y ∂(Measure.pi
    fun _ => torusMeas2) ≤ ∫⁻ Y : Cfg (m + j), ({Y | P Y}).indicator (fun _ => ofReal ((1 - c3) ^ (n - (m +
    j)))) Y ∂(Measure.pi fun _ => torusMeas2) := lintegral_mono fun Y => by
    by_cases hY : P Y
    · have hYm : Y ∈ {Y | P Y} := hY; rw [indicator_of_mem hYm, indicator_of_mem hYm, ofReal_pow (sub_nonneg.mpr hcol)]
      refine pow_le_pow_left' ?_ _; rw [← ofReal_one, ofReal_sub _ hc30]
      have h2R1 : (2 * R + 1) * r_lo < 1 / 2 := (mul_le_mul (by linarith) hr_lh hr0.le (by linarith)).trans_lt hr_sm
      exact tsub_le_tsub_left (torus2_box_collar_area_ge_of_rad hm1 (projE Y) hr0 (by linarith) h2R1 hY.1 hY.2.2).2.2 _
    · have hYn : Y ∉ {Y | P Y} := hY; rw [indicator_of_notMem hYn, indicator_of_notMem hYn]
  refine hle.trans ?_; rw [lintegral_indicator hmP, setLIntegral_const]
  have hP_le : (Measure.pi fun _ : Fin (m + j) => torusMeas2) {Y | P Y} ≤ ofReal ((q3) ^ (m + j - 1)) := by
    let eCast : Fin ((m + j - 1) + 1) ≃ Fin (m + j) := finCongr (by omega)
    let eqv := (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + j) => Torus2) eCast).symm
    have hmp := (measurePreserving_piCongrLeft (fun _ : Fin (m + j) => torusMeas2) eCast).symm
    let Q : Set (Fin ((m + j - 1) + 1) → Torus2) := {Y | ∀ i : Fin (m + j - 1), dist (Y i.succ) (Y 0) ≤ (R + 2) * r_hi}
    have hmQ : MeasurableSet Q := by
      rw [show Q = ⋂ i : Fin (m + j - 1), {Y : Fin ((m + j - 1) + 1) → Torus2 | dist (Y i.succ) (Y 0) ≤ (R + 2) * r_hi}
        by ext; simp only [Q, mem_ofPred_eq, mem_iInter]]
      exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i.succ).dist (measurable_pi_apply
        0)) measurable_const
    have hP_sub : {Y : Cfg (m + j) | P Y} ⊆ eqv ⁻¹' Q := fun Y hY i => by
      have he0 : eCast 0 = i0 := Fin.ext rfl; have h1 := hY.2.1 (eCast i.succ)
      change dist (Y (eCast i.succ)) (Y (eCast 0)) ≤ (R + 2) * r_hi; rw [he0]; exact h1
    exact ((measure_mono hP_sub).trans_eq (hmp.measure_preimage hmQ.nullMeasurableSet)).trans_eq
      (rgg_ball_cluster_prob (mul_nonneg (by linarith) (hr0.le.trans hr_lh)) hR2_half)
  exact (mul_le_mul_right hP_le _).trans_eq (by rw [← ofReal_mul (pow_nonneg (sub_nonneg.mpr hcol) _), mul_comm])
private lemma rgg_cutHalo_case3_prob_le {n k : ℕ} (_hk : 1 ≤ k) {R r_lo
    r_hi : ℝ} (hR0 : 1 ≤ R) (hr0 : 0 < r_lo) (hr_lh : r_lo ≤ r_hi) (hr_sm : (2 * R + 5) * r_hi < 1 / 2) : ((rggMeasure
    n) {X | cutCase3Pred k R r_lo r_hi X}).toReal ≤ ∑ m ∈ Finset.Icc 2 6, ∑ j ∈ Finset.range k, 6 * (n : ℝ) ^ (m +
    j) * (π * ((R + 2) * r_hi) ^ 2) ^ (m + j - 1) * (1 - (1 + 1 / 2000 : ℝ) * π * r_lo ^ 2) ^ (n - (m + j)) := by
  classical
  let q3 := π * ((R + 2) * r_hi) ^ 2; let c3 := (1 + 1 / 2000 : ℝ) * π * r_lo ^ 2
  have hq30 : 0 ≤ q3 := (by dsimp [q3]; positivity); obtain ⟨hcol, _, _, _⟩ := case3_bounds hR0 hr0 hr_lh hr_sm
  let ev (E K' : Finset (Fin n)) (u₀ : Fin n) : Set (Cfg n) := {X | (∀ w ∈ E, dist (X w) (X u₀) ≤ R * r_lo) ∧ (∀ w ∈ K',
    dist (X w) (X u₀) ≤ (R + 2) * r_hi) ∧ (∃ a ∈ E, ∃ b ∈ E, r_lo / 400 < dist (X a) (X b)) ∧ ∃ hu₀ : u₀ ∈ E,
    ∀ z ∉ E ∪ K', X z ∉ (⋃ w ∈ E, closedBall (X w) r_lo) \ torusBoxFinset X u₀ E hu₀}
  have hsub : {X : Cfg n | cutCase3Pred k R r_lo r_hi X} ⊆ ⋃ m ∈ Finset.Icc 2 6, ⋃ j ∈ Finset.range k, ⋃ E ∈
    (Finset.univ : Finset (Fin n)).powersetCard m, ⋃ K' ∈ (Finset.univ \ E).powersetCard j, ⋃ u₀ ∈ E, ev E K' u₀ := by
    rintro X ⟨K', S, hK', hSK', ⟨u₀, hu₀, v₀, hv₀, hdiam, hclose⟩, hsep, hhalo⟩
    have hSne : S.Nonempty := ⟨u₀, hu₀⟩; let P_S : Fin n → Plane2 := fun w => liftPlane2 (X w - X u₀)
    obtain ⟨i0, hi0S, hi0⟩ := exists_mem_eq_inf' hSne (fun w => P_S w 0)
    obtain ⟨i1, hi1S, hi1⟩ := exists_mem_eq_sup' hSne (fun w => P_S w 0)
    obtain ⟨j0, hj0S, hj0⟩ := exists_mem_eq_inf' hSne (fun w => P_S w 1)
    obtain ⟨j1, hj1S, hj1⟩ := exists_mem_eq_sup' hSne (fun w => P_S w 1)
    let E : Finset (Fin n) := {u₀, v₀, i0, i1, j0, j1}; have hES : E ⊆ S := fun x hx => by
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hu₀E : u₀ ∈ E := mem_insert_self _ _
    have hE2 : 2 ≤ E.card := one_lt_card.mpr ⟨u₀, hu₀E, v₀, mem_insert_of_mem (mem_insert_self _ _), fun heq => by
      rw [heq, dist_self] at hdiam; linarith⟩
    have hE6 : E.card ≤ 6 := (card_insert_le _ _).trans <| succ_le_succ <| (card_insert_le _ _).trans <| succ_le_succ <|
      (card_insert_le _ _).trans <| succ_le_succ <| (card_insert_le _ _).trans <| succ_le_succ <|
      (card_insert_le _ _).trans (by rw [Finset.card_singleton])
    have hK's : K' ⊆ Finset.univ \ E := fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      Finset.disjoint_left.mp hSK' (hES h) hw⟩
    refine mem_iUnion₂.mpr ⟨E.card, Finset.mem_Icc.mpr ⟨hE2, hE6⟩, mem_iUnion₂.mpr ⟨K'.card, mem_range.mpr hK',
      mem_iUnion₂.mpr ⟨E, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_iUnion₂.mpr ⟨K', mem_powersetCard.mpr
      ⟨hK's, rfl⟩, mem_iUnion₂.mpr ⟨u₀, hu₀E, fun w hw => hclose w (hES hw), fun w hw => by
            obtain ⟨u, huS, hwu⟩ := hhalo w hw
            exact (dist_triangle _ (X u) _).trans (by linarith [mul_le_mul_of_nonneg_left hr_lh (by linarith : 0 ≤ R),
                                                      hclose u huS]),
          ⟨u₀, hu₀E, v₀, mem_insert_of_mem (mem_insert_self _ _), hdiam⟩, hu₀E, fun z hz ⟨hU, hnBox⟩ => ?_⟩⟩⟩⟩⟩
    by_cases hzS : z ∈ S
    · have ⟨hi0E, hi1E, hj0E, hj1E⟩ : i0 ∈ E ∧ i1 ∈ E ∧ j0 ∈ E ∧ j1 ∈ E := by
        simp only [E, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
      exact hnBox ⟨⟨(inf'_le (fun w => P_S w 0) hi0E).trans (hi0.symm ▸ inf'_le (fun w => P_S w 0) hzS),
          (le_sup' (fun w => P_S w 0) hzS).trans (hi1.symm ▸ le_sup' (fun w => P_S w 0) hi1E)⟩,
        ⟨(inf'_le (fun w => P_S w 1) hj0E).trans (hj0.symm ▸ inf'_le (fun w => P_S w 1) hzS),
          (le_sup' (fun w => P_S w 1) hzS).trans (hj1.symm ▸ le_sup' (fun w => P_S w 1) hj1E)⟩⟩
    · simp only [mem_iUnion, mem_closedBall, exists_prop] at hU; obtain ⟨w, hwE, hw⟩ := hU
      exact (hsep w (hES hwE) z (fun h => (Finset.mem_union.mp h).elim hzS (fun h' => hz (mem_union_right _
        h')))).not_ge (by rw [dist_comm]; exact hw)
  have hnn : ∀ m ∈ Finset.Icc 2 6, ∀ j ∈ Finset.range k, 0 ≤ 6 * (n : ℝ) ^ (m + j) * q3 ^ (m + j - 1) * (1 - c3) ^
      (n - (m + j)) := fun _ _ _ _ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq30 _))
    (pow_nonneg (sub_nonneg.mpr hcol) _)
  refine toReal_le_of_le_ofReal (sum_nonneg fun m hm => sum_nonneg fun j hj => hnn m hm j hj) ?_
  calc (rggMeasure n) _ ≤ ∑ m ∈ Finset.Icc 2 6, ∑ j ∈ Finset.range k, ∑ E ∈ (Finset.univ : Finset (Fin
        n)).powersetCard m, ∑ K' ∈ (Finset.univ \ E).powersetCard j, ∑ u₀ ∈ E, (rggMeasure n) (ev E K' u₀) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ =>
          (measure_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ => (measure_biUnion_finset_le _ _).trans (sum_le_sum
          fun _ _ => (measure_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)))))
    _ ≤ ∑ m ∈ Finset.Icc 2 6, ∑ j ∈ Finset.range k, ofReal (6 * (n : ℝ) ^ (m + j) * q3 ^ (m + j - 1) * (1 - c3) ^ (n -
          (m + j))) := sum_le_sum fun m hm => sum_le_sum fun j hj => by
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm6 : (m : ℝ) ≤ 6 := by exact_mod_cast (Finset.mem_Icc.mp hm).2
          have hnn' := mul_nonneg (pow_nonneg hq30 (m + j - 1)) (pow_nonneg (sub_nonneg.mpr hcol) (n - (m + j)))
          have hstepE : ∀ E ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∑ K' ∈ (Finset.univ \ E).powersetCard j,
            ∑ u₀ ∈ E, (rggMeasure n) (ev E K' u₀) ≤ ofReal (6 * (n : ℝ) ^ j * (q3 ^ (m + j - 1) * (1 - c3) ^ (n - (m +
            j)))) := fun E hE => by
            have hEm := (mem_powersetCard.mp hE).2
            refine (sum_le_sum fun K' hK' => (sum_le_sum fun u₀ hu₀ => (rgg_cutHalo_case3_ev_le hm1 hR0 hr0 hr_lh hr_sm
              E K' (Finset.disjoint_left.mpr fun _ hx hxk => (Finset.mem_sdiff.mp ((mem_powersetCard.mp hK').1 hxk)).2
              hx) hEm (mem_powersetCard.mp hK').2 u₀ hu₀).trans' (measure_mono fun _ hX => ⟨hX.1, hX.2.1, hX.2.2.1,
              hX.2.2.2.2⟩)).trans_eq (by rw [sum_const_ofReal_eq, hEm])).trans ?_
            rw [sum_const_ofReal_eq, card_powersetCard]; refine ofReal_le_ofReal ?_
            rw [← mul_assoc, mul_comm ((Finset.univ \ E).card.choose j : ℝ) (m : ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul hm6 (card_sdiff_choose_le E j) (cast_nonneg _)
              (by norm_num)) hnn'
          refine (sum_le_sum hstepE).trans ?_; rw [sum_const_ofReal_eq, card_powersetCard, card_univ, Fintype.card_fin]
          exact ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
            (by exact_mod_cast choose_le_pow n m : (n.choose m : ℝ) ≤ (n : ℝ) ^ m)
            (mul_nonneg (by positivity) hnn')).trans_eq (by rw [pow_add]; ring))
    _ = _ := by
      rw [ofReal_sum_of_nonneg fun m hm => sum_nonneg fun j hj => hnn m hm j hj]
      exact sum_congr rfl fun m hm => (ofReal_sum_of_nonneg fun j hj => hnn m hm j hj).symm
private lemma gridCenter1_unlift_dist_le {K : ℕ} (hK : 0 < K) (c : Fin K) (z₁ z₂ : ℤ) : ‖gridCenter1 hK (unliftGrid1 hK
    c z₁) - gridCenter1 hK (unliftGrid1 hK c z₂)‖ ≤ ((z₁ - z₂).natAbs : ℝ) / (K : ℝ) := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK
  have hmod : ∀ z : ℤ, ((unliftGrid1 hK c z).1 : ℤ) % K = ((c.1 : ℤ) + z) % K := fun z => by
    dsimp [unliftGrid1]; rw [toNat_of_nonneg (emod_nonneg _ (natCast_ne_zero.mpr hK.ne')), emod_emod]
  have hdvd : (K : ℤ) ∣ (((unliftGrid1 hK c z₁).1 : ℤ) - ((unliftGrid1 hK c z₂).1 : ℤ) - (z₁ - z₂)) := by
    have h1 : (K : ℤ) ∣ (((unliftGrid1 hK c z₁).1 : ℤ) - ((c.1 : ℤ) + z₁)) := dvd_iff_emod_eq_zero.mpr
      (by rw [sub_emod, hmod z₁, sub_self, zero_emod])
    have h2 : (K : ℤ) ∣ (((unliftGrid1 hK c z₂).1 : ℤ) - ((c.1 : ℤ) + z₂)) := dvd_iff_emod_eq_zero.mpr
      (by rw [sub_emod, hmod z₂, sub_self, zero_emod])
    have hs := dvd_sub h1 h2
    rwa [show ((unliftGrid1 hK c z₁).1 : ℤ) - ((c.1 : ℤ) + z₁) - (((unliftGrid1 hK c z₂).1 : ℤ) - ((c.1 : ℤ) + z₂)) =
      ((unliftGrid1 hK c z₁).1 : ℤ) - ((unliftGrid1 hK c z₂).1 : ℤ) - (z₁ - z₂) by ring] at hs
  obtain ⟨m, hm⟩ := hdvd
  have hcoe : gridCenter1 hK (unliftGrid1 hK c z₁) - gridCenter1 hK (unliftGrid1 hK c z₂) = (((z₁ - z₂ : ℤ) : ℝ) /
    (K : ℝ) : AddCircle (1 : ℝ)) := by
    have hmR : ((unliftGrid1 hK c z₁).1 : ℝ) - ((unliftGrid1 hK c z₂).1 : ℝ) - ((z₁ - z₂ : ℤ) : ℝ) = ↑K *
      (m : ℝ) := by exact_mod_cast hm
    dsimp [gridCenter1]
    rw [← AddCircle.coe_sub, show (((unliftGrid1 hK c z₁).1 : ℝ) + 1 / 2) / K - (((unliftGrid1 hK c z₂).1 : ℝ) + 1 / 2)
      / K = ((z₁ - z₂ : ℤ) : ℝ) / K + (m : ℝ) by field_simp; linarith,
      AddCircle.coe_add, coe_int_addCircle, add_zero]
  rw [hcoe, norm_eq]; simp only [inv_one, one_mul, mul_one]; refine (round_le _ 0).trans_eq ?_
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hK0, ← Int.cast_abs, abs_eq_natAbs, Int.cast_natCast]
private lemma liftGrid1_jump_le {K s : ℕ} (hK : 0 < K) (hs : 4 * s + 200 < K) {r_hi : ℝ} (hr_hi : r_hi < 1 / 1000) (c x
    y : Fin K) (hx : (liftGrid1 K c x).natAbs ≤ s) (hnorm : ‖gridCenter1 hK y - gridCenter1 hK x‖ ≤ 1 / (K : ℝ) +
    r_hi) : ((liftGrid1 K c y - liftGrid1 K c x).natAbs : ℝ) ≤ 1 + ↑K * r_hi := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK; let Δ := liftGrid1 K x y
  have hy_eq : y = unliftGrid1 hK c (liftGrid1 K c x + Δ) := by
    have hm1 : ∀ u v : Fin K, ((u.1 : ℤ) + liftGrid1 K u v) % K = (v.1 : ℤ) := fun u v => by
      dsimp [liftGrid1]; have hadd : ((u.1 : ℤ) + ((v.1 : ℤ) - u.1) % K) % K = (v.1 : ℤ) := by
        rw [add_emod, emod_emod, ← add_emod, add_sub_cancel, emod_eq_of_lt (Int.natCast_nonneg _) (ofNat_lt.mpr v.2)]
      split_ifs; · exact hadd
      · rw [← add_sub_assoc, sub_emod_right]; exact hadd
    apply Fin.ext; dsimp [unliftGrid1, Δ]
    have hcomb : ((c.1 : ℤ) + (liftGrid1 K c x + liftGrid1 K x y)) % K = (y.1 : ℤ) := by
      rw [← add_assoc, add_emod, hm1 c x, ← emod_eq_of_lt (Int.natCast_nonneg _) (ofNat_lt.mpr x.2),
        ← add_emod, hm1 x y]
    have hy2 := y.2; clear *- hcomb hy2 hK; omega
  have hΔ_le : (Δ.natAbs : ℝ) ≤ 1 + ↑K * r_hi := by
    have h2 := (div_le_iff₀ hK0).mp ((gridCenter1_sub_norm_eq_liftGrid1 hK x y).le.trans hnorm)
    have h3 : (1 / (K : ℝ) + r_hi) * ↑K = 1 + ↑K * r_hi := (by field_simp); linarith
  have hΔ_lt : 2 * (liftGrid1 K c x + Δ).natAbs + 1 < K := by
    have h4 : (200 : ℝ) < (K : ℝ) := by exact_mod_cast (by clear *- hs; omega : 200 < K)
    have hKr : ↑K * r_hi ≤ ↑K / 1000 := (mul_le_mul_of_nonneg_left hr_hi.le hK0.le).trans_eq (mul_one_div _ _)
    have hΔK : 4 * Δ.natAbs < K := by exact_mod_cast (by linarith [hΔ_le] : (4 * (Δ.natAbs : ℝ)) < K)
    clear *- hx hs hΔK; omega
  rw [show liftGrid1 K c y = liftGrid1 K c x + Δ by rw [hy_eq]; exact liftGrid1_unliftGrid1 c hΔ_lt,
    add_sub_cancel_left]
  exact hΔ_le
private noncomputable def cutM4500 (k : ℕ) : ℝ := ((2 * ↑(4520 + k) + 1) ^ 2) ^ 4500
private lemma cutM4500_nonneg (k : ℕ) : 0 ≤ cutM4500 k := by unfold cutM4500; positivity
private noncomputable def cutCM (k : ℕ) : ℝ := 1 / (16 * ↑(2 * (4520 + k) + 1) ^ 2)
private noncomputable def cutB0 (k : ℕ) : ℕ := 16 * (2 * (4520 + k) + 1) ^ 2 * k + 4 * (4520 + k)
private noncomputable def cutEpsR (k : ℕ) : ℝ :=
  1 / (16 * ((2 * ↑(520 + k) + 5) ^ 2 + ↑(cutB0 k + 4000) ^ 2 + (↑k + 10)))
private abbrev cutHaloPred {n : ℕ} (k : ℕ) (r_lo r_hi : ℝ) (X : Cfg n) : Prop := ∃ K' S : Finset (Fin n), K'.card < k ∧
    Disjoint S K' ∧ 2 ≤ S.card ∧ S.card ≤ (n - K'.card) / 2 ∧ ((threshGraph X r_hi).induce (S : Set (Fin
    n))).Connected ∧ (∀ u ∈ S, ∀ v ∉ S ∪ K', r_lo < dist (X u) (X v)) ∧ (∀ w ∈ K', ∃ u ∈ S, dist (X w) (X u) ≤ r_hi)
private abbrev cutCase4Pred {n : ℕ} (k : ℕ) (r_lo r_hi : ℝ) (X : Cfg n) : Prop := ∃ K' S : Finset (Fin n), K'.card < k ∧
    Disjoint S K' ∧ 2 ≤ S.card ∧ S.card ≤ (n - K'.card) / 2 ∧ ((threshGraph X r_hi).induce (S : Set (Fin
    n))).Connected ∧ (∃ u₀ ∈ S, ∃ w ∈ S, ↑(520 + k) * r_lo < dist (X u₀) (X w)) ∧ (∀ u ∈ S, ∀ v ∉ S ∪ K',
    r_lo < dist (X u) (X v))
private noncomputable def gridCk {n K : ℕ} (hK : 0 < K) (S : Finset (Fin n)) (X : Cfg n) (r_lo : ℝ) : Finset (Cell K) :=
    Finset.univ.filter fun q => ∃ w ∈ S, ∀ i : Fin 2, ‖gridCenter hK q i - X w i‖ ≤ 11 / 20 * r_lo
private lemma gridCenter_unlift_sub_le {K : ℕ} (hK : 0 < K) (e₀ p : Cell K) (z' : ℤ × ℤ) {step : ℕ} (h1 : (z'.1 -
    liftGrid1 K e₀.1 p.1).natAbs ≤ step) (h2 : (z'.2 - liftGrid1 K e₀.2 p.2).natAbs ≤ step) (i : Fin 2) : ‖gridCenter
    hK (unliftGrid hK e₀ z') i - gridCenter hK p i‖ ≤ (step : ℝ) / (K : ℝ) := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK; fin_cases i
  · change ‖gridCenter1 hK (unliftGrid1 hK e₀.1 z'.1) - gridCenter1 hK p.1‖ ≤ _
    rw [(unliftGrid1_liftGrid1 hK e₀.1 p.1).symm]
    exact (gridCenter1_unlift_dist_le hK e₀.1 z'.1 _).trans (div_le_div_of_nonneg_right (cast_le.mpr h1) hK0.le)
  · change ‖gridCenter1 hK (unliftGrid1 hK e₀.2 z'.2) - gridCenter1 hK p.2‖ ≤ _
    rw [(unliftGrid1_liftGrid1 hK e₀.2 p.2).symm]
    exact (gridCenter1_unlift_dist_le hK e₀.2 z'.2 _).trans (div_le_div_of_nonneg_right (cast_le.mpr h2) hK0.le)
private lemma nat_max_sub_le (a₁ a₂ b₁ b₂ : ℤ) : max a₁.natAbs a₂.natAbs - max b₁.natAbs b₂.natAbs ≤ max (a₁ -
    b₁).natAbs (a₂ - b₂).natAbs :=
  have h : ∀ x y : ℤ, x.natAbs ≤ (x - y).natAbs + y.natAbs := fun x y =>
    (congrArg Int.natAbs (sub_add_cancel x y).symm).le.trans (natAbs_add_le _ _)
  Nat.sub_le_iff_le_add.mpr (max_le ((h a₁ b₁).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h a₂ b₂).trans (add_le_add (le_max_right _ _) (le_max_right _ _))))
private lemma z_ext (x y : ℤ) {s : ℕ} (h : max x.natAbs y.natAbs ≤ s) : ∃ z' : ℤ × ℤ, max z'.1.natAbs z'.2.natAbs = s ∧
    (z'.1 - x).natAbs ≤ s - max x.natAbs y.natAbs ∧ (z'.2 - y).natAbs ≤ s - max x.natAbs y.natAbs := by
  let L := max x.natAbs y.natAbs; let ext1 (a : ℤ) := if 0 ≤ a then a + (s - L : ℕ) else a - (s - L : ℕ)
  have h1 (a : ℤ) : (ext1 a).natAbs = a.natAbs + (s - L) ∧ (ext1 a - a).natAbs ≤ s - L := by
    dsimp [ext1]; split_ifs <;> omega
  by_cases hx : x.natAbs = L
  · exact ⟨(ext1 x, y), by rw [(h1 x).1, hx, Nat.add_sub_cancel' h]; exact max_eq_left (by omega), (h1 x).2, by omega⟩
  · have hy : y.natAbs = L := ((max_choice x.natAbs y.natAbs).resolve_left (Ne.symm hx)).symm
    exact ⟨(x, ext1 y), by rw [(h1 y).1, hy, Nat.add_sub_cancel' h]; exact max_eq_right (by omega), by omega, (h1 y).2⟩
private lemma z_clmp (x y : ℤ) {s : ℕ} (h : s < max x.natAbs y.natAbs) : ∃ z' : ℤ × ℤ, max z'.1.natAbs z'.2.natAbs = s ∧
    (z'.1 - x).natAbs ≤ max x.natAbs y.natAbs - s ∧ (z'.2 - y).natAbs ≤ max x.natAbs y.natAbs - s := by
  let cl (a : ℤ) := max (-(s : ℤ)) (min (s : ℤ) a)
  have h1 (a : ℤ) : (cl a).natAbs = min a.natAbs s ∧ (cl a - a).natAbs = a.natAbs - s := by dsimp [cl]; omega
  refine ⟨(cl x, cl y), ?_, (h1 x).2 ▸ Nat.sub_le_sub_right (le_max_left _ _) s, (h1 y).2 ▸
    Nat.sub_le_sub_right (le_max_right _ _) s⟩
  rw [(h1 x).1, (h1 y).1]; omega
private lemma gridCk_step_hit_ring {n K : ℕ} (hK : 0 < K) {S : Finset (Fin n)} {X : Cfg n} {r_lo
    r_hi : ℝ} (hr0 : 0 < r_lo) (hr_sm : r_lo < 1 / 4000) (hr_rat : r_hi ≤ (101 / 100 : ℝ) * r_lo) (hK_lo : 25 /
    r_lo ≤ K) (e₀ : Cell K) (s : ℕ) (hs : 4 * s + 200 < K) {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : dist (X a) (X
    b) ≤ r_hi) (ha_le : lInfLift K e₀ (cellOf hK (X a)) ≤ s) (hb_gt : s < lInfLift K e₀ (cellOf hK (X b))) : ∃ f ∈
    gridCk hK S X r_lo, lInfLift K e₀ f = s := by
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK; let p := cellOf hK (X a); let q := cellOf hK (X b)
  set ap := lInfLift K e₀ p; set aq := lInfLift K e₀ q
  have hcd : ∀ i : Fin 2, ‖gridCenter hK q i - gridCenter hK p i‖ ≤ 1 / ↑K + r_hi := fun i => by
    have h1 := mem_gridCell_dist_center_le hK (show X b ∈ gridCell hK q from rfl) i
    have h2 := mem_gridCell_dist_center_le hK (show X a ∈ gridCell hK p from rfl) i
    have h3 : ‖X b i - X a i‖ ≤ r_hi := (show ‖X b i - X a i‖ ≤ dist (X b) (X a)
      by simpa only [dist_eq_norm,
         PiLp.sub_apply] using norm_apply_le (X b - X a) i).trans (by rw [dist_comm]; exact hab)
    calc ‖gridCenter hK q i - gridCenter hK p i‖ ≤ ‖gridCenter hK q i - X b i‖ + (‖X b i - X a i‖ + ‖X a i - gridCenter
          hK p i‖) := (norm_sub_le_norm_sub_add_norm_sub _ (X b i) _).trans (add_le_add le_rfl
          (norm_sub_le_norm_sub_add_norm_sub _ (X a i) _))
      _ = ‖X b i - gridCenter hK q i‖ + ‖X b i - X a i‖ + ‖X a i - gridCenter hK p i‖ := by
            rw [norm_sub_rev (gridCenter hK q i)]; ring
      _ ≤ 1 / (2 * ↑K) + r_hi + 1 / (2 * ↑K) := add_le_add (add_le_add h1 h3) h2
      _ = 1 / (K : ℝ) + r_hi := by ring
  have hrhi_sm : r_hi < 1 / 1000 := by linarith
  have hJ0 := liftGrid1_jump_le hK hs hrhi_sm e₀.1 p.1 q.1 (le_trans (le_max_left _ _) ha_le) (hcd 0)
  have hJ1 := liftGrid1_jump_le hK hs hrhi_sm e₀.2 p.2 q.2 (le_trans (le_max_right _ _) ha_le) (hcd 1)
  have hdiff : ↑(aq - ap) ≤ 1 + ↑K * r_hi := (cast_le.mpr (nat_max_sub_le _ _ _ _)).trans
    (by rw [Nat.cast_max]; exact max_le hJ0 hJ1)
  have hrad : ∀ step : ℕ, (step : ℝ) ≤ (1 + ↑K * r_hi) / 2 → (step : ℝ) / (K : ℝ) + 1 / (2 * ↑K) ≤ (11 / 20 :
    ℝ) * r_lo := fun step hst => by
      have h1K : 1 / ↑K ≤ r_lo / 25 := (div_le_div_iff₀ hK0 (by norm_num)).mpr
        (by linarith [(div_le_iff₀ hr0).mp hK_lo])
      have h1 : ↑step / ↑K ≤ (1 + ↑K * r_hi) / (2 * ↑K) :=
        (div_le_div_of_nonneg_right hst hK0.le).trans_eq (div_div _ 2 _)
      have h2 : (1 + ↑K * r_hi) / (2 * ↑K) + 1 / (2 * ↑K) = 1 / (K : ℝ) + r_hi / 2 := (by field_simp; ring); linarith
  have hfin : ∀ {v : Fin n} (_ : v ∈ S) (z' : ℤ × ℤ) (step : ℕ), max z'.1.natAbs z'.2.natAbs = s → (z'.1 - liftGrid1 K
      e₀.1 (cellOf hK (X v)).1).natAbs ≤ step → (z'.2 - liftGrid1 K e₀.2 (cellOf hK (X v)).2).natAbs ≤ step → (step : ℝ)
      ≤ (1 + ↑K * r_hi) / 2 → ∃ f ∈ gridCk hK S X r_lo, lInfLift K e₀ f = s := fun {v} hv z' step hmax h1 h2 hst => by
    refine ⟨unliftGrid hK e₀ z', mem_filter.mpr ⟨Finset.mem_univ _, v, hv, fun i => ?_⟩, ?_⟩
    · have hvp : ‖gridCenter hK (cellOf hK (X v)) i - X v i‖ ≤ 1 / (2 * ↑K) := by
        rw [norm_sub_rev]; exact mem_gridCell_dist_center_le hK (show X v ∈ gridCell hK (cellOf hK (X v)) from rfl) i
      exact (norm_sub_le_norm_sub_add_norm_sub _ (gridCenter hK (cellOf hK (X v)) i) _).trans ((add_le_add
        (gridCenter_unlift_sub_le hK e₀ (cellOf hK (X v)) z' h1 h2 i) hvp).trans (hrad _ hst))
    · have hzm1 : 2 * z'.1.natAbs + 1 < K := by have := hmax ▸ le_max_left z'.1.natAbs z'.2.natAbs; omega
      have hzm2 : 2 * z'.2.natAbs + 1 < K := by have := hmax ▸ le_max_right z'.1.natAbs z'.2.natAbs; omega
      dsimp [lInfLift, unliftGrid]; rw [liftGrid1_unliftGrid1 e₀.1 hzm1, liftGrid1_unliftGrid1 e₀.2 hzm2]; exact hmax
  by_cases hbr : s - ap ≤ aq - s
  · have hst : ↑(s - ap) ≤ (1 + ↑K * r_hi) / 2 := (le_div_iff₀' zero_lt_two).mpr
      ((by exact_mod_cast (by omega : 2 * (s - ap) ≤ aq - ap) : (2 : ℝ) * ↑(s - ap) ≤ ↑(aq - ap)).trans hdiff)
    obtain ⟨z', hm, h1, h2⟩ := z_ext (liftGrid1 K e₀.1 p.1) (liftGrid1 K e₀.2 p.2) ha_le; exact hfin ha z' _ hm h1 h2
      hst
  · have hst : ↑(aq - s) ≤ (1 + ↑K * r_hi) / 2 := (le_div_iff₀' zero_lt_two).mpr
      ((by exact_mod_cast (by omega : 2 * (aq - s) ≤ aq - ap) : (2 : ℝ) * ↑(aq - s) ≤ ↑(aq - ap)).trans hdiff)
    obtain ⟨z', hm, h1, h2⟩ := z_clmp (liftGrid1 K e₀.1 q.1) (liftGrid1 K e₀.2 q.2) hb_gt; exact hfin hb z' _ hm h1 h2
      hst
private lemma case4_diam_gt_of_le {k K M : ℕ} {r_lo : ℝ} (hM : M = 4520 + k) (hK0 : (0 : ℝ) < K) (hr0 : 0 < r_lo)
    (h1K : 1 / ↑K ≤ r_lo / 25) : 2 * (1 / (K : ℝ) + √2 * (M : ℝ) / ↑K) ≤ ↑(520 + k) * r_lo := by
  have hbd : 2 * (1 / ↑K + √2 * ↑M / ↑K) ≤ 2 * (1 + 1.42 * ↑M) * (r_lo / 25) :=
    (by linarith [(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      (by rw [sq_sqrt zero_le_two]; norm_num) : √2 < 1.42).le
    (cast_nonneg M)) hK0.le).trans_eq (mul_one_div _ _).symm] : 2 * (1 / ↑K + √2 * ↑M / ↑K) ≤ 2 * (1 + 1.42 * ↑M) * (1 /
      ↑K)).trans
    (mul_le_mul_of_nonneg_left h1K (by positivity))
  rw [show (M : ℝ) = 4520 + ↑k by rw [hM]; push_cast; ring] at hbd ⊢
  rw [show ↑(520 + k) = (520 : ℝ) + ↑k by push_cast; ring]
  exact hbd.trans ((mul_le_mul_of_nonneg_right (by linarith [(cast_nonneg k : (0 : ℝ) ≤ k)] :
    2 * (1 + (1.42 : ℝ) * (4520 + ↑k)) / 25 ≤ 520 + ↑k) hr0.le).trans_eq' (by ring))
private lemma rgg_cutHalo_case4_subset {n k K M : ℕ} (hK : 0 < K) (hM : M = 4520 + k) {r_lo r_hi : ℝ} (hr0 : 0 < r_lo)
    (hr_sm : r_lo < 1 / 4000) (hr_rat : r_hi ≤ (101 / 100 : ℝ) * r_lo) (hK_lo : 25 / r_lo ≤ ↑K) (hK_hi : ↑K ≤ 26 / r_lo)
    (hK_big : 16 * (2 * M + 1) ^ 2 * k + 4 * M + 400 < K) : {X : Cfg n | cutCase4Pred k r_lo r_hi X} ⊆ (⋃ F' : Finset
    (Cell K), ⋃ S' : Finset (Fin n), {X | (7 / 8 : ℝ) * ↑K ^ 2 < ↑F'.card ∧ S'.card ≤ n / 2 + k ∧ ∀ v ∉ S', X v ∉ ⋃ q ∈
    F', gridCell hK q}) ∪ (⋃ E ∈ Finset.univ.filter (fun E : Finset (Cell K) => (K : ℝ) ^ 2 / (16 * ↑(2 * M + 1) ^
    2) ≤ ↑E.card), {X : Cfg n | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q}) ∪ (⋃ e₀ : Cell K, ⋃ E ∈ (Finset.univ.filter
    fun q => lInfLift K e₀ q ≤ M).powersetCard 4500, {X : Cfg n | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q}) := by
  classical
  have hK0 : (0 : ℝ) < K := cast_pos.mpr hK; have h1K : 1 / ↑K ≤ r_lo / 25 := (div_le_div_iff₀ hK0 (by norm_num)).mpr
    (by linarith only [(div_le_iff₀ hr0).mp hK_lo])
  have h12K : 1 / (2 * ↑K) = (1 / 2 : ℝ) * (1 / ↑K) := by ring
  let BM : (Cell K) → Finset (Cell K) := fun e₀ => Finset.univ.filter fun q => lInfLift K e₀ q ≤ M
  rintro X ⟨K', S, hK', hSK', _, hSn, hconn, ⟨u₀, hu₀, w, hw, hfar⟩, hsep⟩
  let F := gridCk hK S X r_lo; let C (z : Fin n) := cellOf hK (X z); let gK := gridCenter hK
  have hcell : ∀ {z : Fin n}, z ∈ S → C z ∈ F := fun {z} hz => mem_filter.mpr ⟨Finset.mem_univ _, z, hz, fun i => by
    rw [norm_sub_rev]; exact (mem_gridCell_dist_center_le hK (show X z ∈ gridCell hK (C z) from rfl) i).trans
      (by linarith only [h1K, h12K, hr0])⟩
  have hu₀F : C u₀ ∈ F := hcell hu₀
  have hdist_lt : ∀ {v z : Fin n}, (∀ i : Fin 2, ‖X v i - X z i‖ ≤ 13 / 20 * r_lo) → dist (X z) (X v) ≤ r_lo :=
    fun {v z} hc => by
    have hsq : dist (X v) (X z) ^ 2 < r_lo ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
      have h0 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hc 0)
      have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hc 1); linarith only [h0, h1, sq_pos_of_pos hr0]
    exact (le_of_sq_le_sq hsq.le hr0.le).trans' (by rw [dist_comm])
  have hbnd_K : ∀ {q f : Cell K}, q ∉ F → f ∈ F → rookAdj hK q f → ∀ v : Fin n, X v ∈ gridCell hK q → v ∈ K' :=
    fun {q f} hq hf hadj v hvq => by
      by_contra hvK'; by_cases hvS : v ∈ S; · exact hq (hvq ▸ hcell hvS)
      obtain ⟨z, hzS, hz⟩ := (mem_filter.mp hf).2
      exact (hsep z hzS v (fun h => (Finset.mem_union.mp h).elim hvS hvK')).not_ge <| hdist_lt fun i => calc
        ‖X v i - X z i‖ = ‖(X v i - gK q i) + (gK q i - gK f i) + (gK f i - X z i)‖ := by congr 1; abel
        _ ≤ ‖X v i - gK q i‖ + ‖gK q i - gK f i‖ + ‖gK f i - X z i‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le
              _ _) le_rfl)
        _ ≤ 1 / (2 * ↑K) + 1 / (K : ℝ) + 11 / 20 * r_lo := add_le_add (add_le_add
              (mem_gridCell_dist_center_le hK hvq i) (gridCenter_rookAdj_dist_le hK hadj i)) (hz i)
        _ ≤ 13 / 20 * r_lo := by linarith only [h1K, h12K, hr0]
  by_cases h78 : (7 / 8 : ℝ) * ↑K ^ 2 < ↑F.card
  · refine Or.inl (Or.inl ?_); simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨F, S ∪ K', h78, (card_union_le S K').trans (by omega), fun v hv hmem => ?_⟩
    obtain ⟨q, hqF, hvq⟩ := hmem; obtain ⟨z, hzS, hz⟩ := (mem_filter.mp hqF).2
    exact (hsep z hzS v hv).not_ge <| hdist_lt fun i => by
      have h := (norm_add_le (X v i - gK q i) (gK q i - X z i)).trans (add_le_add (mem_gridCell_dist_center_le hK hvq
        i) (hz i))
      rw [sub_add_sub_cancel] at h; linarith only [h, h1K, h12K, hr0]
  push Not at h78; let compFc (q : Cell K) := Fᶜ.filter fun z => GridReach (rookAdj hK) Fᶜ q z
  let Ebnd := Fᶜ.filter fun q => ∃ f ∈ F, rookAdj hK q f; let Kcells := K'.image fun z => C z
  have hKc : Kcells.card < k := lt_of_le_of_lt card_image_le hK'
  have hcross_at : ∀ q ∈ Fᶜ, ∃ e ∈ compFc q, ∃ f ∈ F, rookAdj hK e f := fun q hq => by
    obtain ⟨e, _, f, _, hef, hem, hfn⟩ := GridReach.crosses (· ∈ compFc q) (mem_filter.mpr ⟨hq, .refl hq⟩) (fun h =>
      mem_compl.mp (mem_filter.mp h).1 hu₀F) (gridAll_rookReach hK q (C u₀))
    have hfF : f ∈ F := by_contra fun h => hfn (mem_filter.mpr ⟨mem_compl.mpr h, (mem_filter.mp hem).2.trans
      (.step (mem_filter.mp hem).1 (mem_compl.mpr h) hef (.refl (mem_compl.mpr h)))⟩)
    exact ⟨e, hem, f, hfF, hef⟩
  by_cases hbig : ∃ q₁ ∈ Fᶜ, (2 * M + 1) ^ 2 < (compFc q₁).card
  · refine Or.inr ?_; obtain ⟨q₁, hq₁, hcard₁⟩ := hbig; obtain ⟨e₀, he₀_m, f₁, hf₁F, he₀f₁⟩ := hcross_at q₁ hq₁
    have hcomp_eq : compFc e₀ = compFc q₁ := by
      ext z; simp only [compFc, mem_filter]
      exact and_congr_right fun _ => ⟨fun hz => (mem_filter.mp he₀_m).2.trans hz, fun hz => ((mem_filter.mp
        he₀_m).2.symm (rookAdj_symm hK)).trans hz⟩
    obtain ⟨q_out, hq_out_c, hq_out_n⟩ := exists_mem_notMem_of_card_lt_card ((card_lInfLift_ball_le hK e₀
      M).trans_lt (hcomp_eq ▸ hcard₁))
    have hq_far : M < lInfLift K e₀ q_out := by_contra fun h => hq_out_n (mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp
      h⟩)
    have hfar_w : M < lInfLift K e₀ (C u₀) ∨ M < lInfLift K e₀ (C w) := by
      by_contra hboth; push Not at hboth
      have hde0 : ∀ z : Fin n, lInfLift K e₀ (C z) ≤ M → dist (X z) (gK e₀) ≤ 1 / ↑K + √2 * ↑M / ↑K := fun z hz => by
          have ha : dist (X z) (gK (C z)) ≤ 1 / ↑K := by
            rw [dist_eq_norm, norm_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
            have h0 := pow_le_pow_left₀ (norm_nonneg _) (mem_gridCell_dist_center_le hK (show X z ∈ gridCell hK (C z)
              from rfl) 0) 2
            have h1' := pow_le_pow_left₀ (norm_nonneg _) (mem_gridCell_dist_center_le hK (show X z ∈ gridCell hK (C z)
              from rfl) 1) 2
            have hsum : (1 / (2 * (K : ℝ))) ^ 2 + (1 / (2 * (K : ℝ))) ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by
              rw [h12K]; linarith only [sq_nonneg (1 / (K : ℝ))]
            exact (sqrt_le_sqrt (by linarith only [h0, h1', hsum])).trans_eq (sqrt_sq (by positivity))
          have hle_c : (lInfLift K e₀ (C z) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hz
          exact (dist_triangle _ _ _).trans ((add_le_add ha (dist_gridCenter_le_lInfLift hK e₀ _)).trans (by gcongr))
      linarith only [hfar, (dist_triangle_right (X u₀) (X w) (gK e₀)).trans (add_le_add (hde0 u₀ hboth.1) (hde0 w
        hboth.2)), case4_diam_gt_of_le hM hK0 hr0 h1K]
    obtain ⟨w₂, hw₂S, hw₂_far⟩ : ∃ w₂ ∈ S, M < lInfLift K e₀ (C w₂) := hfar_w.elim (fun h => ⟨u₀, hu₀, h⟩) (fun h => ⟨w,
      hw, h⟩)
    obtain ⟨w₁, hw₁S, hw₁_cl⟩ := (mem_filter.mp hf₁F).2
    have hl0 : lInfLift K e₀ e₀ = 0 := by
      dsimp [lInfLift, liftGrid1]; simp only [sub_self, zero_emod, max_self]; split_ifs <;> omega
    have hw₁_near : lInfLift K e₀ (C w₁) ≤ 20 := by
      have hnorm : ∀ i : Fin 2, ‖gK (C w₁) i - gK e₀ i‖ ≤ 62 / 100 * r_lo := fun i => by
        have htri : ‖gK (C w₁) i - gK e₀ i‖ ≤ ‖gK (C w₁) i - X w₁ i‖ + ‖X w₁ i - gK f₁ i‖ + ‖gK f₁ i - gK e₀ i‖ := by
          rw [show gK (C w₁) i - gK e₀ i = (gK (C w₁) i - X w₁ i) + (X w₁ i - gK f₁ i) + (gK f₁ i - gK e₀ i) by abel]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have h1 := mem_gridCell_dist_center_le hK (show X w₁ ∈ gridCell hK (C w₁) from rfl) i
        have h2 := hw₁_cl i; rw [norm_sub_rev] at h1 h2
        linarith only [htri, h1, h2, gridCenter_rookAdj_dist_le hK (rookAdj_symm hK he₀f₁) i, h1K, h12K, hr0]
      have h1D : ∀ (c a : Fin K), ‖gridCenter1 hK a - gridCenter1 hK c‖ ≤ 62 / 100 * r_lo → (liftGrid1 K c
        a).natAbs ≤ 20 := fun c a hna => by
        exact_mod_cast ((div_le_iff₀ hK0).mp ((gridCenter1_sub_norm_eq_liftGrid1 hK c a).le.trans hna)).trans
          (by linarith only [(by rw [mul_comm]; exact (le_div_iff₀ hr0).mp hK_hi : r_lo * ↑K ≤ 26)] :
            62 / 100 * r_lo * ↑K ≤ 20)
      dsimp [lInfLift]; exact max_le (h1D e₀.1 _ (hnorm 0)) (h1D e₀.2 _ (hnorm 1))
    have hex_ring : ∀ s ∈ Finset.Icc 20 (4519 + k), ∃ e_s, lInfLift K e₀ e_s = s ∧ e_s ∈ Fᶜ ∧ ∃ f ∈ F,
      rookAdj hK e_s f := fun s hs => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
      obtain ⟨walk⟩ := hconn.preconnected ⟨w₁, mem_coe.mpr hw₁S⟩ ⟨w₂, mem_coe.mpr hw₂S⟩
      obtain ⟨a, b, hadj, ha_le, hb_gt⟩ := walk_crosses_partition (u := ⟨w₁, mem_coe.mpr hw₁S⟩) (v := ⟨w₂, mem_coe.mpr
        hw₂S⟩) (fun z : (S : Set (Fin n)) => lInfLift K e₀ (C z.1) ≤ s)
        (by dsimp; clear *- hw₁_near hs1; omega) (by dsimp; clear *- hw₂_far hM hs2; omega) walk
      obtain ⟨f_s, hf_sF, hf_sL⟩ := gridCk_step_hit_ring hK hr0 hr_sm hr_rat hK_lo e₀ s
        (by clear *- hK_big hM hs2; omega) (mem_coe.mp a.2) (mem_coe.mp b.2) hadj.2 ha_le (not_le.mp hb_gt)
      obtain ⟨g1, _, g2, hg2, hg12, hg1_le, hg2_gt⟩ := GridReach.crosses (fun z => lInfLift K e₀ z < s)
        (by clear *- hl0 hs1; omega) (by clear *- hq_far hM hs2; omega) (mem_filter.mp hq_out_c).2
      have hg2_eq : lInfLift K e₀ g2 = s := by
        have hstep := lInfLift_step_le_gen hK e₀ (by clear *- hK_big hM hs2 hg1_le; omega) hg12;
        clear *- hstep hg1_le hg2_gt; omega
      have hring := lInfLift_ring_connected_gen e₀ (by clear *- hs1; omega) (by clear *- hK_big hM hs2; omega) g2
        (mem_filter.mpr ⟨Finset.mem_univ _, hg2_eq⟩) f_s (mem_filter.mpr ⟨Finset.mem_univ _, hf_sL⟩)
      obtain ⟨e_s, heR, f_s', _, hef, heFc, hfNotFc⟩ := GridReach.crosses (· ∈ Fᶜ) hg2 (fun h => mem_compl.mp h
        hf_sF) hring
      exact ⟨e_s, (mem_filter.mp heR).2, heFc, f_s', not_not.mp (mem_compl.not.mp hfNotFc), hef⟩
    choose ef hef using hex_ring
    let Eall := (Finset.Icc 20 (4519 + k)).attach.image fun s => ef s.1 s.2; have hEall : Eall.card = 4500 + k := by
      rw [card_image_of_injOn]
      · rw [card_attach, Nat.card_Icc]; omega
      · rintro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq; apply Subtype.ext; dsimp at heq ⊢
        have h1 := (hef s₁ hs₁).1; rw [heq] at h1; exact h1.symm.trans (hef s₂ hs₂).1
    obtain ⟨E, hE_sub, hE_card⟩ := exists_subset_card_eq (show 4500 ≤ (Eall \ Kcells).card by
      have := le_card_sdiff Kcells Eall; clear *- this hEall hKc; omega)
    have hE_BM : E ⊆ BM e₀ := fun q hq => by
      obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (hE_sub hq)).1
      exact mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hef s hs).1]; have := (Finset.mem_Icc.mp hs).2; omega⟩
    refine mem_iUnion.mpr ⟨e₀, mem_iUnion₂.mpr ⟨E, mem_powersetCard.mpr ⟨hE_BM, hE_card⟩, fun v hmem => ?_⟩⟩
    obtain ⟨q, hqE, hvq⟩ := mem_iUnion₂.mp hmem; have hqEall := Finset.mem_sdiff.mp (hE_sub hqE)
    obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hqEall.1; obtain ⟨_, hqFc, f, hfF, hadj⟩ := hef s hs
    exact hqEall.2 (Finset.mem_image.mpr ⟨v, hbnd_K (mem_compl.mp hqFc) hfF hadj v hvq, hvq⟩)
  push Not at hbig; refine Or.inl (Or.inr ?_); have hFc_ge : (1 / 8 : ℝ) * ↑K ^ 2 ≤ ↑Fᶜ.card := by
    have hsum : ↑F.card + ↑Fᶜ.card = (K : ℝ) ^ 2 := by
      have := card_add_card_compl F; simp only [card_prod, Fintype.card_fin, ← sq] at this; exact_mod_cast this
    linarith only [h78, hsum]
  have hcover : Fᶜ ⊆ Ebnd.biUnion compFc := fun q hq => by
    obtain ⟨e, hem, f, hfF, hef⟩ := hcross_at q hq
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨(mem_filter.mp hem).1, f, hfF, hef⟩, mem_filter.mpr ⟨hq, (mem_filter.mp
      hem).2.symm (rookAdj_symm hK)⟩⟩
  have hEbnd : Fᶜ.card ≤ Ebnd.card * (2 * M + 1) ^ 2 := (Finset.card_le_card hcover).trans ((card_biUnion_le).trans <|
    (sum_le_sum fun q hq => hbig q (mem_filter.mp hq).1).trans_eq (by rw [sum_const, smul_eq_mul]))
  let Eempty := Ebnd \ Kcells; have hEe : (K : ℝ) ^ 2 / (16 * ↑(2 * M + 1) ^ 2) ≤ ↑Eempty.card := by
    have h1 : ↑Fᶜ.card ≤ (Ebnd.card : ℝ) * ↑(2 * M + 1) ^ 2 := by exact_mod_cast hEbnd
    have h2 : (Ebnd.card : ℝ) - ↑k ≤ ↑Eempty.card := by
      have hsd : Ebnd.card - Kcells.card ≤ Eempty.card := le_card_sdiff Kcells Ebnd
      have hkc : (Kcells.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKc.le
      have hsR : (Ebnd.card : ℝ) ≤ ↑Eempty.card + ↑Kcells.card := by
        exact_mod_cast (by clear *- hsd; omega : Ebnd.card ≤ Eempty.card + Kcells.card)
      linarith only [hkc, hsR]
    have hk_sm : 16 * ↑(2 * M + 1) ^ 2 * (k : ℝ) ≤ (K : ℝ) ^ 2 := by
      exact_mod_cast (show 16 * (2 * M + 1) ^ 2 * k ≤ K ^ 2 by rw [sq K]; exact (Nat.le_of_lt (lt_of_le_of_lt
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hK_big)).trans (le_mul_self K))
    have hmul : (Ebnd.card : ℝ) * ↑(2 * M + 1) ^ 2 ≤ ↑Eempty.card * ↑(2 * M + 1) ^ 2 + (k : ℝ) * ↑(2 * M + 1) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [h2]) (sq_nonneg _)).trans_eq (add_mul _ _ _)
    rw [div_le_iff₀ (by positivity)]; linarith only [hFc_ge, h1, hmul, hk_sm]
  refine mem_iUnion₂.mpr ⟨Eempty, mem_filter.mpr ⟨Finset.mem_univ _, hEe⟩, fun v hmem => ?_⟩
  obtain ⟨q, hqE, hvq⟩ := mem_iUnion₂.mp hmem; have hqS := Finset.mem_sdiff.mp hqE
  obtain ⟨hqFc, f, hfF, hadj⟩ := mem_filter.mp hqS.1
  exact hqS.2 (Finset.mem_image.mpr ⟨v, hbnd_K (mem_compl.mp hqFc) hfF hadj v hvq, hvq⟩)
private lemma rgg_cutHalo_case4_prob_le {n k K M : ℕ} (_hk : 1 ≤ k) (_hn : 4 * k + 10 ≤ n) (hM : M = 4520 + k) {r_lo
    r_hi : ℝ} (hr0 : 0 < r_lo) (hr_sm : r_lo < 1 / 4000) (hr_rat : r_hi ≤ (101 / 100 : ℝ) * r_lo) (hK_lo : 25 /
    r_lo ≤ K) (hK_hi : ↑K ≤ 26 / r_lo) (hK_big : 16 * (2 * M + 1) ^ 2 * k + 4 * M + 400 < K) : ((rggMeasure n) {X |
    cutCase4Pred k r_lo r_hi X}).toReal ≤ (2 : ℝ) ^ K ^ 2 * (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - (n / 2 + k)) + (2 : ℝ) ^ K
    ^ 2 * (1 - 1 / (16 * ↑(2 * M + 1) ^ 2)) ^ n + (K : ℝ) ^ 2 * cutM4500 k * (1 - (4500 : ℝ) / K ^ 2) ^ n := by
  classical
  have hK : 0 < K := (by omega); let c4 : ℝ := 1 / (16 * ↑(2 * M + 1) ^ 2)
  let av (E : Finset (Cell K)) : Set (Cfg n) := {X | ∀ v : Fin n, X v ∉ ⋃ q ∈ E, gridCell hK q}
  let BM (e₀ : Cell K) : Finset (Cell K) := Finset.univ.filter fun q => lInfLift K e₀ q ≤ M
  have hsub := rgg_cutHalo_case4_subset (n := n) hK hM hr0 hr_sm hr_rat hK_lo hK_hi hK_big
  have hcardK : ∀ E : Finset (Cell K), ↑E.card / (K : ℝ) ^ 2 ≤ 1 := fun E => (div_le_one (by positivity)).mpr
    (by exact_mod_cast (card_le_univ E).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, ← sq]))
  have hpi0 : ∀ E : Finset (Cell K), (rggMeasure n) (av E) = ofReal ((1 - ↑E.card / K ^ 2) ^ n) := fun E => by
    simpa only [av, Finset.notMem_empty, not_false_eq_true, forall_true_left, Finset.card_empty, Nat.sub_zero,
      coe_empty, mem_empty_iff_false] using pi_avoid_grid_eq hK (∅ : Finset (Fin n)) E
  have hnn_b : 0 ≤ 1 - c4 := by
    dsimp only [c4]; have h1 : (1 : ℝ) ≤ ↑(2 * M + 1) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * M + 1))
    linarith [(div_le_one (by positivity)).mpr (by linarith only [h1] : (1 : ℝ) ≤ 16 * ↑(2 * M + 1) ^ 2)]
  have hnn_c : 0 ≤ 1 - (4500 : ℝ) / K ^ 2 := by
    have : (4500 : ℝ) ≤ K ^ 2 := by rw [sq]; exact_mod_cast ((by omega : 4500 ≤ K).trans (le_mul_self K))
    linarith [(div_le_one (by positivity)).mpr this]
  refine toReal_union3_ofReal_le (rggMeasure n) (by positivity) (mul_nonneg (by positivity) (pow_nonneg hnn_b n))
    (mul_nonneg (mul_nonneg (by positivity) (cutM4500_nonneg k)) (pow_nonneg hnn_c n)) hsub ?_ ?_ ?_
  · refine ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun _ _ => measure_iUnion_fintype_le _ _)).trans <|
      (sum_le_sum fun F' _ => sum_le_sum (g := fun _ => ofReal ((1 / 8 : ℝ) ^ (n - (n / 2 + k)))) fun S' _ =>
        ?_).trans_eq (by simp_rw [sum_const_ofReal_eq]; simp only [card_univ, card_finset, card_prod,
          Fintype.card_fin, ← sq]; congr 1; push_cast; ring)
    by_cases hc : (7 / 8 : ℝ) * ↑K ^ 2 < F'.card ∧ S'.card ≤ n / 2 + k
    · refine ((measure_mono fun _ hX => hX.2.2).trans_eq (pi_avoid_grid_eq hK S' F')).trans (ofReal_le_ofReal ?_)
      exact (pow_le_pow_left₀ (by linarith [hcardK F'])
        (by linarith [(lt_div_iff₀ (by positivity)).mpr hc.1] : 1 - ↑F'.card / (K : ℝ) ^ 2 ≤ 1 / 8) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    · rw [show {X : Cfg n | (7 / 8 : ℝ) * ↑K ^ 2 < F'.card ∧ S'.card ≤ n / 2 + k ∧ ∀ v ∉ S', X v ∉ ⋃ q ∈ F',
        gridCell hK q} = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h => hc ⟨h.1, h.2.1⟩, measure_empty]; exact bot_le
  · refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum (g := fun _ => ofReal ((1 - c4) ^ n)) fun E hE =>
      ?_).trans ?_)
    · rw [hpi0 E]; refine ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [hcardK E]) ?_ n)
      have hdiv : c4 ≤ ↑E.card / K ^ 2 := by
        dsimp only [c4]; rw [le_div_iff₀ (by positivity)]
        linarith [(mem_filter.mp hE).2, show c4 * K ^ 2 = (K : ℝ) ^ 2 / (16 * ↑(2 * M + 1) ^ 2) by ring]
      linarith
    · rw [sum_const_ofReal_eq]; refine ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hnn_b n))
      have := card_filter_le (Finset.univ : Finset (Finset (Cell K))) (fun E => (K : ℝ) ^ 2 / (16 * ↑(2 * M + 1) ^
        2) ≤ E.card)
      simp only [card_univ, card_finset, card_prod, Fintype.card_fin, ← sq] at this; exact_mod_cast this
  · refine ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)).trans <|
      (sum_le_sum (g := fun _ => ofReal (cutM4500 k * (1 - (4500 : ℝ) / K ^ 2) ^ n)) fun e₀ _ => ?_).trans_eq
        (by rw [sum_const_ofReal_eq, card_univ, card_prod, Fintype.card_fin]; congr 1; push_cast; ring)
    rw [sum_congr rfl fun E hE => by rw [hpi0 E, (mem_powersetCard.mp hE).2], sum_const_ofReal_eq, card_powersetCard]
    refine ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hnn_c n))
    unfold cutM4500; rw [← hM]; exact_mod_cast (choose_le_choose 4500 (card_lInfLift_ball_le hK e₀
      M)).trans (choose_le_pow _ 4500)
/-! ### Section 4D: Main Penrose '99 Equivalence Theorem `ℙ(ρ_{n,k} = σ_{n,k}) → 1` -/
private lemma hn_pos4 {n k : ℕ} (hn : 4 * k + 10 ≤ n) : (0 : ℝ) < n := cast_pos.mpr (by omega)
private lemma hn_pos100 {n k : ℕ} (hn : 100 * k + 100 ≤ n) : (0 : ℝ) < n := cast_pos.mpr (by omega)
private noncomputable abbrev p99Log (k n : ℕ) : ℝ := log ↑n + ↑(k - 1) * log (log ↑n)
private lemma p99_choose_le_pow {n m : ℕ} (hnm : n ≤ m) (j : ℕ) : ↑(n.choose j) ≤ (m : ℝ) ^ j := by
  exact_mod_cast (choose_le_pow n j).trans (Nat.pow_le_pow_left hnm j)
private lemma p99_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (le_abs_self a).trans
    (abs_le_of_sq_le_sq h hb)
private lemma p99_lt_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := (le_abs_self a).trans_lt
    (abs_lt_of_sq_lt_sq h hb)
private lemma p99_choose_ge_div_fact {n j : ℕ} (_hj : j ≤ n) : ↑(n - j) ^ j / ↑j.factorial ≤ ((n.choose
    j : ℕ) : ℝ) := by
  have hdesc : (n - j) ^ j ≤ n.descFactorial j := by
    clear _hj; induction j with
    | zero => rw [Nat.descFactorial_zero, pow_zero]
    | succ j ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left
        (by omega) j).trans ih)
  rw [div_le_iff₀ (cast_pos.mpr (factorial_pos j)), show ↑(n.choose j) * j.factorial = (n.descFactorial j : ℝ)
    by rw [Nat.descFactorial_eq_factorial_mul_choose, cast_mul, mul_comm]]
  exact_mod_cast hdesc
private lemma p99_log_ratio_one (k : ℕ) (c : ℝ) : Tendsto (fun n : ℕ => (p99Log k n + c) / log ↑n) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun n : ℕ => log (log ↑n) / log ↑n) atTop (𝓝 0) := (show Tendsto (fun x : ℝ => log x /
    x) atTop (𝓝 0) by simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp hL
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add (hLL.const_mul ↑(k - 1))).add (tendsto_const_nhds.div_atTop
    hL (a := c))
  simp only [mul_zero, add_zero] at h1
  exact h1.congr' (by
    filter_upwards [hL.eventually_ge_atTop 2] with n hL2; have : log ↑n ≠ 0 := (by linarith); dsimp [p99Log];
    field_simp)
private lemma p99_exp_neg_np {n k : ℕ} {p c : ℝ} (hn0 : (0 : ℝ) < n) (hLpos : 0 < log ↑n) (hnp : ↑n * p = p99Log k n +
    c) : exp (-↑n * p) = (↑n)⁻¹ * ((log ↑n) ^ (k - 1))⁻¹ * exp (-c) := by
  dsimp [p99Log] at hnp
  rw [neg_mul, hnp, show -(log ↑n + ↑(k - 1) * log (log ↑n) + c) = -log ↑n + -(↑(k - 1) * log (log ↑n)) + -c by ring,
    exp_add, exp_add, exp_neg, exp_log hn0, exp_neg, ← log_pow, exp_log (pow_pos hLpos _)]
private lemma p99_one_sub_tail_bound {n k m : ℕ} {L p q c r1 r2 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hexp : exp (-↑n *
    p) = (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp c) (hsub : -((m : ℝ) * q) ≤ -↑n * p + r1 + r2) : (1 - q) ^ m ≤ (↑n)⁻¹ * (L
    ^ (k - 1))⁻¹ * exp (c + r1) * exp r2 :=
  (one_sub_pow_le_exp hq0 hq1 m).trans <| (exp_le_exp.mpr hsub).trans_eq <| by
    rw [exp_add, exp_add, hexp, exp_add]; ring
private lemma p99_log_pow_exp_neg_zero (m : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : Tendsto (fun n : ℕ => (log ↑n) ^
    m * exp (-c * (log ↑n) ^ α)) atTop (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (m : ℝ) * (log (log ↑n) / (log ↑n) ^ α)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero).comp hL).const_mul (m : ℝ)
  have hdom : Tendsto (fun n : ℕ => exp (-(c / 2) * (log ↑n) ^ α)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_rpow_atTop hα).comp
      hL).const_mul_atTop (by positivity : 0 < c / 2))
  refine squeeze_zero' (by filter_upwards [hL.eventually_ge_atTop 1] with n _; positivity) ?_ hdom
  filter_upwards [hL.eventually_ge_atTop 2, h0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c / 2))] with n hL2 hm
  have hLpos : 0 < log ↑n := (by linarith); have hrp := rpow_pos_of_pos hLpos α
  have hm' : ↑m * log (log ↑n) ≤ (c / 2) * (log ↑n) ^ α := by
    have := mul_le_mul_of_nonneg_right hm hrp.le; rwa [mul_div_assoc', div_mul_cancel₀ _ hrp.ne'] at this
  rw [show (log ↑n) ^ m = exp (↑m * log (log ↑n)) by rw [← log_pow, exp_log (pow_pos hLpos m)],
    ← exp_add]; exact exp_le_exp.mpr (by linarith)
private lemma p99_r_sqrt_ev (k : ℕ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    let r : ℕ → ℝ := fun n => sqrt (max 0 ((p99Log k n + c) / (π * ↑n)))
    ∀ᶠ n : ℕ in atTop, 0 < r n ∧ r n < b ∧ π * ↑n * (r n) ^ 2 = p99Log k n + c := by
  intro r; have hL : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hln0 : Tendsto (fun n : ℕ => log ↑n / ↑n) atTop (𝓝 0) := by
    simpa [rpow_one] using tendsto_log_pow_div_rpow_zero 1 zero_lt_one
  filter_upwards [eventually_ge_atTop 2, hL.eventually_ge_atTop (|c| + 10), (p99_log_ratio_one k c).eventually
    (gt_mem_nhds one_lt_two), hln0.eventually (gt_mem_nhds (show (0 : ℝ) < b ^ 2 / 2 by positivity))]
    with n hn hL10 hrat hln
  have hn0 : (0 : ℝ) < n := cast_pos.mpr (by omega); have hLpos : 0 < log ↑n := by linarith [abs_nonneg c]
  have harg : 0 < (p99Log k n + c) / (π * ↑n) := div_pos (show 0 < p99Log k n + c by
    dsimp [p99Log];
    linarith [neg_abs_le c,
      mul_nonneg (cast_nonneg (k - 1)) (log_nonneg (by linarith [abs_nonneg c] : 1 ≤ log ↑n))]) (by positivity)
  have hsq : (r n) ^ 2 = (p99Log k n + c) / (π * ↑n) := by dsimp [r]; rw [max_eq_right harg.le, sq_sqrt harg.le]
  refine ⟨by dsimp [r]; rw [max_eq_right harg.le]; exact sqrt_pos.mpr harg, p99_lt_of_sq hb.le ?_,
    by rw [hsq]; field_simp⟩
  have hlog_le := ((div_lt_iff₀ hLpos).mp hrat).le; have hlog_n := (div_lt_iff₀ hn0).mp hln
  rw [hsq, div_lt_iff₀ (by positivity)]
  refine (by linarith : p99Log k n + c < b ^ 2 * ↑n).trans (by
    rw [mul_left_comm]; exact (lt_mul_iff_one_lt_left (mul_pos (sq_pos_of_pos hb) hn0)).mpr (by linarith [pi_gt_three]))
private lemma p99_rlo_ge {n : ℕ} {r : ℝ} (hn0 : (0 : ℝ) < n) (hLpos : 0 < log ↑n) (hr0 : 0 < r) (hnp_ge : (1 / 2 : ℝ) *
    log ↑n ≤ ↑n * (π * r ^ 2)) : log ↑n / (8 * ↑n) ≤ r ^ 2 ∧ (log ↑n) ^ (1 / 2 : ℝ) / (4 * sqrt ↑n) ≤ r := by
  have hpi4 : π < 4 := (by linarith [pi_lt_d2]); have hsq : log ↑n / (8 * ↑n) ≤ r ^ 2 := by
    have hn4 : ↑n * (π * r ^ 2) ≤ ↑n * (4 * r ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpi4.le (sq_nonneg r)) hn0.le
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨hsq, p99_le_of_sq hr0.le ?_⟩
  rw [div_pow, mul_pow, sq_sqrt hn0.le, sq, ← rpow_add hLpos, add_halves 1, rpow_one]
  exact (div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith : 8 * ↑n ≤ (4 : ℝ) ^ 2 * (n : ℝ))).trans hsq
private lemma penrose99_upper_tail_eventually {k : ℕ} (hk : 1 ≤ k) {A ε : ℝ} (_hA : 2 ≤ A) (hεA : 4 * exp (-A) < ε / 3)
    {r_hi : ℕ → ℝ} (hr_hi : ∀ᶠ n : ℕ in atTop, 0 < r_hi n ∧ r_hi n < 1 / 2 ∧ π * ↑n * (r_hi n) ^ 2 = p99Log k n +
    A) : ∀ᶠ n : ℕ in atTop, ((rggMeasure n) {X | r_hi n < minDegKThreshold k X}).toReal < ε / 3 := by
  have hL : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnp_div := p99_log_ratio_one k A
  have hratio : Tendsto (fun n : ℕ => ((p99Log k n + A) / log ↑n) ^ (k - 1)) atTop (𝓝 1) := by
    simpa only [one_pow] using hnp_div.pow (k - 1)
  have hrest_zero : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (k - 1), (2 * exp (-A)) * ((2 : ℝ) ^ j / (log ↑n) ^
    (k - 1 - j))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (k - 1), 0 from sum_const_zero.symm]
    exact tendsto_finsetSum (Finset.range (k - 1)) fun j hj => by
      have hj' : k - 1 - j ≠ 0 := by have := mem_range.mp hj; omega
      simpa only [Function.comp_def, mul_zero] using ((tendsto_const_nhds (x := (2 : ℝ) ^ j)).div_atTop
        ((tendsto_pow_atTop hj').comp hL)).const_mul (2 * exp (-A))
  filter_upwards [hr_hi, eventually_ge_atTop (k + 2), hL.eventually_ge_atTop 10, hratio.eventually (gt_mem_nhds
    one_lt_two), hnp_div.eventually (gt_mem_nhds one_lt_two),
    (tendsto_log_pow_div_rpow_zero 1 zero_lt_one).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * (k + 1 : ℝ))
    by positivity)), hrest_zero.eventually (gt_mem_nhds (show 0 < ε / 3 - 4 * exp (-A) by linarith [hεA]))]
    with n ⟨hr0, hr12, hpir⟩ hn hL10 hrat2 hnp2 hlogn hrest
  set L := log ↑n; have hn0 : (0 : ℝ) < n := cast_pos.mpr (by omega); have hLpos : 0 < L := by linarith
  set p := π * (r_hi n) ^ 2; have hnp : ↑n * p = p99Log k n + A := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by
    linarith [mul_le_mul (by linarith [pi_lt_d2] : π ≤ 4) ((sq_le_sq₀ hr0.le (by norm_num)).mpr hr12.le)
      (sq_nonneg _) zero_le_four]
  have hnp2L : ↑n * p ≤ 2 * L := (by rw [hnp]; exact ((div_lt_iff₀ hLpos).mp hnp2).le); have hkp : ↑k * p ≤ log 2 := by
    have h1 : L / ↑n < 1 / (4 * (k + 1 : ℝ)) := by simpa only [rpow_one, pow_one] using hlogn
    have h2 : p ≤ 2 * (L / ↑n) := by rw [mul_div_assoc', le_div_iff₀ hn0]; linarith
    have h3 : ↑k * (2 * (1 / (4 * (k + 1 : ℝ)))) ≤ 1 / 2 := by
      rw [show ↑k * (2 * (1 / (4 * (k + 1 : ℝ)))) = ↑k / (2 * (k + 1 : ℝ)) by field_simp; ring,
                                                                              div_le_iff₀ (by positivity)]
      linarith [(cast_nonneg k : (0 : ℝ) ≤ k)]
    exact ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1.le zero_le_two)) (cast_nonneg k)).trans
      h3).trans (by linarith [log_two_gt_d9])
  have hexp_np := p99_exp_neg_np hn0 hLpos hnp
  have hexp_b : ∀ j < k, (1 - p) ^ (n - 1 - j) ≤ 2 * (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (-A) := fun j hj => by
    have hsub : -(↑(n - 1 - j) * p) ≤ -↑n * p + log 2 + 0 := by
      rw [cast_sub (by omega), cast_sub (by omega)]; push_cast
      linarith [(by ring : -(((n : ℝ) - 1 - (j : ℝ)) * p) = -↑n * p + ((j : ℝ) + 1) * p),
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ k) : (j : ℝ) + 1 ≤ k)
          (by positivity)).trans hkp]
    exact (p99_one_sub_tail_bound (by positivity) hp1 hexp_np hsub).trans_eq (by
      rw [exp_add, exp_log zero_lt_two, exp_zero, mul_one]; ring)
  refine (rgg_minDegK_gt_prob_le (by omega : k < n) hr0.le hr12).trans_lt ?_
  rw [show k = (k - 1) + 1 by omega, sum_range_succ, mul_add]
  have htop : ↑n * (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - 1 - (k - 1))) ≤ 4 * exp (-A) := calc
    _ ≤ ↑n * ((n : ℝ) ^ (k - 1) * p ^ (k - 1) * (2 * (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (-A))) := by
        gcongr; exact p99_choose_le_pow (by omega) _; exact hexp_b (k - 1) (by omega)
    _ = 2 * ((↑n * p) / L) ^ (k - 1) * exp (-A) := by rw [div_pow, ← mul_pow]; field_simp
    _ ≤ 2 * 2 * exp (-A) := by rw [hnp]; gcongr
    _ = 4 * exp (-A) := by ring
  have hrest_le : ↑n * ∑ j ∈ Finset.range (k - 1), ((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) ≤
    ∑ j ∈ Finset.range (k - 1), (2 * exp (-A)) * ((2 : ℝ) ^ j / L ^ (k - 1 - j)) := by
    rw [mul_sum]; refine sum_le_sum fun j hj => ?_; have hjlt := mem_range.mp hj
    calc ↑n * (((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j)) ≤ ↑n * ((n : ℝ) ^ j * p ^ j * (2 *
          (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (-A))) := by
          gcongr; exact p99_choose_le_pow (by omega) _; exact hexp_b j (by omega)
      _ = (2 * exp (-A)) * ((↑n * p) ^ j / L ^ (k - 1)) := by rw [← mul_pow]; field_simp
      _ ≤ (2 * exp (-A)) * ((2 * L) ^ j / L ^ (k - 1)) := by gcongr
      _ = (2 * exp (-A)) * ((2 : ℝ) ^ j / L ^ (k - 1 - j)) := by
          congr 1; rw [mul_pow, (by rw [← pow_add]; congr 1; omega : L ^ (k - 1) = L ^ j * L ^ (k - 1 - j))]; field_simp
  linarith
private lemma p99_measurableSet_deg_eq (n k : ℕ) (r : ℝ) (u : Fin n) : MeasurableSet {X : Cfg n | rggDeg X r u = k -
    1} := measurableSet_threshGraph_pred r (fun G => (Finset.univ.filter (G.Adj u)).card = k - 1)
private lemma p99_lower_tail_cresc_bd {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 10 ≤ n) {A r δ : ℝ} (hL64 : (64 : ℝ) ≤ log
    ↑n) (hr0 : 0 < r) (hδ0 : 0 < δ) (hδeq : δ = (log ↑n) ^ (1 / 4 : ℝ) / sqrt ↑n) (hrlo_ge : (log ↑n) ^ (1 /
    2 : ℝ) / (4 * sqrt ↑n) ≤ r) (hnp_le : ↑n * (π * r ^ 2) ≤ 2 * log ↑n) (hkp1 : (2 * k : ℝ) * (π * r ^
    2) ≤ 1) (hp_cr : π * r ^ 2 + (1 / 8 : ℝ) * r * δ ≤ 1) (hexp_np : exp (-↑n * (π * r ^ 2)) = (↑n)⁻¹ * ((log ↑n) ^ (k -
    1))⁻¹ * exp A) : (n : ℝ) ^ 2 * ((4 * (π * r ^ 2)) * (∑ j ∈ Finset.range (2 * k - 1), ((n - 2).choose
    j : ℝ) * (2 * (π * r ^ 2)) ^ j) * (1 - (π * r ^ 2 + (1 / 8 : ℝ) * r * δ)) ^ (n - 2 * k)) ≤ (8 * ↑(2 * k) * (4 : ℝ)
    ^ (2 * k) * exp (A + 1)) * ((log ↑n) ^ (2 * k) * exp (-(1 / 64 : ℝ) * (log ↑n) ^ (3 / 4 : ℝ))) := by
  set L := log ↑n; have hn0 := hn_pos4 hn
  have hLpos : 0 < L := (by linarith); set p := π * r ^ 2; have hp_pos : 0 < p := by positivity
  have hsum_le : ∑ j ∈ Finset.range (2 * k - 1), ((n - 2).choose j : ℝ) * (2 * p) ^ j ≤ ↑(2 * k) * (4 * L) ^
      (2 * k - 1) := calc
    _ ≤ ∑ _j ∈ Finset.range (2 * k - 1), (4 * L) ^ (2 * k - 1) := sum_le_sum fun j hj => by
          have := mem_range.mp hj
          calc ((n - 2).choose j : ℝ) * (2 * p) ^ j ≤ (n : ℝ) ^ j * (2 * p) ^ j := by
                gcongr; exact p99_choose_le_pow (by omega) _
            _ = (2 * (↑n * p)) ^ j := by rw [← mul_pow, mul_left_comm]
            _ ≤ (4 * L) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    _ = ↑(2 * k - 1) * (4 * L) ^ (2 * k - 1) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast (by omega : 2 * k - 1 ≤ 2 * k)
  have hpow : (1 - (p + 1 / 8 * r * δ)) ^ (n - 2 * k) ≤ (↑n)⁻¹ * exp (A + 1) * exp (-(1 / 64 : ℝ) * L ^ (3 / 4 :
      ℝ)) := by
    have hnk : (n : ℝ) / 2 ≤ ↑(n - 2 * k) := by
      have h := (cast_le (α := ℝ)).mpr (by omega : 4 * k ≤ n); push_cast at h
      rw [cast_sub (by omega)]; push_cast; linarith
    have hrd : 1 / 4 * L ^ (3 / 4 : ℝ) / n ≤ r * δ := (show _ = (L ^ (1 / 2 : ℝ) / (4 * sqrt n)) * δ by
      rw [hδeq, div_mul_div_comm,
        (by rw [← rpow_add hLpos]; norm_num : L ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ (3 / 4 : ℝ)), mul_assoc,
          mul_self_sqrt hn0.le]
      ring).trans_le (mul_le_mul_of_nonneg_right hrlo_ge hδ0.le)
    have hcr : 1 / 64 * L ^ (3 / 4 : ℝ) ≤ ↑(n - 2 * k) * (1 / 8 * r * δ) := by
      rw [show 1 / 64 * L ^ (3 / 4 : ℝ) = n / 2 * ((1 / 8 : ℝ) * (1 / 4 * L ^ (3 / 4 : ℝ) / n)) by field_simp; ring]
      exact mul_le_mul hnk ((mul_le_mul_of_nonneg_left hrd (by norm_num)).trans_eq (by ring)) (by positivity)
        (by positivity)
    have hexp_le : -(↑(n - 2 * k) * (p + 1 / 8 * r * δ)) ≤ -↑n * p + 1 + -(1 / 64 : ℝ) * L ^ (3 / 4 : ℝ) := by
      have hnp_k : -(↑(n - 2 * k) * p) ≤ -↑n * p + 1 := (by rw [cast_sub (by omega)]; push_cast; linarith); linarith
    exact (p99_one_sub_tail_bound (by positivity) hp_cr hexp_np hexp_le).trans ((show (↑n : ℝ)⁻¹ * (L ^
      (k - 1))⁻¹ * exp (A + 1) *
      exp (-(1 / 64 : ℝ) * L ^ (3 / 4 : ℝ)) ≤ (↑n : ℝ)⁻¹ * 1 * exp (A + 1) * exp (-(1 / 64 : ℝ) * L ^ (3 / 4 : ℝ))
      by gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))).trans_eq (by ring))
  have h1 := pow_nonneg (sub_nonneg.mpr hp_cr) (n - 2 * k)
  have h2 : 0 ≤ ∑ j ∈ Finset.range (2 * k - 1), ((n - 2).choose j : ℝ) * (2 * p) ^ j := sum_nonneg fun _ _ => by
    positivity
  calc _ ≤ (n : ℝ) ^ 2 * ((4 * p) * (↑(2 * k) * (4 * L) ^ (2 * k - 1)) *
          ((↑n)⁻¹ * exp (A + 1) * exp (-(1 / 64 : ℝ) * L ^ (3 / 4 : ℝ)))) := by gcongr
    _ = (4 * (↑n * p)) * ↑(2 * k) * (4 : ℝ) ^ (2 * k - 1) * L ^ (2 * k - 1) * exp (A + 1) * exp
          (-(1 / 64 : ℝ) * L ^ (3 / 4 : ℝ)) := by rw [mul_pow]; field_simp
    _ ≤ (8 * L) * ↑(2 * k) * (4 : ℝ) ^ (2 * k) * L ^ (2 * k - 1) * exp (A + 1) * exp (-(1 / 64 : ℝ) * L ^ (3 / 4 :
        ℝ)) := by
        have h4p : 4 * (↑n * p) ≤ 8 * L := by linarith
        have h4k : (4 : ℝ) ^ (2 * k - 1) ≤ (4 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega); gcongr
    _ = _ := by rw [show L ^ (2 * k) = L * L ^ (2 * k - 1) by rw [← pow_succ']; congr 1; omega]; ring
private lemma p99_lower_tail_mu_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 10 ≤ n) {A
    p : ℝ} (hn0 : (0 : ℝ) < n) (hLpos : 0 < log ↑n) (hp_pos : 0 < p) (hp_h : p ≤ 1 / 2) (hnp : ↑n * p = p99Log k n -
    A) (hnp2 : 2 * ↑n * p ^ 2 ≤ 1 / 16) (hfn : (3 / 4 : ℝ) < (↑(n - k) / n) ^ (k - 1)) (hfp : (3 / 4 : ℝ) < ((p99Log k
    n - A) / log n) ^ (k - 1)) (hexp : exp (-↑n * p) = (↑n)⁻¹ * ((log ↑n) ^ (k - 1))⁻¹ * exp A) : (1 / 2 : ℝ) * exp
    A / ((k - 1).factorial : ℝ) ≤ ↑n * (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k)) := by
  set Fk : ℝ := ↑((k - 1).factorial); have hFk_pos : 0 < Fk := cast_pos.mpr (factorial_pos (k - 1))
  have hch : ↑(n - k) ^ (k - 1) / Fk ≤ ((n - 1).choose (k - 1) : ℝ) := by
    simpa [show n - 1 - (k - 1) = n - k by omega] using p99_choose_ge_div_fact (n := n - 1) (j := k - 1) (by omega)
  have hpow : 8 / 9 * exp (-↑n * p) ≤ (1 - p) ^ (n - k) := by
    have hnk : ↑(n - k) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
    have h1 := mul_le_mul_of_nonneg_right hnk hp_pos.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk zero_le_two) (sq_nonneg p)
    calc 8 / 9 * exp (-↑n * p) ≤ exp (-(1 / 16 : ℝ)) * exp (-↑n * p) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-(1 / 16 : ℝ))]) (exp_nonneg _)
      _ ≤ exp (-(↑(n - k) * p) - 2 * ↑(n - k) * p ^ 2) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      _ ≤ (1 - p) ^ (n - k) := exp_le_one_sub_pow hp_pos.le hp_h (n - k)
  calc 1 / 2 * exp A / Fk = (3 / 4 : ℝ) * (3 / 4 : ℝ) * (8 / 9 : ℝ) * exp A / Fk := by ring
    _ ≤ ((↑(n - k) / n) ^ (k - 1)) * ((↑n * p / log n) ^ (k - 1)) * (8 / 9 : ℝ) * exp A / Fk := by rw [hnp]; gcongr
    _ = ↑n * ((↑(n - k) ^ (k - 1) / Fk) * p ^ (k - 1) * (8 / 9 * exp (-↑n * p))) := by
        rw [hexp, div_pow, div_pow, mul_pow]; field_simp
    _ ≤ _ := by gcongr
private lemma p99_lower_tail_close_bd {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 10 ≤ n) {A p
    δ : ℝ} (hn0 : (0 : ℝ) < n) (hLpos : 0 < log ↑n) (hp_pos : 0 < p) (hp_h : p ≤ 1 / 2) (hnp_le : ↑n * p ≤ 2 * log
    n) (hkp1 : (2 * k : ℝ) * p ≤ 1) (hδ : δ = (log ↑n) ^ (1 / 4 : ℝ) / sqrt n) (hexp : exp (-↑n * p) = (↑n)⁻¹ * ((log
    ↑n) ^ (k - 1))⁻¹ * exp A) : (n : ℝ) ^ 2 * (if k = 1 then (0 : ℝ) else (π * δ ^ 2) * (((n - 2).choose (k - 2) : ℝ) *
    p ^ (k - 2) * (1 - p) ^ (n - k))) ≤ (π * (2 : ℝ) ^ k * exp (A + 1)) / (log ↑n) ^ (1 / 2 : ℝ) := by
  set L := log ↑n; have hLh : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← rpow_add hLpos]; norm_num
  split_ifs with hk1; · rw [mul_zero]; positivity
  have hk2 : 2 ≤ k := (by omega); have hpow : (1 - p) ^ (n - k) ≤ (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (A + 1) :=
    (p99_one_sub_tail_bound hp_pos.le (by linarith) hexp (show -(↑(n - k) * p) ≤ -↑n * p + 1 + 0 by
      rw [cast_sub (by omega)]; linarith [mul_nonneg (cast_nonneg k) hp_pos.le])).trans_eq (by rw [exp_zero, mul_one])
  have hδsq : ↑n * (π * δ ^ 2) = π * L ^ (1 / 2 : ℝ) := by
    rw [hδ, div_pow, sq_sqrt hn0.le, sq, ← rpow_add hLpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]; field_simp
  have hch : ((n - 2).choose (k - 2) : ℝ) ≤ (n : ℝ) ^ (k - 2) := p99_choose_le_pow (by omega) _;
  have h1p0 : 0 ≤ (1 - p) ^ (n - k) := pow_nonneg (by linarith) _
  calc _ ≤ (n : ℝ) ^ 2 * ((π * δ ^ 2) * ((n : ℝ) ^ (k - 2) * p ^ (k - 2) * ((↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (A +
        1)))) := by gcongr
    _ = (↑n * (π * δ ^ 2)) * (↑n * p) ^ (k - 2) * (L ^ (k - 1))⁻¹ * exp (A + 1) := by rw [← mul_pow]; field_simp
    _ ≤ (π * L ^ (1 / 2 : ℝ)) * (2 * L) ^ (k - 2) * (L ^ (k - 1))⁻¹ * exp (A + 1) := by rw [hδsq]; gcongr
    _ = (π * (2 : ℝ) ^ (k - 2) * exp (A + 1)) / L ^ (1 / 2 : ℝ) := by
        rw [mul_pow, (by rw [hLh, ← pow_succ]; congr 1; omega : L ^ (k - 1) = L ^ (k - 2) * (L ^ (1 / 2 : ℝ) * L ^ (1
          / 2 : ℝ)))]
        field_simp [(rpow_pos_of_pos hLpos _).ne']
    _ ≤ _ := by have : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (by omega); gcongr
private lemma p99_lower_tail_far_bd {n k : ℕ} (hn : 4 * k + 10 ≤ n) {p μ : ℝ} (hp_h : p ≤ 1 / 2) (hμ0 : 0 < μ) (hμ : μ =
    ↑n * (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k))) : (n : ℝ) ^ 2 * ((((n - 1).choose (k -
    1) : ℝ) * p ^ (k - 1)) ^ 2 * (1 - 2 * p) ^ (n - 2 * k)) / μ ^ 2 ≤ (1 - p)⁻¹ ^ (2 * k) := by
  have hpow : (1 - 2 * p) ^ (n - 2 * k) ≤ (1 - p) ^ (2 * (n - 2 * k)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith)
      (by linarith [sq_nonneg p, show (1 - p) ^ 2 = 1 - 2 * p + p ^ 2 by ring]) _
  have hμsq : μ ^ 2 = (n : ℝ) ^ 2 * (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1)) ^ 2 * (1 - p) ^ (2 * (n - 2 * k)) *
      (1 - p) ^ (2 * k) := by
    rw [hμ, mul_pow, mul_pow, mul_pow, ← pow_mul (1 - p), show (n - k) * 2 = 2 * (n - 2 * k) + 2 * k by omega,
      pow_add]; ring
  rw [div_le_iff₀ (sq_pos_of_pos hμ0), inv_pow, hμsq]
  exact ((by rw [mul_assoc]; gcongr : _ ≤ (n : ℝ) ^ 2 * (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1)) ^ 2 *
    (1 - p) ^ (2 * (n - 2 * k))).trans_eq (by rw [mul_comm (((1 - p) ^ (2 * k))⁻¹), mul_assoc, mul_assoc,
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by linarith)), mul_one]))
private lemma p99_lower_tail_combine {P S μ μ0 Ffar Fclose Fcresc Bfar Bclose Bcresc ε n2 : ℝ} (hμ0 : 0 < μ0) (hμg : μ0
    ≤ μ) (hP : P ≤ (μ + S - μ ^ 2) / μ ^ 2) (hS : S ≤ n2 * (Ffar + Fclose + Fcresc)) (hfar : n2 * Ffar / μ ^ 2 ≤ Bfar)
    (hclose : n2 * Fclose ≤ Bclose) (hcresc : n2 * Fcresc ≤ Bcresc) (hBc0 : 0 ≤ Bclose) (hBr0 : 0 ≤ Bcresc) (h1μ : 1 /
    μ < ε / 6) (herr : (Bfar - 1) + (Bclose + Bcresc) / μ0 ^ 2 < ε / 6) : P < ε / 3 := by
  have hsp : (μ + n2 * (Ffar + Fclose + Fcresc) - μ ^ 2) / μ ^ 2 = 1 / μ + (n2 * Ffar / μ ^ 2 - 1) + (n2 * Fclose + n2 *
      Fcresc) / μ ^ 2 := by field_simp [(lt_of_lt_of_le hμ0 hμg).ne']; ring
  have hd := div_le_div₀ (add_nonneg hBc0 hBr0) (add_le_add hclose hcresc) (sq_pos_of_pos hμ0) (pow_le_pow_left₀ hμ0.le
    hμg 2)
  have h0 := div_le_div_of_nonneg_right (sub_le_sub_right (add_le_add (le_refl μ) hS) (μ ^ 2)) (sq_nonneg μ)
  rw [hsp] at h0; linarith [h1μ]
private noncomputable abbrev lowerTailErr (k n : ℕ) (A p : ℝ) : ℝ := ((1 - p)⁻¹ ^ (2 * k) - 1) + ((π * (2 : ℝ) ^ k *
  exp (A + 1)) / (log ↑n) ^ (1 / 2 : ℝ) + (8 * ↑(2 * k) * (4 : ℝ) ^ (2 * k) * exp (A + 1)) * ((log ↑n) ^ (2 * k) *
  exp (-(1 / 64 : ℝ) * (log ↑n) ^ (3 / 4 : ℝ)))) / (1 / 2 * exp A / ((k - 1).factorial : ℝ)) ^ 2
private lemma p99_lower_tail_step {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 10 ≤ n) {A ε r : ℝ} (_hA : 2 ≤ A) (hεA : 2 *
    ↑((k - 1).factorial) * exp (-A) < ε / 6) (hr0 : 0 < r) (hr14 : r < 1 / 4) (hL64 : (64 : ℝ) ≤ log ↑n) (hpir : π *
    ↑n * r ^ 2 = p99Log k n - A) (hfn : (3 / 4 : ℝ) < (↑(n - k) / ↑n) ^ (k - 1)) (hfp : (3 / 4 : ℝ) < ((p99Log k n -
    A) / log ↑n) ^ (k - 1)) (hnp_lo : (1 / 2 : ℝ) < (p99Log k n - A) / log ↑n) (hnp_hi : (p99Log k n - A) / log
    ↑n < 2) (hlog2n : (log ↑n) ^ 2 / ↑n < 1 / 128) (hpsmall : π * r ^ 2 < 1 / (8 * (k + 1 : ℝ))) (herr : lowerTailErr k
    n A (π * r ^ 2) < ε / 6) : ((rggMeasure n) {X | minDegKThreshold k X ≤ r}).toReal < ε / 3 := by
  set L := log ↑n; have := rggMeasure_isProbabilityMeasure n; have hn0 := hn_pos4 hn
  have hLpos : 0 < L := by linarith only [hL64]
  set Fk : ℝ := ↑((k - 1).factorial); have hFk_pos : 0 < Fk := cast_pos.mpr (factorial_pos (k - 1))
  have hμ0_pos : 0 < 1 / 2 * exp A / Fk := (by positivity); set p := π * r ^ 2; have hp_pos : 0 < p := by positivity
  have hnp : ↑n * p = p99Log k n - A := by dsimp [p]; linarith only [hpir]
  have hp_h : p ≤ 1 / 2 := hpsmall.le.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two
    (by linarith [(cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hnp_ge : 1 / 2 * L ≤ ↑n * p := by rw [hnp]; exact ((lt_div_iff₀ hLpos).mp hnp_lo).le
  have hnp_le : ↑n * p ≤ 2 * L := by rw [hnp]; exact ((div_lt_iff₀ hLpos).mp hnp_hi).le
  have hnp2 : 2 * ↑n * p ^ 2 ≤ 1 / 16 := by
    have := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnp_le 2) hn0.le
    linarith [show 2 * ↑n * p ^ 2 = 2 * ((↑n * p) ^ 2 / (n : ℝ)) by field_simp,
      show 2 * ((2 * L) ^ 2 / (n : ℝ)) = 8 * (L ^ 2 / ↑n) by ring]
  let E : Fin n → Set (Cfg n) := fun u => {X | rggDeg X r u = k - 1}
  have hsub0 : {X : Cfg n | minDegKThreshold k X ≤ r} ⊆ {X | ∀ u : Fin n, X ∉ E u} := fun X hX u hXu => by
    have := (threshGraph_minDeg_ge_iff_ge_minDegKThreshold (by omega : k < n) X hr0.le).mpr hX u
    dsimp [E, rggDeg] at hXu; omega
  set μ := ∑ u : Fin n, ((rggMeasure n) (E u)).toReal
  have hμ_eq : μ = ↑n * (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k)) := by
    have hpe : ∀ u : Fin n, ((rggMeasure n) (E u)).toReal = ((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n -
      k) := fun u => by
      have h1 := rgg_deg_eq_prob (by omega : k - 1 + 1 ≤ n) u hr0.le (by linarith)
      rw [show n - 1 - (k - 1) = n - k by omega] at h1; change ((rggMeasure n) {X | rggDeg X r u = k - 1}).toReal = _
      rw [h1, toReal_ofReal (mul_nonneg (mul_nonneg (cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg
        (by linarith only [hp_h]) _))]
    dsimp only [μ]; rw [sum_congr rfl fun u _ => hpe u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhex : exp (-↑n * p) = (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp A := by
    simpa only [sub_eq_add_neg, neg_neg] using p99_exp_neg_np hn0 hLpos (c := -A) (by linarith only [hnp])
  have hμ_ge : 1 / 2 * exp A / Fk ≤ μ := hμ_eq ▸ p99_lower_tail_mu_ge hk hn hn0 hLpos hp_pos hp_h hnp hnp2 hfn hfp hhex
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ0_pos hμ_ge
  set δ := L ^ (1 / 4 : ℝ) / sqrt n; have hδ0 : 0 < δ := by positivity
  have ⟨hrlo_sq, hrlo_ge⟩ := p99_rlo_ge hn0 hLpos hr0 hnp_ge; have hδr : δ ≤ r := by
    have hLh : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← rpow_add hLpos]; norm_num
    have h8 : (8 : ℝ) ≤ L ^ (1 / 2 : ℝ) := p99_le_of_sq (rpow_nonneg hLpos.le _)
      (by rw [sq (L ^ (1 / 2 : ℝ)), hLh]; linarith only [hL64])
    refine p99_le_of_sq hr0.le ?_; dsimp [δ]
    rw [div_pow, sq_sqrt hn0.le, sq, ← rpow_add hLpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
    refine le_trans ?_ hrlo_sq; rw [div_le_div_iff₀ hn0 (by positivity)]
    have hm : L ^ (1 / 2 : ℝ) * 8 ≤ L := (mul_le_mul_of_nonneg_left h8 (rpow_nonneg hLpos.le _)).trans_eq hLh
    linarith only [mul_le_mul_of_nonneg_right hm hn0.le]
  have hkp1 : (2 * k : ℝ) * p ≤ 1 := (mul_le_mul_of_nonneg_left hpsmall.le (by positivity)).trans
    (by rw [mul_one_div, div_le_one (by positivity)]; linarith only [(cast_nonneg k : (0 : ℝ) ≤ k)])
  set Ffar := (((n - 1).choose (k - 1) : ℝ) * p ^ (k - 1)) ^ 2 * (1 - 2 * p) ^ (n - 2 * k)
  set Fclose := if k = 1 then (0 : ℝ) else (π * δ ^ 2) * (((n - 2).choose (k - 2) : ℝ) * p ^ (k - 2) * (1 - p) ^ (n -
    k))
  set Fcresc := (4 * p) * (∑ j ∈ Finset.range (2 * k - 1), ((n - 2).choose j : ℝ) * (2 * p) ^ j) * (1 - (p + (1 / 8 : ℝ)
    * r * δ)) ^ (n - 2 * k)
  have hp_cr : p + 1 / 8 * r * δ ≤ 1 := by
    have hrδp : 1 / 8 * r * δ ≤ p := (by gcongr : 1 / 8 * r * δ ≤ 1 / 8 * r * r).trans
      (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (by linarith only [pi_gt_three]) (sq_nonneg r))
    linarith only [hrδp, hp_h]
  have hFnn : 0 ≤ Ffar + Fclose + Fcresc := by
    have : 0 ≤ 1 - 2 * p := (by linarith); have : 0 ≤ 1 - p := by linarith
    have : 0 ≤ 1 - (p + (1 / 8 : ℝ) * r * δ) := sub_nonneg.mpr hp_cr
    dsimp [Ffar, Fclose, Fcresc]; split_ifs <;> positivity
  have hsum_pair : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((rggMeasure n) (E u ∩ E v)).toReal ≤ (n : ℝ) ^ 2 * (Ffar +
    Fclose + Fcresc) :=
    ((sum_le_sum fun u _ => sum_le_sum (g := fun _ => Ffar + Fclose + Fcresc) fun v hv => (rgg_pair_deg_prob_le hk
      (by omega) (mem_erase.mp hv).1.symm hδ0 hδr hr14).trans_eq (by simp only [Ffar, Fclose, Fcresc, p,
                                                                     mul_assoc])).trans_eq
      (by simp only [sum_const, card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc])).trans
      (show (n : ℝ) * ↑(n - 1) * (Ffar + Fclose + Fcresc) ≤ _ by
        rw [sq];
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) hn0.le) hFnn)
  have h1μ : 1 / μ < ε / 6 := lt_of_le_of_lt ((div_le_iff₀ hμ_pos).mpr <| (show (1 : ℝ) = (2 * Fk * exp (-A)) * (1 / 2 *
    exp A / Fk) by
    rw [show (2 * Fk * exp (-A)) * (1 / 2 * exp A / Fk) = exp (-A + A) * (Fk / Fk) by rw [exp_add]; ring,
      neg_add_cancel, exp_zero, div_self hFk_pos.ne',
        mul_one]).trans_le (mul_le_mul_of_nonneg_left hμ_ge (by positivity))) hεA
  exact p99_lower_tail_combine hμ0_pos hμ_ge ((toReal_mono (measure_ne_top _ _) (measure_mono hsub0)).trans
    (prob_zero_sum_le (rggMeasure n) E (p99_measurableSet_deg_eq n k r) hμ_pos)) hsum_pair (p99_lower_tail_far_bd hn
    hp_h hμ_pos hμ_eq) (p99_lower_tail_close_bd hk hn hn0 hLpos hp_pos hp_h hnp_le hkp1 rfl hhex)
    (p99_lower_tail_cresc_bd hk hn hL64 hr0 hδ0 rfl hrlo_ge hnp_le hkp1 hp_cr hhex) (by positivity)
    (by positivity) h1μ herr
private lemma penrose99_lower_tail_eventually {k : ℕ} (hk : 1 ≤ k) {A ε : ℝ} (hA : 2 ≤ A) (hεA : 2 * ((k -
    1).factorial : ℝ) * exp (-A) < ε / 6) {r_lo : ℕ → ℝ} (hr_lo : ∀ᶠ n : ℕ in atTop, 0 < r_lo n ∧ r_lo n < 1 / 4 ∧ π *
    ↑n * (r_lo n) ^ 2 = p99Log k n - A) : ∀ᶠ n : ℕ in atTop, ((rggMeasure n) {X | minDegKThreshold k X ≤ r_lo
    n}).toReal < ε / 3 := by
  have hL : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnp_div : Tendsto (fun n : ℕ => (p99Log k n - A) / log ↑n) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using p99_log_ratio_one k (-A)
  have hfac_n : Tendsto (fun n : ℕ => (↑(n - k) / (n : ℝ)) ^ (k - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (k : ℝ)))
    simpa using (h1.congr' (by filter_upwards [eventually_ge_atTop (k + 1)] with n hn
                               have : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
                               rw [cast_sub (by omega)]; field_simp)).pow (k - 1)
  have hfac_p : Tendsto (fun n : ℕ => ((p99Log k n - A) / log n) ^ (k - 1)) atTop (𝓝 1) := by
    simpa only [one_pow] using hnp_div.pow (k - 1)
  have hp_dom : Tendsto (fun n : ℕ => 2 * (log ↑n / n)) atTop (𝓝 0) := by
    simpa [rpow_one] using (tendsto_log_pow_div_rpow_zero 1 zero_lt_one).const_mul (2 : ℝ)
  have hp_zero : Tendsto (fun n : ℕ => (p99Log k n - A) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop 2, hL.eventually_ge_atTop (A + 2)] with n _ hL'; exact
        div_nonneg (by dsimp [p99Log]; linarith [mul_nonneg (cast_nonneg (k - 1)) (log_nonneg (by linarith))])
          (cast_nonneg
        n)) (by
      filter_upwards [eventually_ge_atTop 2, hL.eventually_ge_atTop (A + 2),
        hnp_div.eventually (gt_mem_nhds one_lt_two)] with n _ hL' h2
      rw [mul_div_assoc'];
      exact div_le_div_of_nonneg_right ((div_lt_iff₀ (by linarith)).mp h2).le (cast_nonneg n)) hp_dom
  have hinv_z : Tendsto (fun n : ℕ => (1 - (p99Log k n - A) / n)⁻¹ ^ (2 * k) - 1) atTop (𝓝 0) := by
    have h1m : Tendsto (fun n : ℕ => 1 - (p99Log k n - A) / n) atTop (𝓝 1) :=
      by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero
    simpa using ((h1m.inv₀ one_ne_zero).pow (2 * k)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  set Fk : ℝ := ↑((k - 1).factorial); have hFk_pos : 0 < Fk := cast_pos.mpr (factorial_pos (k - 1))
  have hε0 : 0 < ε := by linarith [show 0 < 2 * Fk * exp (-A) by positivity, hεA]
  have herr_z : Tendsto (fun n : ℕ => lowerTailErr k n A ((p99Log k n - A) / n)) atTop (𝓝 0) := by
    have hc := tendsto_const_nhds (x := π * (2 : ℝ) ^ k * exp (A + 1)).div_atTop ((tendsto_rpow_atTop
      (by positivity : (0 : ℝ) < 1 / 2)).comp hL)
    have hr := (p99_log_pow_exp_neg_zero (2 * k) (by positivity : (0 : ℝ) < 1 / 64)
      (by positivity : (0 : ℝ) < 3 / 4)).const_mul (8 * ↑(2 * k) * (4 : ℝ) ^ (2 * k) * exp (A + 1))
    rw [mul_zero] at hr; simpa [lowerTailErr, Fk] using hinv_z.add ((hc.add hr).div_const _)
  filter_upwards [hr_lo, eventually_ge_atTop (4 * k + 10), hL.eventually_ge_atTop (max 64 (A + 4)),
    hfac_n.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)),
    hfac_p.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)),
    hnp_div.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), hnp_div.eventually (gt_mem_nhds one_lt_two),
    (tendsto_log_pow_div_rpow_zero 2 zero_lt_one).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 128 by norm_num)),
    hp_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * (k + 1 : ℝ)) by positivity)),
    herr_z.eventually (gt_mem_nhds
      (show 0 < ε / 6 by positivity))] with n ⟨hr0, hr14, hpir⟩ hn hL64 hfn hfp hlo hhi hlog2n hps herr
  have hn0 := hn_pos4 hn; have hp_eq : π * (r_lo n) ^ 2 = (p99Log k n - A) / n := by rw [eq_div_iff hn0.ne']; linarith
  exact p99_lower_tail_step hk hn hA hεA hr0 hr14 (le_trans (le_max_left _ _) hL64) hpir hfn hfp hlo hhi
    (by simpa [rpow_one] using hlog2n) (hp_eq.symm ▸ hps) (hp_eq.symm ▸ herr)
private lemma p99_mul_p_le_one {a k : ℕ} {p_lo p_hi : ℝ} (ha : a ≤ k +
    10) (hplh : p_lo ≤ p_hi) (hp0 : 0 ≤ p_lo) (hkp2 : ↑(k + 10) * p_hi ≤ 1) : ↑a * p_lo ≤ 1 :=
  (mul_le_mul (by exact_mod_cast ha) hplh hp0 (cast_nonneg _)).trans hkp2
private lemma p99_four_nphi_pow_le {n j k : ℕ} {p_hi L : ℝ} (hj : j ≤ k -
    1) (hL2 : 1 ≤ L) (hp0 : 0 ≤ p_hi) (hnp_hi : ↑n * p_hi ≤ 2 * L) : (4 * (↑n * p_hi)) ^ j ≤ (8 * L) ^ (k - 1) :=
  (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
private lemma p99_cutHalo_B1 {n k : ℕ} (hk : 1 ≤ k) (hn : 100 * k + 100 ≤ n) {A r_lo r_hi d₁ : ℝ} (hLpos : 0 < log
    ↑n) (hL2 : (1 : ℝ) ≤ log ↑n) (hd₁0 : 0 < d₁) (hd₁_le : d₁ ≤ r_lo / 400) (hr_lh : r_lo ≤ r_hi) (hr_sm4 : r_hi < 1 /
    4) (hnp_hi_le : ↑n * (π * r_hi ^ 2) ≤ 2 * log ↑n) (hkp2 : ↑(k + 10) * (π * r_hi ^ 2) ≤ 1) (hnd1sq : ↑n * (π * d₁ ^
    2) = π / log ↑n ^ (1 / 2 : ℝ)) (hnd1_le1 : ↑n * (π * d₁ ^ 2) ≤ 1) (hexp_nplo : exp (-↑n * (π * r_lo ^
    2)) = (↑n)⁻¹ * (log ↑n ^ (k - 1))⁻¹ * exp A) : ((rggMeasure n) {X | cutCase1Pred k d₁ r_lo r_hi X}).toReal ≤ (↑k *
    π * (8 : ℝ) ^ (k - 1) * exp (A + 2)) / log ↑n ^ (1 / 2 : ℝ) := by
  set L := log ↑n; have hn0 := hn_pos100 hn
  set p_lo := π * r_lo ^ 2; set p_hi := π * r_hi ^ 2; have hrl0 : 0 < r_lo := by linarith [hd₁0, hd₁_le]
  have hplh : p_lo ≤ p_hi := (by dsimp [p_lo, p_hi]; gcongr); have hpl1 : p_lo ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ ↑(k + 10) := by exact_mod_cast (by omega : 1 ≤ k + 10)
    linarith [(one_mul p_hi).symm.trans_le (mul_le_mul_of_nonneg_right hk1 (by positivity))]
  refine (rgg_cutHalo_case1_prob_le hk hd₁0 (by linarith [hd₁0, hd₁_le]) hr_lh hr_sm4).trans <|
    (sum_le_sum (g := fun _ => (π * (8 : ℝ) ^ (k - 1) * exp (A + 2)) / L ^ (1 / 2 : ℝ)) fun j hj => ?_).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul]; ring)
  have hjlt := mem_range.mp hj
  have hpow : (1 - (p_lo - π * d₁ ^ 2)) ^ (n - (j + 2)) ≤ (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (A + 2) := by
    have hp0 : 0 ≤ p_lo - π * d₁ ^ 2 := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₁0.le
      (by linarith [hd₁_le]) 2) pi_pos.le)
    have hjp := p99_mul_p_le_one (by omega : j + 2 ≤ k + 10) hplh (by positivity) hkp2
    have hsub : -(↑(n - (j + 2)) * (p_lo - π * d₁ ^ 2)) ≤ -↑n * p_lo + 2 + 0 := by
      have hnd_sub := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n (j + 2) : (↑(n - (j + 2)) : ℝ) ≤ n)
        (by positivity : 0 ≤ π * d₁ ^ 2)
      rw [show -(↑(n - (j + 2)) * (p_lo - π * d₁ ^ 2)) = -↑n * p_lo + ↑(j + 2) * p_lo + ↑(n - (j + 2)) * (π * d₁ ^ 2) by
        rw [cast_sub (by omega)]; push_cast; ring]; linarith
    exact (p99_one_sub_tail_bound hp0 (by linarith [show 0 ≤ π * d₁ ^ 2 by positivity]) hexp_nplo hsub).trans_eq
      (by rw [exp_zero, mul_one])
  have h8j := p99_four_nphi_pow_le (by omega : j ≤ k - 1) hL2 (by positivity) hnp_hi_le; rw [mul_assoc 4 π _]
  calc _ ≤ ↑n ^ (j + 2) * ((π * d₁ ^ 2) * (4 * p_hi) ^ j * ((↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (A + 2))) := by gcongr
    _ = (↑n * (π * d₁ ^ 2)) * (4 * (↑n * p_hi)) ^ j * (L ^ (k - 1))⁻¹ * exp (A + 2) :=
          by rw [pow_add, sq, mul_pow, mul_pow]; field_simp; ring
    _ ≤ (π / L ^ (1 / 2 : ℝ)) * (8 * L) ^ (k - 1) * (L ^ (k - 1))⁻¹ * exp (A + 2) := by rw [hnd1sq]; gcongr
    _ = _ := by rw [mul_pow]; field_simp
private lemma p99_cutHalo_B2 {n k : ℕ} (hk : 1 ≤ k) (hn : 100 * k + 100 ≤ n) {A r_lo r_hi d₁ : ℝ} (hLpos : 0 < log
    ↑n) (hL2 : (1 : ℝ) ≤ log ↑n) (hd₁0 : 0 < d₁) (hd₁eq : d₁ = log ↑n ^ (-(1 / 4 : ℝ)) / sqrt ↑n) (hd₁_le : d₁ ≤ r_lo /
    400) (hr_lh : r_lo ≤ r_hi) (hr_sm4 : r_hi < 1 / 4) (hrlo_ge : log ↑n ^ (1 / 2 : ℝ) / (4 * sqrt
    ↑n) ≤ r_lo) (hnp_lo_le : ↑n * (π * r_lo ^ 2) ≤ 2 * log ↑n) (hnp_hi_le : ↑n * (π * r_hi ^ 2) ≤ 2 * log
    ↑n) (hkp2 : ↑(k + 10) * (π * r_hi ^ 2) ≤ 1) (hexp_nplo : exp (-↑n * (π * r_lo ^ 2)) = (↑n)⁻¹ * (log ↑n ^ (k -
    1))⁻¹ * exp A) : ((rggMeasure n) {X | cutCase2Pred k d₁ r_lo r_hi X}).toReal ≤ (2 * ↑k * (8 : ℝ) ^ (k - 1) *
    exp (A + 1)) * (log ↑n ^ 1 * exp (-(1 / 80 : ℝ) * log ↑n ^ (1 / 4 : ℝ))) := by
  set L := log ↑n; have hn0 := hn_pos100 hn
  set p_lo := π * r_lo ^ 2; set p_hi := π * r_hi ^ 2; have hrl0 : 0 < r_lo := by linarith [hd₁0, hd₁_le]
  have hplh : p_lo ≤ p_hi := (by dsimp [p_lo, p_hi]; gcongr); have hpl1 : 2 * p_lo ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ ↑(k + 10) := by exact_mod_cast (by omega : 2 ≤ k + 10)
    linarith [mul_le_mul hk2 hplh (by positivity) (by positivity)]
  refine (rgg_cutHalo_case2_prob_le hk hd₁0 hd₁_le hr_lh hr_sm4).trans <| (sum_le_sum (g := fun _ => (2 * (8 : ℝ) ^ (k -
    1) * exp (A + 1)) * (L ^ 1 * exp (-(1 / 80 : ℝ) * L ^ (1 / 4 : ℝ)))) fun j hj => ?_).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul]; ring)
  have hjlt := mem_range.mp hj
  have hpow : (1 - (p_lo + 1 / 10 * r_lo * d₁)) ^ (n - (j + 2)) ≤ (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (A + 1) *
    exp (-(1 / 80 : ℝ) * L ^ (1 / 4 : ℝ)) := by
    have hp1 : p_lo + 1 / 10 * r_lo * d₁ ≤ 1 := by
      have hrd : r_lo * d₁ ≤ r_lo ^ 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [hd₁_le] : d₁ ≤ r_lo) hrl0.le).trans_eq (sq r_lo).symm
      have hpir : 1 / 10 * r_lo * d₁ ≤ p_lo := (mul_assoc _ _ _).trans_le
        ((mul_le_mul_of_nonneg_left hrd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith [pi_gt_three])
        (sq_nonneg r_lo)))
      linarith [show 0 ≤ p_lo by positivity]
    have hnk : ↑n / (2 : ℝ) ≤ ↑(n - (j + 2)) := by
      have h := (cast_le (α := ℝ)).mpr (by omega : 2 * (j + 2) ≤ n); push_cast at h
      rw [cast_sub (by omega)]; push_cast; linarith
    have hrd : 1 / 4 * L ^ (1 / 4 : ℝ) / ↑n ≤ r_lo * d₁ := (show _ = (L ^ (1 / 2 : ℝ) / (4 * sqrt ↑n)) * d₁ by
      have h1' : L ^ (1 / 2 : ℝ) * L ^ (-(1 / 4 : ℝ)) = L ^ (1 / 4 : ℝ) := by rw [← rpow_add hLpos]; norm_num
      rw [hd₁eq, div_mul_div_comm, h1', mul_assoc, mul_self_sqrt hn0.le]; ring).trans_le (mul_le_mul_of_nonneg_right
        hrlo_ge hd₁0.le)
    have hcr : 1 / 80 * L ^ (1 / 4 : ℝ) ≤ ↑(n - (j + 2)) * (1 / 10 * r_lo * d₁) :=
      (show 1 / 80 * L ^ (1 / 4 : ℝ) = ↑n / 2 * ((1 / 10 : ℝ) * (1 / 4 * L ^ (1 / 4 : ℝ) / ↑n)) by
        field_simp;
        ring).trans_le (mul_le_mul hnk ((mul_le_mul_of_nonneg_left hrd (by norm_num)).trans_eq (by ring))
          (by positivity) (by positivity))
    have hjp := p99_mul_p_le_one (by omega : j + 2 ≤ k + 10) hplh (by positivity) hkp2; push_cast at hjp
    have hsub : -(↑(n - (j + 2)) * (p_lo + 1 / 10 * r_lo * d₁)) ≤ -↑n * p_lo + 1 + -(1 / 80 : ℝ) * L ^ (1 / 4 :
        ℝ) := by
      have h1 : -(↑(n - (j + 2)) * p_lo) ≤ -↑n * p_lo + 1 := by rw [cast_sub (by omega)]; push_cast; linarith
      linarith
    exact p99_one_sub_tail_bound (by positivity) hp1 hexp_nplo hsub
  have h8j := p99_four_nphi_pow_le (by omega : j ≤ k - 1) hL2 (by positivity) hnp_hi_le; rw [mul_assoc 4 π _]
  calc _ ≤ ↑n ^ (j + 2) * (p_lo * (4 * p_hi) ^ j * ((↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp (A + 1) * exp (-(1 / 80 : ℝ) * L ^
        (1 / 4 : ℝ)))) := by gcongr
    _ = (↑n * p_lo) * (4 * (↑n * p_hi)) ^ j * (L ^ (k - 1))⁻¹ * exp (A + 1) * exp (-(1 / 80 : ℝ) * L ^ (1 / 4 : ℝ))
        := by rw [pow_add, sq, mul_pow, mul_pow]; field_simp; ring
    _ ≤ (2 * L) * (8 * L) ^ (k - 1) * (L ^ (k - 1))⁻¹ * exp (A + 1) * exp (-(1 / 80 : ℝ) * L ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by rw [mul_pow, pow_one]; field_simp
private lemma p99_cutHalo_B3 {n k : ℕ} (hk : 1 ≤ k) (hn : 100 * k + 100 ≤ n) {A r_lo r_hi : ℝ} (hL2 : (1 : ℝ) ≤ log
    ↑n) (hrl0 : 0 < r_lo) (hr_lh : r_lo ≤ r_hi) (hrh_sm : (2 * ↑(520 + k) + 5) * r_hi < 1 / 2) (hnp_lo : ↑n * (π * r_lo
    ^ 2) = p99Log k n - A) (hnp_lo_ge : (1 / 2 : ℝ) * log ↑n ≤ ↑n * (π * r_lo ^ 2)) (hnp_hi_le : ↑n * (π * r_hi ^
    2) ≤ 2 * log ↑n) (hkp2 : ↑(k + 10) * (π * r_hi ^ 2) ≤ 1) : ((rggMeasure n) {X | cutCase3Pred k ↑(520 + k) r_lo r_hi
    X}).toReal ≤ (30 * ↑k * ((↑(520 + k) + 2) ^ 2 * 2) ^ (k + 5) * exp (A + 2)) * ((log ↑n) ^ (k + 5) / (n : ℝ) ^ (1 /
    4000 : ℝ)) := by
  set L := log ↑n; have hn0 := hn_pos100 hn; set R : ℝ := ↑(520 + k)
  set p_lo := π * r_lo ^ 2; set p_hi := π * r_hi ^ 2; have hplh : p_lo ≤ p_hi := by dsimp [p_lo, p_hi]; gcongr
  have hR1 : 1 ≤ R := by dsimp [R]; exact_mod_cast (by omega : 1 ≤ 520 + k)
  refine (rgg_cutHalo_case3_prob_le hk hR1 hrl0 hr_lh hrh_sm).trans <|
    (sum_le_sum fun m hm => sum_le_sum (g := fun _ => (6 * ((R + 2) ^ 2 * 2) ^ (k + 5) * exp (A + 2)) * (L ^ (k + 5) /
      (n : ℝ) ^ (1 / 4000 : ℝ))) fun j hj => ?_).trans_eq
      (by simp_rw [sum_const, card_range, Nat.card_Icc, nsmul_eq_mul]; norm_num; ring)
  have hm26 := Finset.mem_Icc.mp hm; have hjlt := mem_range.mp hj; let c3 : ℝ := 1 + 1 / 2000
  have hc30 : 0 ≤ c3 := by dsimp [c3]; positivity
  have hpow : (1 - c3 * p_lo) ^ (n - (m + j)) ≤ (↑n)⁻¹ * ((n : ℝ) ^ (1 / 4000 : ℝ))⁻¹ * exp (A + 2) := by
    have hmj1 : ↑(m + j) * p_lo ≤ 1 :=
      (mul_le_mul (by exact_mod_cast (by omega : m + j ≤ k + 10)) hplh (by positivity) (by positivity)).trans hkp2
    have hmj : ↑(m + j) * (c3 * p_lo) ≤ 2 := by linarith [mul_le_mul_of_nonneg_left hmj1 hc30,
      (by dsimp [c3]; norm_num : c3 * 1 ≤ 2), mul_left_comm ↑(m + j) c3 p_lo]
    have hexp_le : -↑(n - (m + j)) * (c3 * p_lo) ≤ (-L + -(1 / 4000 : ℝ) * L) + (A + 2) := by
      dsimp [p99Log, L, c3] at hnp_lo hnp_lo_ge hmj ⊢; rw [cast_sub (by omega)]
      linarith [mul_nonneg (cast_nonneg (k - 1)) (log_nonneg hL2)]
    have h1p1 : c3 * p_lo ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ m + j) : (2 : ℝ) ≤ ↑(m + j))
        (mul_nonneg hc30 (by positivity : 0 ≤ p_lo))]
    exact ((one_sub_pow_le_exp (mul_nonneg hc30 (by positivity)) h1p1 _).trans (exp_le_exp.mpr (by
      rw [← neg_mul]; exact hexp_le) : _ ≤ exp ((-L + -(1 / 4000 : ℝ) * L) + (A + 2)))).trans_eq (by
        rw [exp_add, exp_add, exp_neg, exp_log hn0, show -(1 / 4000 : ℝ) * L = -(L * (1 / 4000 : ℝ)) by ring, exp_neg,
          ← rpow_def_of_pos hn0])
  have hfac : ((R + 2) ^ 2 * (↑n * p_hi)) ^ (m + j - 1) ≤ ((R + 2) ^ 2 * 2 * L) ^ (k + 5) :=
    (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hnp_hi_le (sq_nonneg _)).trans_eq (by ring)) _).trans
      (pow_le_pow_right₀ (by linarith [(one_le_pow₀ (by linarith) : (1 : ℝ) ≤ (R + 2) ^ 2),
        mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ (R + 2) ^ 2 * 2)]) (by omega))
  rw [mul_assoc c3 π _]
  calc _ ≤ 6 * (n : ℝ) ^ (m + j) * (π * ((R + 2) * r_hi) ^ 2) ^ (m + j - 1) * ((↑n)⁻¹ * ((n : ℝ) ^ (1 / 4000 : ℝ))⁻¹
        * exp (A + 2)) := by gcongr
    _ = 6 * ((R + 2) ^ 2 * (↑n * p_hi)) ^ (m + j - 1) * ((n : ℝ) ^ (1 / 4000 : ℝ))⁻¹ * exp (A + 2) := by
        rw [show π * ((R + 2) * r_hi) ^ 2 = (R + 2) ^ 2 * p_hi by dsimp [p_hi]; ring,
          (by rw [← pow_succ']; congr 1; omega : (n : ℝ) ^ (m + j) = (n : ℝ) * ↑n ^ (m + j - 1)),
          (by rw [← mul_pow]; congr 1; ring : ((R + 2) ^ 2 * (↑n * p_hi)) ^ (m + j - 1) =
            (n : ℝ) ^ (m + j - 1) * ((R + 2) ^ 2 * p_hi) ^ (m + j - 1))]; field_simp
    _ ≤ 6 * ((R + 2) ^ 2 * 2 * L) ^ (k + 5) * ((n : ℝ) ^ (1 / 4000 : ℝ))⁻¹ * exp (A + 2) := by gcongr
    _ = _ := by rw [mul_pow, div_eq_mul_inv]; ring
private lemma cutEpsR_bounds (k : ℕ) : ↑(cutB0 k + 400) ^ 2 * cutEpsR k < 1 ∧ (2 * ↑(520 + k) + 5) ^ 2 * cutEpsR
    k < (1 / 2 : ℝ) ^ 2 ∧ cutEpsR k < (1 / 4000 : ℝ) ^ 2 ∧ ↑(k + 10) * (2 * cutEpsR k) ≤ 1 := by
  set R2 : ℝ := (2 * ↑(520 + k) + 5) ^ 2; set B4 : ℝ := ↑(cutB0 k + 4000) ^ 2
  have hR2 := sq_nonneg (2 * ↑(520 + k) + 5 : ℝ); have hB4 := sq_nonneg (cutB0 k + 4000 : ℝ);
  have hk10 : (0 : ℝ) < ↑k + 10 := by positivity
  have hB : ↑(cutB0 k + 400) ^ 2 ≤ B4 := by dsimp [B4]; gcongr; norm_num
  have h4k : (4000 : ℝ) ^ 2 ≤ B4 := by dsimp [B4]; gcongr; exact_mod_cast Nat.le_add_left 4000 _
  have h1 : 2 * ↑(k + 10) ≤ 16 * (↑k + 10 : ℝ) := by push_cast; linarith [(cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold cutEpsR
  · rw [mul_one_div, div_lt_one (by positivity)]; linarith
  · rw [mul_one_div, div_lt_iff₀ (by positivity)]; change R2 < _; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
private lemma p99_cutHalo_B4 {n k : ℕ} (hk : 1 ≤ k) (hn : 100 * k + 100 ≤ n) {A r_lo
    r_hi : ℝ} (hL_ge2M : (2000000 : ℝ) ≤ log ↑n) (hL_gecM : (10000 : ℝ) / cutCM k ≤ log
    ↑n) (hrl0 : 0 < r_lo) (hrl_sm4000 : r_lo < 1 / 4000) (hr_lh : r_lo ≤ r_hi) (hr_rat : r_hi ≤ (101 / 100 : ℝ) *
    r_lo) (hrhi_sq_le : r_hi ^ 2 ≤ cutEpsR k) (hnp_lo : ↑n * (π * r_lo ^ 2) = p99Log k n - A) (hnp_lo_ge : (1 / 2 : ℝ) *
    log ↑n ≤ ↑n * (π * r_lo ^ 2)) : ((rggMeasure n) {X | cutCase4Pred k r_lo r_hi X}).toReal ≤ (1 / 2 : ℝ) ^ (n / 4) +
    exp (-(cutCM k / 2) * ↑n) + (cutM4500 k * exp (2 * A)) / (n : ℝ) := by
  set L := log ↑n; have hn0 := hn_pos100 hn; have hLpos : 0 < L := by linarith
  set R : ℝ := ↑(520 + k); set M : ℕ := 4520 + k; have hcM_pos : 0 < cutCM k := by unfold cutCM; positivity
  set p_lo := π * r_lo ^ 2; set K : ℕ := Nat.ceil (25 / r_lo); have hK_lo : 25 / r_lo ≤ ↑K := Nat.le_ceil _
  have hK_hi : ↑K ≤ 26 / r_lo := by
    have hcl := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 25 / r_lo)
    linarith [(one_le_div hrl0).mpr (by linarith : r_lo ≤ 1), show 25 / r_lo + 1 / r_lo = 26 / r_lo by ring]
  have hK_big : 16 * (2 * M + 1) ^ 2 * k + 4 * M + 400 < K := by
    set B0 : ℕ := cutB0 k + 400; have h1 := (cutEpsR_bounds k).1; change (B0 : ℝ) ^ 2 * cutEpsR k < 1 at h1
    have hsq : (B0 : ℝ) ^ 2 < (25 / r_lo) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hrl0)]
      exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hrl0.le hr_lh 2).trans hrhi_sq_le) (sq_nonneg _)).trans_lt
        (h1.trans_le (by norm_num))
    exact_mod_cast (p99_lt_of_sq (by positivity) hsq).trans_le hK_lo
  have hKsq_raw : (K : ℝ) ^ 2 ≤ 676 * π * ↑n / (↑n * p_lo) := by
    have h1 := pow_le_pow_left₀ (by positivity) hK_hi 2; rw [div_pow] at h1; norm_num at h1
    rwa [show (676 : ℝ) / r_lo ^ 2 = 676 * π * ↑n / (↑n * p_lo) by dsimp [p_lo]; field_simp] at h1
  have hKsq_bd : (K : ℝ) ^ 2 ≤ 1352 * π * ↑n / L := hKsq_raw.trans <|
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hnp_lo_ge).trans_eq (by ring)
  have hnum315 : 1352 * π * ↑n ≤ 4259 * ↑n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_lt_d2.le (by positivity)) hn0.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hn0.le)
  have hKsq_n10 : (K : ℝ) ^ 2 ≤ (n : ℝ) / 10 := hKsq_bd.trans <| by
    have hden : 4259 * ↑n * 10 ≤ ↑n * L :=
      (by ring : 4259 * (n : ℝ) * 10 = (n : ℝ) * 42590) ▸ mul_le_mul_of_nonneg_left (by linarith only [hL_ge2M]) hn0.le
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hnum315 (by norm_num : (0 : ℝ) ≤ 10), hden]
  have hKsq_cM : ↑K ^ 2 ≤ (cutCM k / 2) * ↑n := hKsq_bd.trans <| by
    have hcML : 10000 ≤ cutCM k * L := ((div_le_iff₀ hcM_pos).mp hL_gecM).trans_eq (mul_comm _ _)
    have hden : 5000 * ↑n ≤ ((cutCM k / 2) * ↑n) * L := by
      rw [mul_assoc, mul_left_comm (cutCM k / 2) ↑n L, mul_comm (5000 : ℝ)];
      exact mul_le_mul_of_nonneg_left (by linarith only [hcML]) hn0.le
    rw [div_le_iff₀ hLpos];
    linarith only [hnum315, hden, mul_le_mul_of_nonneg_right (by norm_num : (4259 : ℝ) ≤ 5000) hn0.le]
  refine (rgg_cutHalo_case4_prob_le hk (by omega) rfl hrl0 hrl_sm4000 hr_rat hK_lo hK_hi hK_big).trans
    (add_le_add (add_le_add ?_ ?_) ?_)
  · have hKnat : 10 * K ^ 2 ≤ n := by exact_mod_cast (show ((10 * K ^ 2 : ℕ) : ℝ) ≤ ↑n by push_cast; linarith)
    rw [← pow_add, show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, inv_pow, ← pow_mul,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, mul_inv_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · change (2 : ℝ) ^ K ^ 2 * (1 - cutCM k) ^ n ≤ exp (-(cutCM k / 2) * ↑n)
    have hcM1 : cutCM k ≤ 1 := by
      unfold cutCM; rw [div_le_one (by positivity)]
      linarith [(one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * (4520 + k) + 1)) : (1 : ℝ) ≤ ↑(2 *
        (4520 + k) + 1) ^ 2)]
    have h2e : (2 : ℝ) ^ K ^ 2 ≤ exp (↑K ^ 2) := by
      rw [← rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; push_cast;
      exact exp_le_exp.mpr (mul_le_of_le_one_left (sq_nonneg _) (by linarith [log_two_lt_d9]))
    rw [show cutCM k / 2 * ↑n = (1 / 2 : ℝ) * (cutCM k * ↑n) by ring] at hKsq_cM
    exact (mul_le_mul h2e (one_sub_pow_le_exp hcM_pos.le hcM1 n) (pow_nonneg (sub_nonneg.mpr hcM1) n) (exp_nonneg
      _)).trans <|
      (by rw [← exp_add, mul_comm (n : ℝ), sub_eq_add_neg] :
        exp (↑K ^ 2) * exp (-(↑n * cutCM k)) = exp (↑K ^ 2 - cutCM k * ↑n)).trans_le <|
      exp_le_exp.mpr (by rw [show -(cutCM k / 2) * ↑n = -(1 / 2 : ℝ) * (cutCM k * ↑n) by ring]; linarith)
  · have hKpos : (0 : ℝ) < ↑K := cast_pos.mpr (by omega)
    have h4500_le1 : (4500 : ℝ) / ↑K ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hKpos)).mpr
      (by rw [sq]; exact_mod_cast (by omega : 4500 ≤ K).trans (le_mul_self K))
    have h4500_ge : 2 * L - 2 * A ≤ ↑n * ((4500 : ℝ) / ↑K ^ 2) := by
      have hKraw := (le_div_iff₀ (by linarith only [hnp_lo_ge, hLpos] : 0 < ↑n * p_lo)).mp hKsq_raw
      have hpi_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_lt_d2.le
        (by norm_num : (0 : ℝ) ≤ 676)) hn0.le
      have hLA : L - A ≤ ↑n * p_lo := by
        dsimp [p99Log, L] at hnp_lo ⊢
        linarith only [hnp_lo, mul_nonneg (cast_nonneg (k - 1)) (log_nonneg (by linarith only [hL_ge2M]))]
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hKpos)]
      linarith only [hKraw, hpi_le,
        mul_le_mul_of_nonneg_right (by linarith only [hLA] : 2 * (L - A) ≤ 2 * (↑n * p_lo)) (sq_nonneg ↑K)]
    have hpow : (1 - (4500 : ℝ) / ↑K ^ 2) ^ n ≤ exp (2 * A) / ↑n ^ 2 :=
      (one_sub_pow_le_exp (by positivity) h4500_le1 n).trans <|
      (exp_le_exp.mpr (by linarith : -(↑n * ((4500 : ℝ) / ↑K ^ 2)) ≤ -(2 * L - 2 * A))).trans_eq (by
        rw [show -(2 * L - 2 * A) = 2 * A + -(2 * L) by ring, exp_add, exp_neg,
          show 2 * L = log (↑n ^ 2) by rw [log_pow]; push_cast; rfl, exp_log (sq_pos_of_pos hn0), div_eq_mul_inv])
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : ↑K ^ 2 ≤ (n : ℝ)) (cutM4500_nonneg k))
      (pow_nonneg (by positivity) _)).trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hn0.le
        (cutM4500_nonneg k)))).trans_eq (by field_simp)
private lemma toReal_union3_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {A B C D : Set
    α} (h : A ⊆ (B ∪ C) ∪ D) : (μ A).toReal ≤ (μ B).toReal + (μ C).toReal + (μ D).toReal := by
  have h1 : μ B + μ C ≠ ⊤ := add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have htr := toReal_mono (add_ne_top.mpr ⟨h1, measure_ne_top _ _⟩) ((measure_mono h).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
  rwa [toReal_add h1 (measure_ne_top _ _), toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
private noncomputable abbrev cutHaloBound (k n : ℕ) (A : ℝ) : ℝ := (↑k * π * (8 : ℝ) ^ (k - 1) * exp (A + 2)) / (log ↑n)
  ^ (1 / 2 : ℝ) + (2 * ↑k * (8 : ℝ) ^ (k - 1) * exp (A + 1)) * ((log ↑n) ^ 1 * exp (-(1 / 80 : ℝ) * (log ↑n) ^ (1 /
  4 : ℝ))) + (30 * ↑k * ((↑(520 + k) + 2) ^ 2 * 2) ^ (k + 5) * exp (A + 2)) * ((log ↑n) ^ (k + 5) / (n : ℝ) ^ (1 /
  4000 : ℝ)) + ((1 / 2 : ℝ) ^ (n / 4) + exp (-(cutCM k / 2) * ↑n) + (cutM4500 k * exp (2 * A)) / ↑n)
private lemma p99_cutHalo_step {n k : ℕ} (hk : 1 ≤ k) (hn : 100 * k + 100 ≤ n) {A r_lo r_hi : ℝ} (hA : 2 ≤ A)
    (hrl0 : 0 < r_lo) (hrh0 : 0 < r_hi) (hLbig : max 2000000 (max (10000 / cutCM k) (1000 * A + 100)) ≤ log ↑n)
    (hpir_lo : π * ↑n * r_lo ^ 2 = p99Log k n - A) (hpir_hi : π * ↑n * r_hi ^ 2 = p99Log k n + A) (hlo_ge : (1 /
    2 : ℝ) < (p99Log k n - A) / log ↑n) (hlo_le : (p99Log k n - A) / log ↑n < 2) (hhi_le : (p99Log k n + A) / log
    ↑n < 2) (hrat : ((p99Log k n + A) / log ↑n) / ((p99Log k n - A) / log ↑n) < (101 / 100 : ℝ) ^ 2) (hln_sm : log ↑n /
    ↑n < cutEpsR k) : ((rggMeasure n) {X | cutHaloPred k r_lo r_hi X}).toReal ≤ cutHaloBound k n A := by
  set L := log ↑n; have := rggMeasure_isProbabilityMeasure n
  set R : ℝ := ↑(520 + k); set M : ℕ := 4520 + k; have hn0 := hn_pos100 hn
  have hL_ge50k : (2000000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbig
  have hL_gecM : 10000 / cutCM k ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hL_A : 1000 * A + 100 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hLpos : 0 < L := (by linarith only [hL_ge50k]); set p_lo := π * r_lo ^ 2; set p_hi := π * r_hi ^ 2
  have hnp_lo : ↑n * p_lo = p99Log k n - A := by dsimp [p_lo]; linarith only [hpir_lo]
  have hnp_hi : ↑n * p_hi = p99Log k n + A := by dsimp [p_hi]; linarith only [hpir_hi]
  have hnp_lo_ge : 1 / 2 * L ≤ ↑n * p_lo := by rw [hnp_lo]; exact ((lt_div_iff₀ hLpos).mp hlo_ge).le
  have hnp_lo_le : ↑n * p_lo ≤ 2 * L := by rw [hnp_lo]; exact ((div_lt_iff₀ hLpos).mp hlo_le).le
  have hnp_hi_le : ↑n * p_hi ≤ 2 * L := by rw [hnp_hi]; exact ((div_lt_iff₀ hLpos).mp hhi_le).le
  have hr_lh : r_lo ≤ r_hi := p99_le_of_sq hrh0.le <| le_of_mul_le_mul_left (a := π * ↑n) (by
    rw [mul_assoc, mul_assoc, mul_left_comm π, mul_left_comm π, hnp_lo, hnp_hi]; linarith only [hA]) (by positivity)
  have hr_rat : r_hi ≤ 101 / 100 * r_lo := by
    have hrat' : (↑n * p_hi) / (↑n * p_lo) ≤ (101 / 100 : ℝ) ^ 2 := by
      rw [show (↑n * p_hi) / (↑n * p_lo) = ((p99Log k n + A) / L) / ((p99Log k n - A) / L)
        by rw [hnp_hi, hnp_lo]; field_simp]; exact hrat.le
    have hm := (div_le_iff₀ (by linarith only [hnp_lo_ge, hLpos] : 0 < ↑n * p_lo)).mp hrat'; dsimp [p_hi, p_lo] at hm
    exact p99_le_of_sq (by positivity) (le_of_mul_le_mul_left
      (by linarith only [hm] : (π * ↑n) * r_hi ^ 2 ≤ (π * ↑n) * (101 / 100 * r_lo) ^ 2) (by positivity))
  have hp_hi_le : p_hi ≤ 2 * cutEpsR k := (by rw [mul_div_assoc', le_div_iff₀ hn0];
                                              linarith only [hnp_hi_le] : p_hi ≤ 2 * (L / ↑n)).trans
                                                (by linarith only [hln_sm])
  have hrhi_sq : r_hi ^ 2 ≤ cutEpsR k := by
    dsimp [p_hi] at hp_hi_le;
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [pi_gt_three] : (2 : ℝ) ≤ π) (sq_nonneg r_hi), hp_hi_le]
  have hrh_sm : (2 * R + 5) * r_hi < 1 / 2 := p99_lt_of_sq (by norm_num)
    (by dsimp [R]; rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left hrhi_sq (sq_nonneg _)).trans_lt (cutEpsR_bounds k).2.1)
  have hr_sm4 : r_hi < 1 / 4 := by
    have hR1 : 1 ≤ R := by dsimp [R]; exact_mod_cast (by omega : 1 ≤ 520 + k)
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [hR1] : (2 : ℝ) ≤ 2 * R + 5) hrh0.le, hrh_sm]
  have hrl_sm4000 : r_lo < 1 / 4000 :=
    p99_lt_of_sq (by norm_num) ((pow_le_pow_left₀ hrl0.le hr_lh 2).trans_lt (hrhi_sq.trans_lt (cutEpsR_bounds k).2.2.1))
  set d₁ := L ^ (-(1 / 4 : ℝ)) / sqrt n; have hd₁0 : 0 < d₁ := by positivity
  have ⟨hrlo_sq, hrlo_ge⟩ := p99_rlo_ge hn0 hLpos hrl0 hnp_lo_ge
  have hd₁_le : d₁ ≤ r_lo / 400 := p99_le_of_sq (by positivity) <| by
    dsimp [d₁]; rw [div_pow, div_pow, sq_sqrt hn0.le, sq, ← rpow_add hLpos,
      show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    have hneg1 : L ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [rpow_neg hLpos.le]; exact inv_le_one_of_one_le₀ (one_le_rpow (by linarith only [hL_ge50k]) (by norm_num))
    have hstep : 1 / (n : ℝ) ≤ (L / (8 * n)) / 400 ^ 2 := by
      rw [div_div, div_le_div_iff₀ hn0 (by positivity)];
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hL_ge50k] : (8 * 400 ^ 2 : ℝ) ≤ L) hn0.le]
    exact ((div_le_div_of_nonneg_right hneg1 hn0.le).trans hstep).trans (div_le_div_of_nonneg_right hrlo_sq
      (by positivity))
  let E1 : Set (Cfg n) := {X | cutCase1Pred k d₁ r_lo r_hi X}; let E2 : Set (Cfg n) := {X | cutCase2Pred k d₁ r_lo r_hi
    X}
  let E3 : Set (Cfg n) := {X | cutCase3Pred k R r_lo r_hi X}; let E4 : Set (Cfg n) := {X | cutCase4Pred k r_lo r_hi X}
  have hsub4 : {X : Cfg n | cutHaloPred k r_lo r_hi X} ⊆ ((E1 ∪ E2) ∪ E3) ∪ E4 := by
    rintro X ⟨K', S, hK', hSK', hS2, hSn, hconn, hsep, hKcl⟩; obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v₀, hv₀_er, hv₀_max⟩ := exists_max_image (S.erase u₀) (fun v => dist (X u₀) (X v))
      (card_pos.mp (by rw [card_erase_of_mem hu₀]; omega))
    have hv₀ : v₀ ∈ S := mem_of_mem_erase hv₀_er; have huv₀ : u₀ ≠ v₀ := (ne_of_mem_erase hv₀_er).symm
    have hall : ∀ w ∈ S, dist (X u₀) (X w) ≤ dist (X u₀) (X v₀) := fun w hw =>
      if hwu : w = u₀ then by subst hwu; simp only [dist_self, dist_nonneg] else hv₀_max w (mem_erase.mpr ⟨hwu, hw⟩)
    by_cases h1 : dist (X u₀) (X v₀) ≤ d₁
    · exact Or.inl (Or.inl (Or.inl ⟨K', S, hK', hSK', ⟨u₀, hu₀, v₀, hv₀, huv₀, h1, fun w hw => (hall w hw).trans h1⟩,
      hsep, hKcl⟩))
    by_cases h2 : dist (X u₀) (X v₀) ≤ r_lo / 400
    · exact Or.inl (Or.inl (Or.inr ⟨K', S, hK', hSK', ⟨u₀, hu₀, v₀, hv₀, huv₀, not_le.mp h1, h2, hall⟩, hsep, hKcl⟩))
    by_cases h3 : dist (X u₀) (X v₀) ≤ R * r_lo
    · exact Or.inl (Or.inr ⟨K', S, hK', hSK', ⟨u₀, hu₀, v₀, hv₀, not_le.mp h2,
        fun w hw => by rw [dist_comm]; exact (hall w hw).trans h3⟩, hsep, hKcl⟩)
    exact Or.inr ⟨K', S, hK', hSK', hS2, hSn, hconn, ⟨u₀, hu₀, v₀, hv₀, not_le.mp h3⟩, hsep⟩
  have hexp_nplo : exp (-↑n * p_lo) = (↑n)⁻¹ * (L ^ (k - 1))⁻¹ * exp A := by
    simpa only [sub_eq_add_neg, neg_neg] using p99_exp_neg_np hn0 hLpos (c := -A) (by linarith only [hnp_lo])
  have hkp2 : ↑(k + 10) * p_hi ≤ 1 :=
    (mul_le_mul_of_nonneg_left hp_hi_le (cast_nonneg _)).trans (cutEpsR_bounds k).2.2.2
  have hnd1sq : ↑n * (π * d₁ ^ 2) = π / L ^ (1 / 2 : ℝ) := by
    dsimp [d₁]; rw [div_pow, sq_sqrt hn0.le, sq, ← rpow_add hLpos,
      show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hLpos.le]; field_simp
  have hnd1_le1 : ↑n * (π * d₁ ^ 2) ≤ 1 := (hnd1sq ▸ div_le_one (rpow_pos_of_pos hLpos
    _)).mpr (p99_le_of_sq (rpow_nonneg hLpos.le _) (by
    rw [sq (L ^ (1 / 2 : ℝ)), ← rpow_add hLpos, add_halves 1, rpow_one];
    linarith only [(sq_le_sq₀ pi_pos.le zero_le_four).mpr (by linarith only [pi_lt_d2]), hL_ge50k]))
  have hL1 : 1 ≤ L := by linarith only [hL_ge50k]
  have hB1 := p99_cutHalo_B1 hk hn hLpos hL1 hd₁0 hd₁_le hr_lh hr_sm4 hnp_hi_le hkp2 hnd1sq hnd1_le1 hexp_nplo
  have hB2 := p99_cutHalo_B2 hk hn hLpos hL1 hd₁0 rfl hd₁_le hr_lh hr_sm4 hrlo_ge hnp_lo_le hnp_hi_le hkp2 hexp_nplo
  have hB3 := p99_cutHalo_B3 hk hn hL1 hrl0 hr_lh hrh_sm hnp_lo hnp_lo_ge hnp_hi_le hkp2
  have hB4 := p99_cutHalo_B4 hk hn hL_ge50k hL_gecM hrl0 hrl_sm4000 hr_lh hr_rat hrhi_sq hnp_lo hnp_lo_ge
  have h12 := (toReal_mono (add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le (μ := rggMeasure
    n) E1 E2)).trans_eq (toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
  have hmu := toReal_union3_le (rggMeasure n) (B := E1 ∪ E2) (C := E3) (D := E4) hsub4; let _ := hL_A
  dsimp [cutHaloBound, L] at hB1 hB2 hB3 hB4 ⊢; linarith only [hmu, h12, hB1, hB2, hB3, hB4]
private lemma penrose99_cutHalo_tendsto_zero {k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : 2 ≤ A) {r_lo r_hi : ℕ → ℝ} (hr_lo : ∀ᶠ
    n : ℕ in atTop, 0 < r_lo n ∧ π * ↑n * (r_lo n) ^ 2 = p99Log k n - A) (hr_hi : ∀ᶠ n : ℕ in atTop, 0 < r_hi n ∧ π *
    ↑n * (r_hi n) ^ 2 = p99Log k n + A) : Tendsto (fun n : ℕ => ((rggMeasure n) {X | cutHaloPred k (r_lo n) (r_hi n)
    X}).toReal) atTop (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ => log ↑n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo_div : Tendsto (fun n : ℕ => (p99Log k n - A) / log ↑n) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using p99_log_ratio_one k (-A)
  have hhi_div := p99_log_ratio_one k A; have hcM_pos : 0 < cutCM k := by unfold cutCM; positivity
  have heps_pos : 0 < cutEpsR k := (by unfold cutEpsR; positivity); set R : ℝ := ↑(520 + k)
  have hb0 : Tendsto (fun n => cutHaloBound k n A) atTop (𝓝 0) := by
    have hb1 := tendsto_const_nhds (x := ↑k * π * (8 : ℝ) ^ (k - 1) * exp (A + 2)).div_atTop ((tendsto_rpow_atTop
      (by positivity : (0 : ℝ) < 1 / 2)).comp hL)
    have hb2 := (p99_log_pow_exp_neg_zero 1 (by positivity : (0 : ℝ) < 1 / 80)
      (by positivity : (0 : ℝ) < 1 / 4)).const_mul (2 * ↑k * (8 : ℝ) ^ (k - 1) * exp (A + 1))
    rw [mul_zero] at hb2
    have hb3 := (tendsto_log_pow_div_rpow_zero (k + 5) (by positivity : (0 : ℝ) < 1 / 4000)).const_mul
      (30 * ↑k * ((R + 2) ^ 2 * 2) ^ (k + 5) * exp (A + 2))
    rw [mul_zero] at hb3
    have hb4a : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n / 4)) atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
        (Filter.tendsto_atTop_atTop.mpr fun b : ℕ => ⟨4 * b, fun n hn => by omega⟩)
    have hb4b : Tendsto (fun n : ℕ => exp (-(cutCM k / 2) * ↑n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < cutCM k / 2))
    have hb4c := tendsto_const_nhds (x := cutM4500 k * exp (2 * A)).div_atTop tendsto_natCast_atTop_atTop
    simpa [cutHaloBound, R] using ((hb1.add hb2).add hb3).add ((hb4a.add hb4b).add hb4c)
  refine squeeze_zero' (Eventually.of_forall fun _ => toReal_nonneg) ?_ hb0
  have hlogn : Tendsto (fun n : ℕ => log ↑n / ↑n) atTop (𝓝 0) := by
    simpa [rpow_one] using tendsto_log_pow_div_rpow_zero 1 zero_lt_one
  filter_upwards [hr_lo, hr_hi, eventually_ge_atTop (100 * k + 100), hL.eventually_ge_atTop (max 2000000 (max (10000 /
    cutCM k) (1000 * A + 100))), hlo_div.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), hlo_div.eventually
    (gt_mem_nhds one_lt_two), hhi_div.eventually (gt_mem_nhds one_lt_two),
    (hhi_div.div hlo_div one_ne_zero).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 1 < (101 / 100 : ℝ) ^ 2)),
    hlogn.eventually (gt_mem_nhds heps_pos)] with n ⟨hrl0, hpir_lo⟩ ⟨hrh0,
    hpir_hi⟩ hn hLbig hlo_ge hlo_le hhi_le hrat hln_sm
  exact p99_cutHalo_step hk hn hA hrl0 hrh0 hLbig hpir_lo hpir_hi hlo_ge hlo_le hhi_le hrat hln_sm
/-- Penrose '99 (`doi:10.1002/(SICI)1098-2418(199909)15:2<145::AID-RSA2>3.0.CO;2-G`): `ℙ(ρ_{n,k} = σ_{n,k}) → 1`. -/
theorem penrose99_kConn_eq_minDegK_tendsto_one (k : ℕ) (hk : 1 ≤ k) : Tendsto (fun n : ℕ => ((rggMeasure n) {X : Fin n →
    Torus2 | minDegKThreshold k X = kConnThreshold k X}).toReal) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set Fk : ℝ := ↑((k - 1).factorial); have hFk_pos : 0 < Fk := cast_pos.mpr (factorial_pos (k - 1))
  let A : ℝ := max 2 (log (12 * (Fk + 1) / ε) + 1); have hA2 : 2 ≤ A := le_max_left _ _
  have hexpA : exp (-A) < ε / (12 * (Fk + 1)) := (exp_lt_exp.mpr
      (by linarith [le_max_right 2 (log (12 * (Fk + 1) / ε) + 1)] : -A < -log (12 * (Fk + 1) / ε))).trans_eq
      (by rw [exp_neg, exp_log (by positivity), inv_div])
  have hexpA_lt : 4 * exp (-A) < ε / 3 := (mul_lt_mul_of_pos_left hexpA (by norm_num)).trans_le (by
    rw [show 4 * (ε / (12 * (Fk + 1))) = ε / (3 * (Fk + 1)) by field_simp; ring]
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith))
  have hexpA_lo : 2 * Fk * exp (-A) < ε / 6 := (mul_le_mul_of_nonneg_left hexpA.le (by positivity)).trans_lt (by
    rw [show 2 * Fk * (ε / (12 * (Fk + 1))) = ε * Fk / (6 * (Fk + 1)) by field_simp; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_pos hε (by positivity : (0 : ℝ) < 6)])
  let r_lo : ℕ → ℝ := fun n => sqrt (max 0 ((p99Log k n + (-A)) / (π * ↑n)))
  let r_hi : ℕ → ℝ := fun n => sqrt (max 0 ((p99Log k n + A) / (π * ↑n)))
  have hr_lo_ev : ∀ᶠ n : ℕ in atTop, 0 < r_lo n ∧ r_lo n < 1 / 4 ∧ π * ↑n * (r_lo n) ^ 2 = p99Log k n - A :=
    (p99_r_sqrt_ev k (-A) (by positivity : (0 : ℝ) < 1 / 4)).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
  have hr_hi_ev := p99_r_sqrt_ev k A (by positivity : (0 : ℝ) < 1 / 2)
  have hev_hi := penrose99_upper_tail_eventually hk hA2 hexpA_lt hr_hi_ev
  have hev_lo := penrose99_lower_tail_eventually hk hA2 hexpA_lo hr_lo_ev
  have hev_ch := (penrose99_cutHalo_tendsto_zero hk hA2 (hr_lo_ev.mono fun _ h => ⟨h.1, h.2.2⟩) (hr_hi_ev.mono fun _ h
    => ⟨h.1, h.2.2⟩)).eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop (k + 2)).and (hr_lo_ev.and (hev_lo.and (hev_hi.and
    hev_ch)))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩; obtain ⟨hkn, hrlo, h1, h2, h3⟩ := hN n hn; have := rggMeasure_isProbabilityMeasure n
  let Eeq : Set (Cfg n) := {X | minDegKThreshold k X = kConnThreshold k X}
  have hsub : Eeqᶜ ⊆ ({X | minDegKThreshold k X ≤ r_lo n} ∪ {X | r_hi n < minDegKThreshold k X}) ∪ {X | cutHaloPred k
    (r_lo n) (r_hi n) X} := fun X hX => if hlo : minDegKThreshold k X ≤ r_lo n then Or.inl (Or.inl
    hlo) else if hhi : r_hi n < minDegKThreshold k X then Or.inl (Or.inr hhi) else Or.inr
    (penrose99_kConn_ne_minDegK_imp_cut_halo hk (by omega : k < n) X hrlo.1.le (not_le.mp hlo) (not_lt.mp hhi) hX)
  have hcompl : 1 - ((rggMeasure n) Eeq).toReal = ((rggMeasure n) Eeqᶜ).toReal := by
    rw [measure_compl (measurableSet_rgg_minDegK_eq_kConn n k) (measure_ne_top (rggMeasure n) _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one one_ne_top, toReal_one]
  have hbd := toReal_union3_le (rggMeasure n) hsub
  have hle1 := (toReal_mono one_ne_top (prob_le_one (μ := rggMeasure n) (s := Eeq))).trans_eq toReal_one
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

end PNP.PenroseKConnectivityBoundaryAndPoissonizeCore
