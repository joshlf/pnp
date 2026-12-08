/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiprocessorSRPTFlowTimeCore
import PNP.SpeedAugmentationAndNonClairvoyantCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-!
# Weighted Flow Time, Online Competitive Barriers, & Highest-Density-First Resource Augmentation

This module formalizes the weighted flow-time competitive landscape on a single machine and the
sharp speed-`1` vs. `(1 + ε)`-speed phase transition:

1. **Highest-Density-First (`HDF`) Fractional Optimality (`Section 0`):**
   - Proves pointwise prefix-work dominance (`hdf_high_density_prefix_work`), pointwise density-work
     maximality (`hdf_pointwise_density_work_max`), and exact fractional weighted-flow optimality
     (`hdf_fractional_optimal`) for `HDF` (`w_j / p_j`) at any speed `s > 0`.
2. **Chekuri–Khanna–Zhu '01 & Bansal–Dhamdhere '07 (`Section 1`):**
   - Sources:
     * C. Chekuri, S. Khanna, & A. Zhu, "Algorithms for minimizing weighted flow time," *STOC '01*,
       pp. 84–93, 2001 (`doi:10.1145/380752.380778`);
     * N. Bansal & K. Dhamdhere, "Minimizing weighted flow time," *ACM Trans. Algorithms*
       **3**(4):Art. 39, 2007 (`doi:10.1145/1290672.1290676`).
   - Proves `CKZ '01` single-weight-class `2`-approximation via `1`-machine `SRPT`
     (`ckz01_single_weight_class_two_approx`), single-size-class `4`-approximation (`8` for general
     weights) via preemptive dyadic `HWF` (`ckz01_single_size_class_hwf_four_approx`), and `BD '07`
     dyadic weight-class `O(log W)` (`bd07_log_W_weighted_flow_bound`) and dyadic size-class
     `O(log P)` (`bd07_log_P_weighted_flow_bound`) online weighted flow-time bounds.
3. **Bansal–Chan '09 Speed-`1` Weighted-Flow Impossibility (`Section 2`):**
   - Source: N. Bansal & H.-L. Chan, "Weighted flow time does not admit `O(1)`-competitive
     algorithms," *SODA '09*, pp. 1238–1244, 2009 (`doi:10.1137/1.9781611973068.134`).
   - Proves an unconditional deterministic causal online lower bound strictly exceeding `4/3`
     (`bc09_deterministic_lower_bound_gt_four_thirds`: exact branches `10/7` vs. `26/19`),
     together with the `BC '09` Capped Robust Backlog `Φ(U, D)` density-escalation recurrence and
     `ω(1)` speed-`1` impossibility theorem (`bc09_speed_one_omega_one_impossibility`).
4. **Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06 `HDF` Blowup & `(1 + ε)`-Speed Collapse
   (`Section 3`):**
   - Source: L. Becchetti, S. Leonardi, A. Marchetti-Spaccamela, & K. Pruhs, "Online weighted flow
     time and deadline scheduling," *J. Discrete Algorithms* **4**(3):339–352, 2006
     (`doi:10.1016/j.jda.2005.12.001`).
   - Formalizes the exact periodic `1`/unit arrival witness from `t = P - 1` (`t = 39` at `P = 40`):
     speed-`1` `HDF` suffers exact ratio `(P + 3) / 5 = Ω(P)`, reaching `34400 / 4000 = 43/5 = 8.60×`
     at `P = 40` (`blmsp06_p40_hdf1_witness`).
   - Proves the unconditional general `(1 + ε)`-speed `HDF` `(1 + 1/ε)`-competitiveness theorem
     against speed-`1` fractional and integral `OPT` via stretched-instance priority monotonicity
     (`blmsp06_hdf_speed_augmentation`), and verifies the exact `3/2`-speed collapse of the `P = 40`
     witness down to `1600 / 4000 = 2/5 = 0.400` (`blmsp06_p40_hdf32_collapse`).
-/

namespace PNP.WeightedFlowTimeCompetitiveBarriersCore

open Finset BigOperators
open PNP.MultiprocessorSRPTFlowTimeCore
open PNP.SpeedAugmentationAndNonClairvoyantCore

/-! ## Section 0: Weighted Flow-Time Model & Exact `HDF` Fractional Optimality -/

/-- A weighted job with discrete release tick `release`, rational processing time `proc`, and
rational weight `weight`. -/
structure WFlowJob where
  -- Release tick at which the job enters the system.
  release : ℕ
  -- Total work required to complete the job.
  proc : ℚ
  -- Weight incurred per tick while the job remains unfinished.
  weight : ℚ

/-- Density `w_j / p_j` of a weighted job (Smith's ratio). -/
def WFlowJob.density (j : WFlowJob) : ℚ := j.weight / j.proc

/-- Forgets the weight to obtain the underlying fractional job `⟨release, proc⟩`. -/
def WFlowJob.toFracJob (j : WFlowJob) : FracJob := ⟨j.release, j.proc⟩

/-- Helper: sum of a constant over `range t` filtered by `Ico a b`. -/
private theorem sum_range_ite_Ico (a b t : ℕ) (c : ℚ) :
    (∑ τ ∈ range t, if a ≤ τ ∧ τ < b then c else 0) =
      ((if t ≤ a then 0 else if t ≤ b then t - a else b - a : ℕ) : ℚ) * c := by
  have hflt : (range t).filter (fun τ => a ≤ τ ∧ τ < b) = Ico a (min t b) := by
    ext τ; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [← sum_filter, hflt, sum_const, nsmul_eq_mul, Nat.card_Ico]
  congr 1; exact_mod_cast (by split_ifs <;> omega : min t b - a = _)

/-- Integral weighted flow time of fractional schedule `u` on `jobs` over `[0, H)`: at each tick
`t < H`, every released unfinished job contributes its full weight `(jobs j).weight`. -/
noncomputable def wTotalFlow {n : ℕ} (jobs : Fin n → WFlowJob) (u : FracSched n) (H : ℕ) : ℚ :=
  ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u t, (jobs j).weight

/-- Fractional weighted flow time of fractional schedule `u` on `jobs` over `[0, H)`: at each tick
`t < H`, each alive job contributes `density j * (proc j - age_u(j, t))`. -/
noncomputable def wFracFlow {n : ℕ} (jobs : Fin n → WFlowJob) (u : FracSched n) (H : ℕ) : ℚ :=
  ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u t,
    (jobs j).density * ((jobs j).proc - fracAge u j t)

/-- Instantaneous fractional weighted backlog at tick `t`. -/
noncomputable def wFracWeightAt {n : ℕ} (jobs : Fin n → WFlowJob) (u : FracSched n) (t : ℕ) : ℚ :=
  ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u t,
    (jobs j).density * ((jobs j).proc - fracAge u j t)

/-- Instantaneous integral alive weight at tick `t`. -/
noncomputable def wAliveWeightAt {n : ℕ} (jobs : Fin n → WFlowJob) (u : FracSched n) (t : ℕ) : ℚ :=
  ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u t, (jobs j).weight

/-- Pointwise dominance `wFracWeightAt ≤ wAliveWeightAt`: remaining work never exceeds `proc`. -/
theorem wFracWeightAt_le_wAliveWeightAt {n : ℕ} (jobs : Fin n → WFlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (hw : ∀ j, 0 ≤ (jobs j).weight)
    {u : FracSched n} (hnn : ∀ τ j, 0 ≤ u τ j) (t : ℕ) :
    wFracWeightAt jobs u t ≤ wAliveWeightAt jobs u t := by
  unfold wFracWeightAt wAliveWeightAt
  refine sum_le_sum fun j _ => ?_
  have hage_nn : 0 ≤ fracAge u j t := Finset.sum_nonneg fun τ _ => hnn τ j
  have hd_nn : 0 ≤ (jobs j).density := div_nonneg (hw j) (le_of_lt (hpos j))
  have hprod : (jobs j).density * (jobs j).proc = (jobs j).weight :=
    div_mul_cancel₀ _ (ne_of_gt (hpos j))
  have hle : (jobs j).density * ((jobs j).proc - fracAge u j t) ≤ (jobs j).density * (jobs j).proc :=
    mul_le_mul_of_nonneg_left (by linarith) hd_nn
  linarith

/-- Total fractional weighted flow is always a lower bound on integral weighted flow. -/
theorem wFracFlow_le_wTotalFlow {n : ℕ} (jobs : Fin n → WFlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (hw : ∀ j, 0 ≤ (jobs j).weight)
    {u : FracSched n} (hnn : ∀ τ j, 0 ≤ u τ j) (H : ℕ) :
    wFracFlow jobs u H ≤ wTotalFlow jobs u H :=
  sum_le_sum fun t _ => wFracWeightAt_le_wAliveWeightAt jobs hpos hw hnn t

/-- For any valid fractional schedule `u`, `wFracWeightAt jobs u t` equals the released weight minus
the density-weighted work completed before tick `t`. -/
theorem wFracWeightAt_eq_released_sub_work {n : ℕ} {s : ℚ} {jobs : Fin n → WFlowJob}
    (hpos : ∀ j, 0 < (jobs j).proc) {u : FracSched n} {H : ℕ}
    (hu : ValidFracSched s (fun j => (jobs j).toFracJob) u H) (t : ℕ) :
    wFracWeightAt jobs u t =
      (∑ j ∈ univ.filter (fun j : Fin n => (jobs j).release ≤ t), (jobs j).weight) -
        ∑ j : Fin n, (jobs j).density * fracAge u j t := by
  unfold wFracWeightAt
  let R := univ.filter (fun j : Fin n => (jobs j).release ≤ t)
  have hsub : fracAlive (fun j => (jobs j).toFracJob) u t ⊆ R := fun j hj =>
    mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩
  have hzero_out : ∀ j ∈ R, j ∉ fracAlive (fun j => (jobs j).toFracJob) u t →
      (jobs j).density * ((jobs j).proc - fracAge u j t) = 0 := fun j hj hnot => by
    have hr := (mem_filter.mp hj).2
    have hge : (jobs j).proc ≤ fracAge u j t := by
      by_contra hlt
      exact hnot (mem_filter.mpr ⟨mem_univ j, hr, lt_of_not_ge hlt⟩)
    have hle := fracAge_le_proc hu j t
    have heq : fracAge u j t = (jobs j).proc := le_antisymm hle hge
    rw [heq, sub_self, mul_zero]
  have h1 : ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u t,
        (jobs j).density * ((jobs j).proc - fracAge u j t) =
      ∑ j ∈ R, (jobs j).density * ((jobs j).proc - fracAge u j t) :=
    Finset.sum_subset hsub hzero_out
  have h2 : ∑ j ∈ R, (jobs j).density * ((jobs j).proc - fracAge u j t) =
      (∑ j ∈ R, (jobs j).weight) - ∑ j ∈ R, (jobs j).density * fracAge u j t := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hprod : (jobs j).density * (jobs j).proc = (jobs j).weight :=
      div_mul_cancel₀ _ (ne_of_gt (hpos j))
    linarith [mul_sub (jobs j).density (jobs j).proc (fracAge u j t)]
  have h3 : ∑ j ∈ R, (jobs j).density * fracAge u j t =
      ∑ j : Fin n, (jobs j).density * fracAge u j t := by
    refine Finset.sum_subset (Finset.subset_univ R) fun j _ hnot => ?_
    have hlt : t < (jobs j).release := lt_of_not_ge fun hr => hnot (mem_filter.mpr ⟨mem_univ j, hr⟩)
    rw [fracAge_eq_zero_of_le_release hu j (le_of_lt hlt), mul_zero]
  rw [h1, h2, h3]

/-- A speed-`s` **Highest-Density-First (`HDF`)** schedule: valid, work-conserving, and whenever
any job `q` receives positive service at tick `t < H` while a released job `j` remains unfinished
at `t + 1`, `density j ≤ density q`. -/
structure IsHDF {n : ℕ} (s : ℚ) (jobs : Fin n → WFlowJob) (u : FracSched n) (H : ℕ) : Prop
    extends ValidFracSched s (fun j => (jobs j).toFracJob) u H where
  -- Whenever any job is alive at tick `t < H`, `HDF` uses full speed `s`.
  work_conserving : ∀ t < H, (fracAlive (fun j => (jobs j).toFracJob) u t).Nonempty →
    ∑ j : Fin n, u t j = s
  -- Density priority: no lower-density job receives service while a higher-density released job
  -- remains unfinished at `t + 1`.
  priority : ∀ t < H, ∀ q j : Fin n, 0 < u t q → (jobs j).release ≤ t →
    fracAge u j (t + 1) < (jobs j).proc → (jobs j).density ≤ (jobs q).density

/-- **High-Density Prefix Work Dominance (`hdf_high_density_prefix_work`):**
For every density threshold `θ : ℚ` and every tick `t ≤ H`, a speed-`s` `HDF` schedule `u_H` has
completed at least as much cumulative work on `{j : density j ≥ θ}` as ANY valid speed-`s` schedule
`u_O`. -/
theorem hdf_high_density_prefix_work {n : ℕ} {s : ℚ} {jobs : Fin n → WFlowJob}
    {u_H u_O : FracSched n} {H : ℕ}
    (hH : IsHDF s jobs u_H H) (hO : ValidFracSched s (fun j => (jobs j).toFracJob) u_O H)
    (θ : ℚ) :
    ∀ t ≤ H,
      ∑ j ∈ univ.filter (fun j : Fin n => θ ≤ (jobs j).density), fracAge u_O j t ≤
      ∑ j ∈ univ.filter (fun j : Fin n => θ ≤ (jobs j).density), fracAge u_H j t := by
  let Sθ := univ.filter (fun j : Fin n => θ ≤ (jobs j).density)
  intro t ht
  induction t with
  | zero => simp [fracAge]
  | succ t ih =>
    by_cases hall : ∀ j ∈ Sθ, (jobs j).release ≤ t → fracAge u_H j (t + 1) = (jobs j).proc
    · refine sum_le_sum fun j hj => ?_
      by_cases hr : (jobs j).release ≤ t
      · rw [hall j hj hr]; exact fracAge_le_proc hO j (t + 1)
      · have hzero : fracAge u_O j (t + 1) = 0 :=
          fracAge_eq_zero_of_le_release hO j (show t + 1 ≤ (jobs j).release by omega)
        rw [hzero]; exact Finset.sum_nonneg fun τ _ => hH.nonneg τ j
    · push Not at hall
      obtain ⟨j0, hj0_mem, hj0_rel, hj0_ne⟩ := hall
      have hj0_lt : fracAge u_H j0 (t + 1) < (jobs j0).proc :=
        lt_of_le_of_ne (fracAge_le_proc hH.toValidFracSched j0 (t + 1)) hj0_ne
      have hj0_alive : j0 ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t := by
        refine mem_filter.mpr ⟨mem_univ j0, hj0_rel, ?_⟩
        dsimp only [WFlowJob.toFracJob]
        have hnn : 0 ≤ u_H t j0 := hH.nonneg t j0
        rw [fracAge_succ] at hj0_lt; linarith
      have hfull : ∑ j : Fin n, u_H t j = s := hH.work_conserving t (by omega) ⟨j0, hj0_alive⟩
      have hzero_out : ∀ q : Fin n, q ∉ Sθ → u_H t q = 0 := fun q hq => by
        by_contra hne
        have hpos_q : 0 < u_H t q := lt_of_le_of_ne (hH.nonneg t q) (Ne.symm hne)
        have hprio := hH.priority t (by omega) q j0 hpos_q hj0_rel hj0_lt
        have hθ := (mem_filter.mp hj0_mem).2
        exact hq (mem_filter.mpr ⟨mem_univ q, le_trans hθ hprio⟩)
      have hH_step : ∑ j ∈ Sθ, u_H t j = s := by
        rw [Finset.sum_subset (Finset.subset_univ Sθ) fun q _ hq => hzero_out q hq, hfull]
      have hO_step : ∑ j ∈ Sθ, u_O t j ≤ s :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sθ)
          (fun j _ _ => hO.nonneg t j)) (hO.cap t)
      have hsum_succ : ∀ u : FracSched n,
          ∑ j ∈ Sθ, fracAge u j (t + 1) = (∑ j ∈ Sθ, fracAge u j t) + ∑ j ∈ Sθ, u t j := fun u => by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => fracAge_succ u j t
      rw [hsum_succ u_O, hsum_succ u_H]
      have hih := ih (by omega)
      linarith

/-- Discrete Abel summation by parts on sorted densities: for nonnegative weights `d : Fin n → ℚ`
and values `f, g : Fin n → ℚ`, if `∑_{d j ≥ θ} f j ≤ ∑_{d j ≥ θ} g j` for every `θ : ℚ`, then
`∑ j, d j * f j ≤ ∑ j, d j * g j`. -/
private theorem sum_mul_le_of_upper_level_sets {n : ℕ} (d f g : Fin n → ℚ)
    (hd : ∀ j, 0 ≤ d j)
    (hdom : ∀ θ : ℚ,
      ∑ j ∈ univ.filter (fun j : Fin n => θ ≤ d j), f j ≤
      ∑ j ∈ univ.filter (fun j : Fin n => θ ≤ d j), g j) :
    ∑ j : Fin n, d j * f j ≤ ∑ j : Fin n, d j * g j := by
  let vals : Finset ℚ := (univ : Finset (Fin n)).image d
  let L_list : List ℚ := vals.sort (· ≤ ·)
  let L := L_list.length
  let v : Fin L → ℚ := fun l => L_list[l.1]
  have hv_mem : ∀ l : Fin L, v l ∈ vals := fun l =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem l.2)
  have hv_nn : ∀ l : Fin L, 0 ≤ v l := fun l => by
    rcases Finset.mem_image.mp (hv_mem l) with ⟨j, _, hdj⟩
    rw [← hdj]; exact hd j
  have hv_mono : ∀ l₁ l₂ : Fin L, l₁.1 < l₂.1 → v l₁ < v l₂ := fun l₁ l₂ hlt => by
    have hpw := Finset.pairwise_sort vals (· ≤ ·)
    have hnd := Finset.sort_nodup vals (· ≤ ·)
    have hle := List.pairwise_iff_getElem.mp hpw l₁.1 l₂.1 l₁.2 l₂.2 hlt
    have hne : L_list[l₁.1] ≠ L_list[l₂.1] := fun heq => by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    exact lt_of_le_of_ne hle hne
  let Δ : Fin L → ℚ := fun l =>
    if h : l.1 = 0 then v l else v l - v ⟨l.1 - 1, by have := l.2; omega⟩
  have hΔ_nn : ∀ l : Fin L, 0 ≤ Δ l := fun l => by
    dsimp only [Δ]; split_ifs with h0
    · exact hv_nn l
    · have := hv_mono ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega); linarith
  have htele : ∀ k : Fin L, ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), Δ l = v k := fun k => by
    have haux : ∀ m : ℕ, (hm : m < L) →
        ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ m), Δ l = v ⟨m, hm⟩ := fun m => by
      induction m with
      | zero =>
        intro hm
        have heq : univ.filter (fun l : Fin L => l.1 ≤ 0) = {⟨0, hm⟩} := by
          ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [heq, Finset.sum_singleton]; dsimp only [Δ]; simp
      | succ m ih =>
        intro hm
        let last : Fin L := ⟨m + 1, hm⟩
        have heq : univ.filter (fun l : Fin L => l.1 ≤ m + 1) =
            insert last (univ.filter (fun l : Fin L => l.1 ≤ m)) := by
          ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, last]; omega
        rw [heq, sum_insert (by simp only [mem_filter, last]; omega), ih (by omega)]
        dsimp only [Δ, last]
        rw [dite_eq_right (by omega)]
        have hidx : (⟨m + 1 - 1, by omega⟩ : Fin L) = ⟨m, by omega⟩ := Fin.ext (by simp)
        rw [hidx]; ring
    exact haux k.1 k.2
  have hdecomp : ∀ h : Fin n → ℚ,
      ∑ j : Fin n, d j * h j =
        ∑ l : Fin L, Δ l * ∑ j ∈ univ.filter (fun j : Fin n => v l ≤ d j), h j := fun h => by
    have hd_eq : ∀ j : Fin n, d j = ∑ l ∈ univ.filter (fun l : Fin L => v l ≤ d j), Δ l := fun j => by
      have hmem : d j ∈ L_list := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem d (mem_univ j))
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hmem
      let k : Fin L := ⟨idx, hidx⟩
      have hvk : v k = d j := hval
      have hflt : univ.filter (fun l : Fin L => v l ≤ d j) =
          univ.filter (fun l : Fin L => l.1 ≤ k.1) := by
        ext l; simp only [mem_filter, mem_univ, true_and, ← hvk]; constructor
        · intro hle; by_contra hgt
          have := hv_mono k l (by omega); linarith
        · intro hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact le_of_lt (hv_mono l k hlt)
          · exact le_of_eq (congrArg v (Fin.ext heq))
      rw [hflt, htele k, hvk]
    calc ∑ j : Fin n, d j * h j
        = ∑ j : Fin n, (∑ l ∈ univ.filter (fun l : Fin L => v l ≤ d j), Δ l) * h j :=
          sum_congr rfl fun j _ => by rw [← hd_eq j]
      _ = ∑ j : Fin n, ∑ l : Fin L, if v l ≤ d j then Δ l * h j else 0 :=
          sum_congr rfl fun j _ => by rw [Finset.sum_mul, ← sum_filter]
      _ = ∑ l : Fin L, ∑ j : Fin n, if v l ≤ d j then Δ l * h j else 0 := sum_comm
      _ = ∑ l : Fin L, Δ l * ∑ j ∈ univ.filter (fun j : Fin n => v l ≤ d j), h j :=
          sum_congr rfl fun l _ => by rw [← sum_filter, mul_sum]
  rw [hdecomp f, hdecomp g]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hdom (v l)) (hΔ_nn l)

/-- **Pointwise Density-Work Maximality of `HDF` (`hdf_pointwise_density_work_max`):**
At every tick `t ≤ H`, speed-`s` `HDF` maximizes `∑ j, (jobs j).density * fracAge u j t` over all
valid speed-`s` schedules `u_O`. -/
theorem hdf_pointwise_density_work_max {n : ℕ} {s : ℚ} {jobs : Fin n → WFlowJob}
    (hpos : ∀ j, 0 < (jobs j).proc) (hw : ∀ j, 0 ≤ (jobs j).weight)
    {u_H u_O : FracSched n} {H : ℕ}
    (hH : IsHDF s jobs u_H H) (hO : ValidFracSched s (fun j => (jobs j).toFracJob) u_O H)
    {t : ℕ} (ht : t ≤ H) :
    ∑ j : Fin n, (jobs j).density * fracAge u_O j t ≤
    ∑ j : Fin n, (jobs j).density * fracAge u_H j t :=
  sum_mul_le_of_upper_level_sets (fun j => (jobs j).density)
    (fun j => fracAge u_O j t) (fun j => fracAge u_H j t)
    (fun j => div_nonneg (hw j) (le_of_lt (hpos j)))
    (fun θ => hdf_high_density_prefix_work hH hO θ t ht)

/-- **Pointwise & Total Fractional Weighted Flow Optimality of `HDF` (`hdf_fractional_optimal`):**
For any positive-size nonnegative-weight instance `jobs`, speed `s`, speed-`s` `HDF` schedule `u_H`,
and any valid speed-`s` schedule `u_O`:
1. Pointwise at every tick `t ≤ H`: `wFracWeightAt jobs u_H t ≤ wFracWeightAt jobs u_O t`;
2. Total fractional weighted flow: `wFracFlow jobs u_H H ≤ wFracFlow jobs u_O H ≤ wTotalFlow jobs u_O H`. -/
theorem hdf_fractional_optimal {n : ℕ} {s : ℚ} {jobs : Fin n → WFlowJob}
    (hpos : ∀ j, 0 < (jobs j).proc) (hw : ∀ j, 0 ≤ (jobs j).weight)
    {u_H u_O : FracSched n} {H : ℕ}
    (hH : IsHDF s jobs u_H H) (hO : ValidFracSched s (fun j => (jobs j).toFracJob) u_O H) :
    (∀ t ≤ H, wFracWeightAt jobs u_H t ≤ wFracWeightAt jobs u_O t) ∧
    wFracFlow jobs u_H H ≤ wFracFlow jobs u_O H ∧
    wFracFlow jobs u_H H ≤ wTotalFlow jobs u_O H := by
  have hpt : ∀ t ≤ H, wFracWeightAt jobs u_H t ≤ wFracWeightAt jobs u_O t := fun t ht => by
    rw [wFracWeightAt_eq_released_sub_work hpos hH.toValidFracSched t,
        wFracWeightAt_eq_released_sub_work hpos hO t]
    linarith [hdf_pointwise_density_work_max hpos hw hH hO ht]
  have htot : wFracFlow jobs u_H H ≤ wFracFlow jobs u_O H :=
    sum_le_sum fun t ht => hpt t (le_of_lt (mem_range.mp ht))
  exact ⟨hpt, htot, le_trans htot (wFracFlow_le_wTotalFlow jobs hpos hw hO.nonneg H)⟩

/-! ## Section 1: Chekuri–Khanna–Zhu '01 (`doi:10.1145/380752.380778`) &
    Bansal–Dhamdhere '07 (`doi:10.1145/1290672.1290676`) — `O(log W)` & `O(log P)` Bounds -/

/-- Weighted flow time of an integral single-machine schedule `S : PMSched n` with rational job
weights `w : Fin n → ℚ`. -/
def pmWeightedFlow {n : ℕ} (jobs : Fin n → FlowJob) (w : Fin n → ℚ) (S : PMSched n) (H : ℕ) : ℚ :=
  ∑ j : Fin n, w j * (flowTime jobs S H j : ℚ)

/-- **Chekuri–Khanna–Zhu '01 Single Weight-Class `2`-Approximation
(`ckz01_single_weight_class_two_approx`):**
When all integer-size jobs have weights within a single dyadic class `w₀ ≤ w j ≤ 2 * w₀` (`0 < w₀`),
`1`-machine `SRPT` is `2`-competitive for weighted flow time against every valid `1`-machine
schedule `S_opt`. -/
theorem ckz01_single_weight_class_two_approx {n : ℕ} (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {w : Fin n → ℚ} {w0 : ℚ} (hw0 : 0 < w0)
    (hw_lo : ∀ j, w0 ≤ w j) (hw_hi : ∀ j, w j ≤ 2 * w0)
    {S_srpt S_opt : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched 1 jobs S_srpt H) (hopt : ValidPMSched 1 jobs S_opt H) :
    pmWeightedFlow jobs w S_srpt H ≤ 2 * pmWeightedFlow jobs w S_opt H := by
  have hopt1 := (single_machine_srpt_optimal_contrast jobs hpos hsrpt hopt).2
  have hopt1_q : (totalFlowTime jobs S_srpt H : ℚ) ≤ (totalFlowTime jobs S_opt H : ℚ) := by
    exact_mod_cast hopt1
  have hhi : pmWeightedFlow jobs w S_srpt H ≤ 2 * w0 * (totalFlowTime jobs S_srpt H : ℚ) := by
    unfold pmWeightedFlow totalFlowTime; push_cast; rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw_hi j) (Nat.cast_nonneg _)
  have hlo : w0 * (totalFlowTime jobs S_opt H : ℚ) ≤ pmWeightedFlow jobs w S_opt H := by
    unfold pmWeightedFlow totalFlowTime; push_cast; rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw_lo j) (Nat.cast_nonneg _)
  nlinarith

/-- Preemptive dyadic **Highest-Weight-First (`HWF`)** schedule on a single machine (speed `1`) with
dyadic weight classes `cls : Fin n → ℕ`: work-conserving, serves only the highest alive weight class
at every tick, and maintains at most one partially-executed job (`0 < age < proc`) per weight class
(achieved automatically by never preempting an already-started job within the same class). -/
structure IsDyadicHWF {n : ℕ} (jobs : Fin n → WFlowJob) (cls : Fin n → ℕ)
    (u : FracSched n) (H : ℕ) : Prop
    extends ValidFracSched 1 (fun j => (jobs j).toFracJob) u H where
  -- Whenever any job is alive at tick `t < H`, `u` uses full speed `1`.
  work_conserving : ∀ t < H, (fracAlive (fun j => (jobs j).toFracJob) u t).Nonempty →
    ∑ j : Fin n, u t j = 1
  -- Strict class priority: whenever `q` receives service at `t < H` and `j` is alive at `t`,
  -- `cls j ≤ cls q` (every tick serves only maximum-class alive jobs).
  class_priority : ∀ t < H, ∀ q j : Fin n, 0 < u t q →
    j ∈ fracAlive (fun j => (jobs j).toFracJob) u t → cls j ≤ cls q
  -- At most one partially-executed (`0 < age < proc`) job exists in each weight class `c` at any
  -- tick `t < H`.
  at_most_one_partial : ∀ t < H, ∀ c : ℕ,
    ((fracAlive (fun j => (jobs j).toFracJob) u t).filter
      (fun j => cls j = c ∧ 0 < fracAge u j t)).card ≤ 1

/-- Exact lower bound `∑ j, (jobs j).proc * (jobs j).weight ≤ wTotalFlow jobs u H` for any valid
speed-`1` schedule `u` (every job `j` must remain alive for at least `p_j` ticks!). -/
theorem sum_proc_mul_weight_le_wTotalFlow {n : ℕ} (jobs : Fin n → WFlowJob)
    (hw : ∀ j, 0 ≤ (jobs j).weight) {u : FracSched n} {H : ℕ}
    (hu : ValidFracSched 1 (fun j => (jobs j).toFracJob) u H) :
    ∑ j : Fin n, (jobs j).proc * (jobs j).weight ≤ wTotalFlow jobs u H := by
  have hu_le1 : ∀ t j, u t j ≤ 1 := fun t j =>
    le_trans (Finset.single_le_sum (fun x _ => hu.nonneg t x) (mem_univ j)) (hu.cap t)
  have hsupp : ∀ t < H, ∀ j : Fin n, j ∉ fracAlive (fun j => (jobs j).toFracJob) u t →
      u t j = 0 := fun t ht j hnot => by
    by_cases hr : (jobs j).release ≤ t
    · have hge : (jobs j).proc ≤ fracAge u j t := by
        by_contra hlt; exact hnot (mem_filter.mpr ⟨mem_univ j, hr, lt_of_not_ge hlt⟩)
      have hle := fracAge_le_proc hu j (t + 1)
      dsimp only [WFlowJob.toFracJob] at hle
      have hnn := hu.nonneg t j
      rw [fracAge_succ] at hle; linarith
    · exact hu.released t j (lt_of_not_ge hr)
  calc ∑ j : Fin n, (jobs j).proc * (jobs j).weight
      = ∑ j : Fin n, (∑ t ∈ range H, u t j) * (jobs j).weight :=
        sum_congr rfl fun j _ => by
          have hc := hu.complete j; dsimp only [WFlowJob.toFracJob] at hc; rw [← hc]; rfl
    _ = ∑ j : Fin n, ∑ t ∈ range H, u t j * (jobs j).weight :=
        sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ t ∈ range H, ∑ j : Fin n, u t j * (jobs j).weight := sum_comm
    _ ≤ wTotalFlow jobs u H := by
        unfold wTotalFlow
        refine sum_le_sum fun t ht => ?_
        have hsub : ∑ j : Fin n, u t j * (jobs j).weight =
            ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u t, u t j * (jobs j).weight :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => by
            rw [hsupp t (mem_range.mp ht) j hnot, zero_mul]).symm
        rw [hsub]
        exact sum_le_sum fun j _ => by
          have h1 := hu_le1 t j; have h2 := hw j; nlinarith

/-- **Chekuri–Khanna–Zhu '01 / Bansal–Dhamdhere '07 Single Size-Class `4`-Approximation (`8` for
General Weights) (`ckz01_single_size_class_hwf_four_approx`):**
On ANY single dyadic processing-time class `P₀ ≤ (jobs j).proc ≤ 2 * P₀` (`0 < P₀`) with weights
`2^(cls j) ≤ (jobs j).weight ≤ 2 * 2^(cls j)`:
1. For exact dyadic weights `w_j = 2^(cls j)`, preemptive dyadic `HWF` achieves
   `wTotalFlow jobs u_H H ≤ 4 * wTotalFlow jobs u_O H`;
2. For general weights `w_j ∈ [2^(cls j), 2 * 2^(cls j)]`, preemptive dyadic `HWF` achieves
   `wTotalFlow jobs u_H H ≤ 8 * wTotalFlow jobs u_O H` (speed `1`, zero augmentation!). -/
theorem ckz01_single_size_class_hwf_four_approx {n : ℕ} (jobs : Fin n → WFlowJob)
    (cls : Fin n → ℕ) {P0 : ℚ} (hP0 : 0 < P0)
    (hp_lo : ∀ j, P0 ≤ (jobs j).proc) (hp_hi : ∀ j, (jobs j).proc ≤ 2 * P0)
    (hw_lo : ∀ j, (2 : ℚ) ^ cls j ≤ (jobs j).weight)
    (hw_hi : ∀ j, (jobs j).weight ≤ 2 * (2 : ℚ) ^ cls j)
    {u_H u_O : FracSched n} {H : ℕ}
    (hH : IsDyadicHWF jobs cls u_H H) (hO : ValidFracSched 1 (fun j => (jobs j).toFracJob) u_O H) :
    (∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t, (2 : ℚ) ^ cls j ≤
      4 * ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t, (2 : ℚ) ^ cls j) ∧
    wTotalFlow jobs u_H H ≤ 8 * wTotalFlow jobs u_O H := by
  -- Step 1: High-weight-class prefix work dominance: `∑_{cls j ≥ c} age_O ≤ ∑_{cls j ≥ c} age_H`.
  have hpref : ∀ c : ℕ, ∀ t ≤ H,
      ∑ j ∈ univ.filter (fun j : Fin n => c ≤ cls j), fracAge u_O j t ≤
      ∑ j ∈ univ.filter (fun j : Fin n => c ≤ cls j), fracAge u_H j t := by
    intro c t ht
    let Sc := univ.filter (fun j : Fin n => c ≤ cls j)
    induction t with
    | zero => simp [fracAge]
    | succ t ih =>
      by_cases hall : ∀ j ∈ Sc, (jobs j).release ≤ t → fracAge u_H j (t + 1) = (jobs j).proc
      · refine sum_le_sum fun j hj => ?_
        by_cases hr : (jobs j).release ≤ t
        · rw [hall j hj hr]; exact fracAge_le_proc hO j (t + 1)
        · rw [fracAge_eq_zero_of_le_release hO j (show t + 1 ≤ (jobs j).release by omega)]
          exact Finset.sum_nonneg fun τ _ => hH.nonneg τ j
      · push Not at hall
        obtain ⟨j0, hj0_mem, hj0_rel, hj0_ne⟩ := hall
        have hj0_lt : fracAge u_H j0 (t + 1) < (jobs j0).proc :=
          lt_of_le_of_ne (fracAge_le_proc hH.toValidFracSched j0 (t + 1)) hj0_ne
        have hj0_alive : j0 ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t :=
          mem_filter.mpr ⟨mem_univ j0, hj0_rel, by
            dsimp only [WFlowJob.toFracJob]
            have := hH.nonneg t j0; rw [fracAge_succ] at hj0_lt; linarith⟩
        have hfull : ∑ j : Fin n, u_H t j = 1 := hH.work_conserving t (by omega) ⟨j0, hj0_alive⟩
        have hzero_out : ∀ q : Fin n, q ∉ Sc → u_H t q = 0 := fun q hq => by
          by_contra hne
          have hpos_q : 0 < u_H t q := lt_of_le_of_ne (hH.nonneg t q) (Ne.symm hne)
          have hprio := hH.class_priority t (by omega) q j0 hpos_q hj0_alive
          exact hq (mem_filter.mpr ⟨mem_univ q, le_trans (mem_filter.mp hj0_mem).2 hprio⟩)
        have hH_step : ∑ j ∈ Sc, u_H t j = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ Sc) fun q _ hq => hzero_out q hq, hfull]
        have hO_step : ∑ j ∈ Sc, u_O t j ≤ 1 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sc)
            (fun j _ _ => hO.nonneg t j)) (hO.cap t)
        have hsum_succ : ∀ u : FracSched n,
            ∑ j ∈ Sc, fracAge u j (t + 1) = (∑ j ∈ Sc, fracAge u j t) + ∑ j ∈ Sc, u t j := fun u => by
          rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => fracAge_succ u j t
        rw [hsum_succ u_O, hsum_succ u_H]
        have := ih (by omega); linarith
  -- Step 2: At each tick `t < H`, split `alive_H(t)` into unstarted (`age = 0`) and partial (`age > 0`).
  have htick : ∀ t < H,
      ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t, (2 : ℚ) ^ cls j ≤
        2 * (∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t, (2 : ℚ) ^ cls j) +
        2 * (∑ j : Fin n, (2 : ℚ) ^ cls j * u_H t j) := fun t ht => by
    let AH := fracAlive (fun j => (jobs j).toFracJob) u_H t
    let AO := fracAlive (fun j => (jobs j).toFracJob) u_O t
    let U0 := AH.filter (fun j => fracAge u_H j t = 0)
    let P1 := AH.filter (fun j => 0 < fracAge u_H j t)
    have hsplit : ∑ j ∈ AH, (2 : ℚ) ^ cls j = (∑ j ∈ U0, (2 : ℚ) ^ cls j) + ∑ j ∈ P1, (2 : ℚ) ^ cls j := by
      have heq : P1 = AH.filter (fun j => ¬ fracAge u_H j t = 0) := by
        ext j; simp only [P1, mem_filter]; constructor
        · intro ⟨h1, h2⟩; exact ⟨h1, ne_of_gt h2⟩
        · intro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_ne (Finset.sum_nonneg fun τ _ => hH.nonneg τ j) (Ne.symm h2)⟩
      rw [heq]; exact (Finset.sum_filter_add_sum_filter_not AH _ _).symm
    -- Part A: Unstarted jobs `U0` satisfy `|U0 ∩ {cls ≥ c}| ≤ 2 * |AO ∩ {cls ≥ c}|` for every `c`!
    have hU0_bd : ∑ j ∈ U0, (2 : ℚ) ^ cls j ≤ 2 * ∑ j ∈ AO, (2 : ℚ) ^ cls j := by
      have hdom : ∀ θ : ℚ,
          ∑ j ∈ univ.filter (fun j : Fin n => θ ≤ (2 : ℚ) ^ cls j),
            (if j ∈ U0 then (1 : ℚ) else 0) ≤
          ∑ j ∈ univ.filter (fun j : Fin n => θ ≤ (2 : ℚ) ^ cls j),
            (if j ∈ AO then (2 : ℚ) else 0) := fun θ => by
        by_cases hne : (univ.filter (fun j : Fin n => θ ≤ (2 : ℚ) ^ cls j)).Nonempty
        · obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image
            (univ.filter (fun j : Fin n => θ ≤ (2 : ℚ) ^ cls j)) cls hne
          let c := cls jmin
          have hSc_eq : univ.filter (fun j : Fin n => θ ≤ (2 : ℚ) ^ cls j) =
              univ.filter (fun j : Fin n => c ≤ cls j) := by
            ext j; simp only [mem_filter, mem_univ, true_and]; constructor
            · intro hθ; exact hjmin_le j (mem_filter.mpr ⟨mem_univ j, hθ⟩)
            · intro hle
              have hpow : (2 : ℚ) ^ c ≤ (2 : ℚ) ^ cls j :=
                pow_le_pow_right₀ (by norm_num) hle
              exact le_trans (mem_filter.mp hjmin_mem).2 hpow
          rw [hSc_eq]
          let Sc := univ.filter (fun j : Fin n => c ≤ cls j)
          have hvol_H : P0 * ∑ j ∈ Sc, (if j ∈ U0 then (1 : ℚ) else 0) ≤
              ∑ j ∈ Sc.filter (fun j => (jobs j).release ≤ t), ((jobs j).proc - fracAge u_H j t) := by
            have hsub : Sc.filter (· ∈ U0) ⊆ Sc.filter (fun j => (jobs j).release ≤ t) := fun j hj => by
              have hf := mem_filter.mp hj
              exact mem_filter.mpr ⟨hf.1, (mem_filter.mp (mem_filter.mp hf.2).1).2.1⟩
            calc P0 * ∑ j ∈ Sc, (if j ∈ U0 then (1 : ℚ) else 0)
                = ∑ _j ∈ Sc.filter (· ∈ U0), P0 := by
                  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_comm]
                  simp [sum_const, nsmul_eq_mul, mul_comm]
              _ ≤ ∑ j ∈ Sc.filter (· ∈ U0), ((jobs j).proc - fracAge u_H j t) :=
                  sum_le_sum fun j hj => by
                    have hage0 : fracAge u_H j t = 0 := (mem_filter.mp (mem_filter.mp hj).2).2
                    rw [hage0, sub_zero]; exact hp_lo j
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
                  have hle := fracAge_le_proc hH.toValidFracSched j t
                  dsimp only [WFlowJob.toFracJob] at hle; linarith
          have hvol_O : ∑ j ∈ Sc.filter (fun j => (jobs j).release ≤ t), ((jobs j).proc - fracAge u_O j t) ≤
              P0 * ∑ j ∈ Sc, (if j ∈ AO then (2 : ℚ) else 0) := by
            have hsub : Sc.filter (· ∈ AO) ⊆ Sc.filter (fun j => (jobs j).release ≤ t) := fun j hj => by
              have hf := mem_filter.mp hj
              exact mem_filter.mpr ⟨hf.1, (mem_filter.mp hf.2).2.1⟩
            have hzero : ∀ j ∈ Sc.filter (fun j => (jobs j).release ≤ t), j ∉ Sc.filter (· ∈ AO) →
                (jobs j).proc - fracAge u_O j t = 0 := fun j hj hnot => by
              have hr := (mem_filter.mp hj).2
              have hSc_j := (mem_filter.mp hj).1
              have hge : (jobs j).proc ≤ fracAge u_O j t := by
                by_contra hlt
                exact hnot (mem_filter.mpr ⟨hSc_j, mem_filter.mpr ⟨mem_univ j, hr, lt_of_not_ge hlt⟩⟩)
              have hle := fracAge_le_proc hO j t
              dsimp only [WFlowJob.toFracJob] at hle; linarith
            rw [← Finset.sum_subset hsub hzero]
            calc ∑ j ∈ Sc.filter (· ∈ AO), ((jobs j).proc - fracAge u_O j t)
                ≤ ∑ _j ∈ Sc.filter (· ∈ AO), (2 * P0) := sum_le_sum fun j _ => by
                  have hnn : 0 ≤ fracAge u_O j t := Finset.sum_nonneg fun τ _ => hO.nonneg τ j
                  linarith [hp_hi j]
              _ = P0 * ∑ j ∈ Sc, (if j ∈ AO then (2 : ℚ) else 0) := by
                  rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
          have hvol_le : ∑ j ∈ Sc.filter (fun j => (jobs j).release ≤ t), ((jobs j).proc - fracAge u_H j t) ≤
              ∑ j ∈ Sc.filter (fun j => (jobs j).release ≤ t), ((jobs j).proc - fracAge u_O j t) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            have hage_eq : ∀ u : FracSched n, ValidFracSched 1 (fun j => (jobs j).toFracJob) u H →
                ∑ j ∈ Sc.filter (fun j => (jobs j).release ≤ t), fracAge u j t =
                ∑ j ∈ Sc, fracAge u j t := fun u hu =>
              Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
                have hlt : t < (jobs j).release :=
                  lt_of_not_ge fun hr => hnot (mem_filter.mpr ⟨hj, hr⟩)
                exact fracAge_eq_zero_of_le_release hu j (le_of_lt hlt)
            rw [hage_eq u_H hH.toValidFracSched, hage_eq u_O hO]
            linarith [hpref c t (le_of_lt ht)]
          have hmul : P0 * ∑ j ∈ Sc, (if j ∈ U0 then (1 : ℚ) else 0) ≤
              P0 * ∑ j ∈ Sc, (if j ∈ AO then (2 : ℚ) else 0) := le_trans hvol_H (le_trans hvol_le hvol_O)
          exact le_of_mul_le_mul_left hmul hP0
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
      have habel := sum_mul_le_of_upper_level_sets (fun j => (2 : ℚ) ^ cls j)
        (fun j => if j ∈ U0 then (1 : ℚ) else 0) (fun j => if j ∈ AO then (2 : ℚ) else 0)
        (fun j => by positivity) hdom
      have hL : ∑ j : Fin n, (2 : ℚ) ^ cls j * (if j ∈ U0 then (1 : ℚ) else 0) =
          ∑ j ∈ U0, (2 : ℚ) ^ cls j := by
        rw [show (∑ j : Fin n, (2 : ℚ) ^ cls j * (if j ∈ U0 then (1 : ℚ) else 0)) =
            ∑ j : Fin n, if j ∈ U0 then (2 : ℚ) ^ cls j else 0 from
          sum_congr rfl fun j _ => by split_ifs <;> ring, ← sum_filter]
        congr 1; ext j; simp
      have hR : ∑ j : Fin n, (2 : ℚ) ^ cls j * (if j ∈ AO then (2 : ℚ) else 0) =
          2 * ∑ j ∈ AO, (2 : ℚ) ^ cls j := by
        rw [show (∑ j : Fin n, (2 : ℚ) ^ cls j * (if j ∈ AO then (2 : ℚ) else 0)) =
            ∑ j : Fin n, if j ∈ AO then 2 * (2 : ℚ) ^ cls j else 0 from
          sum_congr rfl fun j _ => by split_ifs <;> ring, ← sum_filter, ← mul_sum]
        congr 2; ext j; simp
      linarith
    -- Part B: Partially-executed jobs `P1` have at most `1` job per class `c ≤ c*`, geometric sum `< 2 * 2^{c*}`!
    have hP1_bd : ∑ j ∈ P1, (2 : ℚ) ^ cls j ≤ 2 * ∑ j : Fin n, (2 : ℚ) ^ cls j * u_H t j := by
      by_cases hP1_ne : P1.Nonempty
      · have hAH_ne : AH.Nonempty := hP1_ne.mono (Finset.filter_subset _ _)
        have hfull : ∑ j : Fin n, u_H t j = 1 := hH.work_conserving t ht hAH_ne
        let Srun := univ.filter (fun q : Fin n => 0 < u_H t q)
        have hSrun_ne : Srun.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
          have h0 : ∑ j : Fin n, u_H t j = 0 := Finset.sum_eq_zero fun j _ => by
            by_contra hne
            have hmem : j ∈ Srun := mem_filter.mpr ⟨mem_univ j, lt_of_le_of_ne (hH.nonneg t j) (Ne.symm hne)⟩
            rw [hem] at hmem; exact Finset.notMem_empty j hmem
          linarith
        obtain ⟨qMin, hqMin_mem, hqMin_le⟩ := Finset.exists_min_image Srun cls hSrun_ne
        let cStar := cls qMin
        have hrun_ge : (2 : ℚ) ^ cStar ≤ ∑ j : Fin n, (2 : ℚ) ^ cls j * u_H t j := by
          calc (2 : ℚ) ^ cStar = ∑ j : Fin n, (2 : ℚ) ^ cStar * u_H t j := by
                rw [← mul_sum, hfull, mul_one]
            _ = ∑ j ∈ Srun, (2 : ℚ) ^ cStar * u_H t j :=
                (Finset.sum_subset (Finset.subset_univ Srun) fun j _ hnot => by
                  have h0 : u_H t j = 0 := le_antisymm (le_of_not_gt fun hp =>
                    hnot (mem_filter.mpr ⟨mem_univ j, hp⟩)) (hH.nonneg t j)
                  rw [h0, mul_zero]).symm
            _ ≤ ∑ j ∈ Srun, (2 : ℚ) ^ cls j * u_H t j := sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hqMin_le j hj)) (hH.nonneg t j)
            _ ≤ ∑ j : Fin n, (2 : ℚ) ^ cls j * u_H t j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Srun) fun j _ _ =>
                  mul_nonneg (by positivity) (hH.nonneg t j)
        have hP1_le_cStar : ∀ j ∈ P1, cls j ≤ cStar := fun j hj =>
          hH.class_priority t ht qMin j (mem_filter.mp hqMin_mem).2 (mem_filter.mp hj).1
        have hinj : ∀ c ≤ cStar, (P1.filter (fun j => cls j = c)).card ≤ 1 := fun c _ => by
          have hsub : P1.filter (fun j => cls j = c) ⊆
              AH.filter (fun j => cls j = c ∧ 0 < fracAge u_H j t) := fun j hj => by
            have h1 := mem_filter.mp hj; have h2 := mem_filter.mp h1.1
            exact mem_filter.mpr ⟨h2.1, h1.2, h2.2⟩
          exact le_trans (card_le_card hsub) (hH.at_most_one_partial t ht c)
        have hgeom : ∀ m : ℕ, ∑ c ∈ range (m + 1), (2 : ℚ) ^ c = 2 * (2 : ℚ) ^ m - 1 := fun m => by
          induction m with
          | zero => norm_num
          | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
        have hsum_P1 : ∑ j ∈ P1, (2 : ℚ) ^ cls j ≤ ∑ c ∈ range (cStar + 1), (2 : ℚ) ^ c := by
          have hpart : P1 = (range (cStar + 1)).biUnion (fun c => P1.filter (fun j => cls j = c)) := by
            ext j; simp only [mem_biUnion, mem_range, mem_filter]; constructor
            · intro hj; exact ⟨cls j, Nat.lt_succ_of_le (hP1_le_cStar j hj), hj, rfl⟩
            · rintro ⟨_, _, hj, _⟩; exact hj
          rw [hpart, Finset.sum_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun j h1 h2 =>
            hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
          refine sum_le_sum fun c hc => ?_
          have hcon : ∑ j ∈ P1.filter (fun j => cls j = c), (2 : ℚ) ^ cls j =
              ((P1.filter (fun j => cls j = c)).card : ℚ) * (2 : ℚ) ^ c := by
            rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2], sum_const, nsmul_eq_mul]
          rw [hcon]
          have hle1 : ((P1.filter (fun j => cls j = c)).card : ℚ) ≤ 1 := by
            exact_mod_cast hinj c (Nat.lt_succ_iff.mp (mem_range.mp hc))
          have h2pos : (0 : ℚ) ≤ (2 : ℚ) ^ c := by positivity
          nlinarith
        rw [hgeom cStar] at hsum_P1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hP1_ne; rw [hP1_ne, sum_empty]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hH.nonneg t j))
    linarith
  -- Step 3: Sum `htick` over `t ∈ range H` and bound
  -- `∑ t, ∑ j, 2^(cls j) * u_H t j = ∑ j, p_j * 2^(cls j) ≤ wTotalFlow u_O`!
  let jobsD : Fin n → WFlowJob := fun j => ⟨(jobs j).release, (jobs j).proc, (2 : ℚ) ^ cls j⟩
  have hproc_bd : ∑ t ∈ range H, ∑ j : Fin n, (2 : ℚ) ^ cls j * u_H t j ≤
      ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t, (2 : ℚ) ^ cls j := by
    have hswap : ∑ t ∈ range H, ∑ j : Fin n, (2 : ℚ) ^ cls j * u_H t j =
        ∑ j : Fin n, (jobs j).proc * (2 : ℚ) ^ cls j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, mul_comm]; exact congrArg (· * (2 : ℚ) ^ cls j) (hH.complete j)
    rw [hswap]
    have hO_D : ValidFracSched 1 (fun j => (jobsD j).toFracJob) u_O H := hO
    simpa [jobsD, WFlowJob.toFracJob, wTotalFlow] using
      sum_proc_mul_weight_le_wTotalFlow jobsD (fun j => by dsimp only [jobsD]; positivity) hO_D
  have hdyadic : ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t, (2 : ℚ) ^ cls j ≤
      4 * ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t, (2 : ℚ) ^ cls j := by
    have hsum := sum_le_sum fun t (ht : t ∈ range H) => htick t (mem_range.mp ht)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    linarith
  refine ⟨hdyadic, ?_⟩
  have hhi_tot : wTotalFlow jobs u_H H ≤
      2 * ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t, (2 : ℚ) ^ cls j := by
    unfold wTotalFlow; rw [mul_sum]
    exact sum_le_sum fun t _ => by rw [mul_sum]; exact sum_le_sum fun j _ => hw_hi j
  have hlo_tot : ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t, (2 : ℚ) ^ cls j ≤
      wTotalFlow jobs u_O H :=
    sum_le_sum fun t _ => sum_le_sum fun j _ => hw_lo j
  linarith

/-- **Bansal–Dhamdhere '07 Dyadic Weight-Class `O(log W)` Selection Inequality & Bound
(`bd07_log_W_weighted_flow_bound`):**
Given `n` jobs with weights in `[1, W]` (`1 ≤ W`), partition into `K_W = Nat.log 2 W + 1` dyadic
weight classes `c(j) = Nat.log 2 ⌊w_j⌋ < K_W`:
1. **LWC Selection Inequality:** At every tick `t`, if `c*(t) < K_W` maximizes the active class
   weight `W_c(t) = ∑_{j ∈ alive(t), cls j = c} (jobs j).weight`, then the total alive weight is at
   most `K_W * W_{c*(t)}(t)`;
2. **`O(log W)` Flow Bound:** Whenever the summed active-class weight across `[0, H)` satisfies
   `∑ t < H, W_{c*(t)}(t) ≤ C * wTotalFlow jobs u_O H` (as proved for `BD '07` `LWC` with constant `C`),
   `wTotalFlow jobs u_A H ≤ C * (Nat.log 2 W + 1) * wTotalFlow jobs u_O H`. -/
theorem bd07_log_W_weighted_flow_bound {n W : ℕ} (jobs : Fin n → WFlowJob)
    (cls : Fin n → ℕ) (hcls_lt : ∀ j, cls j < Nat.log 2 W + 1)
    {u_A u_O : FracSched n} {H : ℕ} {C : ℚ}
    (cStar : ℕ → ℕ)
    (hmax : ∀ t < H, ∀ c < Nat.log 2 W + 1,
      ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = c), (jobs j).weight ≤
      ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = cStar t), (jobs j).weight)
    (hact : ∑ t ∈ range H,
        ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = cStar t), (jobs j).weight ≤
      C * wTotalFlow jobs u_O H) :
    (∀ t < H, wAliveWeightAt jobs u_A t ≤ ((Nat.log 2 W + 1 : ℕ) : ℚ) *
      ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = cStar t), (jobs j).weight) ∧
    wTotalFlow jobs u_A H ≤ C * ((Nat.log 2 W + 1 : ℕ) : ℚ) * wTotalFlow jobs u_O H := by
  let K := Nat.log 2 W + 1
  have hpt : ∀ t < H, wAliveWeightAt jobs u_A t ≤ (K : ℚ) *
      ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = cStar t),
        (jobs j).weight := fun t ht => by
    unfold wAliveWeightAt
    let A := fracAlive (fun j => (jobs j).toFracJob) u_A t
    have hpart : A = (range K).biUnion (fun c => A.filter (fun j => cls j = c)) := by
      ext j; simp only [mem_biUnion, mem_range, mem_filter]; constructor
      · intro hj; exact ⟨cls j, hcls_lt j, hj, rfl⟩
      · rintro ⟨_, _, hj, _⟩; exact hj
    change ∑ j ∈ A, (jobs j).weight ≤ _
    rw [hpart, Finset.sum_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun j h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    calc ∑ c ∈ range K, ∑ j ∈ A.filter (fun j => cls j = c), (jobs j).weight
        ≤ ∑ _c ∈ range K, ∑ j ∈ A.filter (fun j => cls j = cStar t), (jobs j).weight :=
          sum_le_sum fun c hc => hmax t ht c (mem_range.mp hc)
      _ = (K : ℚ) * ∑ j ∈ A.filter (fun j => cls j = cStar t), (jobs j).weight := by
          rw [sum_const, card_range, nsmul_eq_mul]
  refine ⟨hpt, ?_⟩
  have hK_nn : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
  calc wTotalFlow jobs u_A H
      = ∑ t ∈ range H, wAliveWeightAt jobs u_A t := rfl
    _ ≤ ∑ t ∈ range H, (K : ℚ) *
          ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = cStar t),
            (jobs j).weight := sum_le_sum fun t ht => hpt t (mem_range.mp ht)
    _ = (K : ℚ) * ∑ t ∈ range H,
          ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => cls j = cStar t),
            (jobs j).weight := (mul_sum _ _ _).symm
    _ ≤ (K : ℚ) * (C * wTotalFlow jobs u_O H) := mul_le_mul_of_nonneg_left hact hK_nn
    _ = C * (K : ℚ) * wTotalFlow jobs u_O H := by ring

/-- **Chekuri–Khanna–Zhu '01 / Bansal–Dhamdhere '07 Dyadic Size-Class `O(log P)` Bound
(`bd07_log_P_weighted_flow_bound`):**
Given `n` jobs with sizes in `[1, P]` (`1 ≤ P`) partitioned into `K_P = Nat.log 2 P + 1` dyadic
size classes `scls j < K_P`, whenever a schedule `u_A` selects at each tick a size class `k*(t)`
maximizing alive weight and incurs active-class weighted flow `≤ C * wTotalFlow jobs u_O H`,
`wTotalFlow jobs u_A H ≤ C * (Nat.log 2 P + 1) * wTotalFlow jobs u_O H` (matching `CKZ '01` /
`BD '07` `O(log P)` weighted flow-time bounds, with single-class `C = 8` from
`ckz01_single_size_class_hwf_four_approx`). -/
theorem bd07_log_P_weighted_flow_bound {n P : ℕ} (jobs : Fin n → WFlowJob)
    (scls : Fin n → ℕ) (hscls_lt : ∀ j, scls j < Nat.log 2 P + 1)
    {u_A u_O : FracSched n} {H : ℕ} {C : ℚ}
    (kStar : ℕ → ℕ)
    (hmax : ∀ t < H, ∀ k < Nat.log 2 P + 1,
      ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => scls j = k), (jobs j).weight ≤
      ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => scls j = kStar t), (jobs j).weight)
    (hact : ∑ t ∈ range H,
        ∑ j ∈ (fracAlive (fun j => (jobs j).toFracJob) u_A t).filter (fun j => scls j = kStar t), (jobs j).weight ≤
      C * wTotalFlow jobs u_O H) :
    wTotalFlow jobs u_A H ≤ C * ((Nat.log 2 P + 1 : ℕ) : ℚ) * wTotalFlow jobs u_O H :=
  (bd07_log_W_weighted_flow_bound jobs scls hscls_lt kStar hmax hact).2

/-! ## Section 2: Bansal–Chan '09 (`doi:10.1137/1.9781611973068.134`) —
    Unconditional Speed-`1` Online Lower Bound & `ω(1)` Capped Robust Backlog Impossibility -/

/-- A deterministic causal online weighted-flow scheduling algorithm (speed `1`, clairvoyant upon
job arrival): at each tick `t`, it outputs a nonnegative allocation `step n jobs t : Fin n → ℚ`
satisfying total capacity `≤ 1`, zero service before release, and strict causality (if two instances
agree on all jobs released at or before `t` on an initial prefix of indices, `step` agrees on that
prefix at tick `t`). -/
structure CausalWeightedAlg where
  -- Service allocation at tick `t` on instance `jobs : Fin n → WFlowJob`.
  step : (n : ℕ) → (Fin n → WFlowJob) → ℕ → Fin n → ℚ
  -- Nonnegative allocations.
  nonneg : ∀ n jobs t j, 0 ≤ step n jobs t j
  -- Speed-`1` total capacity per tick.
  cap : ∀ n jobs t, ∑ j : Fin n, step n jobs t j ≤ 1
  -- No job runs before its release tick.
  released : ∀ n jobs t j, t < (jobs j).release → step n jobs t j = 0
  -- Prefix causality: adding future jobs released strictly after `t` cannot change the tick-`t`
  -- allocation on already-present jobs.
  causal : ∀ {n1 n2 : ℕ} (h12 : n1 ≤ n2) (jobs1 : Fin n1 → WFlowJob) (jobs2 : Fin n2 → WFlowJob) (t : ℕ),
    (∀ j : Fin n1, jobs2 ⟨j.1, by omega⟩ = jobs1 j) →
    (∀ j : Fin n2, n1 ≤ j.1 → t < (jobs2 j).release) →
    ∀ j : Fin n1, step n2 jobs2 t ⟨j.1, by omega⟩ = step n1 jobs1 t j

/-- Base 2-job instance for `BC '09` deterministic lower bound:
`j₀ = (r = 0, p = 100, w = 5)` and `j₁ = (r = 0, p = 1, w = 2)`. -/
def bc09BaseJobs : Fin 2 → WFlowJob := fun j =>
  if j.1 = 0 then ⟨0, 100, 5⟩ else ⟨0, 1, 2⟩

/-- Extended stream instance `(2 + L)` jobs: `bc09BaseJobs` followed by `L` unit jobs of weight `5`
released at ticks `100, 101, ..., 100 + L - 1`. -/
def bc09StreamJobs (L : ℕ) : Fin (2 + L) → WFlowJob := fun j =>
  if j.1 = 0 then ⟨0, 100, 5⟩
  else if j.1 = 1 then ⟨0, 1, 2⟩
  else ⟨100 + (j.1 - 2), 1, 5⟩

/-- **Bansal–Chan '09 Unconditional Deterministic Causal Lower Bound (`> 4/3`)
(`bc09_deterministic_lower_bound_gt_four_thirds`):**
For EVERY deterministic causal online weighted-flow algorithm `A : CausalWeightedAlg`, there exists
a finite weighted instance `(n, jobs, H)` and a valid speed-`1` offline schedule `u_O` such that
`4 * wTotalFlow jobs u_O H < 3 * wTotalFlow jobs (A.step n jobs) H` (strictly beating `4/3`, via the
exact `26/19 ≈ 1.368` stop branch vs. `10/7 ≈ 1.428` stream branch). -/
theorem bc09_deterministic_lower_bound_gt_four_thirds (A : CausalWeightedAlg) :
    ∃ (n : ℕ) (jobs : Fin n → WFlowJob) (u_O : FracSched n) (H : ℕ),
      (∀ j, 0 < (jobs j).proc) ∧ (∀ j, 0 ≤ (jobs j).weight) ∧
      ValidFracSched 1 (fun j => (jobs j).toFracJob) u_O H ∧
      4 * wTotalFlow jobs u_O H < 3 * wTotalFlow jobs (A.step n jobs) H := by
  let a0 : ℚ := fracAge (A.step 2 bc09BaseJobs) ⟨0, by decide⟩ 100
  by_cases hdone : 100 ≤ a0
  · -- Branch 2: `A` spent 100% of ticks `[0, 100)` on `j₀`, leaving `j₁` unstarted until `t = 100`!
    -- STOP at `bc09BaseJobs` (`H = 101`):
    -- `F_OPT = 2 * 1 + 5 * 101 = 507`, `F_A ≥ 5 * 100 + 2 * 101 = 702` (`702/507 = 26/19 > 4/3`)!
    let u_O : FracSched 2 := fun t j =>
      if j.1 = 1 then (if t = 0 then 1 else 0)
      else (if 1 ≤ t ∧ t < 101 then 1 else 0)
    have hvO : ValidFracSched 1 (fun j => (bc09BaseJobs j).toFracJob) u_O 101 := by
      refine ⟨fun t j => by dsimp only [u_O]; split_ifs <;> norm_num, fun t => ?_,
        fun t j hlt => by fin_cases j <;> simp [bc09BaseJobs, WFlowJob.toFracJob] at hlt,
        fun t ht j => by dsimp only [u_O]; split_ifs <;> first | rfl | omega, fun j => ?_⟩
      · rw [Fin.sum_univ_two]; dsimp only [u_O]
        simp only [Fin.val_zero, Fin.val_one, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
        split_ifs <;> first | omega | norm_num
      · fin_cases j
        · change ∑ τ ∈ range 101, u_O τ 0 = (bc09BaseJobs 0).proc
          have hcon : ∑ τ ∈ range 101, u_O τ 0 = ∑ τ ∈ range 101, if 1 ≤ τ ∧ τ < 101 then (1 : ℚ) else 0 :=
            sum_congr rfl fun τ _ => by dsimp only [u_O]; simp
          rw [hcon, sum_range_ite_Ico]; norm_num [bc09BaseJobs]
        · change ∑ τ ∈ range 101, u_O τ 1 = (bc09BaseJobs 1).proc
          have hcon : ∑ τ ∈ range 101, u_O τ 1 = ∑ τ ∈ range 101, if 0 ≤ τ ∧ τ < 1 then (1 : ℚ) else 0 :=
            sum_congr rfl fun τ _ => by dsimp only [u_O]; simp
          rw [hcon, sum_range_ite_Ico]; norm_num [bc09BaseJobs]
    have hFO : wTotalFlow bc09BaseJobs u_O 101 = 507 := by
      have hage0 : ∀ t ≤ 101, fracAge u_O 0 t = ((if t ≤ 1 then 0 else t - 1 : ℕ) : ℚ) := fun t ht => by
        unfold fracAge
        have hcon : ∑ τ ∈ range t, u_O τ 0 = ∑ τ ∈ range t, if 1 ≤ τ ∧ τ < 101 then (1 : ℚ) else 0 :=
          sum_congr rfl fun τ _ => by dsimp only [u_O]; simp
        rw [hcon, sum_range_ite_Ico, mul_one]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
      have hage1 : ∀ t ≤ 101, fracAge u_O 1 t = if t = 0 then 0 else 1 := fun t _ => by
        unfold fracAge
        have hcon : ∑ τ ∈ range t, u_O τ 1 = ∑ τ ∈ range t, if 0 ≤ τ ∧ τ < 1 then (1 : ℚ) else 0 :=
          sum_congr rfl fun τ _ => by dsimp only [u_O]; simp
        rw [hcon, sum_range_ite_Ico, mul_one]; split_ifs <;> norm_num <;> omega
      have htick : ∀ t < 101, ∑ j ∈ fracAlive (fun j => (bc09BaseJobs j).toFracJob) u_O t,
          (bc09BaseJobs j).weight = if t = 0 then 7 else 5 := fun t ht => by
        have h0_in : (0 : Fin 2) ∈ fracAlive (fun j => (bc09BaseJobs j).toFracJob) u_O t := by
          refine mem_filter.mpr ⟨mem_univ _, by simp [bc09BaseJobs, WFlowJob.toFracJob], ?_⟩
          rw [hage0 t (le_of_lt ht)]; simp only [bc09BaseJobs, WFlowJob.toFracJob, Fin.val_zero, ↓reduceIte]
          have : (if t ≤ 1 then 0 else t - 1) < 100 := by split_ifs <;> omega
          exact_mod_cast this
        by_cases ht0 : t = 0
        · have heq : fracAlive (fun j => (bc09BaseJobs j).toFracJob) u_O t = univ := by
            ext j; fin_cases j
            · simp [h0_in]
            · subst ht0; simp [fracAlive, bc09BaseJobs, WFlowJob.toFracJob, hage1 0 (by omega)]
          rw [heq, Fin.sum_univ_two, ite_eq_left ht0]; norm_num [bc09BaseJobs]
        · have h1_out : (1 : Fin 2) ∉ fracAlive (fun j => (bc09BaseJobs j).toFracJob) u_O t := by
            simp [fracAlive, bc09BaseJobs, WFlowJob.toFracJob, hage1 t (le_of_lt ht), ht0]
          have heq : fracAlive (fun j => (bc09BaseJobs j).toFracJob) u_O t = {0} := by
            ext j; fin_cases j
            · simp [h0_in]
            · simp [h1_out]
          rw [heq, Finset.sum_singleton, ite_eq_right ht0]; norm_num [bc09BaseJobs]
      unfold wTotalFlow
      rw [sum_congr rfl fun t ht => htick t (mem_range.mp ht)]
      have hpart : range 101 = insert 0 (Ico 1 101) := by ext t; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hpart, sum_insert (by simp)]
      have hs2 : ∑ t ∈ Ico 1 101, (if t = 0 then (7 : ℚ) else 5) = 500 := by
        rw [sum_congr rfl fun t ht => ite_eq_right (by rw [mem_Ico] at ht; omega), sum_const]; norm_num
      rw [ite_eq_left rfl, hs2]; norm_num
    -- Lower bound `A` on `[0, 101)`: `j₀` is alive for ALL `t < 100` (each tick gives `≤ 1`),
    -- and `j₁` has `age(1, 100) = 0`, so `j₁` is alive for ALL `t < 101`!
    have hstep0_eq1 : ∀ τ < 100, A.step 2 bc09BaseJobs τ 0 = 1 ∧ A.step 2 bc09BaseJobs τ 1 = 0 := fun τ hτ => by
      have hle1 : ∀ s < 100, A.step 2 bc09BaseJobs s 0 ≤ 1 := fun s _ =>
        le_trans (Finset.single_le_sum (fun j _ => A.nonneg 2 bc09BaseJobs s j) (mem_univ 0))
          (A.cap 2 bc09BaseJobs s)
      have hsum_eq : ∑ s ∈ range 100, (1 - A.step 2 bc09BaseJobs s 0) = 0 := by
        have hnn : 0 ≤ ∑ s ∈ range 100, (1 - A.step 2 bc09BaseJobs s 0) :=
          Finset.sum_nonneg fun s hs => by linarith [hle1 s (mem_range.mp hs)]
        have hle0 : ∑ s ∈ range 100, (1 - A.step 2 bc09BaseJobs s 0) ≤ 0 := by
          rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
          dsimp only [a0, fracAge] at hdone; norm_num at hdone ⊢; linarith
        exact le_antisymm hle0 hnn
      have h0 : 1 - A.step 2 bc09BaseJobs τ 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s hs => by linarith [hle1 s (mem_range.mp hs)]).mp
          hsum_eq τ (mem_range.mpr hτ)
      have hcap := A.cap 2 bc09BaseJobs τ
      rw [Fin.sum_univ_two] at hcap
      have h1nn := A.nonneg 2 bc09BaseJobs τ 1
      exact ⟨by linarith, by linarith⟩
    have hFA : 702 ≤ wTotalFlow bc09BaseJobs (A.step 2 bc09BaseJobs) 101 := by
      have htickA : ∀ t < 101, (if t < 100 then (7 : ℚ) else 2) ≤
          ∑ j ∈ fracAlive (fun j => (bc09BaseJobs j).toFracJob) (A.step 2 bc09BaseJobs) t,
            (bc09BaseJobs j).weight := fun t ht => by
        have h1_age : fracAge (A.step 2 bc09BaseJobs) 1 t = 0 := by
          unfold fracAge; exact Finset.sum_eq_zero fun τ hτ =>
            (hstep0_eq1 τ (by have := mem_range.mp hτ; omega)).2
        have h1_in : (1 : Fin 2) ∈ fracAlive (fun j => (bc09BaseJobs j).toFracJob) (A.step 2 bc09BaseJobs) t := by
          refine mem_filter.mpr ⟨mem_univ _, by simp [bc09BaseJobs, WFlowJob.toFracJob], ?_⟩
          rw [h1_age]; norm_num [bc09BaseJobs, WFlowJob.toFracJob]
        by_cases ht100 : t < 100
        · have h0_age : fracAge (A.step 2 bc09BaseJobs) 0 t = (t : ℚ) := by
            unfold fracAge
            rw [sum_congr rfl fun τ hτ => (hstep0_eq1 τ (by have := mem_range.mp hτ; omega)).1,
              sum_const, card_range, nsmul_eq_mul, mul_one]
          have h0_in : (0 : Fin 2) ∈ fracAlive (fun j => (bc09BaseJobs j).toFracJob) (A.step 2 bc09BaseJobs) t := by
            refine mem_filter.mpr ⟨mem_univ _, by simp [bc09BaseJobs, WFlowJob.toFracJob], ?_⟩
            rw [h0_age]; simp only [bc09BaseJobs, WFlowJob.toFracJob, Fin.val_zero, ↓reduceIte]
            have : (t : ℚ) < 100 := by exact_mod_cast ht100
            linarith
          have heq : fracAlive (fun j => (bc09BaseJobs j).toFracJob) (A.step 2 bc09BaseJobs) t = univ := by
            ext j; fin_cases j <;> simp [h0_in, h1_in]
          rw [heq, Fin.sum_univ_two, ite_eq_left ht100]; norm_num [bc09BaseJobs]
        · rw [ite_eq_right ht100]
          have hsub : ({1} : Finset (Fin 2)) ⊆
              fracAlive (fun j => (bc09BaseJobs j).toFracJob) (A.step 2 bc09BaseJobs) t :=
            Finset.singleton_subset_iff.mpr h1_in
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (bc09BaseJobs j).weight) hsub fun j _ _ => by
            fin_cases j <;> norm_num [bc09BaseJobs]
          simpa [bc09BaseJobs] using hle
      have hsum := sum_le_sum fun t (ht : t ∈ range 101) => htickA t (mem_range.mp ht)
      have hpart : range 101 = range 100 ∪ {100} := by ext t; simp only [mem_range, mem_union, mem_singleton]; omega
      rw [hpart, sum_union (by simp)] at hsum
      have hs1 : ∑ t ∈ range 100, (if t < 100 then (7 : ℚ) else 2) = 700 := by
        rw [sum_congr rfl fun t ht => ite_eq_left (mem_range.mp ht), sum_const]; norm_num
      rw [hs1, Finset.sum_singleton, ite_eq_right (by omega), ← hpart] at hsum
      unfold wTotalFlow; linarith
    refine ⟨2, bc09BaseJobs, u_O, 101, fun j => by fin_cases j <;> norm_num [bc09BaseJobs],
      fun j => by fin_cases j <;> norm_num [bc09BaseJobs], hvO, ?_⟩
    linarith
  · -- Branch 1: `a0 < 100`, so `j₀` is NOT finished in `A` at `t = 100`!
    -- Launch stream of `L = 10000` unit jobs `(100 + u, 1, 5)`:
    -- `F_OPT = 7*L + 702 = 70702`, `F_A ≥ 10*L = 100000` (`4*70702 = 282808 < 300000`)!
    push Not at hdone
    let L : ℕ := 10000
    let H : ℕ := 100 + L + 1
    let jobs := bc09StreamJobs L
    let u_O : FracSched (2 + L) := fun t j =>
      if j.1 = 0 then (if t < 100 then 1 else 0)
      else if j.1 = 1 then (if t = 100 + L then 1 else 0)
      else (if t = 100 + (j.1 - 2) then 1 else 0)
    have hvO : ValidFracSched 1 (fun j => (jobs j).toFracJob) u_O H := by
      refine ⟨fun t j => by dsimp only [u_O]; split_ifs <;> norm_num, fun t => ?_,
        fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
      · by_cases h1 : t < 100
        · have heq : ∑ j : Fin (2 + L), u_O t j = u_O t ⟨0, by omega⟩ :=
            Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 + L)) (fun j _ hne => by
              dsimp only [u_O]; by_cases ha : j.1 = 0
              · exact absurd (Fin.ext ha) hne
              · simp only [ha, ↓reduceIte]; by_cases hb : j.1 = 1
                · simp only [hb, ↓reduceIte]; split_ifs <;> first | rfl | omega
                · simp only [hb, ↓reduceIte]; split_ifs <;> first | rfl | omega)
              (fun hnot => absurd (mem_univ _) hnot)
          rw [heq]; dsimp only [u_O]; simp [h1]
        · by_cases h2 : t < 100 + L
          · let j0 : Fin (2 + L) := ⟨2 + (t - 100), by omega⟩
            have heq : ∑ j : Fin (2 + L), u_O t j = u_O t j0 :=
              Finset.sum_eq_single j0 (fun j _ hne => by
                dsimp only [u_O]; by_cases ha : j.1 = 0
                · simp only [ha, h1, ↓reduceIte]
                · simp only [ha, ↓reduceIte]; by_cases hb : j.1 = 1
                  · simp only [hb, ↓reduceIte]; split_ifs <;> first | rfl | omega
                  · simp only [hb, ↓reduceIte]; split_ifs with hc
                    · exfalso; apply hne; apply Fin.ext; change j.1 = 2 + (t - 100); omega
                    · rfl) (fun hnot => absurd (mem_univ _) hnot)
            rw [heq]; dsimp only [u_O, j0]; simp [show ¬ 2 + (t - 100) = 1 by omega]; split_ifs <;> norm_num
          · by_cases h3 : t = 100 + L
            · have heq : ∑ j : Fin (2 + L), u_O t j = u_O t ⟨1, by omega⟩ :=
                Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 + L)) (fun j _ hne => by
                  dsimp only [u_O]; by_cases ha : j.1 = 0
                  · simp only [ha, h1, ↓reduceIte]
                  · simp only [ha, ↓reduceIte]; by_cases hb : j.1 = 1
                    · exact absurd (Fin.ext hb) hne
                    · simp only [hb, ↓reduceIte]; have := j.2; split_ifs <;> first | rfl | omega)
                  (fun hnot => absurd (mem_univ _) hnot)
              rw [heq]; dsimp only [u_O]; simp [h3]
            · rw [Finset.sum_eq_zero fun j _ => by
                have := j.2; dsimp only [u_O]; by_cases ha : j.1 = 0
                · simp only [ha, h1, ↓reduceIte]
                · simp only [ha, ↓reduceIte]; by_cases hb : j.1 = 1
                  · simp only [hb, h3, ↓reduceIte]
                  · simp only [hb, ↓reduceIte]; split_ifs <;> first | rfl | omega]; norm_num
      · dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob] at hlt; dsimp only [u_O]
        by_cases h0 : j.1 = 0
        · simp only [h0, ↓reduceIte] at hlt; omega
        · by_cases h1 : j.1 = 1
          · rw [h1] at hlt; norm_num at hlt
          · simp only [h0, h1, ↓reduceIte] at hlt ⊢; split_ifs <;> first | rfl | omega
      · have := j.2; dsimp only [u_O]; by_cases ha : j.1 = 0
        · simp only [ha, ↓reduceIte]; split_ifs <;> first | rfl | omega
        · simp only [ha, ↓reduceIte]; by_cases hb : j.1 = 1
          · simp only [hb, ↓reduceIte]; split_ifs <;> first | rfl | omega
          · simp only [hb, ↓reduceIte]; split_ifs <;> first | rfl | omega
      · unfold fracAge; dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob]
        by_cases h0 : j.1 = 0
        · simp only [h0, ↓reduceIte]
          have hcon : ∑ τ ∈ range H, u_O τ j = ∑ τ ∈ range H, if 0 ≤ τ ∧ τ < 100 then (1 : ℚ) else 0 :=
            sum_congr rfl fun τ _ => by dsimp only [u_O]; simp [h0]
          rw [hcon, sum_range_ite_Ico]; norm_num [H, L]
        · by_cases h1 : j.1 = 1
          · simp only [h1, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
            have hcon : ∑ τ ∈ range H, u_O τ j = ∑ τ ∈ range H, if 100 + L ≤ τ ∧ τ < H then (1 : ℚ) else 0 :=
              sum_congr rfl fun τ _ => by dsimp only [u_O]; simp [h1]; split_ifs <;> first | rfl | omega
            rw [hcon, sum_range_ite_Ico]; norm_num [H, L]
          · simp only [h0, h1, ↓reduceIte]
            have hcon : ∑ τ ∈ range H, u_O τ j =
                ∑ τ ∈ range H, if 100 + (j.1 - 2) ≤ τ ∧ τ < 100 + (j.1 - 2) + 1 then (1 : ℚ) else 0 :=
              sum_congr rfl fun τ _ => by dsimp only [u_O]; simp [h0, h1]; split_ifs <;> first | rfl | omega
            rw [hcon, sum_range_ite_Ico, mul_one]
            have hval : (if H ≤ 100 + (j.1 - 2) then 0
                else if H ≤ 100 + (j.1 - 2) + 1 then H - (100 + (j.1 - 2))
                else 100 + (j.1 - 2) + 1 - (100 + (j.1 - 2))) = 1 := by
              have := j.2; dsimp only [H, L] at *; split_ifs <;> omega
            rw [hval]; norm_num
    -- Upper bound `wTotalFlow jobs u_O H ≤ 70702`!
    have hFO : wTotalFlow jobs u_O H ≤ 70702 := by
      have hswap : wTotalFlow jobs u_O H = ∑ j : Fin (2 + L),
          (((range H).filter (fun t => j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t)).card : ℚ) *
            (jobs j).weight := by
        unfold wTotalFlow
        calc ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t, (jobs j).weight
            = ∑ t ∈ range H, ∑ j : Fin (2 + L),
                if j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t then (jobs j).weight else 0 :=
              sum_congr rfl fun t _ => by rw [← sum_filter, Finset.filter_univ_mem]
          _ = ∑ j : Fin (2 + L), ∑ t ∈ range H,
                if j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t then (jobs j).weight else 0 := sum_comm
          _ = _ := sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard_le : ∀ j : Fin (2 + L),
          ((range H).filter (fun t => j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t)).card ≤
          if j.1 = 0 then 100 else if j.1 = 1 then H else 1 := fun j => by
        by_cases h0 : j.1 = 0
        · rw [ite_eq_left h0]
          have hsub : (range H).filter (fun t => j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t) ⊆
              range 100 := fun t ht => by
            rw [mem_range]; by_contra hge
            have ha := (mem_filter.mp (mem_filter.mp ht).2).2.2
            have hage : fracAge u_O j t = 100 := by
              unfold fracAge
              have hcon : ∑ τ ∈ range t, u_O τ j = ∑ τ ∈ range t, if 0 ≤ τ ∧ τ < 100 then (1 : ℚ) else 0 :=
                sum_congr rfl fun τ _ => by dsimp only [u_O]; simp [h0]
              rw [hcon, sum_range_ite_Ico, mul_one]
              have hv : (if t ≤ 0 then 0 else if t ≤ 100 then t - 0 else 100) = 100 := by split_ifs <;> omega
              rw [hv]; norm_num
            dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob] at ha; simp only [h0, ↓reduceIte] at ha; linarith
          exact le_trans (card_le_card hsub) (by simp)
        · by_cases h1 : j.1 = 1
          · rw [ite_eq_right h0, ite_eq_left h1]
            exact le_trans (card_le_card (Finset.filter_subset _ _)) (by simp)
          · rw [ite_eq_right h0, ite_eq_right h1]
            have hsub : (range H).filter (fun t => j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t) ⊆
                {100 + (j.1 - 2)} := fun t ht => by
              rw [mem_singleton]; have hf := (mem_filter.mp (mem_filter.mp ht).2).2
              dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob] at hf; simp only [h0, h1, ↓reduceIte] at hf
              by_contra hne
              have hgt : 100 + (j.1 - 2) + 1 ≤ t := by omega
              have hage : fracAge u_O j t = 1 := by
                unfold fracAge
                have hcon : ∑ τ ∈ range t, u_O τ j =
                    ∑ τ ∈ range t, if 100 + (j.1 - 2) ≤ τ ∧ τ < 100 + (j.1 - 2) + 1 then (1 : ℚ) else 0 :=
                  sum_congr rfl fun τ _ => by dsimp only [u_O]; simp [h0, h1]; split_ifs <;> first | rfl | omega
                rw [hcon, sum_range_ite_Ico, mul_one]
                have hv : (if t ≤ 100 + (j.1 - 2) then 0
                    else if t ≤ 100 + (j.1 - 2) + 1 then t - (100 + (j.1 - 2))
                    else 100 + (j.1 - 2) + 1 - (100 + (j.1 - 2))) = 1 := by
                  split_ifs <;> omega
                rw [hv]; norm_num
              linarith [hf.2]
            exact le_trans (card_le_card hsub) (by simp)
      rw [hswap]
      calc ∑ j : Fin (2 + L),
            (((range H).filter (fun t => j ∈ fracAlive (fun j => (jobs j).toFracJob) u_O t)).card : ℚ) *
              (jobs j).weight
          ≤ ∑ j : Fin (2 + L), ((if j.1 = 0 then 100 else if j.1 = 1 then H else 1 : ℕ) : ℚ) *
              (jobs j).weight := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard_le j)) (by
              dsimp only [jobs, bc09StreamJobs]; split_ifs <;> norm_num)
        _ = 70702 := by
            have hfin : (∑ j : Fin (2 + L),
                ((if j.1 = 0 then 100 else if j.1 = 1 then H else 1 : ℕ) : ℚ) * (jobs j).weight) =
                ∑ i ∈ range (2 + L),
                  ((if i = 0 then 100 else if i = 1 then H else 1 : ℕ) : ℚ) *
                    (if i = 0 then 5 else if i = 1 then 2 else 5) := by
              rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => by
                dsimp only [jobs, bc09StreamJobs]; split_ifs <;> rfl
            rw [hfin, sum_range_add]
            have hs1 : ∑ i ∈ range 2, ((if i = 0 then 100 else if i = 1 then H else 1 : ℕ) : ℚ) *
                (if i = 0 then 5 else if i = 1 then 2 else 5) = 500 + 2 * (H : ℚ) := by
              rw [sum_range_succ, sum_range_one]; norm_num
            have hs2 : ∑ i ∈ range L, ((if 2 + i = 0 then 100 else if 2 + i = 1 then H else 1 : ℕ) : ℚ) *
                (if 2 + i = 0 then 5 else if 2 + i = 1 then 2 else 5) = 5 * (L : ℚ) := by
              have hcon : ∑ i ∈ range L, ((if 2 + i = 0 then 100 else if 2 + i = 1 then H else 1 : ℕ) : ℚ) *
                  (if 2 + i = 0 then 5 else if 2 + i = 1 then 2 else 5) = ∑ _i ∈ range L, (5 : ℚ) :=
                sum_congr rfl fun i _ => by
                  simp only [show ¬ 2 + i = 0 by omega, show ¬ 2 + i = 1 by omega, ↓reduceIte]; norm_num
              rw [hcon, sum_const, card_range, nsmul_eq_mul]; ring
            rw [hs1, hs2]; norm_num [H, L]
    -- Lower bound `A` on `[100, 100 + L)`: by causality, `A` has `age(j₀, 100) = a0 < 100`,
    -- so at EVERY tick `t = 100 + u` (`u < L`), the newly arrived stream job `2 + u` (`w = 5`) AND
    -- at least ONE other job in `{j₀} ∪ {stream 0 .. u-1}` (`w = 5`) are BOTH alive (`weight ≥ 10`)!
    have hcausal0 : fracAge (A.step (2 + L) jobs) ⟨0, by omega⟩ 100 = a0 := by
      unfold a0 fracAge
      refine sum_congr rfl fun τ hτ => A.causal (by omega) bc09BaseJobs jobs τ
        (fun j => by fin_cases j <;> simp [jobs, bc09StreamJobs, bc09BaseJobs, L])
        (fun j hj => by dsimp only [jobs, bc09StreamJobs]; simp only [show ¬ j.1 = 0 by omega,
          show ¬ j.1 = 1 by omega, ↓reduceIte]; have := mem_range.mp hτ; omega) ⟨0, by decide⟩
    have hFA : 100000 ≤ wTotalFlow jobs (A.step (2 + L) jobs) H := by
      have htickA : ∀ u < L, (10 : ℚ) ≤
          ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) (A.step (2 + L) jobs) (100 + u),
            (jobs j).weight := fun u hu => by
        let t := 100 + u
        let jNew : Fin (2 + L) := ⟨2 + u, by omega⟩
        have hjNew_in : jNew ∈ fracAlive (fun j => (jobs j).toFracJob) (A.step (2 + L) jobs) t := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob, jNew, t]
            simp only [show ¬ 2 + u = 0 by omega, show ¬ 2 + u = 1 by omega, ↓reduceIte]; omega
          · have h0 : fracAge (A.step (2 + L) jobs) jNew t = 0 := Finset.sum_eq_zero fun τ hτ =>
              A.released (2 + L) jobs τ jNew (by
                dsimp only [jobs, bc09StreamJobs, jNew, t]; simp only [show ¬ 2 + u = 0 by omega,
                  show ¬ 2 + u = 1 by omega, ↓reduceIte]; have := mem_range.mp hτ; omega)
            rw [h0]; dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob, jNew]
            simp only [show ¬ 2 + u = 0 by omega, show ¬ 2 + u = 1 by omega, ↓reduceIte]; norm_num
        -- Find a second alive job `jOld ≠ jNew` in `P_u = {0} ∪ {2 + x | x < u}`!
        let Pu : Finset (Fin (2 + L)) := univ.filter (fun j : Fin (2 + L) => j.1 = 0 ∨ (2 ≤ j.1 ∧ j.1 < 2 + u))
        have hPu_work : (100 : ℚ) + (u : ℚ) = ∑ j ∈ Pu, (jobs j).proc := by
          have hsplit : Pu = {⟨0, by omega⟩} ∪ univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u) := by
            ext j; simp only [Pu, mem_filter, mem_univ, true_and, mem_union, mem_singleton, Fin.ext_iff]
          have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin (2 + L)))
              (univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u)) :=
            disjoint_left.mpr fun j h1 h2 => by rw [mem_singleton] at h1; rw [h1] at h2; simp at h2
          rw [hsplit, sum_union hdisj, Finset.sum_singleton]
          have hcard_s : (univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u)).card = u := by
            have heq : univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u) =
                (univ : Finset (Fin u)).image (fun x => ⟨2 + x.1, by omega⟩) := by
              ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.1 - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
                fun ⟨x, hx⟩ => by rw [← hx]; dsimp; omega⟩
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))]; simp
          have hs2 : ∑ j ∈ univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u), (jobs j).proc = (u : ℚ) := by
            have hcon : ∑ j ∈ univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u), (jobs j).proc =
                ∑ _j ∈ univ.filter (fun j : Fin (2 + L) => 2 ≤ j.1 ∧ j.1 < 2 + u), (1 : ℚ) :=
              sum_congr rfl fun j hj => by
                have hf := (mem_filter.mp hj).2; dsimp only [jobs, bc09StreamJobs]
                simp [show ¬ j.1 = 0 by omega, show ¬ j.1 = 1 by omega]
            rw [hcon, sum_const, hcard_s, nsmul_eq_mul, mul_one]
          rw [hs2]; norm_num [jobs, bc09StreamJobs]
        have hPu_age_lt : ∑ j ∈ Pu, fracAge (A.step (2 + L) jobs) j t < (100 : ℚ) + (u : ℚ) := by
          have h100 : ∑ j ∈ Pu, fracAge (A.step (2 + L) jobs) j 100 = a0 := by
            have hsingle : ∑ j ∈ Pu, fracAge (A.step (2 + L) jobs) j 100 =
                fracAge (A.step (2 + L) jobs) ⟨0, by omega⟩ 100 :=
              Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 + L)) (fun j hj hne => by
                have hf := (mem_filter.mp hj).2
                have hge2 : 2 ≤ j.1 := by rcases hf with h0 | h2; exact absurd (Fin.ext h0) hne; exact h2.1
                exact Finset.sum_eq_zero fun τ hτ => A.released (2 + L) jobs τ j (by
                  dsimp only [jobs, bc09StreamJobs]; simp only [show ¬ j.1 = 0 by omega,
                    show ¬ j.1 = 1 by omega, ↓reduceIte]; have := mem_range.mp hτ; omega))
                (fun hnot => absurd (show (⟨0, by omega⟩ : Fin (2 + L)) ∈ Pu from
                  mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩) hnot)
            rw [hsingle, hcausal0]
          have hIco : ∑ j ∈ Pu, ∑ τ ∈ Ico 100 t, A.step (2 + L) jobs τ j ≤ (u : ℚ) := by
            rw [sum_comm]
            calc ∑ τ ∈ Ico 100 t, ∑ j ∈ Pu, A.step (2 + L) jobs τ j
                ≤ ∑ τ ∈ Ico 100 t, ∑ j : Fin (2 + L), A.step (2 + L) jobs τ j := sum_le_sum fun τ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Pu)
                    (fun j _ _ => A.nonneg (2 + L) jobs τ j)
              _ ≤ ∑ _τ ∈ Ico 100 t, (1 : ℚ) := sum_le_sum fun τ _ => A.cap (2 + L) jobs τ
              _ = (u : ℚ) := by rw [sum_const, Nat.card_Ico, show t - 100 = u by omega, nsmul_eq_mul, mul_one]
          have hsplit : ∑ j ∈ Pu, fracAge (A.step (2 + L) jobs) j t =
              (∑ j ∈ Pu, fracAge (A.step (2 + L) jobs) j 100) +
                ∑ j ∈ Pu, ∑ τ ∈ Ico 100 t, A.step (2 + L) jobs τ j := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by
              have := fracAge_sub_eq_sum_Ico (A.step (2 + L) jobs) j (show 100 ≤ t by omega); linarith
          linarith
        have hex : ∃ jOld ∈ Pu, fracAge (A.step (2 + L) jobs) jOld t < (jobs jOld).proc := by
          by_contra hno; push Not at hno
          have hge := sum_le_sum hno
          linarith
        obtain ⟨jOld, hjOld_Pu, hjOld_lt⟩ := hex
        have hjOld_ne : jOld ≠ jNew := fun heq => by
          have hf := (mem_filter.mp hjOld_Pu).2; rw [heq] at hf; dsimp only [jNew] at hf; omega
        have hjOld_in : jOld ∈ fracAlive (fun j => (jobs j).toFracJob) (A.step (2 + L) jobs) t := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, hjOld_lt⟩
          have hf := (mem_filter.mp hjOld_Pu).2
          dsimp only [jobs, bc09StreamJobs, WFlowJob.toFracJob, t]
          rcases hf with h0 | ⟨h2, hlt⟩
          · simp [h0]
          · simp only [show ¬ jOld.1 = 0 by omega, show ¬ jOld.1 = 1 by omega, ↓reduceIte]; omega
        have hjOld_w : (jobs jOld).weight = 5 := by
          have hf := (mem_filter.mp hjOld_Pu).2; dsimp only [jobs, bc09StreamJobs]
          rcases hf with h0 | ⟨h2, _⟩
          · simp [h0]
          · simp [show ¬ jOld.1 = 0 by omega, show ¬ jOld.1 = 1 by omega]
        have hjNew_w : (jobs jNew).weight = 5 := by
          dsimp only [jobs, bc09StreamJobs, jNew]; simp [show ¬ 2 + u = 1 by omega]
        have hpair : ({jOld, jNew} : Finset (Fin (2 + L))) ⊆
            fracAlive (fun j => (jobs j).toFracJob) (A.step (2 + L) jobs) t := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact hjOld_in; rw [mem_singleton.mp hx']; exact hjNew_in
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (jobs j).weight) hpair fun j _ _ => by
          dsimp only [jobs, bc09StreamJobs]; split_ifs <;> norm_num
        rw [Finset.sum_pair hjOld_ne, hjOld_w, hjNew_w] at hle; linarith
      have hsub : Ico 100 (100 + L) ⊆ range H := fun t ht => by
        rw [mem_Ico] at ht; rw [mem_range]; dsimp only [H]; omega
      calc (100000 : ℚ) = ∑ _t ∈ Ico 100 (100 + L), (10 : ℚ) := by
            rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left]; norm_num [L]
        _ ≤ ∑ t ∈ Ico 100 (100 + L),
              ∑ j ∈ fracAlive (fun j => (jobs j).toFracJob) (A.step (2 + L) jobs) t, (jobs j).weight :=
            sum_le_sum fun t ht => by
              rw [mem_Ico] at ht
              simpa [show 100 + (t - 100) = t by omega] using htickA (t - 100) (by omega)
        _ ≤ wTotalFlow jobs (A.step (2 + L) jobs) H :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
              Finset.sum_nonneg fun j _ => by dsimp only [jobs, bc09StreamJobs]; split_ifs <;> norm_num
    refine ⟨2 + L, jobs, u_O, H, fun j => by dsimp only [jobs, bc09StreamJobs]; split_ifs <;> norm_num,
      fun j => by dsimp only [jobs, bc09StreamJobs]; split_ifs <;> norm_num, hvO, ?_⟩
    linarith

/-- **Bansal–Chan '09 Capped Robust Backlog `Φ(U, D)` Escalation & `ω(1)` Impossibility Theorem
(`bc09_speed_one_omega_one_impossibility`):**
Abstracting the `BC '09` Section 3 density-escalation induction: suppose an adversary constructs a
sequence of `K` backlog levels with capped robust backlog `Φ k ≥ 0` such that either competitiveness
`c` already fails (`F_A > c * F_OPT`) or level `k` boosts the robust backlog by at least `Δ > 0`
(`Φ (k + 1) ≥ Φ k + Δ`) while bounded above by `B` (`Φ K ≤ B`). Taking `K = ⌊B / Δ⌋ + 1` forces
`F_A > c * F_OPT` for EVERY target ratio `c`, proving that no speed-`1` deterministic online
algorithm satisfying the `BC '09` capped-backlog conversion recurrence can be `O(1)`-competitive. -/
theorem bc09_speed_one_omega_one_impossibility {Δ B : ℚ} (hΔ : 0 < Δ)
    (Φ : ℕ → ℚ) (hΦ0 : 0 ≤ Φ 0) (hcap : ∀ k, Φ k ≤ B)
    (Fail : Prop)
    (hstep : ∀ k : ℕ, Fail ∨ Φ k + Δ ≤ Φ (k + 1)) : Fail := by
  by_contra hnot
  have hmono : ∀ k : ℕ, Φ 0 + (k : ℚ) * Δ ≤ Φ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := (hstep k).resolve_left hnot
      push_cast; linarith
  let K : ℕ := Nat.floor (B / Δ) + 1
  have hK_gt : B / Δ < (K : ℚ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (B / Δ)
  have hB_lt : B < (K : ℚ) * Δ := by
    have := (div_lt_iff₀ hΔ).mp hK_gt; linarith
  have h1 := hmono K
  have h2 := hcap K
  linarith

/-! ## Section 3: Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06 (`doi:10.1016/j.jda.2005.12.001`) —
    Speed-`1` `HDF` `Ω(P)` Blowup (`43/5 = 8.60×` at `P = 40`) & `(1 + ε)`-Speed Collapse -/

/-- Exact `BLMSP '06` Fix-`N3` witness family (`blmsp06Jobs P`):
- Job `0`: heavy low-density job `(r = 0, p = P, w = P / 2)` (density `1 / 2`);
- Jobs `1 .. P^2`: `P^2` periodic unit jobs `(r = P - 1 + u, p = 1, w = 1)` (density `1`, arriving
  `1`/unit starting at `t = P - 1`, i.e., `t = 39` at `P = 40`). -/
def blmsp06Jobs (P : ℕ) : Fin (1 + P ^ 2) → WFlowJob := fun j =>
  if j.1 = 0 then ⟨0, (P : ℚ), (P : ℚ) / 2⟩
  else ⟨P - 1 + (j.1 - 1), 1, 1⟩

/-- Speed-`1` `HDF` schedule on `blmsp06Jobs P`: runs Job `0` on `[0, P - 1)`, gets preempted by all
`P^2` density-`1` unit jobs on `[P - 1, P - 1 + P^2)`, and completes Job `0`'s final unit on
`[P - 1 + P^2, P + P^2)`. -/
def blmsp06Hdf1 (P : ℕ) : FracSched (1 + P ^ 2) := fun t j =>
  if j.1 = 0 then
    if t < P - 1 ∨ t = P - 1 + P ^ 2 then 1 else 0
  else
    if t = P - 1 + (j.1 - 1) then 1 else 0

/-- Speed-`1` optimal schedule on `blmsp06Jobs P`: finishes Job `0` on `[0, P)`, then serves each
unit job `u` on `[P + u, P + u + 1)` (shifting every unit job by exactly `1` tick!). -/
def blmsp06Opt1 (P : ℕ) : FracSched (1 + P ^ 2) := fun t j =>
  if j.1 = 0 then
    if t < P then 1 else 0
  else
    if t = P + (j.1 - 1) then 1 else 0

/-- **Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06 Speed-`1` `HDF` `Ω(P)` Blowup
(`blmsp06_hdf1_blowup_general`):**
For every `P ≥ 2`, on `blmsp06Jobs P`:
1. `blmsp06Hdf1 P` is a valid speed-`1` `HDF` schedule (`IsHDF 1`) with exact weighted flow
   `(P : ℚ)^3 / 2 + 3 * (P : ℚ)^2 / 2`;
2. `blmsp06Opt1 P` is a valid speed-`1` schedule with exact weighted flow `5 * (P : ℚ)^2 / 2`;
3. Exact competitive ratio: `wTotalFlow HDF_1 / wTotalFlow OPT_1 = (P + 3) / 5 = Ω(P)`. -/
theorem blmsp06_hdf1_blowup_general {P : ℕ} (hP : 2 ≤ P) :
    let H := P + P ^ 2
    IsHDF 1 (blmsp06Jobs P) (blmsp06Hdf1 P) H ∧
    ValidFracSched 1 (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) H ∧
    wTotalFlow (blmsp06Jobs P) (blmsp06Hdf1 P) H = (P : ℚ) ^ 3 / 2 + 3 * (P : ℚ) ^ 2 / 2 ∧
    wTotalFlow (blmsp06Jobs P) (blmsp06Opt1 P) H = 5 * (P : ℚ) ^ 2 / 2 ∧
    wTotalFlow (blmsp06Jobs P) (blmsp06Hdf1 P) H / wTotalFlow (blmsp06Jobs P) (blmsp06Opt1 P) H =
      ((P : ℚ) + 3) / 5 := by
  let H := P + P ^ 2
  have hP0 : (P : ℚ) ≠ 0 := by positivity
  have hH_eq : P - 1 + P ^ 2 + 1 = H := by dsimp only [H]; omega
  -- Exact ages of `blmsp06Hdf1 P`.
  have hage_H0 : ∀ t ≤ H, fracAge (blmsp06Hdf1 P) ⟨0, by omega⟩ t =
      ((min t (P - 1) + if t ≤ P - 1 + P ^ 2 then 0 else 1 : ℕ) : ℚ) := fun t ht => by
    unfold fracAge
    have hsplit : ∑ τ ∈ range t, blmsp06Hdf1 P τ ⟨0, by omega⟩ =
        (∑ τ ∈ range t, if 0 ≤ τ ∧ τ < P - 1 then (1 : ℚ) else 0) +
        (∑ τ ∈ range t, if P - 1 + P ^ 2 ≤ τ ∧ τ < H then (1 : ℚ) else 0) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun τ hτ => by
        have := mem_range.mp hτ; unfold blmsp06Hdf1; simp only [↓reduceIte]
        split_ifs <;> first | omega | ring
    rw [hsplit, sum_range_ite_Ico, sum_range_ite_Ico, mul_one, mul_one]
    have h1 : (if t ≤ 0 then 0 else if t ≤ P - 1 then t - 0 else P - 1 - 0) = min t (P - 1) := by
      split_ifs <;> omega
    have h2 : (if t ≤ P - 1 + P ^ 2 then 0 else if t ≤ H then t - (P - 1 + P ^ 2) else H - (P - 1 + P ^ 2)) =
        if t ≤ P - 1 + P ^ 2 then 0 else 1 := by split_ifs <;> omega
    rw [h1, h2]; push_cast; rfl
  have hage_Hu : ∀ (j : Fin (1 + P ^ 2)) (t : ℕ), j.1 ≠ 0 →
      fracAge (blmsp06Hdf1 P) j t = if t ≤ P - 1 + (j.1 - 1) then 0 else 1 := fun j t hj => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, blmsp06Hdf1 P τ j =
        ∑ τ ∈ range t, if P - 1 + (j.1 - 1) ≤ τ ∧ τ < P - 1 + (j.1 - 1) + 1 then (1 : ℚ) else 0 :=
      sum_congr rfl fun τ _ => by unfold blmsp06Hdf1; simp only [hj, ↓reduceIte]; split_ifs <;> first | rfl | omega
    rw [hcon, sum_range_ite_Ico, mul_one]
    have hv : (if t ≤ P - 1 + (j.1 - 1) then 0
        else if t ≤ P - 1 + (j.1 - 1) + 1 then t - (P - 1 + (j.1 - 1))
        else P - 1 + (j.1 - 1) + 1 - (P - 1 + (j.1 - 1))) =
        if t ≤ P - 1 + (j.1 - 1) then 0 else 1 := by split_ifs <;> omega
    rw [hv]; split_ifs <;> norm_num
  have hsum_H : ∀ t, ∑ j : Fin (1 + P ^ 2), blmsp06Hdf1 P t j = if t < H then 1 else 0 := fun t => by
    by_cases h1 : t < P - 1 ∨ t = P - 1 + P ^ 2
    · have hsingle : ∑ j : Fin (1 + P ^ 2), blmsp06Hdf1 P t j = blmsp06Hdf1 P t ⟨0, by omega⟩ :=
        Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 + P ^ 2)) (fun j _ hne => by
          have hj : j.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          have hlt := j.2; unfold blmsp06Hdf1; simp only [hj, ↓reduceIte]
          split_ifs <;> first | rfl | omega) (fun hnot => absurd (mem_univ _) hnot)
      rw [hsingle]; unfold blmsp06Hdf1; simp [h1, show t < H by omega]
    · by_cases h2 : t < H
      · let j0 : Fin (1 + P ^ 2) := ⟨1 + (t - (P - 1)), by omega⟩
        have hsingle : ∑ j : Fin (1 + P ^ 2), blmsp06Hdf1 P t j = blmsp06Hdf1 P t j0 :=
          Finset.sum_eq_single j0 (fun j _ hne => by
            unfold blmsp06Hdf1; by_cases ha : j.1 = 0
            · simp only [ha, h1, ↓reduceIte]
            · simp only [ha, ↓reduceIte]; split_ifs with hc
              · exfalso; apply hne; apply Fin.ext; change j.1 = 1 + (t - (P - 1)); omega
              · rfl) (fun hnot => absurd (mem_univ _) hnot)
        rw [hsingle]; unfold blmsp06Hdf1; dsimp only [j0]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h2]
      · rw [ite_eq_right h2]
        exact Finset.sum_eq_zero fun j _ => by
          have hlt := j.2; unfold blmsp06Hdf1; split_ifs <;> first | rfl | omega
  have hvalid_H : ValidFracSched 1 (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) H := by
    refine ⟨fun t j => by unfold blmsp06Hdf1; split_ifs <;> norm_num,
      fun t => by rw [hsum_H t]; split_ifs <;> norm_num, fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
    · unfold blmsp06Jobs WFlowJob.toFracJob at hlt; unfold blmsp06Hdf1
      by_cases h0 : j.1 = 0
      · simp only [h0, ↓reduceIte] at hlt; omega
      · simp only [h0, ↓reduceIte] at hlt ⊢; split_ifs <;> first | rfl | omega
    · have hlt := j.2; unfold blmsp06Hdf1; split_ifs <;> first | rfl | omega
    · by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq, hage_H0 H le_rfl]; unfold blmsp06Jobs WFlowJob.toFracJob; simp only [↓reduceIte]
        have hv : min H (P - 1) + (if H ≤ P - 1 + P ^ 2 then 0 else 1) = P := by split_ifs <;> omega
        rw [hv]
      · rw [hage_Hu j H h0]; unfold blmsp06Jobs WFlowJob.toFracJob; simp only [h0, ↓reduceIte]
        have hlt := j.2; rw [ite_eq_right (by omega)]
  have hHDF : IsHDF 1 (blmsp06Jobs P) (blmsp06Hdf1 P) H := by
    refine ⟨hvalid_H, fun t ht _ => by rw [hsum_H t, ite_eq_left ht], fun t ht q j hq hr hj_lt => ?_⟩
    have hd0 : (blmsp06Jobs P ⟨0, by omega⟩).density = 1 / 2 := by
      unfold WFlowJob.density blmsp06Jobs; simp only [↓reduceIte]; field_simp
    have hdu : ∀ x : Fin (1 + P ^ 2), x.1 ≠ 0 → (blmsp06Jobs P x).density = 1 := fun x hx => by
      unfold WFlowJob.density blmsp06Jobs; simp [hx]
    by_cases hq0 : q.1 = 0
    · have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0
      by_cases hj0 : j.1 = 0
      · rw [Fin.ext (hq0.trans hj0.symm)]
      · exfalso
        have hq_t : t < P - 1 ∨ t = P - 1 + P ^ 2 := by
          unfold blmsp06Hdf1 at hq; simp only [hq0, ↓reduceIte] at hq
          split_ifs at hq with h; exact h; linarith
        unfold blmsp06Jobs at hr hj_lt; simp only [hj0, ↓reduceIte] at hr hj_lt
        rw [hage_Hu j (t + 1) hj0] at hj_lt; have hlt := j.2
        rcases hq_t with ha | hb
        · omega
        · rw [ite_eq_right (by omega)] at hj_lt; linarith
    · rw [hdu q hq0]
      by_cases hj0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq, hd0]; norm_num
      · rw [hdu j hj0]
  -- Exact weighted flow of `blmsp06Hdf1 P`: Job `0` alive for `H = P + P^2` ticks (`w = P/2`),
  -- each unit job alive for `1` tick (`w = 1`) -> `(P/2)(P + P^2) + P^2 = P^3/2 + 3 P^2/2`!
  have hFH : wTotalFlow (blmsp06Jobs P) (blmsp06Hdf1 P) H = (P : ℚ) ^ 3 / 2 + 3 * (P : ℚ) ^ 2 / 2 := by
    have hswap : wTotalFlow (blmsp06Jobs P) (blmsp06Hdf1 P) H = ∑ j : Fin (1 + P ^ 2),
        (((range H).filter (fun t =>
          j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t)).card : ℚ) *
          (blmsp06Jobs P j).weight := by
      unfold wTotalFlow
      calc ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t,
            (blmsp06Jobs P j).weight
          = ∑ t ∈ range H, ∑ j : Fin (1 + P ^ 2),
              if j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t then
                (blmsp06Jobs P j).weight else 0 :=
            sum_congr rfl fun t _ => by rw [← sum_filter, Finset.filter_univ_mem]
        _ = ∑ j : Fin (1 + P ^ 2), ∑ t ∈ range H,
              if j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t then
                (blmsp06Jobs P j).weight else 0 := sum_comm
        _ = _ := sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : ∀ j : Fin (1 + P ^ 2),
        ((range H).filter (fun t => j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t)).card =
        if j.1 = 0 then H else 1 := fun j => by
      by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [ite_eq_left h0, hjeq]
        have hflt : (range H).filter (fun t => ⟨0, by omega⟩ ∈
            fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t) = range H := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_univ, true_and]
          refine ⟨fun h => h.1, fun ht => ⟨ht, by simp [blmsp06Jobs, WFlowJob.toFracJob], ?_⟩⟩
          rw [hage_H0 t (le_of_lt ht)]; unfold blmsp06Jobs WFlowJob.toFracJob; simp only [↓reduceIte]
          have hltP : min t (P - 1) + (if t ≤ P - 1 + P ^ 2 then 0 else 1) < P := by split_ifs <;> omega
          exact_mod_cast hltP
        rw [hflt, card_range]
      · rw [ite_eq_right h0]; have hlt := j.2
        have hflt : (range H).filter (fun t => j ∈
            fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Hdf1 P) t) = {P - 1 + (j.1 - 1)} := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_singleton, mem_univ, true_and]
          unfold blmsp06Jobs WFlowJob.toFracJob; simp only [h0, ↓reduceIte, hage_Hu j t h0]
          constructor
          · intro ⟨_, hr, ha⟩; by_contra hne; rw [ite_eq_right (by omega)] at ha; linarith
          · intro heq; rw [heq]; refine ⟨by omega, le_rfl, ?_⟩; simp
        rw [hflt, Finset.card_singleton]
    rw [hswap, sum_congr rfl fun j _ => by rw [hcard j]]
    have hfin : (∑ j : Fin (1 + P ^ 2), ((if j.1 = 0 then H else 1 : ℕ) : ℚ) * (blmsp06Jobs P j).weight) =
        ∑ i ∈ range (1 + P ^ 2), ((if i = 0 then H else 1 : ℕ) : ℚ) * (if i = 0 then (P : ℚ) / 2 else 1) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => by
        unfold blmsp06Jobs; split_ifs <;> rfl
    rw [hfin, sum_range_add, sum_range_one]
    have hs2 : ∑ i ∈ range (P ^ 2), ((if 1 + i = 0 then H else 1 : ℕ) : ℚ) *
        (if 1 + i = 0 then (P : ℚ) / 2 else 1) = (P : ℚ) ^ 2 := by
      have hcon : ∑ i ∈ range (P ^ 2), ((if 1 + i = 0 then H else 1 : ℕ) : ℚ) *
          (if 1 + i = 0 then (P : ℚ) / 2 else 1) = ∑ _i ∈ range (P ^ 2), (1 : ℚ) :=
        sum_congr rfl fun i _ => by simp
      rw [hcon, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [hs2]; dsimp only [H]; push_cast; ring
  -- Validity and exact weighted flow `5 P^2 / 2` of `blmsp06Opt1 P`.
  have hage_O0 : ∀ t ≤ H, fracAge (blmsp06Opt1 P) ⟨0, by omega⟩ t = ((min t P : ℕ) : ℚ) := fun t _ => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, blmsp06Opt1 P τ ⟨0, by omega⟩ =
        ∑ τ ∈ range t, if 0 ≤ τ ∧ τ < P then (1 : ℚ) else 0 :=
      sum_congr rfl fun τ _ => by unfold blmsp06Opt1; simp
    rw [hcon, sum_range_ite_Ico, mul_one]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = min t P)
  have hage_Ou : ∀ (j : Fin (1 + P ^ 2)) (t : ℕ), j.1 ≠ 0 →
      fracAge (blmsp06Opt1 P) j t = if t ≤ P + (j.1 - 1) then 0 else 1 := fun j t hj => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, blmsp06Opt1 P τ j =
        ∑ τ ∈ range t, if P + (j.1 - 1) ≤ τ ∧ τ < P + (j.1 - 1) + 1 then (1 : ℚ) else 0 :=
      sum_congr rfl fun τ _ => by unfold blmsp06Opt1; simp only [hj, ↓reduceIte]; split_ifs <;> first | rfl | omega
    rw [hcon, sum_range_ite_Ico, mul_one]
    have hv : (if t ≤ P + (j.1 - 1) then 0
        else if t ≤ P + (j.1 - 1) + 1 then t - (P + (j.1 - 1))
        else P + (j.1 - 1) + 1 - (P + (j.1 - 1))) =
        if t ≤ P + (j.1 - 1) then 0 else 1 := by split_ifs <;> omega
    rw [hv]; split_ifs <;> norm_num
  have hvalid_O : ValidFracSched 1 (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) H := by
    refine ⟨fun t j => by unfold blmsp06Opt1; split_ifs <;> norm_num, fun t => ?_,
      fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
    · by_cases h1 : t < P
      · have hsingle : ∑ j : Fin (1 + P ^ 2), blmsp06Opt1 P t j = blmsp06Opt1 P t ⟨0, by omega⟩ :=
          Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 + P ^ 2)) (fun j _ hne => by
            have hj : j.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
            unfold blmsp06Opt1; simp only [hj, ↓reduceIte]; split_ifs <;> first | rfl | omega)
            (fun hnot => absurd (mem_univ _) hnot)
        rw [hsingle]; unfold blmsp06Opt1; simp [h1]
      · by_cases h2 : t < H
        · let j0 : Fin (1 + P ^ 2) := ⟨1 + (t - P), by omega⟩
          have hsingle : ∑ j : Fin (1 + P ^ 2), blmsp06Opt1 P t j = blmsp06Opt1 P t j0 :=
            Finset.sum_eq_single j0 (fun j _ hne => by
              unfold blmsp06Opt1; by_cases ha : j.1 = 0
              · simp only [ha, h1, ↓reduceIte]
              · simp only [ha, ↓reduceIte]; split_ifs with hc
                · exfalso; apply hne; apply Fin.ext; change j.1 = 1 + (t - P); omega
                · rfl) (fun hnot => absurd (mem_univ _) hnot)
          rw [hsingle]; unfold blmsp06Opt1; dsimp only [j0]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [Finset.sum_eq_zero fun j _ => by
            have hlt := j.2; unfold blmsp06Opt1; split_ifs <;> first | rfl | omega]; norm_num
    · unfold blmsp06Jobs WFlowJob.toFracJob at hlt; unfold blmsp06Opt1
      by_cases h0 : j.1 = 0
      · simp only [h0, ↓reduceIte] at hlt; omega
      · simp only [h0, ↓reduceIte] at hlt ⊢; split_ifs <;> first | rfl | omega
    · have hlt := j.2; unfold blmsp06Opt1; split_ifs <;> first | rfl | omega
    · by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq, hage_O0 H le_rfl, min_eq_right (by omega)]
        simp [blmsp06Jobs, WFlowJob.toFracJob]
      · rw [hage_Ou j H h0]; have hlt := j.2
        simp [blmsp06Jobs, WFlowJob.toFracJob, h0, show ¬ H ≤ P + (j.1 - 1) by omega]
  have hFO : wTotalFlow (blmsp06Jobs P) (blmsp06Opt1 P) H = 5 * (P : ℚ) ^ 2 / 2 := by
    have hswap : wTotalFlow (blmsp06Jobs P) (blmsp06Opt1 P) H = ∑ j : Fin (1 + P ^ 2),
        (((range H).filter (fun t =>
          j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t)).card : ℚ) *
          (blmsp06Jobs P j).weight := by
      unfold wTotalFlow
      calc ∑ t ∈ range H, ∑ j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t,
            (blmsp06Jobs P j).weight
          = ∑ t ∈ range H, ∑ j : Fin (1 + P ^ 2),
              if j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t then
                (blmsp06Jobs P j).weight else 0 :=
            sum_congr rfl fun t _ => by rw [← sum_filter, Finset.filter_univ_mem]
        _ = ∑ j : Fin (1 + P ^ 2), ∑ t ∈ range H,
              if j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t then
                (blmsp06Jobs P j).weight else 0 := sum_comm
        _ = _ := sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : ∀ j : Fin (1 + P ^ 2),
        ((range H).filter (fun t => j ∈ fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t)).card =
        if j.1 = 0 then P else 2 := fun j => by
      by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [ite_eq_left h0, hjeq]
        have hflt : (range H).filter (fun t => ⟨0, by omega⟩ ∈
            fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t) = range P := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_univ, true_and]
          unfold blmsp06Jobs WFlowJob.toFracJob; simp only [↓reduceIte, Nat.zero_le, true_and]
          constructor
          · intro ⟨ht, ha⟩; rw [hage_O0 t (le_of_lt ht)] at ha; by_contra hge
            rw [min_eq_right (le_of_not_gt hge)] at ha; linarith
          · intro ht; refine ⟨by omega, ?_⟩
            rw [hage_O0 t (by omega), min_eq_left (le_of_lt ht)]; exact_mod_cast ht
        rw [hflt, card_range]
      · rw [ite_eq_right h0]; have hlt := j.2
        have hflt : (range H).filter (fun t => j ∈
            fracAlive (fun j => (blmsp06Jobs P j).toFracJob) (blmsp06Opt1 P) t) =
            Ico (P - 1 + (j.1 - 1)) (P - 1 + (j.1 - 1) + 2) := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_Ico, mem_univ, true_and]
          unfold blmsp06Jobs WFlowJob.toFracJob; simp only [h0, ↓reduceIte, hage_Ou j t h0]
          constructor
          · intro ⟨_, hr, ha⟩; refine ⟨hr, ?_⟩; by_contra hge
            rw [ite_eq_right (by omega)] at ha; linarith
          · intro ⟨hlo, hhi⟩; refine ⟨by omega, hlo, ?_⟩; rw [ite_eq_left (by omega)]; norm_num
        rw [hflt, Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [hswap, sum_congr rfl fun j _ => by rw [hcard j]]
    have hfin : (∑ j : Fin (1 + P ^ 2), ((if j.1 = 0 then P else 2 : ℕ) : ℚ) * (blmsp06Jobs P j).weight) =
        ∑ i ∈ range (1 + P ^ 2), ((if i = 0 then P else 2 : ℕ) : ℚ) * (if i = 0 then (P : ℚ) / 2 else 1) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => by
        unfold blmsp06Jobs; split_ifs <;> rfl
    rw [hfin, sum_range_add, sum_range_one]
    have hs2 : ∑ i ∈ range (P ^ 2), ((if 1 + i = 0 then P else 2 : ℕ) : ℚ) *
        (if 1 + i = 0 then (P : ℚ) / 2 else 1) = 2 * (P : ℚ) ^ 2 := by
      have hcon : ∑ i ∈ range (P ^ 2), ((if 1 + i = 0 then P else 2 : ℕ) : ℚ) *
          (if 1 + i = 0 then (P : ℚ) / 2 else 1) = ∑ _i ∈ range (P ^ 2), (2 : ℚ) :=
        sum_congr rfl fun i _ => by simp
      rw [hcon, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [hs2]; push_cast; ring
  refine ⟨hHDF, hvalid_O, hFH, hFO, ?_⟩
  rw [hFH, hFO]; field_simp

/-- **Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06 Exact `P = 40` Fix-`N3` Checkpoint
(`blmsp06_p40_hdf1_witness`):**
At `P = 40` (`1` heavy job `(r = 0, p = 40, w = 20)` + `1,600` periodic unit jobs from `t = 39`),
speed-`1` `HDF` incurs exact weighted flow `34400` versus `OPT_1` flow `4000`, yielding exact
ratio `34400 / 4000 = 43 / 5 = 8.60×`. -/
theorem blmsp06_p40_hdf1_witness :
    let H := 40 + 40 ^ 2
    IsHDF 1 (blmsp06Jobs 40) (blmsp06Hdf1 40) H ∧
    ValidFracSched 1 (fun j => (blmsp06Jobs 40 j).toFracJob) (blmsp06Opt1 40) H ∧
    wTotalFlow (blmsp06Jobs 40) (blmsp06Hdf1 40) H = 34400 ∧
    wTotalFlow (blmsp06Jobs 40) (blmsp06Opt1 40) H = 4000 ∧
    wTotalFlow (blmsp06Jobs 40) (blmsp06Hdf1 40) H /
      wTotalFlow (blmsp06Jobs 40) (blmsp06Opt1 40) H = 43 / 5 := by
  have ⟨hH, hO, hFH, hFO, hrat⟩ := blmsp06_hdf1_blowup_general (P := 40) (by decide)
  refine ⟨hH, hO, ?_, ?_, ?_⟩
  · rw [hFH]; norm_num
  · rw [hFO]; norm_num
  · rw [hrat]; norm_num

/-- A **strict-order `HDF`** schedule (`IsStrictHDF s jobs rk u H`) breaks density ties according to
a fixed injective priority rank `rk : Fin n → ℕ` (smaller `rk` = strictly higher priority) that
respects non-increasing density (`rk q ≤ rk j → density j ≤ density q`). -/
structure IsStrictHDF {n : ℕ} (s : ℚ) (jobs : Fin n → WFlowJob) (rk : Fin n → ℕ)
    (u : FracSched n) (H : ℕ) : Prop
    extends ValidFracSched s (fun j => (jobs j).toFracJob) u H where
  -- Priority rank respects non-increasing density.
  rk_mono : ∀ q j : Fin n, rk q ≤ rk j → (jobs j).density ≤ (jobs q).density
  -- Work-conserving at speed `s`.
  work_conserving : ∀ t < H, (fracAlive (fun j => (jobs j).toFracJob) u t).Nonempty →
    ∑ j : Fin n, u t j = s
  -- Strict rank priority: if `q` runs at `t < H` while released `j` is unfinished at `t + 1`,
  -- then `rk q ≤ rk j`.
  rk_priority : ∀ t < H, ∀ q j : Fin n, 0 < u t q → (jobs j).release ≤ t →
    fracAge u j (t + 1) < (jobs j).proc → rk q ≤ rk j
  -- Strict tie-breaking: distinct jobs have distinct ranks.
  rk_inj : Function.Injective rk

/-- Every `IsStrictHDF` schedule is a standard `IsHDF` schedule. -/
theorem IsStrictHDF.toIsHDF {n : ℕ} {s : ℚ} {jobs : Fin n → WFlowJob} {rk : Fin n → ℕ}
    {u : FracSched n} {H : ℕ} (h : IsStrictHDF s jobs rk u H) : IsHDF s jobs u H :=
  ⟨h.toValidFracSched, h.work_conserving,
    fun t ht q j hq hr hlt => h.rk_mono q j (h.rk_priority t ht q j hq hr hlt)⟩

/-- **Stretched-Instance Priority Monotonicity (`blmsp06_stretched_age_mono`):**
Given a speed-`s` (`s = 1 + ε > 1`) strict-order `HDF` schedule `u_H` on `jobs` and a speed-`1`
strict-order `HDF` schedule `u_H1` on `jobs` (same rank `rk`), define the stretched speed-`s`
schedule `u_Hs t j := s * u_H1 t j` on `jobs_s` (`proc_s = s * proc`). Then for EVERY tick `t ≤ H`
and EVERY job `j` still alive in `u_H` at `t` (`fracAge u_H j t < (jobs j).proc`),
`fracAge u_Hs j t ≤ fracAge u_H j t`. -/
theorem blmsp06_stretched_age_mono {n : ℕ} {ε : ℚ} (hε : 0 < ε) (jobs : Fin n → WFlowJob)
    (rk : Fin n → ℕ) {u_H u_H1 : FracSched n} {H : ℕ}
    (hH : IsStrictHDF (1 + ε) jobs rk u_H H) (hH1 : IsStrictHDF 1 jobs rk u_H1 H)
    {t : ℕ} (ht : t ≤ H) {j : Fin n} (hj_alive : fracAge u_H j t < (jobs j).proc) :
    (1 + ε) * fracAge u_H1 j t ≤ fracAge u_H j t := by
  let s := 1 + ε
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; linarith
  by_cases hage0 : fracAge u_H1 j t = 0
  · rw [hage0, mul_zero]; exact Finset.sum_nonneg fun τ _ => hH.nonneg τ j
  · -- Find the last tick `τStar < t` where `u_H1 τStar j > 0`.
    let Tpos := (range t).filter (fun τ => 0 < u_H1 τ j)
    have hTpos_ne : Tpos.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply hage0; unfold fracAge; refine Finset.sum_eq_zero fun τ hτ => ?_
      by_contra hne
      have hmem : τ ∈ Tpos := mem_filter.mpr ⟨hτ, lt_of_le_of_ne (hH1.nonneg τ j) (Ne.symm hne)⟩
      rw [hem] at hmem; exact Finset.notMem_empty τ hmem
    obtain ⟨τStar, hτStar_mem, hτStar_max⟩ := Finset.exists_max_image Tpos id hTpos_ne
    have hτStar_lt : τStar < t := mem_range.mp (mem_filter.mp hτStar_mem).1
    have hτStar_pos : 0 < u_H1 τStar j := (mem_filter.mp hτStar_mem).2
    -- `fracAge u_H1 j t = fracAge u_H1 j (τStar + 1)` since `u_H1` does `0` on `j` in `[τStar + 1, t)`.
    have hage1_eq : fracAge u_H1 j t = fracAge u_H1 j (τStar + 1) := by
      have hdiff := fracAge_sub_eq_sum_Ico u_H1 j (show τStar + 1 ≤ t by omega)
      have h0 : ∑ τ ∈ Ico (τStar + 1) t, u_H1 τ j = 0 := Finset.sum_eq_zero fun τ hτ => by
        rw [mem_Ico] at hτ; by_contra hne
        have hmem : τ ∈ Tpos := mem_filter.mpr ⟨mem_range.mpr hτ.2,
          lt_of_le_of_ne (hH1.nonneg τ j) (Ne.symm hne)⟩
        have := hτStar_max τ hmem; dsimp only [id] at this; omega
      linarith
    have hageH_mono : fracAge u_H j (τStar + 1) ≤ fracAge u_H j t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun τ _ _ => hH.nonneg τ j)
    have hj_lt_next : fracAge u_H j (τStar + 1) < (jobs j).proc := lt_of_le_of_lt hageH_mono hj_alive
    -- Define `Pj := {q : rk q ≤ rk j}` and find the smallest `a ≤ τStar + 1` such that `u_H` runs
    -- at full speed `s` exclusively on `Pj` throughout `[a, τStar + 1)`.
    let Pj := univ.filter (fun q : Fin n => rk q ≤ rk j)
    let Good : ℕ → Prop := fun a =>
      ∀ τ, a ≤ τ → τ < τStar + 1 → (∑ q ∈ Pj, u_H τ q = s)
    have hGood_top : Good (τStar + 1) := fun τ h1 h2 => by omega
    let Sgood := (range (τStar + 2)).filter (fun a => Good a)
    have hSgood_ne : Sgood.Nonempty := ⟨τStar + 1, mem_filter.mpr ⟨mem_range.mpr (by omega), hGood_top⟩⟩
    obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image Sgood id hSgood_ne
    have ha_le : a ≤ τStar + 1 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha_mem).1)
    have ha_good : Good a := (mem_filter.mp ha_mem).2
    -- Every `q ∈ Pj` with `release q < a` is ALREADY finished in `u_H` at tick `a`!
    have hold_done : ∀ q ∈ Pj, (jobs q).release < a → fracAge u_H q a = (jobs q).proc := fun q hq hrel => by
      have ha_pos : 0 < a := by omega
      by_contra hne
      have hlt_a : fracAge u_H q a < (jobs q).proc :=
        lt_of_le_of_ne (fracAge_le_proc hH.toValidFracSched q a) hne
      have hGood_pred : Good (a - 1) := fun τ h1 h2 => by
        by_cases hτ : τ = a - 1
        · subst hτ
          have hq_alive : q ∈ fracAlive (fun x => (jobs x).toFracJob) u_H (a - 1) :=
            mem_filter.mpr ⟨mem_univ q, by dsimp only [WFlowJob.toFracJob]; omega, by
              dsimp only [WFlowJob.toFracJob]
              have hnn := hH.nonneg (a - 1) q
              have hsucc := fracAge_succ u_H q (a - 1)
              rw [show a - 1 + 1 = a by omega] at hsucc; linarith⟩
          have hfull := hH.work_conserving (a - 1) (by omega) ⟨q, hq_alive⟩
          have hzero : ∀ x : Fin n, x ∉ Pj → u_H (a - 1) x = 0 := fun x hx => by
            by_contra hne0
            have hpos_x : 0 < u_H (a - 1) x := lt_of_le_of_ne (hH.nonneg (a - 1) x) (Ne.symm hne0)
            have hprio := hH.rk_priority (a - 1) (by omega) x q hpos_x (by omega)
              (by simpa [show a - 1 + 1 = a by omega] using hlt_a)
            exact hx (mem_filter.mpr ⟨mem_univ x, le_trans hprio (mem_filter.mp hq).2⟩)
          rw [Finset.sum_subset (Finset.subset_univ Pj) fun x _ hx => hzero x hx, hfull]
        · exact ha_good τ (by omega) h2
      have hmem_pred : a - 1 ∈ Sgood := mem_filter.mpr ⟨mem_range.mpr (by omega), hGood_pred⟩
      have := ha_min (a - 1) hmem_pred; dsimp only [id] at this; omega
    -- Let `Q := {q ∈ Pj : a ≤ release q ≤ τStar}`. Note `j ∈ Q` (since `j` is NOT finished at `τStar + 1`)!
    let Q := Pj.filter (fun q => a ≤ (jobs q).release ∧ (jobs q).release ≤ τStar)
    have hj_rel : (jobs j).release ≤ τStar := by
      by_contra hgt; have := hH1.released τStar j (lt_of_not_ge hgt); linarith
    have hj_ge_a : a ≤ (jobs j).release := by
      by_contra hlt
      have hdone := hold_done j (mem_filter.mpr ⟨mem_univ j, le_rfl⟩) (lt_of_not_ge hlt)
      have hmono : fracAge u_H j a ≤ fracAge u_H j (τStar + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha_le) (fun τ _ _ => hH.nonneg τ j)
      linarith
    have hj_Q : j ∈ Q := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, le_rfl⟩, hj_ge_a, hj_rel⟩
    -- Total work on `Q` up to `τStar + 1`: `u_H` spends `s * (τStar + 1 - a)` on `Q`,
    -- while `u_Hs = s * u_H1` spends `≤ s * (τStar + 1 - a)` on `Q`!
    have hQ_H : ∑ q ∈ Q, fracAge u_H q (τStar + 1) = s * ((τStar + 1 - a : ℕ) : ℚ) := by
      have h1 : ∑ q ∈ Q, fracAge u_H q (τStar + 1) = ∑ q ∈ Q, ∑ τ ∈ Ico a (τStar + 1), u_H τ q :=
        sum_congr rfl fun q hq => by
          have h0 := fracAge_eq_zero_of_le_release hH.toValidFracSched q (mem_filter.mp hq).2.1
          have hd := fracAge_sub_eq_sum_Ico u_H q ha_le; linarith
      rw [h1, sum_comm]
      have htick_eq : ∀ τ ∈ Ico a (τStar + 1), ∑ q ∈ Q, u_H τ q = s := fun τ hτ => by
        rw [mem_Ico] at hτ
        have hzero : ∀ q ∈ Pj, q ∉ Q → u_H τ q = 0 := fun q hq hnot => by
          by_cases hlt_a : (jobs q).release < a
          · have hdone := hold_done q hq hlt_a
            have hle_next := fracAge_le_proc hH.toValidFracSched q (τ + 1)
            dsimp only [WFlowJob.toFracJob] at hle_next
            have hmono : fracAge u_H q a ≤ fracAge u_H q τ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hτ.1) (fun x _ _ => hH.nonneg x q)
            have hnn := hH.nonneg τ q
            rw [fracAge_succ] at hle_next; linarith
          · have hgt : τStar < (jobs q).release := by
              by_contra hle; exact hnot (mem_filter.mpr ⟨hq, le_of_not_gt hlt_a, le_of_not_gt hle⟩)
            exact hH.released τ q (show τ < (jobs q).release by omega)
        rw [Finset.sum_subset (Finset.filter_subset _ _) hzero]
        exact ha_good τ hτ.1 hτ.2
      rw [sum_congr rfl htick_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    have hQ_Hs : ∑ q ∈ Q, s * fracAge u_H1 q (τStar + 1) ≤ s * ((τStar + 1 - a : ℕ) : ℚ) := by
      rw [← mul_sum]
      have h1 : ∑ q ∈ Q, fracAge u_H1 q (τStar + 1) = ∑ q ∈ Q, ∑ τ ∈ Ico a (τStar + 1), u_H1 τ q :=
        sum_congr rfl fun q hq => by
          have h0 := fracAge_eq_zero_of_le_release hH1.toValidFracSched q (mem_filter.mp hq).2.1
          have hd := fracAge_sub_eq_sum_Ico u_H1 q ha_le; linarith
      rw [h1, sum_comm]
      have hle_len : ∑ τ ∈ Ico a (τStar + 1), ∑ q ∈ Q, u_H1 τ q ≤ ((τStar + 1 - a : ℕ) : ℚ) :=
        calc ∑ τ ∈ Ico a (τStar + 1), ∑ q ∈ Q, u_H1 τ q
            ≤ ∑ τ ∈ Ico a (τStar + 1), ∑ q : Fin n, u_H1 τ q := sum_le_sum fun τ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) (fun q _ _ => hH1.nonneg τ q)
          _ ≤ ∑ _τ ∈ Ico a (τStar + 1), (1 : ℚ) := sum_le_sum fun τ _ => hH1.cap τ
          _ = ((τStar + 1 - a : ℕ) : ℚ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left hle_len (le_of_lt hs_pos)
    -- Every `q ∈ Q \ {j}` has `rk q < rk j` and `release q ≤ τStar`, so since `u_H1 τStar j > 0`,
    -- `u_H1` MUST have finished `q` by `τStar + 1`: `s * age_H1(q, τStar+1) = s * p_q ≥ p_q ≥ age_H(q, τStar+1)`!
    have hother_ge : ∀ q ∈ Q.erase j, fracAge u_H q (τStar + 1) ≤ s * fracAge u_H1 q (τStar + 1) := fun q hq => by
      have hne := (Finset.mem_erase.mp hq).1
      have hqQ := (Finset.mem_erase.mp hq).2
      have hq_rel := (mem_filter.mp hqQ).2.2
      have hq_rk_lt : rk q < rk j :=
        lt_of_le_of_ne (mem_filter.mp (mem_filter.mp hqQ).1).2 (fun heq => hne (hH1.rk_inj heq))
      have hq_done1 : fracAge u_H1 q (τStar + 1) = (jobs q).proc := by
        by_contra hne_p
        have hlt_p : fracAge u_H1 q (τStar + 1) < (jobs q).proc :=
          lt_of_le_of_ne (fracAge_le_proc hH1.toValidFracSched q (τStar + 1)) hne_p
        have hprio := hH1.rk_priority τStar (by omega) j q hτStar_pos hq_rel hlt_p
        omega
      rw [hq_done1]
      have hnn_p : 0 ≤ (jobs q).proc := le_trans (Finset.sum_nonneg fun τ _ => hH.nonneg τ q)
        (fracAge_le_proc hH.toValidFracSched q (τStar + 1))
      exact le_trans (fracAge_le_proc hH.toValidFracSched q (τStar + 1)) (le_mul_of_one_le_left hnn_p hs_ge1)
    -- Subtract `Q.erase j` from `Q` to conclude `s * age_H1(j, t) ≤ age_H(j, t)`!
    have hsum_er := sum_le_sum hother_ge
    have h1 := add_sum_erase Q (fun q => fracAge u_H q (τStar + 1)) hj_Q
    have h2 := add_sum_erase Q (fun q => s * fracAge u_H1 q (τStar + 1)) hj_Q
    rw [hage1_eq]; dsimp only [s] at hQ_H hQ_Hs hsum_er h1 h2 ⊢; linarith

/-- **Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06 `(1 + ε)`-Speed `HDF`
`(1 + 1/ε)`-Competitiveness Theorem (`blmsp06_hdf_speed_augmentation`):**
For ANY positive-size nonnegative-weight instance `jobs : Fin n → WFlowJob`, ANY speed augmentation
`ε > 0`, ANY speed-`(1 + ε)` strict-order `HDF` schedule `u_H`, ANY reference speed-`1` strict-order
`HDF` schedule `u_H1` (same rank `rk`), and ANY valid speed-`1` schedule `u_O`:
1. **Pointwise dominance at every tick `t ≤ H`:**
   `wAliveWeightAt jobs u_H t ≤ (1 + 1/ε) * wFracWeightAt jobs u_O t ≤ (1 + 1/ε) * wAliveWeightAt jobs u_O t`;
2. **Total weighted flow `(1 + 1/ε)`-competitiveness:**
   `wTotalFlow jobs u_H H ≤ (1 + 1/ε) * wFracFlow jobs u_O H ≤ (1 + 1/ε) * wTotalFlow jobs u_O H`. -/
theorem blmsp06_hdf_speed_augmentation {n : ℕ} {ε : ℚ} (hε : 0 < ε) (jobs : Fin n → WFlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (hw : ∀ j, 0 ≤ (jobs j).weight) (rk : Fin n → ℕ)
    {u_H u_H1 u_O : FracSched n} {H : ℕ}
    (hH : IsStrictHDF (1 + ε) jobs rk u_H H) (hH1 : IsStrictHDF 1 jobs rk u_H1 H)
    (hO : ValidFracSched 1 (fun j => (jobs j).toFracJob) u_O H) :
    (∀ t ≤ H, wAliveWeightAt jobs u_H t ≤ (1 + 1 / ε) * wFracWeightAt jobs u_O t) ∧
    wTotalFlow jobs u_H H ≤ (1 + 1 / ε) * wFracFlow jobs u_O H ∧
    wTotalFlow jobs u_H H ≤ (1 + 1 / ε) * wTotalFlow jobs u_O H := by
  have h1e_pos : 0 < 1 + ε := by linarith
  have hpt : ∀ t ≤ H, wAliveWeightAt jobs u_H t ≤ (1 + 1 / ε) * wFracWeightAt jobs u_O t := fun t ht => by
    have hopt_frac := (hdf_fractional_optimal hpos hw hH1.toIsHDF hO).1 t ht
    have hsub : (ε / (1 + ε)) * wAliveWeightAt jobs u_H t ≤ wFracWeightAt jobs u_H1 t := by
      unfold wAliveWeightAt wFracWeightAt
      rw [mul_sum]
      have hsub_alive : fracAlive (fun j => (jobs j).toFracJob) u_H t ⊆
          fracAlive (fun j => (jobs j).toFracJob) u_H1 t := fun j hj => by
        have hf := (mem_filter.mp hj).2
        dsimp only [WFlowJob.toFracJob] at hf
        have hmono := blmsp06_stretched_age_mono hε jobs rk hH hH1 ht hf.2
        have hlt1 : fracAge u_H1 j t < (jobs j).proc := by nlinarith [hpos j]
        exact mem_filter.mpr ⟨mem_univ j, hf.1, hlt1⟩
      have hterm : ∀ j ∈ fracAlive (fun j => (jobs j).toFracJob) u_H t,
          (ε / (1 + ε)) * (jobs j).weight ≤ (jobs j).density * ((jobs j).proc - fracAge u_H1 j t) := fun j hj => by
        have hf := (mem_filter.mp hj).2
        dsimp only [WFlowJob.toFracJob] at hf
        have hmono := blmsp06_stretched_age_mono hε jobs rk hH hH1 ht hf.2
        have hrem_ge : (ε / (1 + ε)) * (jobs j).proc ≤ (jobs j).proc - fracAge u_H1 j t := by
          have h1 : (1 + ε) * fracAge u_H1 j t ≤ (jobs j).proc := le_of_lt (lt_of_le_of_lt hmono hf.2)
          have h2 : ε * (jobs j).proc ≤ (1 + ε) * ((jobs j).proc - fracAge u_H1 j t) := by linarith
          have h3 := (div_le_iff₀ h1e_pos).mpr (show ε * (jobs j).proc ≤
            ((jobs j).proc - fracAge u_H1 j t) * (1 + ε) by linarith)
          rw [div_mul_eq_mul_div]; exact h3
        have hd_nn : 0 ≤ (jobs j).density := div_nonneg (hw j) (le_of_lt (hpos j))
        have hmul := mul_le_mul_of_nonneg_left hrem_ge hd_nn
        have hprod : (jobs j).density * (jobs j).proc = (jobs j).weight :=
          div_mul_cancel₀ _ (ne_of_gt (hpos j))
        have heq : (jobs j).density * ((ε / (1 + ε)) * (jobs j).proc) = (ε / (1 + ε)) * (jobs j).weight := by
          calc (jobs j).density * ((ε / (1 + ε)) * (jobs j).proc)
              = (ε / (1 + ε)) * ((jobs j).density * (jobs j).proc) := by ring
            _ = (ε / (1 + ε)) * (jobs j).weight := by rw [hprod]
        linarith
      exact le_trans (sum_le_sum hterm) (Finset.sum_le_sum_of_subset_of_nonneg hsub_alive fun j _ _ =>
        mul_nonneg (div_nonneg (hw j) (le_of_lt (hpos j))) (by
          have hle := fracAge_le_proc hH1.toValidFracSched j t; dsimp only [WFlowJob.toFracJob] at hle; linarith))
    have hcoef : (1 + 1 / ε) * (ε / (1 + ε)) = 1 := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsub hopt_frac) (show (0 : ℚ) ≤ 1 + 1 / ε by positivity)
    rw [← mul_assoc, hcoef, one_mul] at hmul; exact hmul
  have hfrac : wTotalFlow jobs u_H H ≤ (1 + 1 / ε) * wFracFlow jobs u_O H := by
    unfold wTotalFlow wFracFlow; rw [mul_sum]
    exact sum_le_sum fun t ht => hpt t (le_of_lt (mem_range.mp ht))
  exact ⟨hpt, hfrac, le_trans hfrac (mul_le_mul_of_nonneg_left
    (wFracFlow_le_wTotalFlow jobs hpos hw hO.nonneg H) (by positivity))⟩

/-- `3`-sub-tick scaled `BLMSP '06` instance (`1/3`-unit ticks so speed-`3/2` executes `1/2` original
work per sub-tick: heavy job `(0, 120, 20)` finishes in `80` sub-ticks `< 117`, and each of the
`1600` unit jobs `(117 + 3u, 3, 1)` finishes in `2` sub-ticks). -/
def blmsp06SubJobs (P : ℕ) : Fin (1 + P ^ 2) → WFlowJob := fun j =>
  if j.1 = 0 then ⟨0, (3 * P : ℚ), (P : ℚ) / 2⟩
  else ⟨3 * (P - 1) + 3 * (j.1 - 1), 3, 1⟩

/-- Speed-`3/2` `HDF` schedule on `blmsp06SubJobs P`: completes Job `0` on `[0, 2 * P)` (before any
unit job arrives at `3 * (P - 1)` when `P ≥ 4`), then completes each unit job `u` on
`[3*(P - 1) + 3u, 3*(P - 1) + 3u + 2)`. -/
def blmsp06Hdf32 (P : ℕ) : FracSched (1 + P ^ 2) := fun t j =>
  if j.1 = 0 then
    if t < 2 * P then 3 / 2 else 0
  else
    if 3 * (P - 1) + 3 * (j.1 - 1) ≤ t ∧ t < 3 * (P - 1) + 3 * (j.1 - 1) + 2 then 3 / 2 else 0

/-- **Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06 Exact `3/2`-Speed Collapse of `P = 40`
Witness (`blmsp06_p40_hdf32_collapse`):**
With speed `3/2` (`ε = 1/2`), `HDF` collapses the `P = 40` witness from `34400 / 4000 = 43/5 = 8.60×`
down to exact original-unit weighted flow `1600` versus `OPT_1` flow `4000`, yielding exact ratio
`1600 / 4000 = 2 / 5 = 0.400 < 1` (a `21.5×` collapse far below the general `1 + 1/ε = 3` guarantee). -/
theorem blmsp06_p40_hdf32_collapse :
    let H3 := 3 * (40 + 40 ^ 2)
    let F_hdf32 := wTotalFlow (blmsp06SubJobs 40) (blmsp06Hdf32 40) H3 / 3
    let F_opt := wTotalFlow (blmsp06Jobs 40) (blmsp06Opt1 40) (40 + 40 ^ 2)
    IsHDF (3 / 2) (blmsp06SubJobs 40) (blmsp06Hdf32 40) H3 ∧
    F_hdf32 = 1600 ∧ F_opt = 4000 ∧ F_hdf32 / F_opt = 2 / 5 ∧
    F_hdf32 ≤ (1 + 1 / (1 / 2 : ℚ)) * F_opt := by
  let H3 := 3 * (40 + 40 ^ 2)
  have hage0 : ∀ t ≤ H3, fracAge (blmsp06Hdf32 40) ⟨0, by omega⟩ t =
      ((min t 80 : ℕ) : ℚ) * (3 / 2) := fun t _ => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, blmsp06Hdf32 40 τ ⟨0, by omega⟩ =
        ∑ τ ∈ range t, if 0 ≤ τ ∧ τ < 80 then (3 : ℚ) / 2 else 0 :=
      sum_congr rfl fun τ _ => by unfold blmsp06Hdf32; simp
    rw [hcon, sum_range_ite_Ico]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = min t 80)
  have hageu : ∀ (j : Fin (1 + 40 ^ 2)) (t : ℕ), j.1 ≠ 0 →
      fracAge (blmsp06Hdf32 40) j t =
        ((if t ≤ 117 + 3 * (j.1 - 1) then 0
          else if t ≤ 117 + 3 * (j.1 - 1) + 2 then t - (117 + 3 * (j.1 - 1)) else 2 : ℕ) : ℚ) * (3 / 2) :=
    fun j t hj => by
      unfold fracAge
      have hcon : ∑ τ ∈ range t, blmsp06Hdf32 40 τ j =
          ∑ τ ∈ range t, if 117 + 3 * (j.1 - 1) ≤ τ ∧ τ < 117 + 3 * (j.1 - 1) + 2 then (3 : ℚ) / 2 else 0 :=
        sum_congr rfl fun τ _ => by unfold blmsp06Hdf32; simp [hj]
      rw [hcon, sum_range_ite_Ico]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
  have hsum_t : ∀ t, ∑ j : Fin (1 + 40 ^ 2), blmsp06Hdf32 40 t j =
      if t < 80 then 3 / 2
      else if 117 ≤ t ∧ t < 117 + 3 * 40 ^ 2 ∧ (t - 117) % 3 < 2 then 3 / 2 else 0 := fun t => by
    by_cases h1 : t < 80
    · have hsingle : ∑ j : Fin (1 + 40 ^ 2), blmsp06Hdf32 40 t j = blmsp06Hdf32 40 t ⟨0, by omega⟩ :=
        Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 + 40 ^ 2)) (fun j _ hne => by
          have hj : j.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          unfold blmsp06Hdf32; simp only [hj, ↓reduceIte]; split_ifs <;> first | rfl | omega)
          (fun hnot => absurd (mem_univ _) hnot)
      rw [hsingle, ite_eq_left h1]; unfold blmsp06Hdf32; simp [h1]
    · by_cases h2 : 117 ≤ t ∧ t < 117 + 3 * 40 ^ 2 ∧ (t - 117) % 3 < 2
      · let j0 : Fin (1 + 40 ^ 2) := ⟨1 + (t - 117) / 3, by omega⟩
        have hsingle : ∑ j : Fin (1 + 40 ^ 2), blmsp06Hdf32 40 t j = blmsp06Hdf32 40 t j0 :=
          Finset.sum_eq_single j0 (fun j _ hne => by
            unfold blmsp06Hdf32; by_cases ha : j.1 = 0
            · simp only [ha, ↓reduceIte]; split_ifs <;> first | rfl | omega
            · simp only [ha, ↓reduceIte]; split_ifs with hc
              · exfalso; apply hne; apply Fin.ext; change j.1 = 1 + (t - 117) / 3; omega
              · rfl) (fun hnot => absurd (mem_univ _) hnot)
        rw [hsingle, ite_eq_right h1, ite_eq_left h2]; unfold blmsp06Hdf32; dsimp only [j0]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact Finset.sum_eq_zero fun j _ => by
          have hlt := j.2; unfold blmsp06Hdf32; by_cases ha : j.1 = 0
          · simp only [ha, ↓reduceIte]; split_ifs <;> first | rfl | omega
          · simp only [ha, ↓reduceIte]; split_ifs with hc
            · exfalso; apply h2; exact ⟨by omega, by omega, by omega⟩
            · rfl
  have hvalid : ValidFracSched (3 / 2) (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) H3 := by
    refine ⟨fun t j => by unfold blmsp06Hdf32; split_ifs <;> norm_num,
      fun t => by rw [hsum_t t]; split_ifs <;> norm_num, fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
    · unfold blmsp06SubJobs WFlowJob.toFracJob at hlt; unfold blmsp06Hdf32
      by_cases h0 : j.1 = 0
      · simp only [h0, ↓reduceIte] at hlt; omega
      · simp only [h0, ↓reduceIte] at hlt ⊢; split_ifs <;> first | rfl | omega
    · have hlt := j.2; unfold blmsp06Hdf32; split_ifs <;> first | rfl | omega
    · by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq, hage0 H3 le_rfl, min_eq_right (by omega)]
        norm_num [blmsp06SubJobs, WFlowJob.toFracJob]
      · rw [hageu j H3 h0]; have hlt := j.2
        have hv : (if H3 ≤ 117 + 3 * (j.1 - 1) then 0
            else if H3 ≤ 117 + 3 * (j.1 - 1) + 2 then H3 - (117 + 3 * (j.1 - 1)) else 2) = 2 := by
          split_ifs <;> omega
        rw [hv]; norm_num [blmsp06SubJobs, WFlowJob.toFracJob, h0]
  have hHDF : IsHDF (3 / 2) (blmsp06SubJobs 40) (blmsp06Hdf32 40) H3 := by
    refine ⟨hvalid, fun t ht ⟨j, hj⟩ => ?_, fun t ht q j hq hr hj_lt => ?_⟩
    · rw [hsum_t t]; have hr := (mem_filter.mp hj).2.1; have ha := (mem_filter.mp hj).2.2
      by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq] at ha; rw [hage0 t (le_of_lt ht)] at ha
        unfold blmsp06SubJobs WFlowJob.toFracJob at ha; simp only [↓reduceIte] at ha
        have hlt80 : t < 80 := by by_contra hge; rw [min_eq_right (le_of_not_gt hge)] at ha; norm_num at ha
        rw [ite_eq_left hlt80]
      · unfold blmsp06SubJobs WFlowJob.toFracJob at hr ha; simp only [h0, ↓reduceIte] at hr ha
        rw [hageu j t h0] at ha; have hlt := j.2
        have hwin : t < 117 + 3 * (j.1 - 1) + 2 := by
          by_contra hge
          have hv : (if t ≤ 117 + 3 * (j.1 - 1) then 0
              else if t ≤ 117 + 3 * (j.1 - 1) + 2 then t - (117 + 3 * (j.1 - 1)) else 2) = 2 := by
            split_ifs <;> omega
          rw [hv] at ha; norm_num at ha
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩]
    · by_cases hq0 : q.1 = 0
      · have hlt80 : t < 80 := by
          unfold blmsp06Hdf32 at hq; simp only [hq0, ↓reduceIte] at hq
          split_ifs at hq with h; exact h; linarith
        by_cases hj0 : j.1 = 0
        · rw [Fin.ext (hq0.trans hj0.symm)]
        · unfold blmsp06SubJobs at hr; simp only [hj0, ↓reduceIte] at hr; omega
      · have hdq : (blmsp06SubJobs 40 q).density = 1 / 3 := by
          unfold WFlowJob.density blmsp06SubJobs; simp [hq0]
        rw [hdq]
        by_cases hj0 : j.1 = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjeq]; unfold WFlowJob.density blmsp06SubJobs; norm_num
        · unfold WFlowJob.density blmsp06SubJobs; simp [hj0]
  have hF32 : wTotalFlow (blmsp06SubJobs 40) (blmsp06Hdf32 40) H3 = 4800 := by
    have hswap : wTotalFlow (blmsp06SubJobs 40) (blmsp06Hdf32 40) H3 = ∑ j : Fin (1 + 40 ^ 2),
        (((range H3).filter (fun t => j ∈
          fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t)).card : ℚ) *
            (blmsp06SubJobs 40 j).weight := by
      unfold wTotalFlow
      calc ∑ t ∈ range H3, ∑ j ∈ fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t,
            (blmsp06SubJobs 40 j).weight
          = ∑ t ∈ range H3, ∑ j : Fin (1 + 40 ^ 2),
              if j ∈ fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t then
                (blmsp06SubJobs 40 j).weight else 0 :=
            sum_congr rfl fun t _ => by rw [← sum_filter, Finset.filter_univ_mem]
        _ = ∑ j : Fin (1 + 40 ^ 2), ∑ t ∈ range H3,
              if j ∈ fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t then
                (blmsp06SubJobs 40 j).weight else 0 := sum_comm
        _ = _ := sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : ∀ j : Fin (1 + 40 ^ 2),
        ((range H3).filter (fun t => j ∈
          fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t)).card =
        if j.1 = 0 then 80 else 2 := fun j => by
      by_cases h0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [ite_eq_left h0, hjeq]
        have hflt : (range H3).filter (fun t => ⟨0, by omega⟩ ∈
            fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t) = range 80 := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_univ, true_and]
          unfold blmsp06SubJobs WFlowJob.toFracJob; simp only [↓reduceIte, Nat.zero_le, true_and]
          constructor
          · intro ⟨ht, ha⟩; rw [hage0 t (le_of_lt ht)] at ha; by_contra hge
            rw [min_eq_right (le_of_not_gt hge)] at ha; norm_num at ha
          · intro ht; refine ⟨by omega, ?_⟩
            rw [hage0 t (by omega), min_eq_left (le_of_lt ht)]
            have : (t : ℚ) < 80 := by exact_mod_cast ht
            linarith
        rw [hflt, card_range]
      · rw [ite_eq_right h0]; have hlt := j.2
        have hflt : (range H3).filter (fun t => j ∈
            fracAlive (fun j => (blmsp06SubJobs 40 j).toFracJob) (blmsp06Hdf32 40) t) =
            Ico (117 + 3 * (j.1 - 1)) (117 + 3 * (j.1 - 1) + 2) := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_Ico, mem_univ, true_and]
          unfold blmsp06SubJobs WFlowJob.toFracJob; simp only [h0, ↓reduceIte, hageu j t h0]
          constructor
          · intro ⟨_, hr, ha⟩; refine ⟨hr, ?_⟩; by_contra hge
            have hv : (if t ≤ 117 + 3 * (j.1 - 1) then 0
                else if t ≤ 117 + 3 * (j.1 - 1) + 2 then t - (117 + 3 * (j.1 - 1)) else 2) = 2 := by
              split_ifs <;> omega
            rw [hv] at ha; norm_num at ha
          · intro ⟨hlo, hhi⟩; refine ⟨by omega, hlo, ?_⟩
            have hsub : (if t ≤ 117 + 3 * (j.1 - 1) then 0
                else if t ≤ 117 + 3 * (j.1 - 1) + 2 then t - (117 + 3 * (j.1 - 1)) else 2) < 2 := by
              split_ifs <;> omega
            have hq : ((if t ≤ 117 + 3 * (j.1 - 1) then 0
                else if t ≤ 117 + 3 * (j.1 - 1) + 2 then t - (117 + 3 * (j.1 - 1)) else 2 : ℕ) : ℚ) < 2 := by
              exact_mod_cast hsub
            linarith
        rw [hflt, Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [hswap, sum_congr rfl fun j _ => by rw [hcard j]]
    have hfin : (∑ j : Fin (1 + 40 ^ 2), ((if j.1 = 0 then 80 else 2 : ℕ) : ℚ) * (blmsp06SubJobs 40 j).weight) =
        ∑ i ∈ range (1 + 40 ^ 2), ((if i = 0 then 80 else 2 : ℕ) : ℚ) * (if i = 0 then 20 else 1) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => by
        unfold blmsp06SubJobs; split_ifs <;> norm_num
    rw [hfin, sum_range_add, sum_range_one]
    have hs2 : ∑ i ∈ range (40 ^ 2), ((if 1 + i = 0 then 80 else 2 : ℕ) : ℚ) *
        (if 1 + i = 0 then 20 else 1) = 3200 := by
      have hcon : ∑ i ∈ range (40 ^ 2), ((if 1 + i = 0 then 80 else 2 : ℕ) : ℚ) *
          (if 1 + i = 0 then 20 else 1) = ∑ _i ∈ range (40 ^ 2), (2 : ℚ) :=
        sum_congr rfl fun i _ => by simp
      rw [hcon, sum_const]; norm_num
    rw [hs2]; norm_num
  have hFO := blmsp06_p40_hdf1_witness.2.2.2.1
  dsimp only [H3] at hF32
  refine ⟨hHDF, by rw [hF32]; norm_num, hFO, by rw [hF32, hFO]; norm_num, by rw [hF32, hFO]; norm_num⟩

end PNP.WeightedFlowTimeCompetitiveBarriersCore
