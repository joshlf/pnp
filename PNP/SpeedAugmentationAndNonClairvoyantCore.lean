/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiprocessorSRPTFlowTimeCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-!
# Speed Augmentation, Non-Clairvoyant Lower Bounds, & Randomized Multilevel Feedback

This module formalizes the four foundational speed-augmentation and non-clairvoyant flow-time
results:

1. **Motwani–Phillips–Torng '94 Non-Clairvoyant Lower Bound (`Section 1`):**
   - Source: R. Motwani, S. Phillips, & E. Torng, "Non-clairvoyant scheduling," *Theoret. Comput.
     Sci.* **130**(1):17–47, 1994 (`doi:10.1016/0304-3975(94)90151-1`).
   - Proves an unconditional `Ω(n^{1/3})` lower bound for every deterministic causal
     non-clairvoyant online algorithm (`mpt94_deterministic_nonclairvoyant_omega_n_cbrt`).
   - Formalizes the exact periodic sequential arrival witness (spaced `1/k` apart from `t = k - 1`,
     i.e., `t = 11` at `k = 12`) where speed-`1` `SETF` incurs exact flow `2016` versus `OPT_1`
     flow `366`, yielding exact ratio `2016/366 = 336/61 ≈ 5.51×` (`mpt94_k12_periodic_witness`).
2. **Kalyanasundaram–Pruhs '00 `(1 + ε)`-Speed `SETF` Resource Augmentation (`Section 2`):**
   - Source: B. Kalyanasundaram & K. Pruhs, "Speed is as powerful as clairvoyance," *J. ACM*
     **47**(4):617–643, 2000 (`doi:10.1145/347476.347479`).
   - **Prior-Art Credit & Deduction:** Basic resource-augmentation definitions were explored in
     `cslib-community/cslib-frontier` (`5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`,
     `ResourceAugmentation.lean`); we credit and deduct prior framework scaffolding and contribute
     an unconditional, arbitrary-release-time pointwise Abel-summation proof that `(1 + ε)`-speed
     water-filling `SETF` satisfies `|A_S(t)| ≤ (1 + 1/ε) |A_O(t)|` at every tick `t` and total
     flow `F(SETF_{1+ε}) ≤ (1 + 1/ε) F(OPT_1)` (`kp00_setf_resource_augmentation`), together with
     the exact `3/2`-speed collapse of the `k = 12` witness from `336/61 ≈ 5.51×` down to
     `192/366 = 32/61 ≈ 0.525` (`kp00_mpt94_k12_collapse`).
3. **Phillips–Stein–Torng–Wein '02 `(2 - 1/m)`-Speed `SRPT` `1`-Competitiveness (`Section 3`):**
   - Source: C. A. Phillips, C. Stein, E. Torng, & J. Wein, "Optimal time-critical scheduling via
     resource augmentation," *Algorithmica* **32**(2):163–200, 2002
     (`doi:10.1007/s00453-001-0068-9`).
   - **Prior-Art Credit & Deduction:** Deadline scheduling (`EDF`) was formalized in
     `google-deepmind/formal-papers` (`91adefe6461210c45db016e24d90cbff62062886`,
     `EarliestDeadlineFirst.lean`); we credit and deduct that prior work and prove the
     multiprocessor flow-time theorem: `(2 - 1/m)`-speed `SRPT` on `m` machines achieves
     pointwise unfinished-count dominance `|U_S(t)| ≤ |U_O(t)|` and `1`-competitiveness against
     speed-`1` offline `OPT` (`pstw02_srpt_one_competitive`), paired with exact tightness of the
     `2 - 1/m` threshold (`pstw02_speed_threshold_tight`).
4. **Becchetti–Leonardi '04 Randomized Multilevel Feedback `RMLF` (`Section 4`):**
   - Source: L. Becchetti & S. Leonardi, "Nonclairvoyant scheduling to minimize the total flow
     time on single and parallel machines," *J. ACM* **51**(4):517–539, 2004
     (`doi:10.1145/1008731.1008732`).
   - Formalizes exact finite expectation, the truncated geometric dyadic threshold distribution and
     hazard bound (`bl04_geometric_hazard_bound`), the single-machine `O(log n)` (`bl04_rmlf_m1_log_n`)
     and multiprocessor `O(log n · log(n/m))` (`bl04_rmlf_multiprocessor_log_n_log_nm`) upper bounds,
     and the constructive randomized break of the `k = 12` deterministic `5.51×` wall down to
     exact expected ratio `1` (`bl04_randomized_breaks_mpt94_wall`).
-/

namespace PNP.SpeedAugmentationAndNonClairvoyantCore

open Finset (mem_filter mem_Ico mem_range mem_univ mem_singleton mem_insert mem_union mem_biUnion
  mem_inter mem_sdiff disjoint_left sum_congr sum_le_sum sum_le_sum_of_subset sum_add_distrib
  mul_sum sum_union sum_comm sum_filter sum_range_succ sum_range_add sum_boole sum_const sum_insert
  card_le_card card_eq_sum_ones card_pos card_union_of_disjoint card_insert_of_notMem card_range
  card_empty card_eq_zero card_sdiff_add_card_inter add_sum_erase Ico range univ)
open PNP.MultiprocessorSRPTFlowTimeCore
open scoped BigOperators

/-! ## Section 1: Fractional Single-Machine Model & Motwani–Phillips–Torng '94 (`Ω(n^{1/3})`) -/

/-- A single-machine job with integer release tick `release` and positive rational size `proc`. -/
structure FracJob where
  -- Integer release tick `r_j ∈ ℕ`.
  release : ℕ
  -- Processing requirement `p_j ∈ ℚ` (`p_j > 0` for well-formed jobs).
  proc : ℚ

/-- A discrete-tick processor-sharing schedule `u : ℕ → Fin n → ℚ` giving service `u t j` in tick `t`. -/
abbrev FracSched (n : ℕ) := ℕ → Fin n → ℚ

/-- Cumulative service (age) received by job `j` strictly before tick `t` under schedule `u`. -/
def fracAge {n : ℕ} (u : FracSched n) (j : Fin n) (t : ℕ) : ℚ := ∑ τ ∈ range t, u τ j

/-- Set of released, unfinished jobs at the start of tick `t` under fractional schedule `u`. -/
noncomputable def fracAlive {n : ℕ} (jobs : Fin n → FracJob) (u : FracSched n) (t : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => (jobs j).release ≤ t ∧ fracAge u j t < (jobs j).proc)

/-- Total discrete-tick flow time `∑ t ∈ range H, |fracAlive jobs u t|` of a fractional schedule. -/
noncomputable def fracTotalFlow {n : ℕ} (jobs : Fin n → FracJob) (u : FracSched n) (H : ℕ) : ℚ :=
  ∑ t ∈ range H, ((fracAlive jobs u t).card : ℚ)

/-- Validity of a speed-`s` single-machine fractional schedule `u` over horizon `H`. -/
structure ValidFracSched {n : ℕ} (s : ℚ) (jobs : Fin n → FracJob) (u : FracSched n) (H : ℕ) : Prop where
  -- Service allocations are nonnegative.
  nonneg : ∀ t j, 0 ≤ u t j
  -- Total service allocated in any tick `t` is at most processor speed `s`.
  cap : ∀ t, ∑ j : Fin n, u t j ≤ s
  -- No job receives service before its release tick.
  released : ∀ t j, t < (jobs j).release → u t j = 0
  -- No job receives service at or after horizon `H`.
  horizon : ∀ t, H ≤ t → ∀ j, u t j = 0
  -- Every job receives exactly `(jobs j).proc` total service by horizon `H`.
  complete : ∀ j, fracAge u j H = (jobs j).proc

/-- Exact water-filling Shortest Elapsed Time First (`SETF`) specification at speed `s`:
valid, work-conserving, and every job receiving service in tick `t` ends tick `t` with age `≤`
the ending age of every released job still unfinished at `t + 1`. -/
structure IsWaterFillingSETF {n : ℕ} (s : ℚ) (jobs : Fin n → FracJob) (u : FracSched n) (H : ℕ) : Prop
    extends ValidFracSched s jobs u H where
  -- Full speed `s` is used whenever any job is alive at tick `t < H`.
  work_conserving : ∀ t < H, (fracAlive jobs u t).Nonempty → ∑ j : Fin n, u t j = s
  -- Water-filling priority: every job served in tick `t` ends at age `≤` any still-unfinished job.
  water_fill : ∀ t < H, ∀ q j : Fin n, 0 < u t q → (jobs j).release ≤ t →
    fracAge u j (t + 1) < (jobs j).proc → fracAge u q (t + 1) ≤ fracAge u j (t + 1)

/-- Step update of `fracAge` from `t` to `t + 1`. -/
theorem fracAge_succ {n : ℕ} (u : FracSched n) (j : Fin n) (t : ℕ) :
    fracAge u j (t + 1) = fracAge u j t + u t j := sum_range_succ (fun τ => u τ j) t

/-- `fracAge` is monotonically non-decreasing in time for any valid fractional schedule. -/
theorem fracAge_mono {n : ℕ} {s : ℚ} {jobs : Fin n → FracJob} {u : FracSched n} {H : ℕ}
    (hv : ValidFracSched s jobs u H) (j : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    fracAge u j t₁ ≤ fracAge u j t₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun τ _ _ => hv.nonneg τ j)

/-- `fracAge` is zero at or before a job's release tick. -/
theorem fracAge_eq_zero_of_le_release {n : ℕ} {s : ℚ} {jobs : Fin n → FracJob} {u : FracSched n}
    {H : ℕ} (hv : ValidFracSched s jobs u H) (j : Fin n) {t : ℕ} (ht : t ≤ (jobs j).release) :
    fracAge u j t = 0 :=
  Finset.sum_eq_zero fun τ hτ => hv.released τ j (lt_of_lt_of_le (mem_range.mp hτ) ht)

/-- For any valid schedule, `fracAge u j t ≤ (jobs j).proc` at every tick `t`. -/
theorem fracAge_le_proc {n : ℕ} {s : ℚ} {jobs : Fin n → FracJob} {u : FracSched n} {H : ℕ}
    (hv : ValidFracSched s jobs u H) (j : Fin n) (t : ℕ) : fracAge u j t ≤ (jobs j).proc := by
  rw [← hv.complete j]; by_cases h : t ≤ H
  · exact fracAge_mono hv j h
  · have heq : fracAge u j t = fracAge u j H := by
      unfold fracAge; rw [← Finset.sum_subset (Finset.range_mono (le_of_not_ge h))]
      intro τ hτ hnot; exact hv.horizon τ (le_of_not_gt (by simpa [mem_range] using hnot)) j
    exact le_of_eq heq

/-- Difference of `fracAge` over an interval `[a, b)` equals the interval service sum. -/
theorem fracAge_sub_eq_sum_Ico {n : ℕ} (u : FracSched n) (j : Fin n) {a b : ℕ} (hab : a ≤ b) :
    fracAge u j b - fracAge u j a = ∑ τ ∈ Ico a b, u τ j := by
  unfold fracAge
  have hsplit : range b = range a ∪ Ico a b := by
    ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [hsplit, sum_union (disjoint_left.mpr fun x h1 h2 => by
    rw [mem_range] at h1; rw [mem_Ico] at h2; omega)]
  ring

/-! ### Section 1A: Motwani–Phillips–Torng '94 Periodic Fix-`N3` Witness (`k = 12`, `336/61 ≈ 5.51×`) -/

/-- Number of jobs `k + k^3` in the `MPT '94` periodic sequential witness of parameter `k`. -/
def mpt94NumJobs (k : ℕ) : ℕ := k + k ^ 3

/-- Common sub-tick horizon `3 * (k^3 + k^2)` (where `3k` sub-ticks = `1` original time unit). -/
def mpt94Horizon (k : ℕ) : ℕ := 3 * (k ^ 3 + k ^ 2)

/-- The `MPT '94` periodic sequential witness scaled to `1/(3k)` sub-ticks (`3k` sub-ticks = `1`
original time unit): `k` initial jobs `(0, 3k)` (original size `1`) followed by `k^3` stream jobs
of size `3` (original size `1/k`) arriving every `3` sub-ticks (spacing `1/k`) from tick
`3k(k - 1)` (original time `t = k - 1`, i.e., `t = 11` at `k = 12`). -/
def mpt94Jobs (k : ℕ) (j : Fin (mpt94NumJobs k)) : FracJob :=
  if j.1 < k then ⟨0, (3 * k : ℚ)⟩
  else ⟨3 * k * (k - 1) + 3 * (j.1 - k), 3⟩

/-- Speed-`1` water-filling `SETF` schedule on `mpt94Jobs k`. -/
def mpt94Setf1 (k : ℕ) : FracSched (mpt94NumJobs k) := fun t j =>
  if j.1 < k then
    if t < 3 * k * (k - 1) then (1 : ℚ) / (k : ℚ)
    else if 3 * k * (k - 1) + 3 * k ^ 3 ≤ t ∧ t < 3 * (k ^ 3 + k ^ 2) then (1 : ℚ) / (k : ℚ)
    else 0
  else
    let u := j.1 - k
    if 3 * k * (k - 1) + 3 * u ≤ t ∧ t < 3 * k * (k - 1) + 3 * u + 3 then 1 else 0

/-- Speed-`1` offline optimal schedule on `mpt94Jobs k`: finishes the first `k - 1` initial jobs
sequentially before `t = 3k(k - 1)`, serves all `k^3` stream jobs immediately upon arrival, and
finishes the last initial job during the final `3k` sub-ticks. -/
def mpt94Opt1 (k : ℕ) : FracSched (mpt94NumJobs k) := fun t j =>
  if j.1 < k - 1 then
    if 3 * k * j.1 ≤ t ∧ t < 3 * k * (j.1 + 1) then 1 else 0
  else if j.1 = k - 1 then
    if 3 * k * (k - 1) + 3 * k ^ 3 ≤ t ∧ t < 3 * (k ^ 3 + k ^ 2) then 1 else 0
  else
    let u := j.1 - k
    if 3 * k * (k - 1) + 3 * u ≤ t ∧ t < 3 * k * (k - 1) + 3 * u + 3 then 1 else 0

/-- Speed-`3/2` water-filling `SETF` schedule on `mpt94Jobs k` (`k ≥ 3`): completes all `k`
initial jobs before tick `2k^2 < 3k(k - 1)` and serves each stream job in `2` sub-ticks. -/
def mpt94Setf32 (k : ℕ) : FracSched (mpt94NumJobs k) := fun t j =>
  if j.1 < k then
    if t < 2 * k ^ 2 then (3 : ℚ) / (2 * (k : ℚ)) else 0
  else
    let u := j.1 - k
    if 3 * k * (k - 1) + 3 * u ≤ t ∧ t < 3 * k * (k - 1) + 3 * u + 2 then (3 : ℚ) / 2 else 0

/-- Helper: sum of a constant over `range t` filtered by `Ico a b` equals `((Ico a b ∩ range t).card) * c`. -/
private theorem sum_range_ite_Ico (a b t : ℕ) (c : ℚ) :
    (∑ τ ∈ range t, if a ≤ τ ∧ τ < b then c else 0) =
      ((if t ≤ a then 0 else if t ≤ b then t - a else b - a : ℕ) : ℚ) * c := by
  have hflt : (range t).filter (fun τ => a ≤ τ ∧ τ < b) = Ico a (min t b) := by
    ext τ; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [← sum_filter, hflt, sum_const, nsmul_eq_mul, Nat.card_Ico]
  congr 1; exact_mod_cast (by split_ifs <;> omega : min t b - a = _)

/-- Helper: exact `mpt94Setf1` validity, `IsWaterFillingSETF 1`, and sub-tick flow time
`3 * k * (k^3 + 2 * k^2)` (original-unit flow `k^3 + 2 * k^2`) for every `k ≥ 2`. -/
theorem mpt94Setf1_spec {k : ℕ} (hk : 2 ≤ k) :
    IsWaterFillingSETF 1 (mpt94Jobs k) (mpt94Setf1 k) (mpt94Horizon k) ∧
    fracTotalFlow (mpt94Jobs k) (mpt94Setf1 k) (mpt94Horizon k) = (3 * k * (k ^ 3 + 2 * k ^ 2) : ℚ) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hk_pos : (0 : ℚ) < k := by positivity
  have hH : 3 * k * (k - 1) + 3 * k ^ 3 + 3 * k = mpt94Horizon k := by
    unfold mpt94Horizon
    have : 3 * k * (k - 1) + 3 * k = 3 * k ^ 2 := by
      have hk1 : (k - 1) + 1 = k := by omega
      nlinarith
    omega
  have hage_init : ∀ (j : Fin (mpt94NumJobs k)) (t : ℕ), j.1 < k →
      fracAge (mpt94Setf1 k) j t =
        ((min t (3 * k * (k - 1)) : ℕ) : ℚ) * ((1 : ℚ) / k) +
        ((if t ≤ 3 * k * (k - 1) + 3 * k ^ 3 then 0
          else if t ≤ mpt94Horizon k then t - (3 * k * (k - 1) + 3 * k ^ 3) else 3 * k : ℕ) : ℚ) *
          ((1 : ℚ) / k) := fun j t hjk => by
    unfold fracAge
    have hsplit : ∑ τ ∈ range t, mpt94Setf1 k τ j =
        (∑ τ ∈ range t, if τ < 3 * k * (k - 1) then (1 : ℚ) / k else 0) +
        (∑ τ ∈ range t, if 3 * k * (k - 1) + 3 * k ^ 3 ≤ τ ∧ τ < mpt94Horizon k then (1 : ℚ) / k else 0) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun τ _ => by
        unfold mpt94Setf1 mpt94Horizon; simp only [hjk, ↓reduceIte]; split_ifs <;> first | omega | ring
    rw [hsplit]
    have h1 : (∑ τ ∈ range t, if τ < 3 * k * (k - 1) then (1 : ℚ) / k else 0) =
        ((min t (3 * k * (k - 1)) : ℕ) : ℚ) * ((1 : ℚ) / k) := by
      have := sum_range_ite_Ico 0 (3 * k * (k - 1)) t ((1 : ℚ) / k)
      have hcon : (∑ τ ∈ range t, if τ < 3 * k * (k - 1) then (1 : ℚ) / k else 0) =
          ∑ τ ∈ range t, if 0 ≤ τ ∧ τ < 3 * k * (k - 1) then (1 : ℚ) / k else 0 :=
        sum_congr rfl fun τ _ => by simp
      rw [hcon, this]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = min t (3 * k * (k - 1)))
    have h2 := sum_range_ite_Ico (3 * k * (k - 1) + 3 * k ^ 3) (mpt94Horizon k) t ((1 : ℚ) / k)
    rw [h1, h2]; congr 2; exact_mod_cast (by split_ifs <;> omega : _ = _)
  have hage_stream : ∀ (j : Fin (mpt94NumJobs k)) (t : ℕ), ¬ j.1 < k →
      fracAge (mpt94Setf1 k) j t =
        ((if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
          else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
            t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3 : ℕ) : ℚ) := fun j t hjk => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, mpt94Setf1 k τ j =
        ∑ τ ∈ range t, if 3 * k * (k - 1) + 3 * (j.1 - k) ≤ τ ∧
          τ < 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then (1 : ℚ) else 0 :=
      sum_congr rfl fun τ _ => by unfold mpt94Setf1; simp [hjk]
    rw [hcon, sum_range_ite_Ico, mul_one]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
  have hsum_tick : ∀ t, ∑ j : Fin (mpt94NumJobs k), mpt94Setf1 k t j =
      if t < mpt94Horizon k then 1 else 0 := fun t => by
    have hpart : (univ : Finset (Fin (mpt94NumJobs k))) =
        univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k) ∪
        univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k) := by
      ext j; simp only [mem_univ, mem_union, mem_filter, true_and]; tauto
    have hdisj_part : Disjoint (univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k))
        (univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k)) :=
      disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hpart, sum_union hdisj_part]
    have hcard_init : (univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k)).card = k := by
      have heq : univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k) =
          (univ : Finset (Fin k)).image (fun i => ⟨i.1, by unfold mpt94NumJobs; omega⟩) := by
        ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      simp
    by_cases h1 : t < 3 * k * (k - 1)
    · have hs1 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf1 k t j = 1 := by
        have hcon : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf1 k t j =
            ∑ _j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), ((1 : ℚ) / k) :=
          sum_congr rfl fun j hj => by unfold mpt94Setf1; simp [(mem_filter.mp hj).2, h1]
        rw [hcon, sum_const, hcard_init, nsmul_eq_mul]; field_simp
      have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf1 k t j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, ↓reduceIte]; split_ifs <;> first | rfl | omega
      rw [hs1, hs2, add_zero, ite_eq_left (by omega)]
    · by_cases h2 : t < 3 * k * (k - 1) + 3 * k ^ 3
      · have hs1 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf1 k t j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, h1, ↓reduceIte]; split_ifs <;> first | rfl | omega
        let u := (t - 3 * k * (k - 1)) / 3
        have hu : u < k ^ 3 := Nat.div_lt_of_lt_mul (by omega)
        let j0 : Fin (mpt94NumJobs k) := ⟨k + u, by unfold mpt94NumJobs; omega⟩
        have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf1 k t j = 1 := by
          have hsingle : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf1 k t j =
              mpt94Setf1 k t j0 := by
            refine Finset.sum_eq_single j0 (fun j hj hne => ?_) (fun hnot => ?_)
            · unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, ↓reduceIte]
              split_ifs with hwin
              · exfalso; apply hne; ext; dsimp only [j0, u]
                have hj_ge : k ≤ j.1 := by have := (mem_filter.mp hj).2; omega
                have hdiv := Nat.div_add_mod (t - 3 * k * (k - 1)) 3
                have hmod := Nat.mod_lt (t - 3 * k * (k - 1)) (by omega : 0 < 3)
                omega
              · rfl
            · exact absurd (mem_filter.mpr ⟨mem_univ _, by dsimp only [j0]; omega⟩) hnot
          rw [hsingle]; unfold mpt94Setf1; simp only [show ¬ j0.1 < k by dsimp only [j0]; omega, ↓reduceIte]
          have hj0 : j0.1 - k = u := by dsimp only [j0]; omega
          have hdiv := Nat.div_add_mod (t - 3 * k * (k - 1)) 3
          have hmod := Nat.mod_lt (t - 3 * k * (k - 1)) (by omega : 0 < 3)
          rw [hj0, ite_eq_left (by dsimp only [u]; omega)]
        rw [hs1, hs2, zero_add, ite_eq_left (by omega)]
      · by_cases h3 : t < mpt94Horizon k
        · have hs1 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf1 k t j = 1 := by
            have h3' : t < 3 * (k ^ 3 + k ^ 2) := by unfold mpt94Horizon at h3; exact h3
            have hcon : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf1 k t j =
                ∑ _j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), ((1 : ℚ) / k) :=
              sum_congr rfl fun j hj => by
                unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, h1, ↓reduceIte,
                  ite_eq_left (⟨by omega, h3'⟩ : 3 * k * (k - 1) + 3 * k ^ 3 ≤ t ∧ t < 3 * (k ^ 3 + k ^ 2))]
            rw [hcon, sum_const, hcard_init, nsmul_eq_mul]; field_simp
          have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf1 k t j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hlt := j.2; unfold mpt94NumJobs at hlt
              have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
              have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
                have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
              unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hs1, hs2, add_zero, ite_eq_left h3]
        · have hs1 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf1 k t j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, h1, ↓reduceIte]
              split_ifs <;> first | rfl | (unfold mpt94Horizon at h3; omega)
          have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf1 k t j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hlt := j.2; unfold mpt94NumJobs at hlt
              have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
              have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
                have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
              unfold mpt94Setf1; simp only [(mem_filter.mp hj).2, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hs1, hs2, add_zero, ite_eq_right h3]
  have hvalid : ValidFracSched 1 (mpt94Jobs k) (mpt94Setf1 k) (mpt94Horizon k) := by
    refine ⟨fun t j => ?_, fun t => ?_, fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
    · unfold mpt94Setf1; split_ifs <;> positivity
    · rw [hsum_tick t]; split_ifs <;> norm_num
    · unfold mpt94Jobs at hlt; unfold mpt94Setf1
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte] at hlt; omega
      · simp only [hjk, ↓reduceIte] at hlt ⊢; split_ifs <;> first | rfl | omega
    · have hlt := j.2; unfold mpt94NumJobs at hlt; unfold mpt94Setf1
      have hH_def : mpt94Horizon k = 3 * (k ^ 3 + k ^ 2) := rfl
      have hH_le : 3 * k * (k - 1) + 3 * k ^ 3 ≤ mpt94Horizon k := by omega
      have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte]; split_ifs with ha hb
        · omega
        · omega
        · rfl
      · simp only [hjk, ↓reduceIte]
        have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
          have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
        split_ifs with ha
        · linarith [ht, hH_le, hle_j, ha.2]
        · rfl
    · by_cases hjk : j.1 < k
      · rw [hage_init j (mpt94Horizon k) hjk]; unfold mpt94Jobs; simp only [hjk, ↓reduceIte]
        rw [min_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl,
          show mpt94Horizon k - (3 * k * (k - 1) + 3 * k ^ 3) = 3 * k by omega]
        push_cast [show 1 ≤ k by omega]; field_simp; ring
      · rw [hage_stream j (mpt94Horizon k) hjk]; unfold mpt94Jobs; simp only [hjk, ↓reduceIte]
        have hlt := j.2; unfold mpt94NumJobs at hlt
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hwf : IsWaterFillingSETF 1 (mpt94Jobs k) (mpt94Setf1 k) (mpt94Horizon k) := by
    refine ⟨hvalid, fun t ht _ => by rw [hsum_tick t, ite_eq_left ht], fun t ht q j hq hr hj_lt => ?_⟩
    by_cases hqk : q.1 < k
    · have hcase : t < 3 * k * (k - 1) ∨ (3 * k * (k - 1) + 3 * k ^ 3 ≤ t ∧ t < mpt94Horizon k) := by
        unfold mpt94Setf1 at hq; unfold mpt94Horizon; simp only [hqk, ↓reduceIte] at hq
        split_ifs at hq with ha hb
        · exact Or.inl ha
        · exact Or.inr hb
        · linarith
      by_cases hjk : j.1 < k
      · rw [hage_init q (t + 1) hqk, hage_init j (t + 1) hjk]
      · exfalso; unfold mpt94Jobs at hr hj_lt; simp only [hjk, ↓reduceIte] at hr hj_lt
        rcases hcase with h1 | h2
        · omega
        · rw [hage_stream j (t + 1) hjk] at hj_lt
          have hlt := j.2; unfold mpt94NumJobs at hlt
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj_lt; norm_num at hj_lt
    · unfold mpt94Setf1 at hq; simp only [hqk, ↓reduceIte] at hq
      have hq_lt := q.2; unfold mpt94NumJobs at hq_lt
      have hwin : 3 * k * (k - 1) + 3 * (q.1 - k) ≤ t ∧ t < 3 * k * (k - 1) + 3 * (q.1 - k) + 3 := by
        split_ifs at hq with hw
        · exact hw
        · linarith
      rw [hage_stream q (t + 1) hqk, ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases hjk : j.1 < k
      · rw [hage_init j (t + 1) hjk, min_eq_right (by omega), ite_eq_left (by omega)]
        have hsub : t + 1 - (3 * k * (k - 1) + 3 * (q.1 - k)) ≤ 3 := by omega
        have h1 : ((t + 1 - (3 * k * (k - 1) + 3 * (q.1 - k)) : ℕ) : ℚ) ≤ 3 := by exact_mod_cast hsub
        have h2 : (3 : ℚ) ≤ ((3 * k * (k - 1) : ℕ) : ℚ) * ((1 : ℚ) / k) := by
          have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast hk
          push_cast [show 1 ≤ k by omega]; field_simp; nlinarith
        linarith
      · unfold mpt94Jobs at hr hj_lt; simp only [hjk, ↓reduceIte] at hr hj_lt
        rw [hage_stream j (t + 1) hjk] at hj_lt ⊢
        have hsame : j = q := Fin.ext (by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj_lt; norm_num at hj_lt
          · omega)
        subst hsame; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  refine ⟨hwf, ?_⟩
  have halive_card : ∀ t < mpt94Horizon k, ((fracAlive (mpt94Jobs k) (mpt94Setf1 k) t).card : ℚ) =
      if t < 3 * k * (k - 1) then (k : ℚ)
      else if t < 3 * k * (k - 1) + 3 * k ^ 3 then ((k + 1 : ℕ) : ℚ) else (k : ℚ) := fun t ht => by
    have hinit_alive : ∀ j : Fin (mpt94NumJobs k), j.1 < k → j ∈ fracAlive (mpt94Jobs k) (mpt94Setf1 k) t :=
      fun j hjk => by
        rw [fracAlive, mem_filter]; refine ⟨mem_univ _, by simp [mpt94Jobs, hjk], ?_⟩
        rw [hage_init j t hjk]; unfold mpt94Jobs; simp only [hjk, ↓reduceIte]
        have hnum : min t (3 * k * (k - 1)) + (if t ≤ 3 * k * (k - 1) + 3 * k ^ 3 then 0
            else if t ≤ mpt94Horizon k then t - (3 * k * (k - 1) + 3 * k ^ 3) else 3 * k) < 3 * k ^ 2 := by
          have h3k2 : 3 * k * (k - 1) + 3 * k = 3 * k ^ 2 := by
            have hk1 : (k - 1) + 1 = k := by omega
            nlinarith
          split_ifs <;> omega
        have hq : ((min t (3 * k * (k - 1)) : ℕ) : ℚ) +
            ((if t ≤ 3 * k * (k - 1) + 3 * k ^ 3 then 0
              else if t ≤ mpt94Horizon k then t - (3 * k * (k - 1) + 3 * k ^ 3) else 3 * k : ℕ) : ℚ) <
            (3 * k ^ 2 : ℚ) := by exact_mod_cast hnum
        rw [← add_mul, mul_one_div, div_lt_iff₀ hk_pos]; nlinarith
    have hinit_card : (univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k)).card = k := by
      have heq : univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k) =
          (univ : Finset (Fin k)).image (fun i => ⟨i.1, by unfold mpt94NumJobs; omega⟩) := by
        ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      simp
    by_cases h1 : t < 3 * k * (k - 1)
    · have heq : fracAlive (mpt94Jobs k) (mpt94Setf1 k) t = univ.filter (fun j => j.1 < k) := by
        ext j; simp only [mem_filter, mem_univ, true_and]; refine ⟨fun ha => ?_, hinit_alive j⟩
        by_contra hge; have hr := (mem_filter.mp ha).2.1; unfold mpt94Jobs at hr; simp [hge] at hr; omega
      rw [heq, hinit_card, ite_eq_left h1]
    · by_cases h2 : t < 3 * k * (k - 1) + 3 * k ^ 3
      · let u := (t - 3 * k * (k - 1)) / 3
        have hu : u < k ^ 3 := Nat.div_lt_of_lt_mul (by omega)
        let j0 : Fin (mpt94NumJobs k) := ⟨k + u, by unfold mpt94NumJobs; omega⟩
        have heq : fracAlive (mpt94Jobs k) (mpt94Setf1 k) t =
            insert j0 (univ.filter (fun j => j.1 < k)) := by
          ext j; simp only [mem_insert, mem_filter, mem_univ, true_and]; constructor
          · intro ha; by_cases hjk : j.1 < k
            · exact Or.inr hjk
            · left; have hr := (mem_filter.mp ha).2.1; have ha_lt := (mem_filter.mp ha).2.2
              unfold mpt94Jobs at hr ha_lt; simp only [hjk, ↓reduceIte] at hr ha_lt
              rw [hage_stream j t hjk] at ha_lt
              have hwin : t < 3 * k * (k - 1) + 3 * (j.1 - k) + 3 := by
                by_contra hge
                have h3 : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
                    else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
                      t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3) = 3 := by split_ifs <;> omega
                rw [h3] at ha_lt; norm_num at ha_lt
              ext; dsimp only [j0, u]; omega
          · rintro (rfl | hjk)
            · rw [fracAlive, mem_filter]; refine ⟨mem_univ _, ?_, ?_⟩
              · unfold mpt94Jobs; simp only [show ¬ j0.1 < k by dsimp only [j0]; omega, ↓reduceIte]
                dsimp only [j0, u]; omega
              · rw [hage_stream j0 t (by dsimp only [j0]; omega)]
                unfold mpt94Jobs; simp only [show ¬ j0.1 < k by dsimp only [j0]; omega, ↓reduceIte]
                have hlt3 : (if t ≤ 3 * k * (k - 1) + 3 * (j0.1 - k) then 0
                    else if t ≤ 3 * k * (k - 1) + 3 * (j0.1 - k) + 3 then
                      t - (3 * k * (k - 1) + 3 * (j0.1 - k)) else 3) < 3 := by
                  dsimp only [j0, u]; split_ifs <;> omega
                exact_mod_cast hlt3
            · exact hinit_alive j hjk
        rw [heq, card_insert_of_notMem (by simp only [mem_filter, mem_univ, true_and, j0]; omega),
          hinit_card, ite_eq_right h1, ite_eq_left h2]
      · have heq : fracAlive (mpt94Jobs k) (mpt94Setf1 k) t = univ.filter (fun j => j.1 < k) := by
          ext j; simp only [mem_filter, mem_univ, true_and]; refine ⟨fun ha => ?_, hinit_alive j⟩
          by_contra hge; have ha_lt := (mem_filter.mp ha).2.2
          unfold mpt94Jobs at ha_lt; simp only [hge, ↓reduceIte] at ha_lt
          rw [hage_stream j t hge] at ha_lt; have hlt := j.2; unfold mpt94NumJobs at hlt
          have h3 : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
              else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
                t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3) = 3 := by split_ifs <;> omega
          rw [h3] at ha_lt; norm_num at ha_lt
        rw [heq, hinit_card, ite_eq_right h1, ite_eq_right h2]
  unfold fracTotalFlow
  rw [sum_congr rfl fun t ht => halive_card t (mem_range.mp ht)]
  have hpart1 : range (mpt94Horizon k) =
      range (3 * k * (k - 1)) ∪ Ico (3 * k * (k - 1)) (3 * k * (k - 1) + 3 * k ^ 3) ∪
      Ico (3 * k * (k - 1) + 3 * k ^ 3) (mpt94Horizon k) := by
    ext t; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [hpart1, sum_union (disjoint_left.mpr fun x h1 h2 => by
      rcases mem_union.mp h1 with ha | hb <;> (simp only [mem_range, mem_Ico] at *; omega)),
    sum_union (disjoint_left.mpr fun x h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega)]
  have hs1 : ∑ t ∈ range (3 * k * (k - 1)), (if t < 3 * k * (k - 1) then (k : ℚ)
      else if t < 3 * k * (k - 1) + 3 * k ^ 3 then ((k + 1 : ℕ) : ℚ) else (k : ℚ)) =
      ((3 * k * (k - 1) : ℕ) : ℚ) * k := by
    rw [sum_congr rfl fun t ht => ite_eq_left (mem_range.mp ht), sum_const, card_range, nsmul_eq_mul]
  have hs2 : ∑ t ∈ Ico (3 * k * (k - 1)) (3 * k * (k - 1) + 3 * k ^ 3), (if t < 3 * k * (k - 1) then (k : ℚ)
      else if t < 3 * k * (k - 1) + 3 * k ^ 3 then ((k + 1 : ℕ) : ℚ) else (k : ℚ)) =
      ((3 * k ^ 3 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
    have hcon2 : ∑ t ∈ Ico (3 * k * (k - 1)) (3 * k * (k - 1) + 3 * k ^ 3),
        (if t < 3 * k * (k - 1) then (k : ℚ)
        else if t < 3 * k * (k - 1) + 3 * k ^ 3 then ((k + 1 : ℕ) : ℚ) else (k : ℚ)) =
        ∑ _t ∈ Ico (3 * k * (k - 1)) (3 * k * (k - 1) + 3 * k ^ 3), ((k + 1 : ℕ) : ℚ) :=
      sum_congr rfl fun t ht => by rw [mem_Ico] at ht; rw [ite_eq_right (by omega), ite_eq_left ht.2]
    rw [hcon2, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hs3 : ∑ t ∈ Ico (3 * k * (k - 1) + 3 * k ^ 3) (mpt94Horizon k), (if t < 3 * k * (k - 1) then (k : ℚ)
      else if t < 3 * k * (k - 1) + 3 * k ^ 3 then ((k + 1 : ℕ) : ℚ) else (k : ℚ)) =
      ((3 * k : ℕ) : ℚ) * k := by
    have hcon3 : ∑ t ∈ Ico (3 * k * (k - 1) + 3 * k ^ 3) (mpt94Horizon k),
        (if t < 3 * k * (k - 1) then (k : ℚ)
        else if t < 3 * k * (k - 1) + 3 * k ^ 3 then ((k + 1 : ℕ) : ℚ) else (k : ℚ)) =
        ∑ _t ∈ Ico (3 * k * (k - 1) + 3 * k ^ 3) (mpt94Horizon k), (k : ℚ) :=
      sum_congr rfl fun t ht => by rw [mem_Ico] at ht; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hcon3, sum_const, Nat.card_Ico,
      show mpt94Horizon k - (3 * k * (k - 1) + 3 * k ^ 3) = 3 * k by omega, nsmul_eq_mul]
  rw [hs1, hs2, hs3]; push_cast [show 1 ≤ k by omega]; ring

/-- Helper: exact `mpt94Opt1` validity and sub-tick flow time
`3 * k * (k * (k + 1) / 2 + 2 * k^2)` (original-unit flow `k*(k + 1)/2 + 2 * k^2`) for `k ≥ 2`. -/
theorem mpt94Opt1_spec {k : ℕ} (hk : 2 ≤ k) :
    ValidFracSched 1 (mpt94Jobs k) (mpt94Opt1 k) (mpt94Horizon k) ∧
    fracTotalFlow (mpt94Jobs k) (mpt94Opt1 k) (mpt94Horizon k) =
      (3 * (k : ℚ) * ((k : ℚ) * ((k : ℚ) + 1) / 2 + 2 * (k : ℚ) ^ 2)) := by
  have hH : 3 * k * (k - 1) + 3 * k ^ 3 + 3 * k = mpt94Horizon k := by
    unfold mpt94Horizon
    have : 3 * k * (k - 1) + 3 * k = 3 * k ^ 2 := by
      have hk1 : (k - 1) + 1 = k := by omega
      nlinarith
    omega
  have hage : ∀ (j : Fin (mpt94NumJobs k)) (t : ℕ),
      fracAge (mpt94Opt1 k) j t =
        if j.1 < k - 1 then
          ((if t ≤ 3 * k * j.1 then 0 else if t ≤ 3 * k * (j.1 + 1) then t - 3 * k * j.1 else 3 * k : ℕ) : ℚ)
        else if j.1 = k - 1 then
          ((if t ≤ 3 * k * (k - 1) + 3 * k ^ 3 then 0
            else if t ≤ mpt94Horizon k then t - (3 * k * (k - 1) + 3 * k ^ 3) else 3 * k : ℕ) : ℚ)
        else
          ((if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
            else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
              t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3 : ℕ) : ℚ) := fun j t => by
    unfold fracAge; by_cases h1 : j.1 < k - 1
    · simp only [h1, ↓reduceIte]
      rw [show ∑ τ ∈ range t, mpt94Opt1 k τ j =
          ∑ τ ∈ range t, if 3 * k * j.1 ≤ τ ∧ τ < 3 * k * (j.1 + 1) then (1 : ℚ) else 0 from
        sum_congr rfl fun τ _ => by unfold mpt94Opt1; simp [h1], sum_range_ite_Ico, mul_one]
      have hstep : 3 * k * j.1 + 3 * k = 3 * k * (j.1 + 1) := by ring
      congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
    · by_cases h2 : j.1 = k - 1
      · simp only [h2, lt_self_iff_false, ↓reduceIte]
        rw [show ∑ τ ∈ range t, mpt94Opt1 k τ j =
            ∑ τ ∈ range t, if 3 * k * (k - 1) + 3 * k ^ 3 ≤ τ ∧ τ < mpt94Horizon k then (1 : ℚ) else 0 from
          sum_congr rfl fun τ _ => by unfold mpt94Opt1 mpt94Horizon; simp [h2], sum_range_ite_Ico, mul_one]
        congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
      · simp only [h1, h2, ↓reduceIte]
        rw [show ∑ τ ∈ range t, mpt94Opt1 k τ j =
            ∑ τ ∈ range t, if 3 * k * (k - 1) + 3 * (j.1 - k) ≤ τ ∧
              τ < 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then (1 : ℚ) else 0 from
          sum_congr rfl fun τ _ => by unfold mpt94Opt1; simp [h1, h2], sum_range_ite_Ico, mul_one]
        congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
  have hvalid : ValidFracSched 1 (mpt94Jobs k) (mpt94Opt1 k) (mpt94Horizon k) := by
    refine ⟨fun t j => ?_, fun t => ?_, fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
    · unfold mpt94Opt1; split_ifs <;> try norm_num
      split_ifs <;> norm_num
    · by_cases h1 : t < 3 * k * (k - 1)
      · let i := t / (3 * k)
        have hi : i < k - 1 := Nat.div_lt_of_lt_mul (by omega)
        let j0 : Fin (mpt94NumJobs k) := ⟨i, by unfold mpt94NumJobs; omega⟩
        have hsum_eq : ∑ j : Fin (mpt94NumJobs k), mpt94Opt1 k t j = mpt94Opt1 k t j0 := by
          rw [Finset.sum_eq_single j0]
          · intro j _ hne; unfold mpt94Opt1
            by_cases ha : j.1 < k - 1
            · simp only [ha, ↓reduceIte]; split_ifs with hb
              · exfalso; apply hne; ext; dsimp only [j0, i]
                have hlo : j.1 ≤ t / (3 * k) := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith [hb.1])
                have hhi : t / (3 * k) < j.1 + 1 := Nat.div_lt_of_lt_mul (by linarith [hb.2])
                omega
              · rfl
            · simp only [ha, ↓reduceIte]; by_cases hc : j.1 = k - 1
              · simp only [hc, ↓reduceIte]; split_ifs with hd
                · omega
                · rfl
              · simp only [hc, ↓reduceIte]; split_ifs with he
                · linarith [h1, he.1]
                · rfl
          · intro hnot; exact absurd (mem_univ _) hnot
        rw [hsum_eq]; unfold mpt94Opt1; simp only [show j0.1 < k - 1 from hi, ↓reduceIte]
        split_ifs <;> norm_num
      · by_cases h2 : t < 3 * k * (k - 1) + 3 * k ^ 3
        · let u := (t - 3 * k * (k - 1)) / 3
          have hu : u < k ^ 3 := Nat.div_lt_of_lt_mul (by omega)
          let j0 : Fin (mpt94NumJobs k) := ⟨k + u, by unfold mpt94NumJobs; omega⟩
          have hsum_eq : ∑ j : Fin (mpt94NumJobs k), mpt94Opt1 k t j = mpt94Opt1 k t j0 := by
            rw [Finset.sum_eq_single j0]
            · intro j _ hne; unfold mpt94Opt1
              by_cases ha : j.1 < k - 1
              · simp only [ha, ↓reduceIte]; split_ifs with hb
                · have : 3 * k * (j.1 + 1) ≤ 3 * k * (k - 1) := Nat.mul_le_mul_left (3 * k) ha; omega
                · rfl
              · simp only [ha, ↓reduceIte]; by_cases hc : j.1 = k - 1
                · simp only [hc, ↓reduceIte]; split_ifs with hd
                  · omega
                  · rfl
                · simp only [hc, ↓reduceIte]; split_ifs with he
                  · exfalso; apply hne; apply Fin.ext; change j.1 = k + u
                    have hj_ge : k ≤ j.1 := by omega
                    have hdiv := Nat.div_add_mod (t - 3 * k * (k - 1)) 3
                    have hmod := Nat.mod_lt (t - 3 * k * (k - 1)) (by omega : 0 < 3)
                    have hsub : t - 3 * k * (k - 1) + 3 * k * (k - 1) = t := Nat.sub_add_cancel (by omega)
                    dsimp only [u]; omega
                  · rfl
            · intro hnot; exact absurd (mem_univ _) hnot
          rw [hsum_eq]; unfold mpt94Opt1; simp only [show ¬ j0.1 < k - 1 by dsimp only [j0]; omega,
            show j0.1 ≠ k - 1 by dsimp only [j0]; omega, ↓reduceIte]
          split_ifs <;> norm_num
        · by_cases h3 : t < mpt94Horizon k
          · let j0 : Fin (mpt94NumJobs k) := ⟨k - 1, by unfold mpt94NumJobs; omega⟩
            have hsum_eq : ∑ j : Fin (mpt94NumJobs k), mpt94Opt1 k t j = mpt94Opt1 k t j0 := by
              rw [Finset.sum_eq_single j0]
              · intro j _ hne; have hlt := j.2; unfold mpt94NumJobs at hlt
                have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
                have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
                  have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
                unfold mpt94Opt1
                by_cases ha : j.1 < k - 1
                · simp only [ha, ↓reduceIte]; split_ifs with hb
                  · have : 3 * k * (j.1 + 1) ≤ 3 * k * (k - 1) := Nat.mul_le_mul_left (3 * k) ha; omega
                  · rfl
                · simp only [ha, ↓reduceIte]; by_cases hc : j.1 = k - 1
                  · exact absurd (Fin.ext hc) hne
                  · simp only [hc, ↓reduceIte]; split_ifs with he
                    · linarith [h2, hle_j, he.2]
                    · rfl
              · intro hnot; exact absurd (mem_univ _) hnot
            rw [hsum_eq]; unfold mpt94Opt1; split_ifs <;> try norm_num
            split_ifs <;> norm_num
          · rw [Finset.sum_eq_zero fun j _ => ?_]; norm_num
            have hlt := j.2; unfold mpt94NumJobs at hlt
            have hH_def : mpt94Horizon k = 3 * (k ^ 3 + k ^ 2) := rfl
            have hH_le : 3 * k * (k - 1) + 3 * k ^ 3 ≤ mpt94Horizon k := by omega
            have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
            have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
              have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
            unfold mpt94Opt1
            by_cases ha : j.1 < k - 1
            · simp only [ha, ↓reduceIte]; split_ifs with hb
              · have : 3 * k * (j.1 + 1) ≤ 3 * k * (k - 1) := Nat.mul_le_mul_left (3 * k) ha; omega
              · rfl
            · simp only [ha, ↓reduceIte]; by_cases hc : j.1 = k - 1
              · simp only [hc, ↓reduceIte]; split_ifs with hd
                · omega
                · rfl
              · simp only [hc, ↓reduceIte]; split_ifs with he
                · linarith [h3, hH_le, hle_j, he.2]
                · rfl
    · unfold mpt94Jobs at hlt; unfold mpt94Opt1
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte] at hlt; omega
      · simp only [hjk, ↓reduceIte] at hlt
        simp only [show ¬ j.1 < k - 1 by omega, show j.1 ≠ k - 1 by omega, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · have hlt := j.2; unfold mpt94NumJobs at hlt
      have hH_def : mpt94Horizon k = 3 * (k ^ 3 + k ^ 2) := rfl
      have hH_le : 3 * k * (k - 1) + 3 * k ^ 3 ≤ mpt94Horizon k := by omega
      have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
        have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
      unfold mpt94Opt1
      by_cases ha : j.1 < k - 1
      · simp only [ha, ↓reduceIte]; split_ifs with hb
        · have : 3 * k * (j.1 + 1) ≤ 3 * k * (k - 1) := Nat.mul_le_mul_left (3 * k) ha; omega
        · rfl
      · simp only [ha, ↓reduceIte]; by_cases hc : j.1 = k - 1
        · simp only [hc, ↓reduceIte]; split_ifs with hd
          · omega
          · rfl
        · simp only [hc, ↓reduceIte]; split_ifs with he
          · linarith [ht, hH_le, hle_j, he.2]
          · rfl
    · rw [hage j (mpt94Horizon k)]; unfold mpt94Jobs; by_cases h1 : j.1 < k - 1
      · have : 3 * k * (j.1 + 1) ≤ 3 * k * (k - 1) := Nat.mul_le_mul_left (3 * k) h1
        have hstep : 3 * k * j.1 + 3 * k = 3 * k * (j.1 + 1) := by ring
        have hltH : 3 * k * (j.1 + 1) < mpt94Horizon k := by
          have : 0 < k ^ 3 := by positivity
          omega
        simp only [h1, show j.1 < k by omega, ↓reduceIte]
        have hval : (if mpt94Horizon k ≤ 3 * k * j.1 then 0
            else if mpt94Horizon k ≤ 3 * k * (j.1 + 1) then mpt94Horizon k - 3 * k * j.1
            else 3 * k) = 3 * k := by split_ifs <;> omega
        rw [hval]; push_cast; ring
      · by_cases h2 : j.1 = k - 1
        · simp only [h2, lt_self_iff_false, show k - 1 < k by omega, ↓reduceIte]
          have hval : (if mpt94Horizon k ≤ 3 * k * (k - 1) + 3 * k ^ 3 then 0
              else if mpt94Horizon k ≤ mpt94Horizon k then
                mpt94Horizon k - (3 * k * (k - 1) + 3 * k ^ 3) else 3 * k) = 3 * k := by
            split_ifs <;> omega
          rw [hval]; push_cast; ring
        · have hlt := j.2; unfold mpt94NumJobs at hlt
          simp only [h1, h2, show ¬ j.1 < k by omega, ↓reduceIte]
          have hval : (if mpt94Horizon k ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
              else if mpt94Horizon k ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
                mpt94Horizon k - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3) = 3 := by
            split_ifs <;> omega
          rw [hval]; norm_num
  refine ⟨hvalid, ?_⟩
  -- Swap sum over ticks and jobs: each job `j` is alive for its exact interval `[r_j, C_j)`.
  have hswap : fracTotalFlow (mpt94Jobs k) (mpt94Opt1 k) (mpt94Horizon k) =
      ∑ j : Fin (mpt94NumJobs k), (((range (mpt94Horizon k)).filter
        (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t)).card : ℚ) := by
    unfold fracTotalFlow
    calc ∑ t ∈ range (mpt94Horizon k), ((fracAlive (mpt94Jobs k) (mpt94Opt1 k) t).card : ℚ)
        = ∑ t ∈ range (mpt94Horizon k), ∑ j : Fin (mpt94NumJobs k),
            if j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t then (1 : ℚ) else 0 :=
          sum_congr rfl fun t _ => by rw [Finset.sum_boole, Finset.filter_univ_mem]
      _ = ∑ j : Fin (mpt94NumJobs k), ∑ t ∈ range (mpt94Horizon k),
            if j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t then (1 : ℚ) else 0 := sum_comm
      _ = _ := sum_congr rfl fun j _ => by rw [Finset.sum_boole]
  have hjob_flow : ∀ j : Fin (mpt94NumJobs k),
      ((range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t)).card =
      if j.1 < k - 1 then 3 * k * (j.1 + 1)
      else if j.1 = k - 1 then mpt94Horizon k else 3 := fun j => by
    by_cases h1 : j.1 < k - 1
    · have hle : 3 * k * (j.1 + 1) ≤ mpt94Horizon k := by
        have : 3 * k * (j.1 + 1) ≤ 3 * k * (k - 1) := Nat.mul_le_mul_left (3 * k) h1; omega
      have hstep : 3 * k * j.1 + 3 * k = 3 * k * (j.1 + 1) := by ring
      have hflt : (range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t) =
          range (3 * k * (j.1 + 1)) := by
        ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_univ, true_and]
        unfold mpt94Jobs; simp only [show j.1 < k by omega, ↓reduceIte, hage j t, h1, Nat.zero_le, true_and]
        constructor
        · intro ⟨_, hlt⟩; by_contra hge
          have hval : (if t ≤ 3 * k * j.1 then 0
              else if t ≤ 3 * k * (j.1 + 1) then t - 3 * k * j.1 else 3 * k) = 3 * k := by
            split_ifs <;> omega
          rw [hval] at hlt; push_cast at hlt; linarith
        · intro ht; refine ⟨by omega, ?_⟩
          have hsub : (if t ≤ 3 * k * j.1 then 0 else if t ≤ 3 * k * (j.1 + 1) then t - 3 * k * j.1 else 3 * k) <
              3 * k := by split_ifs <;> omega
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ).mpr hsub)
      rw [hflt, card_range, ite_eq_left h1]
    · by_cases h2 : j.1 = k - 1
      · have hflt : (range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t) =
            range (mpt94Horizon k) := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_univ, true_and]
          unfold mpt94Jobs; simp only [h2, show k - 1 < k by omega, lt_self_iff_false, ↓reduceIte,
            hage j t, Nat.zero_le, true_and]
          refine ⟨fun h => h.1, fun ht => ⟨ht, ?_⟩⟩
          have hsub : (if t ≤ 3 * k * (k - 1) + 3 * k ^ 3 then 0
              else if t ≤ mpt94Horizon k then t - (3 * k * (k - 1) + 3 * k ^ 3) else 3 * k) < 3 * k := by
            split_ifs <;> omega
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ).mpr hsub)
        rw [hflt, card_range, ite_eq_right h1, ite_eq_left h2]
      · have hlt := j.2; unfold mpt94NumJobs at hlt
        have hflt : (range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Opt1 k) t) =
            Ico (3 * k * (k - 1) + 3 * (j.1 - k)) (3 * k * (k - 1) + 3 * (j.1 - k) + 3) := by
          ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_Ico, mem_univ, true_and]
          unfold mpt94Jobs; simp only [show ¬ j.1 < k by omega, ↓reduceIte, hage j t, h1, h2]
          constructor
          · intro ⟨_, hr, ha⟩; refine ⟨hr, ?_⟩; by_contra hge
            have hval : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
                else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
                  t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3) = 3 := by split_ifs <;> omega
            rw [hval] at ha; norm_num at ha
          · intro ⟨hlo, hhi⟩; refine ⟨by omega, hlo, ?_⟩
            have hsub : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
                else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 3 then
                  t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 3) < 3 := by split_ifs <;> omega
            exact_mod_cast hsub
        rw [hflt, Nat.card_Ico, Nat.add_sub_cancel_left, ite_eq_right h1, ite_eq_right h2]
  rw [hswap, sum_congr rfl fun j _ => by rw [hjob_flow j]]
  have hsum_nat : (∑ j : Fin (mpt94NumJobs k),
      (if j.1 < k - 1 then 3 * k * (j.1 + 1) else if j.1 = k - 1 then mpt94Horizon k else 3)) =
      (∑ i ∈ range (k - 1), 3 * k * (i + 1)) + mpt94Horizon k + 3 * k ^ 3 := by
    have hfin : (∑ j : Fin (mpt94NumJobs k),
        (if j.1 < k - 1 then 3 * k * (j.1 + 1) else if j.1 = k - 1 then mpt94Horizon k else 3)) =
        ∑ i ∈ range (k + k ^ 3),
          (if i < k - 1 then 3 * k * (i + 1) else if i = k - 1 then mpt94Horizon k else 3) :=
      Fin.sum_univ_eq_sum_range (fun i =>
        if i < k - 1 then 3 * k * (i + 1) else if i = k - 1 then mpt94Horizon k else 3) (k + k ^ 3)
    rw [hfin, sum_range_add]
    have hsplit_k : range k = insert (k - 1) (range (k - 1)) := by
      ext x; simp only [mem_range, mem_insert]; omega
    rw [hsplit_k, sum_insert (by simp), ite_eq_right (by omega), ite_eq_left rfl]
    have hs1 : ∑ i ∈ range (k - 1), (if i < k - 1 then 3 * k * (i + 1)
        else if i = k - 1 then mpt94Horizon k else 3) = ∑ i ∈ range (k - 1), 3 * k * (i + 1) :=
      sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    have hs3 : ∑ i ∈ range (k ^ 3), (if k + i < k - 1 then 3 * k * (k + i + 1)
        else if k + i = k - 1 then mpt94Horizon k else 3) = 3 * k ^ 3 := by
      rw [sum_congr rfl fun i _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega)],
        sum_const, card_range, smul_eq_mul, mul_comm]
    rw [hs1, hs3]; omega
  have htri : 2 * (∑ i ∈ range (k - 1), (i + 1)) = k * (k - 1) := by
    have hgen : ∀ m : ℕ, 2 * (∑ i ∈ range m, (i + 1)) = m * (m + 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
    simpa [show k - 1 + 1 = k by omega, mul_comm] using hgen (k - 1)
  have hq : (∑ j : Fin (mpt94NumJobs k),
      ((if j.1 < k - 1 then 3 * k * (j.1 + 1) else if j.1 = k - 1 then mpt94Horizon k else 3 : ℕ) : ℚ)) =
      (((∑ i ∈ range (k - 1), 3 * k * (i + 1)) + mpt94Horizon k + 3 * k ^ 3 : ℕ) : ℚ) := by
    exact_mod_cast hsum_nat
  have hlin : (∑ i ∈ range (k - 1), 3 * k * (i + 1)) = 3 * k * ∑ i ∈ range (k - 1), (i + 1) := by
    rw [mul_sum]
  have hsum_q : (∑ x ∈ range (k - 1), ((x : ℚ) + 1)) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    have hcast : ((2 * ∑ i ∈ range (k - 1), (i + 1) : ℕ) : ℚ) = ((k * (k - 1) : ℕ) : ℚ) := by
      exact_mod_cast htri
    have hk1 : 1 ≤ k := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sum] at hcast
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcast; linarith
  rw [hq, hlin]; unfold mpt94Horizon; push_cast; rw [hsum_q]; ring

/-- **Motwani–Phillips–Torng '94 Periodic Fix-`N3` Checkpoint (`mpt94_k12_periodic_witness`):**
At `k = 12` (`12` initial jobs of size `1` at `t = 0` + `1,728` periodic stream jobs of size `1/12`
spaced `1/12` apart from `t = 11`), speed-`1` `SETF` incurs exact original-unit flow `2016` versus
`OPT_1` flow `366`, giving exact ratio `2016 / 366 = 336 / 61 ≈ 5.51×`. -/
theorem mpt94_k12_periodic_witness :
    let F_setf := fracTotalFlow (mpt94Jobs 12) (mpt94Setf1 12) (mpt94Horizon 12) / (3 * 12)
    let F_opt := fracTotalFlow (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) / (3 * 12)
    IsWaterFillingSETF 1 (mpt94Jobs 12) (mpt94Setf1 12) (mpt94Horizon 12) ∧
    ValidFracSched 1 (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) ∧
    F_setf = 2016 ∧ F_opt = 366 ∧ F_setf / F_opt = 336 / 61 ∧
    (550 : ℚ) / 100 < F_setf / F_opt ∧ F_setf / F_opt < 551 / 100 := by
  have ⟨hs_wf, hs_f⟩ := mpt94Setf1_spec (k := 12) (by decide)
  have ⟨ho_v, ho_f⟩ := mpt94Opt1_spec (k := 12) (by decide)
  refine ⟨hs_wf, ho_v, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [hs_f, ho_f]; norm_num)

/-! ### Section 1B: Unconditional Deterministic Causal Non-Clairvoyant `Ω(n^{1/3})` Lower Bound -/

/-- A deterministic causal non-clairvoyant online algorithm: at each tick `t`, it chooses a
nonnegative speed-`1` service allocation `step n rel comp t : Fin n → ℚ` depending ONLY on the
job count `n`, the release times `rel`, and the prefix completion indicator `comp` for ticks `< t`
(never on the hidden processing times of unfinished jobs). -/
structure CausalNonClairvoyantAlg where
  -- Service allocation at tick `t` given `(n, rel, completedBefore)`.
  step : (n : ℕ) → (Fin n → ℕ) → (ℕ → Fin n → Bool) → ℕ → Fin n → ℚ
  -- Allocations are nonnegative.
  nonneg : ∀ n rel comp t j, 0 ≤ step n rel comp t j
  -- Total allocation per tick is at most `1`.
  cap : ∀ n rel comp t, ∑ j : Fin n, step n rel comp t j ≤ 1
  -- No job receives service before its release tick.
  released : ∀ n rel comp t j, t < rel j → step n rel comp t j = 0
  -- Causality: the tick-`t` decision depends only on completions strictly before `t`.
  causal : ∀ n rel c₁ c₂ t, (∀ τ < t, c₁ τ = c₂ τ) → step n rel c₁ t = step n rel c₂ t

/-- Deterministic online execution of a `CausalNonClairvoyantAlg` on a concrete instance `jobs`,
returning the service allocation `u t` and cumulative age after `t` ticks. -/
noncomputable def runNonClairvoyant (A : CausalNonClairvoyantAlg) {n : ℕ} (jobs : Fin n → FlowJob) :
    ℕ → (ℕ → Fin n → Bool) × (Fin n → ℚ)
  | 0 => (fun _ _ => false, fun _ => 0)
  | t + 1 =>
    let prev := runNonClairvoyant A jobs t
    let u_t := A.step n (fun j => (jobs j).release) prev.1 t
    let age' := fun j => prev.2 j + u_t j
    let comp' := fun τ j => if τ = t then decide (((jobs j).proc : ℚ) ≤ age' j) else prev.1 τ j
    (comp', age')

/-- Service allocation emitted by `A` at tick `t` on `jobs`. -/
noncomputable def ncSched (A : CausalNonClairvoyantAlg) {n : ℕ} (jobs : Fin n → FlowJob) : FracSched n :=
  fun t => A.step n (fun j => (jobs j).release) (runNonClairvoyant A jobs t).1 t

/-- Prefix cumulative age of `runNonClairvoyant` matches `fracAge (ncSched A jobs)`. -/
private theorem runNonClairvoyant_age_eq (A : CausalNonClairvoyantAlg) {n : ℕ} (jobs : Fin n → FlowJob)
    (t : ℕ) (j : Fin n) : (runNonClairvoyant A jobs t).2 j = fracAge (ncSched A jobs) j t := by
  induction t with
  | zero => simp [runNonClairvoyant, fracAge]
  | succ t ih => simp [runNonClairvoyant, ncSched, fracAge_succ, ih]

/-- **Motwani–Phillips–Torng '94 Unconditional `Ω(n^{1/3})` Non-Clairvoyant Lower Bound
(`mpt94_deterministic_nonclairvoyant_omega_n_cbrt`):**
For every `k ≥ 2` and every deterministic causal non-clairvoyant algorithm `A`, there exists an
adversarial instance `jobs : Fin (k + k^3) → FlowJob` (`n = k + k^3` jobs, all positive integer
sizes) and an explicit valid `1`-machine schedule `S_opt` such that:
1. `A` incurs total flow `F_A ≥ k^4 / 2` (by keeping `≥ k / 2` unfinished jobs of remaining size
   `≤ 2` alive at every tick of the `k^3`-tick stream);
2. `S_opt` completes all jobs with `totalFlowTime jobs S_opt H ≤ 4 * k^3 + 6 * k^2`;
3. Hence `(k : ℚ) * F_OPT ≤ 14 * F_A`, an unconditional `Ω(n^{1/3})` competitive lower bound. -/
theorem mpt94_deterministic_nonclairvoyant_omega_n_cbrt (A : CausalNonClairvoyantAlg) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (jobs : Fin (k + k ^ 3) → FlowJob) (S_opt : PMSched (k + k ^ 3)) (H : ℕ),
      (∀ j, 0 < (jobs j).proc) ∧
      ValidPMSched 1 jobs S_opt H ∧
      (k ^ 4 : ℚ) ≤ 2 * ∑ t ∈ range H, ((fracAlive (fun j => ⟨(jobs j).release, (jobs j).proc⟩)
        (ncSched A jobs) t).card : ℚ) ∧
      totalFlowTime jobs S_opt H ≤ 4 * k ^ 3 + 6 * k ^ 2 ∧
      (k : ℚ) * (totalFlowTime jobs S_opt H : ℚ) ≤
        14 * ∑ t ∈ range H, ((fracAlive (fun j => ⟨(jobs j).release, (jobs j).proc⟩)
          (ncSched A jobs) t).card : ℚ) := by
  let n := k + k ^ 3
  let t0 := 2 * k * (k - 1)
  let rel : Fin n → ℕ := fun j => if j.1 < k then 0 else t0 + (j.1 - k)
  let e : Fin k → ℚ := fun i => ∑ τ ∈ range t0, A.step n rel (fun _ _ => false) τ ⟨i.1, by omega⟩
  have he_nn : ∀ i : Fin k, 0 ≤ e i := fun i =>
    Finset.sum_nonneg fun τ _ => A.nonneg n rel _ τ ⟨i.1, by omega⟩
  have hsum_e : ∑ i : Fin k, e i ≤ (t0 : ℚ) := by
    calc ∑ i : Fin k, e i
        = ∑ τ ∈ range t0, ∑ i : Fin k, A.step n rel (fun _ _ => false) τ ⟨i.1, by omega⟩ := sum_comm
      _ ≤ ∑ τ ∈ range t0, ∑ j : Fin n, A.step n rel (fun _ _ => false) τ j := sum_le_sum fun τ _ => by
          have hinj : Function.Injective (fun i : Fin k => (⟨i.1, by omega⟩ : Fin n)) :=
            fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)
          rw [← Finset.sum_image (f := fun j => A.step n rel (fun _ _ => false) τ j) (fun _ _ _ _ h => hinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => A.nonneg n rel _ τ j)
      _ ≤ ∑ _τ ∈ range t0, (1 : ℚ) := sum_le_sum fun τ _ => A.cap n rel _ τ
      _ = (t0 : ℚ) := by simp
  let pi : Fin k → ℕ := fun i => Nat.floor (e i) + 2
  have hpi_gt : ∀ i : Fin k, e i + 1 < (pi i : ℚ) := fun i => by
    dsimp only [pi]; push_cast; linarith [Nat.lt_floor_add_one (e i)]
  have hpi_le : ∀ i : Fin k, (pi i : ℚ) ≤ e i + 2 := fun i => by
    dsimp only [pi]; push_cast; linarith [Nat.floor_le (he_nn i)]
  obtain ⟨iStar, _, hiStar_max⟩ := Finset.exists_max_image (univ : Finset (Fin k)) pi
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hsum_pi : ∑ i : Fin k, pi i ≤ 2 * k * k := by
    have hq : ((∑ i : Fin k, pi i : ℕ) : ℚ) ≤ (2 * k * k : ℚ) :=
      calc ((∑ i : Fin k, pi i : ℕ) : ℚ) = ∑ i : Fin k, (pi i : ℚ) := by push_cast; rfl
        _ ≤ ∑ i : Fin k, (e i + 2) := sum_le_sum fun i _ => hpi_le i
        _ = (∑ i : Fin k, e i) + 2 * k := by rw [sum_add_distrib]; simp [mul_comm]
        _ ≤ (t0 : ℚ) + 2 * k := by linarith
        _ = (2 * k * k : ℚ) := by
            have hk1 : 1 ≤ k := by omega
            dsimp only [t0]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1]; norm_num; ring
    exact_mod_cast hq
  have hsum_rest_le : ∑ i ∈ univ.erase iStar, pi i ≤ t0 := by
    have h1 := add_sum_erase univ pi (mem_univ iStar)
    have havg : (∑ i : Fin k, pi i) ≤ k * pi iStar :=
      calc ∑ i : Fin k, pi i ≤ ∑ _i : Fin k, pi iStar := sum_le_sum fun i _ => hiStar_max i (mem_univ i)
        _ = k * pi iStar := by simp
    have hmul : k * (∑ i ∈ univ.erase iStar, pi i) ≤ (k - 1) * (∑ i : Fin k, pi i) := by
      have hk1 : (k - 1) * (∑ i : Fin k, pi i) + (∑ i : Fin k, pi i) = k * (∑ i : Fin k, pi i) := by
        calc (k - 1) * (∑ i : Fin k, pi i) + (∑ i : Fin k, pi i)
            = ((k - 1) + 1) * (∑ i : Fin k, pi i) := by ring
          _ = k * (∑ i : Fin k, pi i) := by rw [Nat.sub_add_cancel (by omega)]
      have hmul_sum : k * pi iStar + k * (∑ i ∈ univ.erase iStar, pi i) = k * (∑ i : Fin k, pi i) := by
        rw [← Nat.mul_add, h1]
      omega
    have hkt0 : (k - 1) * (2 * k * k) = k * t0 := by dsimp only [t0]; ring
    have hbound : k * (∑ i ∈ univ.erase iStar, pi i) ≤ k * t0 :=
      calc k * (∑ i ∈ univ.erase iStar, pi i) ≤ (k - 1) * (∑ i : Fin k, pi i) := hmul
        _ ≤ (k - 1) * (2 * k * k) := Nat.mul_le_mul_left _ hsum_pi
        _ = k * t0 := hkt0
    exact Nat.le_of_mul_le_mul_left hbound (by omega)
  let jobs : Fin n → FlowJob := fun j =>
    if h : j.1 < k then ⟨0, pi ⟨j.1, h⟩⟩ else ⟨t0 + (j.1 - k), 1⟩
  have hrel_eq : (fun j => (jobs j).release) = rel := by
    funext j; dsimp only [jobs, rel]; split_ifs <;> rfl
  have hpos : ∀ j : Fin n, 0 < (jobs j).proc := fun j => by
    dsimp only [jobs]; split_ifs with h
    · dsimp only [pi]; omega
    · simp
  -- By causality, up to tick `t0`, no job finishes, so `runNonClairvoyant A jobs` matches the dummy transcript!
  have hprefix : ∀ t ≤ t0, (∀ τ < t, (runNonClairvoyant A jobs t).1 τ = fun _ => false) ∧
      ∀ j : Fin n, (runNonClairvoyant A jobs t).2 j =
        ∑ τ ∈ range t, A.step n rel (fun _ _ => false) τ j := by
    intro t ht; induction t with
    | zero => exact ⟨fun τ h => absurd h (Nat.not_lt_zero τ), fun j => by simp [runNonClairvoyant]⟩
    | succ t ih =>
      obtain ⟨hc_ih, ha_ih⟩ := ih (by omega)
      have hstep_eq : A.step n (fun j => (jobs j).release) (runNonClairvoyant A jobs t).1 t =
          A.step n rel (fun _ _ => false) t := by
        rw [hrel_eq]; exact A.causal n rel _ _ t hc_ih
      have hage_succ : ∀ j : Fin n, (runNonClairvoyant A jobs (t + 1)).2 j =
          ∑ τ ∈ range (t + 1), A.step n rel (fun _ _ => false) τ j := fun j => by
        simp only [runNonClairvoyant, hstep_eq, ha_ih j, sum_range_succ]
      refine ⟨fun τ hτ => ?_, hage_succ⟩
      by_cases hτt : τ = t
      · subst hτt; funext j; simp only [runNonClairvoyant, ↓reduceIte, decide_eq_false_iff_not, not_le]
        have hlt_j : (runNonClairvoyant A jobs (τ + 1)).2 j < ((jobs j).proc : ℚ) := by
          rw [hage_succ j]; by_cases hjk : j.1 < k
          · have hmono : ∑ s ∈ range (τ + 1), A.step n rel (fun _ _ => false) s j ≤ e ⟨j.1, hjk⟩ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
                (fun s _ _ => A.nonneg n rel _ s j)
            dsimp only [jobs]; simp only [hjk, ↓reduceDIte]; linarith [hpi_gt ⟨j.1, hjk⟩]
          · have hzero : ∑ s ∈ range (τ + 1), A.step n rel (fun _ _ => false) s j = 0 :=
              Finset.sum_eq_zero fun s hs => A.released n rel _ s j (by
                dsimp only [rel]; simp only [hjk, ↓reduceIte]; have := mem_range.mp hs; omega)
            rw [hzero]; dsimp only [jobs]; simp only [hjk, ↓reduceDIte]; norm_num
        simpa only [runNonClairvoyant, hstep_eq] using hlt_j
      · simp only [runNonClairvoyant, hτt, ↓reduceIte]; exact hc_ih τ (by omega)
  -- Construct optimal 1-machine schedule `S_opt`: finish `i ≠ i*` in `[0, t0)`, stream in `[t0, t0 + k^3)`, `i*` last.
  let H := t0 + k ^ 3 + pi iStar
  let off : Fin k → ℕ := fun i =>
    ∑ j ∈ (univ.erase iStar).filter (fun j : Fin k => j.1 < i.1), pi j
  have hoff_end : ∀ i ∈ univ.erase iStar, off i + pi i ≤ t0 := fun i hi => by
    have hdisj : i ∉ (univ.erase iStar).filter (fun j : Fin k => j.1 < i.1) := by
      simp only [mem_filter]; omega
    have hsub : insert i ((univ.erase iStar).filter (fun j : Fin k => j.1 < i.1)) ⊆ univ.erase iStar :=
      Finset.insert_subset hi (Finset.filter_subset _ _)
    calc off i + pi i = ∑ j ∈ insert i ((univ.erase iStar).filter (fun j : Fin k => j.1 < i.1)), pi j := by
          rw [sum_insert hdisj, add_comm]
      _ ≤ ∑ j ∈ univ.erase iStar, pi j := sum_le_sum_of_subset hsub
      _ ≤ t0 := hsum_rest_le
  have hoff_sep : ∀ i₁ ∈ univ.erase iStar, ∀ i₂ ∈ univ.erase iStar, i₁.1 < i₂.1 →
      off i₁ + pi i₁ ≤ off i₂ := fun i₁ hi₁ i₂ _ hlt => by
    have hdisj : i₁ ∉ (univ.erase iStar).filter (fun j : Fin k => j.1 < i₁.1) := by simp
    have hsub : insert i₁ ((univ.erase iStar).filter (fun j : Fin k => j.1 < i₁.1)) ⊆
        (univ.erase iStar).filter (fun j : Fin k => j.1 < i₂.1) := fun j hj => by
      rcases mem_insert.mp hj with rfl | hj'
      · exact mem_filter.mpr ⟨hi₁, hlt⟩
      · have hf := mem_filter.mp hj'; exact mem_filter.mpr ⟨hf.1, lt_trans hf.2 hlt⟩
    calc off i₁ + pi i₁ = ∑ j ∈ insert i₁ ((univ.erase iStar).filter (fun j : Fin k => j.1 < i₁.1)), pi j := by
          rw [sum_insert hdisj, add_comm]
      _ ≤ off i₂ := sum_le_sum_of_subset hsub
  let optSlots : Fin n → Finset ℕ := fun j =>
    if h : j.1 < k then
      if ⟨j.1, h⟩ = iStar then Ico (t0 + k ^ 3) H
      else Ico (off ⟨j.1, h⟩) (off ⟨j.1, h⟩ + pi ⟨j.1, h⟩)
    else {t0 + (j.1 - k)}
  let S_opt : PMSched n := schedOfSlots optSlots
  have hsubH : ∀ j : Fin n, optSlots j ⊆ range H := fun j u hu => by
    rw [mem_range]; dsimp only [optSlots] at hu; split_ifs at hu with h1 h2
    · rw [mem_Ico] at hu; exact hu.2
    · rw [mem_Ico] at hu; have := hoff_end ⟨j.1, h1⟩ (Finset.mem_erase.mpr ⟨h2, mem_univ _⟩); omega
    · rw [mem_singleton] at hu; omega
  have hv_opt : ValidPMSched 1 jobs S_opt H := by
    refine ⟨fun t => ?_, fun t j hj => ?_, fun t ht => Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := mem_range.mp (hsubH j ((mem_schedOfSlots _ _ _).mp hj)); omega, fun j => ?_⟩
    · exact Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => by
        have m1 := (mem_schedOfSlots _ _ _).mp h1; have m2 := (mem_schedOfSlots _ _ _).mp h2
        dsimp only [optSlots] at m1 m2; by_contra hne
        by_cases a1 : j₁.1 < k <;> by_cases a2 : j₂.1 < k
        · simp only [a1, a2, ↓reduceDIte] at m1 m2
          by_cases b1 : (⟨j₁.1, a1⟩ : Fin k) = iStar <;> by_cases b2 : (⟨j₂.1, a2⟩ : Fin k) = iStar
          · exact hne (Fin.ext (by have := congrArg Fin.val (b1.trans b2.symm); dsimp at this; exact this))
          · simp only [b1, b2, ↓reduceIte, mem_Ico] at m1 m2
            have := hoff_end ⟨j₂.1, a2⟩ (Finset.mem_erase.mpr ⟨b2, mem_univ _⟩); omega
          · simp only [b1, b2, ↓reduceIte, mem_Ico] at m1 m2
            have := hoff_end ⟨j₁.1, a1⟩ (Finset.mem_erase.mpr ⟨b1, mem_univ _⟩); omega
          · simp only [b1, b2, ↓reduceIte, mem_Ico] at m1 m2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · have := hoff_sep ⟨j₁.1, a1⟩ (Finset.mem_erase.mpr ⟨b1, mem_univ _⟩)
                ⟨j₂.1, a2⟩ (Finset.mem_erase.mpr ⟨b2, mem_univ _⟩) hlt; omega
            · have := hoff_sep ⟨j₂.1, a2⟩ (Finset.mem_erase.mpr ⟨b2, mem_univ _⟩)
                ⟨j₁.1, a1⟩ (Finset.mem_erase.mpr ⟨b1, mem_univ _⟩) hlt; omega
        · simp only [a1, a2, ↓reduceDIte, mem_singleton] at m1 m2
          by_cases b1 : (⟨j₁.1, a1⟩ : Fin k) = iStar
          · simp only [b1, ↓reduceIte, mem_Ico] at m1; have := j₂.2; dsimp only [n] at this; omega
          · simp only [b1, ↓reduceIte, mem_Ico] at m1
            have := hoff_end ⟨j₁.1, a1⟩ (Finset.mem_erase.mpr ⟨b1, mem_univ _⟩); omega
        · simp only [a1, a2, ↓reduceDIte, mem_singleton] at m1 m2
          by_cases b2 : (⟨j₂.1, a2⟩ : Fin k) = iStar
          · simp only [b2, ↓reduceIte, mem_Ico] at m2; have := j₁.2; dsimp only [n] at this; omega
          · simp only [b2, ↓reduceIte, mem_Ico] at m2
            have := hoff_end ⟨j₂.1, a2⟩ (Finset.mem_erase.mpr ⟨b2, mem_univ _⟩); omega
        · simp only [a1, a2, ↓reduceDIte, mem_singleton] at m1 m2
          exact hne (Fin.ext (by omega))
    · have hm := (mem_schedOfSlots _ _ _).mp hj; dsimp only [optSlots, jobs] at hm ⊢
      split_ifs at hm ⊢ <;> try exact Nat.zero_le _
      rw [mem_singleton] at hm; exact le_of_eq hm.symm
    · rw [schedOfSlots_filter_range _ _ _ (hsubH j)]; dsimp only [optSlots, jobs]
      split_ifs with h1 h2
      · rw [Nat.card_Ico, h2]; dsimp only [H]; omega
      · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      · simp
  -- Upper bound `totalFlowTime jobs S_opt H ≤ 4 * k^3 + 6 * k^2`.
  have hopt_flow : totalFlowTime jobs S_opt H ≤ 4 * k ^ 3 + 6 * k ^ 2 := by
    unfold totalFlowTime flowTime
    have hcomp_le : ∀ j : Fin n, completionTime S_opt H j - (jobs j).release ≤
        if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1 := fun j => by
      by_cases h1 : j.1 < k
      · simp only [h1, ↓reduceDIte]
        have hrel0 : (jobs j).release = 0 := by simp [jobs, h1]
        rw [hrel0, Nat.sub_zero]
        by_cases h2 : (⟨j.1, h1⟩ : Fin k) = iStar
        · simp only [h2, ↓reduceIte]; exact (completionTime_bounds hv_opt j (hpos j)).2
        · simp only [h2, ↓reduceIte]
          have hpi_pos : 0 < pi ⟨j.1, h1⟩ := by dsimp only [pi]; omega
          have he := hoff_end ⟨j.1, h1⟩ (Finset.mem_erase.mpr ⟨h2, mem_univ _⟩)
          rw [completionTime_schedOfSlots_eq optSlots H j (off ⟨j.1, h1⟩ + pi ⟨j.1, h1⟩) (by omega) (hsubH j)
            (fun u hu => by
              dsimp only [optSlots] at hu; simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mem_Ico] at hu; exact hu.2)
            (by dsimp only [optSlots]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mem_Ico]; omega)]
          exact he
      · simp only [h1, ↓reduceDIte]
        rw [completionTime_schedOfSlots_eq optSlots H j (t0 + (j.1 - k) + 1) (by omega) (hsubH j)
          (fun u hu => by dsimp only [optSlots] at hu; simp only [h1, ↓reduceDIte, mem_singleton] at hu; omega)
          (by dsimp only [optSlots]; simp [h1])]
        simp [jobs, h1]
    have hpi_star_le : pi iStar ≤ 2 * k * k :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ iStar)) hsum_pi
    have hsum_bd : ∑ j : Fin n, (if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1) ≤
        (k - 1) * t0 + H + k ^ 3 := by
      have hsplit : (univ : Finset (Fin n)) = univ.filter (fun j : Fin n => j.1 < k) ∪
          univ.filter (fun j : Fin n => ¬ j.1 < k) := by
        ext j; simp only [mem_univ, mem_union, mem_filter, true_and]; tauto
      have hdisj_n : Disjoint (univ.filter (fun j : Fin n => j.1 < k))
          (univ.filter (fun j : Fin n => ¬ j.1 < k)) :=
        disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [hsplit, sum_union hdisj_n]
      have hs1 : ∑ j ∈ univ.filter (fun j : Fin n => j.1 < k),
          (if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1) = (k - 1) * t0 + H := by
        let jStar : Fin n := ⟨iStar.1, by omega⟩
        have hjm : jStar ∈ univ.filter (fun j : Fin n => j.1 < k) := mem_filter.mpr ⟨mem_univ _, iStar.2⟩
        rw [← add_sum_erase _ _ hjm]
        have h1 : (if h : jStar.1 < k then if ⟨jStar.1, h⟩ = iStar then H else t0 else 1) = H := by
          simp [jStar]
        have h2 : ∑ j ∈ (univ.filter (fun j : Fin n => j.1 < k)).erase jStar,
            (if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1) = (k - 1) * t0 := by
          have hcard : ((univ.filter (fun j : Fin n => j.1 < k)).erase jStar).card = k - 1 := by
            rw [Finset.card_erase_of_mem hjm]
            have heq : univ.filter (fun j : Fin n => j.1 < k) =
                (univ : Finset (Fin k)).image (fun i => ⟨i.1, by omega⟩) := by
              ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
            simp
          have hcon1 : ∑ j ∈ (univ.filter (fun j : Fin n => j.1 < k)).erase jStar,
              (if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1) =
              ∑ _j ∈ (univ.filter (fun j : Fin n => j.1 < k)).erase jStar, t0 :=
            sum_congr rfl fun j hj => by
              have hne := (Finset.mem_erase.mp hj).1; have hlt := (mem_filter.mp (Finset.mem_erase.mp hj).2).2
              have hne' : (⟨j.1, hlt⟩ : Fin k) ≠ iStar := fun he => hne (Fin.ext (by
                have := congrArg Fin.val he; dsimp only [jStar] at this ⊢; exact this))
              simp [hlt, hne']
          rw [hcon1, sum_const, hcard, smul_eq_mul]
        rw [h1, h2, add_comm]
      have hs2 : ∑ j ∈ univ.filter (fun j : Fin n => ¬ j.1 < k),
          (if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1) = k ^ 3 := by
        have hcard : (univ.filter (fun j : Fin n => ¬ j.1 < k)).card = k ^ 3 := by
          have heq : univ.filter (fun j : Fin n => ¬ j.1 < k) =
              (univ : Finset (Fin (k ^ 3))).image (fun u => ⟨k + u.1, by omega⟩) := by
            ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨j.1 - k, by omega⟩, Fin.ext (by dsimp; omega)⟩, fun ⟨u, hu⟩ => by rw [← hu]; dsimp; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega))]; simp
        have hcon2 : ∑ j ∈ univ.filter (fun j : Fin n => ¬ j.1 < k),
            (if h : j.1 < k then if ⟨j.1, h⟩ = iStar then H else t0 else 1) =
            ∑ _j ∈ univ.filter (fun j : Fin n => ¬ j.1 < k), 1 :=
          sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
        rw [hcon2, sum_const, hcard, smul_eq_mul, mul_one]
      rw [hs1, hs2]
    have htot := le_trans (sum_le_sum fun j _ => hcomp_le j) hsum_bd
    have ht0_le : t0 ≤ 2 * k ^ 2 := by
      dsimp only [t0]
      calc 2 * k * (k - 1) ≤ 2 * k * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
        _ = 2 * k ^ 2 := by ring
    have hmul_le : (k - 1) * t0 ≤ 2 * k ^ 3 := by
      have h1 : (k - 1) * t0 ≤ k * (2 * k ^ 2) := Nat.mul_le_mul (Nat.sub_le k 1) ht0_le
      nlinarith
    have hk2eq : 2 * k * k = 2 * k ^ 2 := by ring
    have hH_le : H ≤ 2 * k ^ 2 + k ^ 3 + 2 * k ^ 2 := by dsimp only [H]; omega
    omega
  -- Lower bound `A`'s flow time: at every tick `t = t0 + u` (`u < k^3`), `2 * |alive_A(t)| ≥ k`.
  let fjobs : Fin n → FracJob := fun j => ⟨(jobs j).release, (jobs j).proc⟩
  have hA_tick : ∀ u < k ^ 3, (k : ℚ) ≤ 2 * ((fracAlive fjobs (ncSched A jobs) (t0 + u)).card : ℚ) := fun u hu => by
    let t := t0 + u
    have hA_alive_rem : ∀ j ∈ fracAlive fjobs (ncSched A jobs) t,
        (fjobs j).proc - fracAge (ncSched A jobs) j t ≤ 2 := fun j hj => by
      by_cases hjk : j.1 < k
      · have hage_ge : e ⟨j.1, hjk⟩ ≤ fracAge (ncSched A jobs) j t := by
          have h1 : fracAge (ncSched A jobs) j t0 = e ⟨j.1, hjk⟩ := by
            rw [← runNonClairvoyant_age_eq, (hprefix t0 le_rfl).2 j]
          have h2 : fracAge (ncSched A jobs) j t0 ≤ fracAge (ncSched A jobs) j t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun τ _ _ => A.nonneg n (fun j => (jobs j).release) (runNonClairvoyant A jobs τ).1 τ j)
          linarith
        have hproc_eq : (fjobs j).proc = (pi ⟨j.1, hjk⟩ : ℚ) := by simp [fjobs, jobs, hjk]
        linarith [hpi_le ⟨j.1, hjk⟩]
      · have hproc_eq : (fjobs j).proc = 1 := by simp [fjobs, jobs, hjk]
        have hnn : 0 ≤ fracAge (ncSched A jobs) j t :=
          Finset.sum_nonneg fun τ _ => A.nonneg n (fun j => (jobs j).release) (runNonClairvoyant A jobs τ).1 τ j
        linarith
    -- Sum of `(p_j - age_j(t))` over all jobs with `release < t` is `≥ k`!
    let R_prev := univ.filter (fun j : Fin n => (jobs j).release < t)
    -- Total arrived work of `R_prev`: `k` initial jobs (`∑ pi > ∑ e + k`) + `u` stream jobs (`u`).
    have hR_prev_work : (∑ i : Fin k, e i) + (k : ℚ) + (u : ℚ) ≤ ∑ j ∈ R_prev, (fjobs j).proc := by
      have ht0_pos : 0 < t0 := by
        have hk1 : 1 ≤ k - 1 := by omega
        dsimp only [t0]; nlinarith
      have hsplit : R_prev = univ.filter (fun j : Fin n => j.1 < k) ∪
          univ.filter (fun j : Fin n => k ≤ j.1 ∧ j.1 < k + u) := by
        ext j; simp only [R_prev, mem_filter, mem_univ, true_and, mem_union]
        by_cases hjk : j.1 < k
        · have hrel0 : (jobs j).release = 0 := by dsimp only [jobs]; simp [hjk]
          rw [hrel0]; dsimp only [t]; omega
        · have hrel1 : (jobs j).release = t0 + (j.1 - k) := by dsimp only [jobs]; simp [hjk]
          rw [hrel1]; dsimp only [t]; omega
      have hdisj_r : Disjoint (univ.filter (fun j : Fin n => j.1 < k))
          (univ.filter (fun j : Fin n => k ≤ j.1 ∧ j.1 < k + u)) :=
        disjoint_left.mpr fun j h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
      rw [hsplit, sum_union hdisj_r]
      have hs1 : (∑ i : Fin k, e i) + (k : ℚ) ≤
          ∑ j ∈ univ.filter (fun j : Fin n => j.1 < k), (fjobs j).proc := by
        have heq : univ.filter (fun j : Fin n => j.1 < k) =
            (univ : Finset (Fin k)).image (fun i => ⟨i.1, by omega⟩) := by
          ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
        rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
        calc (∑ i : Fin k, e i) + (k : ℚ) = ∑ i : Fin k, (e i + 1) := by rw [sum_add_distrib]; simp
          _ ≤ ∑ i : Fin k, (pi i : ℚ) := sum_le_sum fun i _ => le_of_lt (hpi_gt i)
          _ = _ := sum_congr rfl fun i _ => by simp [fjobs, jobs, i.2]
      have hs2 : ∑ j ∈ univ.filter (fun j : Fin n => k ≤ j.1 ∧ j.1 < k + u), (fjobs j).proc = (u : ℚ) := by
        have heq : univ.filter (fun j : Fin n => k ≤ j.1 ∧ j.1 < k + u) =
            (univ : Finset (Fin u)).image (fun x => ⟨k + x.1, by omega⟩) := by
          ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.1 - k, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨x, hx⟩ => by rw [← hx]; dsimp; omega⟩
        rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))]
        have hcon : ∑ x : Fin u, (fjobs ⟨k + x.1, by omega⟩).proc = ∑ _x : Fin u, (1 : ℚ) :=
          sum_congr rfl fun x _ => by simp [fjobs, jobs, show ¬ k + x.1 < k by omega]
        rw [hcon, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    -- Total work done by `A` strictly before `t = t0 + u`: `≤ ∑_{i < k} e i + u`!
    have hA_work_le : ∑ j ∈ R_prev, fracAge (ncSched A jobs) j t ≤ (∑ i : Fin k, e i) + (u : ℚ) := by
      have ht0_tot : ∑ j : Fin n, fracAge (ncSched A jobs) j t0 = ∑ i : Fin k, e i := by
        have hsplit : (univ : Finset (Fin n)) = univ.filter (fun j : Fin n => j.1 < k) ∪
            univ.filter (fun j : Fin n => ¬ j.1 < k) := by
          ext j; simp only [mem_univ, mem_union, mem_filter, true_and]; tauto
        have hdisj_n : Disjoint (univ.filter (fun j : Fin n => j.1 < k))
            (univ.filter (fun j : Fin n => ¬ j.1 < k)) :=
          disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        rw [hsplit, sum_union hdisj_n]
        have hs1 : ∑ j ∈ univ.filter (fun j : Fin n => j.1 < k), fracAge (ncSched A jobs) j t0 =
            ∑ i : Fin k, e i := by
          have heq : univ.filter (fun j : Fin n => j.1 < k) =
              (univ : Finset (Fin k)).image (fun i => ⟨i.1, by omega⟩) := by
            ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
          rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          exact sum_congr rfl fun i _ => by rw [← runNonClairvoyant_age_eq, (hprefix t0 le_rfl).2]
        have hs2 : ∑ j ∈ univ.filter (fun j : Fin n => ¬ j.1 < k), fracAge (ncSched A jobs) j t0 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← runNonClairvoyant_age_eq, (hprefix t0 le_rfl).2 j]
            exact Finset.sum_eq_zero fun τ hτ => A.released n rel _ τ j (by
              dsimp only [rel]; simp only [(mem_filter.mp hj).2, ↓reduceIte]
              have := mem_range.mp hτ; omega)
        rw [hs1, hs2, add_zero]
      have hIco_le : ∑ τ ∈ Ico t0 t, ∑ j : Fin n, ncSched A jobs τ j ≤ (u : ℚ) := by
        calc ∑ τ ∈ Ico t0 t, ∑ j : Fin n, ncSched A jobs τ j
            ≤ ∑ _τ ∈ Ico t0 t, (1 : ℚ) := sum_le_sum fun τ _ =>
              A.cap n (fun j => (jobs j).release) (runNonClairvoyant A jobs τ).1 τ
          _ = (u : ℚ) := by rw [sum_const, Nat.card_Ico, show t - t0 = u by omega, nsmul_eq_mul, mul_one]
      have htot_le : ∑ j : Fin n, fracAge (ncSched A jobs) j t ≤ (∑ i : Fin k, e i) + (u : ℚ) := by
        calc ∑ j : Fin n, fracAge (ncSched A jobs) j t
            = (∑ j : Fin n, fracAge (ncSched A jobs) j t0) +
              ∑ j : Fin n, ∑ τ ∈ Ico t0 t, ncSched A jobs τ j := by
              rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by
                have := fracAge_sub_eq_sum_Ico (ncSched A jobs) j (show t0 ≤ t by omega); linarith
          _ = (∑ i : Fin k, e i) + ∑ τ ∈ Ico t0 t, ∑ j : Fin n, ncSched A jobs τ j := by
              rw [ht0_tot]; congr 1; exact sum_comm
          _ ≤ (∑ i : Fin k, e i) + (u : ℚ) := by linarith
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => Finset.sum_nonneg fun τ _ =>
          A.nonneg n (fun j => (jobs j).release) (runNonClairvoyant A jobs τ).1 τ j)) htot_le
    -- Combine: `k ≤ ∑_{j ∈ R_prev} (p_j - age_j(t)) ≤ ∑_{j ∈ alive(t)} (p_j - age_j(t)) ≤ 2 * |alive(t)|`!
    have hrem_pos : (k : ℚ) ≤ ∑ j ∈ fracAlive fjobs (ncSched A jobs) t,
        ((fjobs j).proc - fracAge (ncSched A jobs) j t) := by
      have hsub1 : (k : ℚ) ≤ ∑ j ∈ R_prev, ((fjobs j).proc - fracAge (ncSched A jobs) j t) := by
        rw [Finset.sum_sub_distrib]; linarith
      have hsub2 : ∑ j ∈ R_prev, ((fjobs j).proc - fracAge (ncSched A jobs) j t) ≤
          ∑ j ∈ R_prev.filter (fun j => fracAge (ncSched A jobs) j t < (fjobs j).proc),
            ((fjobs j).proc - fracAge (ncSched A jobs) j t) := by
        rw [← Finset.sum_filter_add_sum_filter_not R_prev (fun j => fracAge (ncSched A jobs) j t < (fjobs j).proc)]
        have hnonpos : ∑ j ∈ R_prev.filter (fun j => ¬ fracAge (ncSched A jobs) j t < (fjobs j).proc),
            ((fjobs j).proc - fracAge (ncSched A jobs) j t) ≤ 0 :=
          Finset.sum_nonpos fun j hj => by have := (mem_filter.mp hj).2; linarith
        linarith
      have hsub3 : R_prev.filter (fun j => fracAge (ncSched A jobs) j t < (fjobs j).proc) ⊆
          fracAlive fjobs (ncSched A jobs) t := fun j hj => by
        have hf := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp hf.1).2, hf.2⟩
      exact le_trans hsub1 (le_trans hsub2 (Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun j hj _ => by
        have := (mem_filter.mp hj).2.2; linarith))
    calc (k : ℚ) ≤ ∑ j ∈ fracAlive fjobs (ncSched A jobs) t, ((fjobs j).proc - fracAge (ncSched A jobs) j t) := hrem_pos
      _ ≤ ∑ _j ∈ fracAlive fjobs (ncSched A jobs) t, (2 : ℚ) := sum_le_sum hA_alive_rem
      _ = 2 * ((fracAlive fjobs (ncSched A jobs) t).card : ℚ) := by simp [mul_comm]
  have hA_flow : (k ^ 4 : ℚ) ≤ 2 * ∑ t ∈ range H, ((fracAlive fjobs (ncSched A jobs) t).card : ℚ) := by
    have hsub_Ico : Ico t0 (t0 + k ^ 3) ⊆ range H := fun t ht => by
      rw [mem_Ico] at ht; rw [mem_range]; dsimp only [H]; omega
    calc (k ^ 4 : ℚ) = ∑ _t ∈ Ico t0 (t0 + k ^ 3), (k : ℚ) := by
          rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ t ∈ Ico t0 (t0 + k ^ 3), (2 * ((fracAlive fjobs (ncSched A jobs) t).card : ℚ)) :=
          sum_le_sum fun t ht => by
            rw [mem_Ico] at ht
            simpa [show t0 + (t - t0) = t by omega] using hA_tick (t - t0) (by omega)
      _ = 2 * ∑ t ∈ Ico t0 (t0 + k ^ 3), ((fracAlive fjobs (ncSched A jobs) t).card : ℚ) := by rw [← mul_sum]
      _ ≤ 2 * ∑ t ∈ range H, ((fracAlive fjobs (ncSched A jobs) t).card : ℚ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ => by positivity)
            (by norm_num)
  refine ⟨jobs, S_opt, H, hpos, hv_opt, hA_flow, hopt_flow, ?_⟩
  have hopt_q : (totalFlowTime jobs S_opt H : ℚ) ≤ 4 * (k : ℚ) ^ 3 + 6 * (k : ℚ) ^ 2 := by exact_mod_cast hopt_flow
  have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hk3_le : 6 * (k : ℚ) ^ 3 ≤ 3 * (k : ℚ) ^ 4 := by
    have hk2_nn : (0 : ℚ) ≤ (k : ℚ) ^ 2 := sq_nonneg (k : ℚ)
    have hk3_nn : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
    nlinarith
  nlinarith

/-! ## Section 2: Kalyanasundaram–Pruhs '00 (`doi:10.1145/347476.347479`) —
    `(1 + ε)`-Speed `SETF` `(1 + 1/ε)`-Competitiveness via Pointwise Abel Summation -/

/-- Exact discrete Abel-summation identity for an increasing positive sequence `y : Fin L → ℚ`
and real/rational values `a : Fin L → ℚ`: writing `S_k := ∑ i ≤ k, a i` and telescoping weights
`w_k := 1 / y_k - (if k + 1 < L then 1 / y_{k + 1} else 0)`,
`∑ i, a i / y i = ∑ k, w_k * S_k`. -/
private theorem abel_summation_inv {L : ℕ} (y a : Fin L → ℚ) :
    (∑ i : Fin L, a i / y i) =
      ∑ k : Fin L,
        ((1 / y k - if h : k.1 + 1 < L then 1 / y ⟨k.1 + 1, h⟩ else 0) *
          ∑ i ∈ univ.filter (fun i : Fin L => i.1 ≤ k.1), a i) := by
  let w : Fin L → ℚ := fun k => 1 / y k - if h : k.1 + 1 < L then 1 / y ⟨k.1 + 1, h⟩ else 0
  have htele : ∀ i : Fin L, ∑ k ∈ univ.filter (fun k : Fin L => i.1 ≤ k.1), w k = 1 / y i := by
    intro i
    have haux : ∀ d : ℕ, ∀ m : ℕ, (hm : m + d < L) →
        ∑ k ∈ univ.filter (fun k : Fin L => m ≤ k.1 ∧ k.1 ≤ m + d), w k =
          1 / y ⟨m, by omega⟩ - if h : m + d + 1 < L then 1 / y ⟨m + d + 1, h⟩ else 0 := by
      intro d; induction d with
      | zero =>
        intro m hm
        have heq : univ.filter (fun k : Fin L => m ≤ k.1 ∧ k.1 ≤ m + 0) = {⟨m, hm⟩} := by
          ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [heq, Finset.sum_singleton]
      | succ d ih =>
        intro m hm
        let last : Fin L := ⟨m + (d + 1), hm⟩
        have heq : univ.filter (fun k : Fin L => m ≤ k.1 ∧ k.1 ≤ m + (d + 1)) =
            insert last (univ.filter (fun k : Fin L => m ≤ k.1 ∧ k.1 ≤ m + d)) := by
          ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, last]; omega
        rw [heq, sum_insert (by simp only [mem_filter, last]; omega), ih m (by omega)]
        dsimp only [w, last]
        have hlt_md : m + d + 1 < L := by omega
        rw [dite_eq_left hlt_md]
        have hidx : (⟨m + d + 1, hlt_md⟩ : Fin L) = ⟨m + (d + 1), hm⟩ := Fin.ext (show m + d + 1 = m + (d + 1) by omega)
        rw [hidx]; ring
    have hlt : i.1 + (L - 1 - i.1) < L := by omega
    have hflt : univ.filter (fun k : Fin L => i.1 ≤ k.1) =
        univ.filter (fun k : Fin L => i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (L - 1 - i.1)) := by
      ext k; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hflt, haux (L - 1 - i.1) i.1 hlt]
    rw [dite_eq_right (by omega), sub_zero]
  calc ∑ i : Fin L, a i / y i
      = ∑ i : Fin L, a i * (1 / y i) := sum_congr rfl fun i _ => by rw [div_eq_mul_one_div]
    _ = ∑ i : Fin L, a i * ∑ k ∈ univ.filter (fun k : Fin L => i.1 ≤ k.1), w k :=
        sum_congr rfl fun i _ => by rw [htele i]
    _ = ∑ i : Fin L, ∑ k : Fin L, if i.1 ≤ k.1 then w k * a i else 0 :=
        sum_congr rfl fun i _ => by
          rw [mul_sum, sum_filter]; exact sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = ∑ k : Fin L, ∑ i : Fin L, if i.1 ≤ k.1 then w k * a i else 0 := sum_comm
    _ = ∑ k : Fin L, w k * ∑ i ∈ univ.filter (fun i : Fin L => i.1 ≤ k.1), a i :=
        sum_congr rfl fun k _ => by rw [mul_sum, sum_filter]

/-- **Kalyanasundaram–Pruhs '00 Pointwise Alive-Count Bound (`kp00_setf_pointwise_alive_bound`):**
For ANY arbitrary-release-time instance `jobs`, ANY speed augmentation `ε > 0`, ANY speed-`(1 + ε)`
water-filling `SETF` schedule `u_S`, and ANY valid speed-`1` schedule `u_O`, at EVERY tick `t < H`:
`(|fracAlive jobs u_S t| : ℚ) ≤ (1 + 1 / ε) * (|fracAlive jobs u_O t| : ℚ)`. -/
theorem kp00_setf_pointwise_alive_bound {n : ℕ} {ε : ℚ} (hε : 0 < ε) (jobs : Fin n → FracJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {u_S u_O : FracSched n} {H : ℕ}
    (hS : IsWaterFillingSETF (1 + ε) jobs u_S H) (hO : ValidFracSched 1 jobs u_O H)
    {t : ℕ} (ht : t < H) :
    ((fracAlive jobs u_S t).card : ℚ) ≤ (1 + 1 / ε) * ((fracAlive jobs u_O t).card : ℚ) := by
  classical
  have hs_pos : 0 < 1 + ε := by linarith
  -- Partition `A_S := fracAlive jobs u_S t` into zero-age jobs `A_0` and positive-age jobs `A_pos`.
  let A_S := fracAlive jobs u_S t
  let A_O := fracAlive jobs u_O t
  let A_0 := A_S.filter (fun j => fracAge u_S j t = 0)
  let A_pos := A_S.filter (fun j => 0 < fracAge u_S j t)
  have hA_S_part : A_S.card = A_0.card + A_pos.card := by
    have hdisj : Disjoint A_0 A_pos := disjoint_left.mpr fun j h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; linarith
    have hunion : A_0 ∪ A_pos = A_S := by
      ext j; simp only [A_0, A_pos, mem_union, mem_filter]
      have hnn : 0 ≤ fracAge u_S j t := Finset.sum_nonneg fun τ _ => hS.nonneg τ j
      exact ⟨fun h => h.elim And.left And.left, fun hj => by
        rcases eq_or_lt_of_le hnn with h0 | hp
        · exact Or.inl ⟨hj, h0.symm⟩
        · exact Or.inr ⟨hj, hp⟩⟩
    rw [← hunion, card_union_of_disjoint hdisj]
  -- Every zero-age job in `A_S` was released at tick `t`, so it is also in `A_O`!
  have hA0_rel : ∀ j ∈ A_0, (jobs j).release = t := fun j hj => by
    have hmem := (mem_filter.mp hj).1; have hage0 := (mem_filter.mp hj).2
    have hr := (mem_filter.mp hmem).2.1; have hlt := (mem_filter.mp hmem).2.2
    by_contra hne; have hlt_t : (jobs j).release < t := lt_of_le_of_ne hr hne
    have hne_prev : (fracAlive jobs u_S (t - 1)).Nonempty :=
      ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by
        have := fracAge_mono hS.toValidFracSched j (show t - 1 ≤ t by omega); linarith⟩⟩
    have hsum_prev : ∑ q : Fin n, u_S (t - 1) q = 1 + ε := hS.work_conserving (t - 1) (by omega) hne_prev
    obtain ⟨q, _, hq_pos⟩ : ∃ q ∈ (univ : Finset (Fin n)), 0 < u_S (t - 1) q := by
      by_contra hall; push Not at hall
      have hle0 : ∑ q : Fin n, u_S (t - 1) q ≤ 0 := Finset.sum_nonpos fun q _ => hall q (mem_univ q)
      linarith
    have hwf := hS.water_fill (t - 1) (by omega) q j hq_pos (by omega)
      (by simpa [show t - 1 + 1 = t by omega] using hlt)
    rw [show t - 1 + 1 = t by omega] at hwf
    have hq_age_pos : 0 < fracAge u_S q t := by
      have : fracAge u_S q t = fracAge u_S q (t - 1) + u_S (t - 1) q := by
        simpa [show t - 1 + 1 = t by omega] using fracAge_succ u_S q (t - 1)
      have hnn : 0 ≤ fracAge u_S q (t - 1) := Finset.sum_nonneg fun τ _ => hS.nonneg τ q
      linarith
    linarith
  have hA0_sub_AO : A_0 ⊆ A_O := fun j hj => by
    have hr := hA0_rel j hj
    exact mem_filter.mpr ⟨mem_univ _, le_of_eq hr, by
      rw [fracAge_eq_zero_of_le_release hO j (le_of_eq hr.symm)]; exact hpos j⟩
  -- For any positive threshold `y > 0`, define the clean suffix start `t0 y ≤ t`:
  -- the smallest `a ≤ t` such that every tick `τ ∈ [a, t)` has full speed `1 + ε`
  -- and serves only jobs with age `≤ y` at `t`.
  let clean : ℚ → ℕ → Prop := fun y τ =>
    (∑ j : Fin n, u_S τ j = 1 + ε) ∧ ∀ j : Fin n, 0 < u_S τ j → fracAge u_S j t ≤ y
  let t0 : ℚ → ℕ := fun y =>
    let bad := (range t).filter (fun τ => ¬ clean y τ)
    if hne : bad.Nonempty then bad.max' hne + 1 else 0
  have ht0_le : ∀ y, t0 y ≤ t := fun y => by
    dsimp only [t0]; split_ifs with hne
    · have := mem_range.mp (mem_filter.mp (Finset.max'_mem _ hne)).1; omega
    · exact Nat.zero_le t
  have ht0_clean : ∀ y τ, t0 y ≤ τ → τ < t → clean y τ := fun y τ hge hlt => by
    by_contra hbad
    have hmem : τ ∈ (range t).filter (fun τ => ¬ clean y τ) := mem_filter.mpr ⟨mem_range.mpr hlt, hbad⟩
    have hne : ((range t).filter (fun τ => ¬ clean y τ)).Nonempty := ⟨τ, hmem⟩
    have hle := Finset.le_max' _ τ hmem
    dsimp only [t0] at hge; rw [dite_eq_left hne] at hge; omega
  have ht0_anti : ∀ {y₁ y₂}, y₁ ≤ y₂ → t0 y₂ ≤ t0 y₁ := fun {y₁ y₂} hy => by
    dsimp only [t0]
    have hsub : (range t).filter (fun τ => ¬ clean y₂ τ) ⊆ (range t).filter (fun τ => ¬ clean y₁ τ) :=
      fun τ hτ => mem_filter.mpr ⟨(mem_filter.mp hτ).1, fun hc =>
        (mem_filter.mp hτ).2 ⟨hc.1, fun j hj => le_trans (hc.2 j hj) hy⟩⟩
    split_ifs with h2 h1
    · have := Finset.le_max' _ _ (hsub (Finset.max'_mem _ h2)); omega
    · exact absurd (h2.mono hsub) h1
    · exact Nat.zero_le _
    · exact le_rfl
  -- Key water-filling exclusion: NO job released before `t0 y` with final age `≤ y` receives work in `[t0 y, t)`
  -- OR remains alive at `t`!
  have hno_old_alive_le : ∀ y, ∀ j : Fin n, (jobs j).release < t0 y → fracAge u_S j t ≤ y →
      j ∉ A_S ∧ ∀ τ, t0 y ≤ τ → τ < t → u_S τ j = 0 := fun y j hr hy => by
    have hne_bad : ((range t).filter (fun τ => ¬ clean y τ)).Nonempty := by
      by_contra hemp; dsimp only [t0] at hr; rw [dite_eq_right hemp] at hr; omega
    let τs := ((range t).filter (fun τ => ¬ clean y τ)).max' hne_bad
    have hτs_eq : t0 y = τs + 1 := by dsimp only [t0]; rw [dite_eq_left hne_bad]
    have hτs_lt : τs < t := mem_range.mp (mem_filter.mp (Finset.max'_mem _ hne_bad)).1
    have hτs_bad : ¬ clean y τs := (mem_filter.mp (Finset.max'_mem _ hne_bad)).2
    have hno_unf : ¬ fracAge u_S j (τs + 1) < (jobs j).proc := by
      intro hunf
      have halive_τs : j ∈ fracAlive jobs u_S τs := mem_filter.mpr ⟨mem_univ _, by omega,
        lt_of_le_of_lt (fracAge_mono hS.toValidFracSched j (Nat.le_succ τs)) hunf⟩
      have hfull : ∑ q : Fin n, u_S τs q = 1 + ε := hS.work_conserving τs (by omega) ⟨j, halive_τs⟩
      have hex_q : ∃ q : Fin n, 0 < u_S τs q ∧ y < fracAge u_S q t := by
        by_contra hall; push Not at hall; exact hτs_bad ⟨hfull, hall⟩
      rcases hex_q with ⟨q, hq_pos, hq_gt⟩
      have hq_stop : fracAge u_S q (τs + 1) = fracAge u_S q t := by
        have hdiff := fracAge_sub_eq_sum_Ico u_S q (show τs + 1 ≤ t by omega)
        have h0 : ∑ τ ∈ Ico (τs + 1) t, u_S τ q = 0 := Finset.sum_eq_zero fun τ hτ => by
          rw [mem_Ico] at hτ
          by_contra hne0
          have hpos_τ : 0 < u_S τ q := lt_of_le_of_ne (hS.nonneg τ q) (Ne.symm hne0)
          have hle_y := (ht0_clean y τ (by omega) hτ.2).2 q hpos_τ
          linarith
        linarith
      have hwf := hS.water_fill τs (by omega) q j hq_pos (by omega) hunf
      have hj_mono := fracAge_mono hS.toValidFracSched j (show τs + 1 ≤ t by omega)
      linarith
    have hdone : fracAge u_S j (τs + 1) = (jobs j).proc :=
      le_antisymm (fracAge_le_proc hS.toValidFracSched j (τs + 1)) (le_of_not_gt hno_unf)
    refine ⟨fun hjA => ?_, fun τ hge hlt => ?_⟩
    · have hlt := (mem_filter.mp hjA).2.2
      have hmono := fracAge_mono hS.toValidFracSched j (show τs + 1 ≤ t by omega)
      linarith
    · by_contra hne0
      have hpos_τ : 0 < u_S τ j := lt_of_le_of_ne (hS.nonneg τ j) (Ne.symm hne0)
      have hle_p := fracAge_le_proc hS.toValidFracSched j (τ + 1)
      have hmono := fracAge_mono hS.toValidFracSched j (show τs + 1 ≤ τ by omega)
      rw [fracAge_succ] at hle_p; linarith
  -- Sort the distinct positive ages `{fracAge u_S j t | j ∈ A_pos}` in strictly increasing order `y_0 < ... < y_{L-1}`.
  let ages : Finset ℚ := A_pos.image (fun j => fracAge u_S j t)
  let ageList : List ℚ := ages.sort (· ≤ ·)
  let L : ℕ := ageList.length
  let y : Fin L → ℚ := fun l => ageList[l.1]
  have hy_mem : ∀ l : Fin L, y l ∈ ages := fun l =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem l.2)
  have hy_pos : ∀ l : Fin L, 0 < y l := fun l => by
    rcases Finset.mem_image.mp (hy_mem l) with ⟨j, hj, hyj⟩
    rw [← hyj]; exact (mem_filter.mp hj).2
  have hy_strict : ∀ l₁ l₂ : Fin L, l₁.1 < l₂.1 → y l₁ < y l₂ := fun l₁ l₂ hlt => by
    have hpw := Finset.pairwise_sort ages (· ≤ ·)
    have hnd := Finset.sort_nodup ages (· ≤ ·)
    have hle := List.pairwise_iff_getElem.mp hpw l₁.1 l₂.1 l₁.2 l₂.2 hlt
    have hne : ageList[l₁.1] ≠ ageList[l₂.1] := fun heq => by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    exact lt_of_le_of_ne hle hne
  -- Define disjoint release slices `J l = {j : t0(y_l) ≤ r_j < t_hi(l)}` where `t_hi 0 = t`, `t_hi (l+1) = t0(y_l)`.
  let tHi : Fin L → ℕ := fun l => if h : l.1 = 0 then t else t0 (y ⟨l.1 - 1, by omega⟩)
  let J : Fin L → Finset (Fin n) := fun l =>
    univ.filter (fun j => t0 (y l) ≤ (jobs j).release ∧ (jobs j).release < tHi l)
  let C : Fin L → Finset (Fin n) := fun l => A_pos.filter (fun j => fracAge u_S j t = y l)
  -- Fact 0: `J l` are pairwise disjoint, every `j ∈ J l` has `r_j < t`, and `A_0` is disjoint from every `J l`.
  have hJ_disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin L)) : Set (Fin L)) J := fun l₁ _ l₂ _ hne => by
    simp only [Function.onFun]; rw [disjoint_left]; intro j h1 h2
    have f1 := (mem_filter.mp h1).2; have f2 := (mem_filter.mp h2).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hhi : tHi l₂ ≤ t0 (y l₁) := by
        dsimp only [tHi]; rw [dite_eq_right (by omega)]
        exact ht0_anti (if he : l₁.1 = l₂.1 - 1 then le_of_eq (congrArg y (Fin.ext he))
          else le_of_lt (hy_strict l₁ ⟨l₂.1 - 1, by have := l₂.2; omega⟩ (show l₁.1 < l₂.1 - 1 by omega)))
      omega
    · have hhi : tHi l₁ ≤ t0 (y l₂) := by
        dsimp only [tHi]; rw [dite_eq_right (by omega)]
        exact ht0_anti (if he : l₂.1 = l₁.1 - 1 then le_of_eq (congrArg y (Fin.ext he))
          else le_of_lt (hy_strict l₂ ⟨l₁.1 - 1, by have := l₁.2; omega⟩ (show l₂.1 < l₁.1 - 1 by omega)))
      omega
  have hJ_lt_t : ∀ l : Fin L, ∀ j ∈ J l, (jobs j).release < t := fun l j hj => by
    have hf := (mem_filter.mp hj).2.2; dsimp only [tHi] at hf; split_ifs at hf
    · exact hf
    · exact lt_of_lt_of_le hf (ht0_le _)
  -- Fact 1: `C l ⊆ J l`, hence `S l := ∑_{j ∈ J l} age_S(j, t) ≥ |C l| * y l`.
  let S : Fin L → ℚ := fun l => ∑ j ∈ J l, fracAge u_S j t
  let O : Fin L → ℚ := fun l => ∑ j ∈ J l, fracAge u_O j t
  have hC_sub_J : ∀ l : Fin L, C l ⊆ J l := fun l j hj => by
    have hjA := (mem_filter.mp hj).1; have hjy := (mem_filter.mp hj).2
    have hge : t0 (y l) ≤ (jobs j).release := by
      by_contra hlt; exact (hno_old_alive_le (y l) j (lt_of_not_ge hlt) (le_of_eq hjy)).1 (mem_filter.mp hjA).1
    have hlt_hi : (jobs j).release < tHi l := by
      dsimp only [tHi]; split_ifs with hl0
      · have hr := (mem_filter.mp (mem_filter.mp hjA).1).2.1
        by_contra hge_t
        have hreq : (jobs j).release = t := le_antisymm hr (le_of_not_gt hge_t)
        have ha0 := fracAge_eq_zero_of_le_release hS.toValidFracSched j (le_of_eq hreq.symm)
        linarith [(mem_filter.mp hjA).2]
      · by_contra hge_prev
        let lprev : Fin L := ⟨l.1 - 1, by have := l.2; omega⟩
        have hgt_prev : y lprev < fracAge u_S j t := by
          rw [hjy]; exact hy_strict lprev l (by dsimp only [lprev]; omega)
        have hzero : fracAge u_S j t = 0 := by
          have h1 := fracAge_eq_zero_of_le_release hS.toValidFracSched j (le_of_not_gt hge_prev)
          have h2 := fracAge_sub_eq_sum_Ico u_S j (ht0_le (y lprev))
          have h3 : ∑ τ ∈ Ico (t0 (y lprev)) t, u_S τ j = 0 := Finset.sum_eq_zero fun τ hτ => by
            rw [mem_Ico] at hτ; by_contra hne0
            have hle_p := (ht0_clean (y lprev) τ hτ.1 hτ.2).2 j
              (lt_of_le_of_ne (hS.nonneg τ j) (Ne.symm hne0))
            linarith
          linarith
        linarith [(mem_filter.mp hjA).2]
    exact mem_filter.mpr ⟨mem_univ _, hge, hlt_hi⟩
  have hS_ge_Cy : ∀ l : Fin L, ((C l).card : ℚ) * y l ≤ S l := fun l =>
    calc ((C l).card : ℚ) * y l = ∑ _j ∈ C l, y l := by simp
      _ = ∑ j ∈ C l, fracAge u_S j t := sum_congr rfl fun j hj => ((mem_filter.mp hj).2).symm
      _ ≤ S l := Finset.sum_le_sum_of_subset_of_nonneg (hC_sub_J l)
          (fun j _ _ => Finset.sum_nonneg fun τ _ => hS.nonneg τ j)
  -- Fact 2: Every `j ∈ J l` has `age_S(j, t) ≤ y l`, so `S l - O l ≤ |J l ∩ A_O| * y l`.
  have hJ_age_le : ∀ l : Fin L, ∀ j ∈ J l, fracAge u_S j t ≤ y l := fun l j hj => by
    by_contra hgt; push Not at hgt
    have hge := (mem_filter.mp hj).2.1
    have h0 := fracAge_eq_zero_of_le_release hS.toValidFracSched j hge
    have hdiff := fracAge_sub_eq_sum_Ico u_S j (ht0_le (y l))
    have hsum0 : ∑ τ ∈ Ico (t0 (y l)) t, u_S τ j = 0 := Finset.sum_eq_zero fun τ hτ => by
      rw [mem_Ico] at hτ; by_contra hne0
      have := (ht0_clean (y l) τ hτ.1 hτ.2).2 j (lt_of_le_of_ne (hS.nonneg τ j) (Ne.symm hne0))
      linarith
    linarith [hy_pos l]
  have hSO_le_AO : ∀ l : Fin L, S l - O l ≤ ((J l ∩ A_O).card : ℚ) * y l := fun l => by
    calc S l - O l = ∑ j ∈ J l, (fracAge u_S j t - fracAge u_O j t) := by
          dsimp only [S, O]; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ J l, (if j ∈ A_O then y l else 0) := sum_le_sum fun j hj => by
          split_ifs with hAO
          · have hnn : 0 ≤ fracAge u_O j t := Finset.sum_nonneg fun τ _ => hO.nonneg τ j
            linarith [hJ_age_le l j hj]
          · have hdone_O : (jobs j).proc ≤ fracAge u_O j t := by
              by_contra hlt; exact hAO (mem_filter.mpr ⟨mem_univ _, le_of_lt (hJ_lt_t l j hj), lt_of_not_ge hlt⟩)
            linarith [fracAge_le_proc hS.toValidFracSched j t]
      _ = ((J l ∩ A_O).card : ℚ) * y l := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          rw [show (J l).filter (· ∈ A_O) = J l ∩ A_O by ext j; simp [mem_filter, mem_inter]]
  -- Fact 3: Prefix excess `∑_{l ≤ k} S l = (1 + ε) * (t - t0(y k))` and `∑_{l ≤ k} O l ≤ t - t0(y k)`.
  have hprefix_SO : ∀ k : Fin L,
      (ε / (1 + ε)) * (∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), S l) ≤
        ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), (S l - O l) := fun k => by
    let P_k := (univ.filter (fun l : Fin L => l.1 ≤ k.1)).biUnion J
    have hP_eq : P_k = univ.filter (fun j : Fin n => t0 (y k) ≤ (jobs j).release ∧ (jobs j).release < t) := by
      ext j; simp only [P_k, mem_biUnion, mem_filter, mem_univ, true_and, J]; constructor
      · rintro ⟨l, hlk, hge, hlt⟩
        have hle_t0 : t0 (y k) ≤ t0 (y l) :=
          if he : l.1 = k.1 then le_of_eq (congrArg (fun x => t0 (y x)) (Fin.ext he.symm))
          else ht0_anti (le_of_lt (hy_strict l k (by omega)))
        exact ⟨le_trans hle_t0 hge, hJ_lt_t l j (mem_filter.mpr ⟨mem_univ _, hge, hlt⟩)⟩
      · rintro ⟨hge, hlt⟩
        have hex : ∃ l : Fin L, l.1 ≤ k.1 ∧ t0 (y l) ≤ (jobs j).release := ⟨k, le_rfl, hge⟩
        let m := Nat.find (show ∃ m, ∃ hm : m < L, m ≤ k.1 ∧ t0 (y ⟨m, hm⟩) ≤ (jobs j).release from
          ⟨k.1, k.2, le_rfl, hge⟩)
        have hm := Nat.find_spec (show ∃ m, ∃ hm : m < L, m ≤ k.1 ∧ t0 (y ⟨m, hm⟩) ≤ (jobs j).release from
          ⟨k.1, k.2, le_rfl, hge⟩)
        rcases hm with ⟨hmL, hmk, hmge⟩
        refine ⟨⟨m, hmL⟩, hmk, hmge, ?_⟩
        dsimp only [tHi]; split_ifs with hm0
        · exact hlt
        · by_contra hge_p
          exact Nat.find_min (show ∃ m, ∃ hm : m < L, m ≤ k.1 ∧ t0 (y ⟨m, hm⟩) ≤ (jobs j).release from
            ⟨k.1, k.2, le_rfl, hge⟩) (show m - 1 < m by omega)
            ⟨by omega, by omega, le_of_not_gt hge_p⟩
    have hsum_S : ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), S l =
        (1 + ε) * ((t - t0 (y k) : ℕ) : ℚ) := by
      rw [show ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), S l = ∑ j ∈ P_k, fracAge u_S j t from
        (Finset.sum_biUnion fun a _ b _ hab => hJ_disj (mem_univ a) (mem_univ b) hab).symm]
      calc ∑ j ∈ P_k, fracAge u_S j t
          = ∑ j ∈ P_k, ∑ τ ∈ Ico (t0 (y k)) t, u_S τ j := sum_congr rfl fun j hj => by
              rw [hP_eq, mem_filter] at hj
              have h0 := fracAge_eq_zero_of_le_release hS.toValidFracSched j hj.2.1
              have hd := fracAge_sub_eq_sum_Ico u_S j (ht0_le (y k)); linarith
        _ = ∑ τ ∈ Ico (t0 (y k)) t, ∑ j ∈ P_k, u_S τ j := sum_comm
        _ = ∑ τ ∈ Ico (t0 (y k)) t, ∑ j : Fin n, u_S τ j := sum_congr rfl fun τ hτ => by
              rw [mem_Ico] at hτ
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot => ?_
              by_contra hne0
              have hpos_j : 0 < u_S τ j := lt_of_le_of_ne (hS.nonneg τ j) (Ne.symm hne0)
              have hr_le : (jobs j).release ≤ τ := by
                by_contra hgt; exact hne0 (hS.released τ j (lt_of_not_ge hgt))
              have hy_le := (ht0_clean (y k) τ hτ.1 hτ.2).2 j hpos_j
              have hr_ge : t0 (y k) ≤ (jobs j).release := by
                by_contra hlt_r
                exact hne0 ((hno_old_alive_le (y k) j (lt_of_not_ge hlt_r) hy_le).2 τ hτ.1 hτ.2)
              exact hjnot (hP_eq ▸ mem_filter.mpr ⟨mem_univ _, hr_ge, lt_of_le_of_lt hr_le hτ.2⟩)
        _ = ∑ _τ ∈ Ico (t0 (y k)) t, (1 + ε) := sum_congr rfl fun τ hτ =>
              (ht0_clean (y k) τ (mem_Ico.mp hτ).1 (mem_Ico.mp hτ).2).1
        _ = (1 + ε) * ((t - t0 (y k) : ℕ) : ℚ) := by simp [Nat.card_Ico, mul_comm]
    have hsum_O : ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), O l ≤ ((t - t0 (y k) : ℕ) : ℚ) := by
      rw [show ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), O l = ∑ j ∈ P_k, fracAge u_O j t from
        (Finset.sum_biUnion fun a _ b _ hab => hJ_disj (mem_univ a) (mem_univ b) hab).symm]
      calc ∑ j ∈ P_k, fracAge u_O j t
          = ∑ j ∈ P_k, ∑ τ ∈ Ico (t0 (y k)) t, u_O τ j := sum_congr rfl fun j hj => by
              rw [hP_eq, mem_filter] at hj
              have h0 := fracAge_eq_zero_of_le_release hO j hj.2.1
              have hd := fracAge_sub_eq_sum_Ico u_O j (ht0_le (y k)); linarith
        _ = ∑ τ ∈ Ico (t0 (y k)) t, ∑ j ∈ P_k, u_O τ j := sum_comm
        _ ≤ ∑ τ ∈ Ico (t0 (y k)) t, ∑ j : Fin n, u_O τ j := sum_le_sum fun τ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hO.nonneg τ j)
        _ ≤ ∑ _τ ∈ Ico (t0 (y k)) t, (1 : ℚ) := sum_le_sum fun τ _ => hO.cap τ
        _ = ((t - t0 (y k) : ℕ) : ℚ) := by simp [Nat.card_Ico]
    rw [Finset.sum_sub_distrib, hsum_S]
    have hε_eq : ε / (1 + ε) * ((1 + ε) * ((t - t0 (y k) : ℕ) : ℚ)) = ε * ((t - t0 (y k) : ℕ) : ℚ) := by
      field_simp
    rw [hε_eq]; linarith
  -- Abel summation!
  have hAbel : (ε / (1 + ε)) * (A_pos.card : ℚ) ≤ ((A_O \ A_0).card : ℚ) := by
    have hApos_part : (A_pos.card : ℚ) = ∑ l : Fin L, ((C l).card : ℚ) := by
      have hdisjC : Set.PairwiseDisjoint (↑(univ : Finset (Fin L)) : Set (Fin L)) C := fun a _ b _ hab => by
        simp only [Function.onFun]; rw [disjoint_left]; intro j h1 h2
        have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h <;> linarith [hy_strict _ _ h]
      have hbiC : (univ : Finset (Fin L)).biUnion C = A_pos := by
        ext j; simp only [mem_biUnion, mem_univ, true_and, C, mem_filter]; constructor
        · rintro ⟨_, hj, _⟩; exact hj
        · intro hj
          have hm : fracAge u_S j t ∈ ageList :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hm
          exact ⟨⟨idx, hidx⟩, hj, heq.symm⟩
      have hnat : A_pos.card = ∑ l : Fin L, (C l).card := by
        rw [← hbiC, Finset.card_biUnion hdisjC]
      exact_mod_cast hnat
    have hAO_disj_sum : ∑ l : Fin L, ((J l ∩ A_O).card : ℚ) ≤ ((A_O \ A_0).card : ℚ) := by
      have hdisjJA : Set.PairwiseDisjoint (↑(univ : Finset (Fin L)) : Set (Fin L)) (fun l => J l ∩ A_O) :=
        fun a _ b _ hab => Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (hJ_disj (mem_univ a) (mem_univ b) hab))
      have hsub : (univ : Finset (Fin L)).biUnion (fun l => J l ∩ A_O) ⊆ A_O \ A_0 := fun j hj => by
        rcases mem_biUnion.mp hj with ⟨l, _, hjl⟩
        refine mem_sdiff.mpr ⟨(mem_inter.mp hjl).2, fun hj0 => ?_⟩
        have h1 := hA0_rel j hj0; have h2 := hJ_lt_t l j (mem_inter.mp hjl).1; omega
      have hnat : ∑ l : Fin L, (J l ∩ A_O).card ≤ (A_O \ A_0).card := by
        rw [← Finset.card_biUnion hdisjJA]; exact card_le_card hsub
      exact_mod_cast hnat
    have hw_nn : ∀ k : Fin L, 0 ≤ (1 / y k - if h : k.1 + 1 < L then 1 / y ⟨k.1 + 1, h⟩ else 0) := fun k => by
      split_ifs with hk1
      · have hlt := hy_strict k ⟨k.1 + 1, hk1⟩ (Nat.lt_succ_self k.1)
        have := one_div_le_one_div_of_le (hy_pos k) (le_of_lt hlt); linarith
      · rw [sub_zero]; exact div_nonneg (by norm_num) (le_of_lt (hy_pos k))
    calc (ε / (1 + ε)) * (A_pos.card : ℚ)
        = (ε / (1 + ε)) * ∑ l : Fin L, ((C l).card : ℚ) := by rw [hApos_part]
      _ ≤ (ε / (1 + ε)) * ∑ l : Fin L, S l / y l :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => (le_div_iff₀ (hy_pos l)).mpr (hS_ge_Cy l))
            (by positivity)
      _ = ∑ k : Fin L, (1 / y k - if h : k.1 + 1 < L then 1 / y ⟨k.1 + 1, h⟩ else 0) *
            ((ε / (1 + ε)) * ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), S l) := by
          rw [abel_summation_inv y S, mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin L, (1 / y k - if h : k.1 + 1 < L then 1 / y ⟨k.1 + 1, h⟩ else 0) *
            ∑ l ∈ univ.filter (fun l : Fin L => l.1 ≤ k.1), (S l - O l) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hprefix_SO k) (hw_nn k)
      _ = ∑ l : Fin L, (S l - O l) / y l := (abel_summation_inv y (fun l => S l - O l)).symm
      _ ≤ ∑ l : Fin L, ((J l ∩ A_O).card : ℚ) :=
          sum_le_sum fun l _ => (div_le_iff₀ (hy_pos l)).mpr (hSO_le_AO l)
      _ ≤ ((A_O \ A_0).card : ℚ) := hAO_disj_sum
  -- Combine `A_0 ⊆ A_O` and `A_pos`!
  have hAO_split : (A_O.card : ℚ) = (A_0.card : ℚ) + ((A_O \ A_0).card : ℚ) := by
    have hnat : A_O.card = A_0.card + (A_O \ A_0).card := by
      have := card_sdiff_add_card_inter A_O A_0
      rw [Finset.inter_eq_right.mpr hA0_sub_AO] at this; omega
    exact_mod_cast hnat
  have hAS_q : (A_S.card : ℚ) = (A_0.card : ℚ) + (A_pos.card : ℚ) := by exact_mod_cast hA_S_part
  have hcoef : (1 + 1 / ε) * (ε / (1 + ε)) = 1 := by field_simp; ring
  have hpos_le : (A_pos.card : ℚ) ≤ (1 + 1 / ε) * ((A_O \ A_0).card : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hAbel (show (0 : ℚ) ≤ 1 + 1 / ε by positivity)
    rw [← mul_assoc, hcoef, one_mul] at hmul; exact hmul
  have h1_le : (1 : ℚ) ≤ 1 + 1 / ε := by have : (0 : ℚ) < 1 / ε := div_pos one_pos hε; linarith
  have hA0_le : (A_0.card : ℚ) ≤ (1 + 1 / ε) * (A_0.card : ℚ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) h1_le
  dsimp only [A_S, A_O] at hAS_q hAO_split hpos_le hA0_le ⊢
  nlinarith

/-- **Kalyanasundaram–Pruhs '00 `(1 + ε)`-Speed `SETF` Theorem (`kp00_setf_resource_augmentation`):**
For ANY arbitrary-release-time positive-size job instance `jobs` and ANY speed augmentation `ε > 0`,
every speed-`(1 + ε)` water-filling `SETF` schedule `u_S` is `(1 + 1 / ε)`-competitive for total
flow time against EVERY valid speed-`1` offline schedule `u_O`. -/
theorem kp00_setf_resource_augmentation {n : ℕ} {ε : ℚ} (hε : 0 < ε) (jobs : Fin n → FracJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {u_S u_O : FracSched n} {H : ℕ}
    (hS : IsWaterFillingSETF (1 + ε) jobs u_S H) (hO : ValidFracSched 1 jobs u_O H) :
    fracTotalFlow jobs u_S H ≤ (1 + 1 / ε) * fracTotalFlow jobs u_O H := by
  unfold fracTotalFlow
  calc ∑ t ∈ range H, ((fracAlive jobs u_S t).card : ℚ)
      ≤ ∑ t ∈ range H, (1 + 1 / ε) * ((fracAlive jobs u_O t).card : ℚ) :=
        sum_le_sum fun t ht => kp00_setf_pointwise_alive_bound hε jobs hpos hS hO (mem_range.mp ht)
    _ = (1 + 1 / ε) * ∑ t ∈ range H, ((fracAlive jobs u_O t).card : ℚ) := (mul_sum _ _ _).symm

/-- Exact validity, `IsWaterFillingSETF (3/2)`, and sub-tick flow time `4 * k^3` (original-unit
flow `(4/3) * k^2`) of `mpt94Setf32 k` on `mpt94Jobs k` for every `k ≥ 3`. -/
theorem mpt94Setf32_spec {k : ℕ} (hk : 3 ≤ k) :
    IsWaterFillingSETF (3 / 2) (mpt94Jobs k) (mpt94Setf32 k) (mpt94Horizon k) ∧
    fracTotalFlow (mpt94Jobs k) (mpt94Setf32 k) (mpt94Horizon k) = (4 * (k : ℚ) ^ 3) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hk_pos : (0 : ℚ) < k := by positivity
  have h2k2_le : 2 * k ^ 2 ≤ 3 * k * (k - 1) := by
    have hk1 : (k - 1) + 1 = k := by omega
    nlinarith
  have hH_ge : 3 * k * (k - 1) + 3 * k ^ 3 ≤ mpt94Horizon k := by
    have hk1 : (k - 1) + 1 = k := by omega
    unfold mpt94Horizon; nlinarith
  have hage_init : ∀ (j : Fin (mpt94NumJobs k)) (t : ℕ), j.1 < k →
      fracAge (mpt94Setf32 k) j t = ((min t (2 * k ^ 2) : ℕ) : ℚ) * ((3 : ℚ) / (2 * k)) := fun j t hjk => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, mpt94Setf32 k τ j =
        ∑ τ ∈ range t, if 0 ≤ τ ∧ τ < 2 * k ^ 2 then (3 : ℚ) / (2 * k) else 0 :=
      sum_congr rfl fun τ _ => by unfold mpt94Setf32; simp [hjk]
    rw [hcon, sum_range_ite_Ico]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = min t (2 * k ^ 2))
  have hage_stream : ∀ (j : Fin (mpt94NumJobs k)) (t : ℕ), ¬ j.1 < k →
      fracAge (mpt94Setf32 k) j t =
        ((if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
          else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
            t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2 : ℕ) : ℚ) * ((3 : ℚ) / 2) := fun j t hjk => by
    unfold fracAge
    have hcon : ∑ τ ∈ range t, mpt94Setf32 k τ j =
        ∑ τ ∈ range t, if 3 * k * (k - 1) + 3 * (j.1 - k) ≤ τ ∧
          τ < 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then (3 : ℚ) / 2 else 0 :=
      sum_congr rfl fun τ _ => by unfold mpt94Setf32; simp [hjk]
    rw [hcon, sum_range_ite_Ico]; congr 1; exact_mod_cast (by split_ifs <;> omega : _ = _)
  have hcard_init : (univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k)).card = k := by
    have heq : univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k) =
        (univ : Finset (Fin k)).image (fun i => ⟨i.1, by unfold mpt94NumJobs; omega⟩) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
    simp
  have hsum_tick : ∀ t, ∑ j : Fin (mpt94NumJobs k), mpt94Setf32 k t j =
      if t < 2 * k ^ 2 then 3 / 2
      else if 3 * k * (k - 1) ≤ t ∧ t < 3 * k * (k - 1) + 3 * k ^ 3 ∧ (t - 3 * k * (k - 1)) % 3 < 2 then 3 / 2
      else 0 := fun t => by
    have hpart : (univ : Finset (Fin (mpt94NumJobs k))) =
        univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k) ∪
        univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k) := by
      ext j; simp only [mem_univ, mem_union, mem_filter, true_and]; tauto
    have hdisj_part : Disjoint (univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k))
        (univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k)) :=
      disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hpart, sum_union hdisj_part]
    by_cases h1 : t < 2 * k ^ 2
    · have hs1 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf32 k t j = 3 / 2 := by
        have hcon : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf32 k t j =
            ∑ _j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), ((3 : ℚ) / (2 * k)) :=
          sum_congr rfl fun j hj => by unfold mpt94Setf32; simp [(mem_filter.mp hj).2, h1]
        rw [hcon, sum_const, hcard_init, nsmul_eq_mul]; field_simp
      have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf32 k t j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          unfold mpt94Setf32; simp only [(mem_filter.mp hj).2, ↓reduceIte]; split_ifs <;> first | rfl | omega
      rw [hs1, hs2, add_zero, ite_eq_left h1]
    · have hs1 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => j.1 < k), mpt94Setf32 k t j = 0 :=
        Finset.sum_eq_zero fun j hj => by unfold mpt94Setf32; simp [(mem_filter.mp hj).2, h1]
      by_cases h2 : 3 * k * (k - 1) ≤ t ∧ t < 3 * k * (k - 1) + 3 * k ^ 3 ∧ (t - 3 * k * (k - 1)) % 3 < 2
      · let u := (t - 3 * k * (k - 1)) / 3
        have hu : u < k ^ 3 := Nat.div_lt_of_lt_mul (by omega)
        let j0 : Fin (mpt94NumJobs k) := ⟨k + u, by unfold mpt94NumJobs; omega⟩
        have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf32 k t j = 3 / 2 := by
          have hsingle : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf32 k t j =
              mpt94Setf32 k t j0 := by
            refine Finset.sum_eq_single j0 (fun j hj hne => ?_) (fun hnot => ?_)
            · unfold mpt94Setf32; simp only [(mem_filter.mp hj).2, ↓reduceIte]
              split_ifs with hw
              · exfalso; apply hne; ext; dsimp only [j0, u]
                have hj_ge : k ≤ j.1 := by have := (mem_filter.mp hj).2; omega
                have hdiv := Nat.div_add_mod (t - 3 * k * (k - 1)) 3
                have hmod := Nat.mod_lt (t - 3 * k * (k - 1)) (by omega : 0 < 3)
                omega
              · rfl
            · exact absurd (mem_filter.mpr ⟨mem_univ _, by dsimp only [j0]; omega⟩) hnot
          rw [hsingle]; unfold mpt94Setf32; simp only [show ¬ j0.1 < k by dsimp only [j0]; omega, ↓reduceIte]
          have hj0 : j0.1 - k = u := by dsimp only [j0]; omega
          have hdiv := Nat.div_add_mod (t - 3 * k * (k - 1)) 3
          have hmod := Nat.mod_lt (t - 3 * k * (k - 1)) (by omega : 0 < 3)
          rw [hj0, ite_eq_left (by dsimp only [u]; omega)]
        rw [hs1, hs2, zero_add, ite_eq_right h1, ite_eq_left h2]
      · have hs2 : ∑ j ∈ univ.filter (fun j : Fin (mpt94NumJobs k) => ¬ j.1 < k), mpt94Setf32 k t j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hlt := j.2; unfold mpt94NumJobs at hlt
            have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
            have hle_j : 3 * (j.1 - k) + 3 ≤ 3 * k ^ 3 := by
              have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
            unfold mpt94Setf32; simp only [(mem_filter.mp hj).2, ↓reduceIte]
            split_ifs with hw
            · exfalso; apply h2
              have hmod : (t - 3 * k * (k - 1)) % 3 < 2 := by
                have hd : t - 3 * k * (k - 1) = 3 * (j.1 - k) + (t - (3 * k * (k - 1) + 3 * (j.1 - k))) := by omega
                omega
              exact ⟨by omega, by omega, hmod⟩
            · rfl
        rw [hs1, hs2, add_zero, ite_eq_right h1, ite_eq_right h2]
  have hvalid : ValidFracSched (3 / 2) (mpt94Jobs k) (mpt94Setf32 k) (mpt94Horizon k) := by
    refine ⟨fun t j => ?_, fun t => ?_, fun t j hlt => ?_, fun t ht j => ?_, fun j => ?_⟩
    · unfold mpt94Setf32; split_ifs <;> positivity
    · rw [hsum_tick t]; split_ifs <;> norm_num
    · unfold mpt94Jobs at hlt; unfold mpt94Setf32
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte] at hlt; omega
      · simp only [hjk, ↓reduceIte] at hlt ⊢; split_ifs <;> first | rfl | omega
    · have hlt := j.2; unfold mpt94NumJobs at hlt; unfold mpt94Setf32
      have hH_le : 3 * k * (k - 1) + 3 * k ^ 3 ≤ mpt94Horizon k := by omega
      have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte]; split_ifs with ha
        · omega
        · rfl
      · simp only [hjk, ↓reduceIte]
        have hle_j : 3 * (j.1 - k) + 2 ≤ 3 * k ^ 3 := by
          have := Nat.mul_le_mul_left 3 (show j.1 - k + 1 ≤ k ^ 3 by omega); omega
        split_ifs with ha
        · linarith [ht, hH_le, hle_j, ha.2]
        · rfl
    · by_cases hjk : j.1 < k
      · rw [hage_init j (mpt94Horizon k) hjk, min_eq_right (by omega)]; unfold mpt94Jobs; simp only [hjk, ↓reduceIte]
        push_cast; field_simp
      · rw [hage_stream j (mpt94Horizon k) hjk]; unfold mpt94Jobs; simp only [hjk, ↓reduceIte]
        have hlt := j.2; unfold mpt94NumJobs at hlt
        have hval : (if mpt94Horizon k ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
            else if mpt94Horizon k ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
              mpt94Horizon k - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2) = 2 := by split_ifs <;> omega
        rw [hval]; norm_num
  have hwf : IsWaterFillingSETF (3 / 2) (mpt94Jobs k) (mpt94Setf32 k) (mpt94Horizon k) := by
    refine ⟨hvalid, fun t ht ⟨j, hj⟩ => ?_, fun t ht q j hq hr hj_lt => ?_⟩
    · rw [hsum_tick t]; have hr := (mem_filter.mp hj).2.1; have ha := (mem_filter.mp hj).2.2
      by_cases hjk : j.1 < k
      · rw [hage_init j t hjk] at ha; unfold mpt94Jobs at ha; simp only [hjk, ↓reduceIte] at ha
        have hlt2 : t < 2 * k ^ 2 := by
          by_contra hge; rw [min_eq_right (le_of_not_gt hge)] at ha
          have heq : ((2 * k ^ 2 : ℕ) : ℚ) * (3 / (2 * (k : ℚ))) = 3 * k := by push_cast; field_simp
          linarith
        rw [ite_eq_left hlt2]
      · unfold mpt94Jobs at hr ha; simp only [hjk, ↓reduceIte] at hr ha
        rw [hage_stream j t hjk] at ha; have hlt := j.2; unfold mpt94NumJobs at hlt
        have hwin : t < 3 * k * (k - 1) + 3 * (j.1 - k) + 2 := by
          by_contra hge
          have hval : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
              else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
                t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2) = 2 := by split_ifs <;> omega
          rw [hval] at ha; norm_num at ha
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩]
    · by_cases hqk : q.1 < k
      · have hlt2 : t < 2 * k ^ 2 := by
          unfold mpt94Setf32 at hq; simp only [hqk, ↓reduceIte] at hq
          split_ifs at hq with h
          · exact h
          · linarith
        by_cases hjk : j.1 < k
        · rw [hage_init q (t + 1) hqk, hage_init j (t + 1) hjk]
        · unfold mpt94Jobs at hr; simp only [hjk, ↓reduceIte] at hr; omega
      · unfold mpt94Setf32 at hq; simp only [hqk, ↓reduceIte] at hq
        have hwin : 3 * k * (k - 1) + 3 * (q.1 - k) ≤ t ∧ t < 3 * k * (k - 1) + 3 * (q.1 - k) + 2 := by
          split_ifs at hq with hw
          · exact hw
          · linarith
        by_cases hjk : j.1 < k
        · exfalso; rw [hage_init j (t + 1) hjk, min_eq_right (by omega)] at hj_lt
          unfold mpt94Jobs at hj_lt; simp only [hjk, ↓reduceIte] at hj_lt
          have heq : ((2 * k ^ 2 : ℕ) : ℚ) * (3 / (2 * (k : ℚ))) = 3 * k := by push_cast; field_simp
          linarith
        · unfold mpt94Jobs at hr hj_lt; simp only [hjk, ↓reduceIte] at hr hj_lt
          rw [hage_stream j (t + 1) hjk] at hj_lt
          have hsame : j.1 = q.1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hval : (if t + 1 ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
                  else if t + 1 ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
                    t + 1 - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2) = 2 := by split_ifs <;> omega
              rw [hval] at hj_lt; norm_num at hj_lt
            · omega
          rw [Fin.ext hsame]
  refine ⟨hwf, ?_⟩
  -- Swap sum over ticks and jobs: `k` initial jobs alive for `2k^2` ticks, `k^3` stream jobs alive for `2` ticks.
  have hswap : fracTotalFlow (mpt94Jobs k) (mpt94Setf32 k) (mpt94Horizon k) =
      ∑ j : Fin (mpt94NumJobs k), (((range (mpt94Horizon k)).filter
        (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Setf32 k) t)).card : ℚ) := by
    unfold fracTotalFlow
    calc ∑ t ∈ range (mpt94Horizon k), ((fracAlive (mpt94Jobs k) (mpt94Setf32 k) t).card : ℚ)
        = ∑ t ∈ range (mpt94Horizon k), ∑ j : Fin (mpt94NumJobs k),
            if j ∈ fracAlive (mpt94Jobs k) (mpt94Setf32 k) t then (1 : ℚ) else 0 :=
          sum_congr rfl fun t _ => by rw [Finset.sum_boole, Finset.filter_univ_mem]
      _ = ∑ j : Fin (mpt94NumJobs k), ∑ t ∈ range (mpt94Horizon k),
            if j ∈ fracAlive (mpt94Jobs k) (mpt94Setf32 k) t then (1 : ℚ) else 0 := sum_comm
      _ = _ := sum_congr rfl fun j _ => by rw [Finset.sum_boole]
  have hjob_flow : ∀ j : Fin (mpt94NumJobs k),
      ((range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Setf32 k) t)).card =
      if j.1 < k then 2 * k ^ 2 else 2 := fun j => by
    by_cases hjk : j.1 < k
    · have hflt : (range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Setf32 k) t) =
          range (2 * k ^ 2) := by
        ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_univ, true_and]
        unfold mpt94Jobs; simp only [hjk, ↓reduceIte, hage_init j t hjk, Nat.zero_le, true_and]
        constructor
        · intro ⟨_, ha⟩; by_contra hge; rw [min_eq_right (le_of_not_gt hge)] at ha
          have heq : ((2 * k ^ 2 : ℕ) : ℚ) * (3 / (2 * (k : ℚ))) = 3 * k := by push_cast; field_simp
          linarith
        · intro ht; refine ⟨by omega, ?_⟩
          rw [min_eq_left (le_of_lt ht)]
          have htq : (t : ℚ) < 2 * (k : ℚ) ^ 2 := by exact_mod_cast ht
          have h1 : (t : ℚ) * (3 / (2 * (k : ℚ))) < (2 * (k : ℚ) ^ 2) * (3 / (2 * (k : ℚ))) :=
            mul_lt_mul_of_pos_right htq (by positivity)
          have h2 : (2 * (k : ℚ) ^ 2) * (3 / (2 * (k : ℚ))) = 3 * k := by field_simp
          linarith
      rw [hflt, card_range, ite_eq_left hjk]
    · have hlt := j.2; unfold mpt94NumJobs at hlt
      have hflt : (range (mpt94Horizon k)).filter (fun t => j ∈ fracAlive (mpt94Jobs k) (mpt94Setf32 k) t) =
          Ico (3 * k * (k - 1) + 3 * (j.1 - k)) (3 * k * (k - 1) + 3 * (j.1 - k) + 2) := by
        ext t; unfold fracAlive; simp only [mem_filter, mem_range, mem_Ico, mem_univ, true_and]
        unfold mpt94Jobs; simp only [hjk, ↓reduceIte, hage_stream j t hjk]
        constructor
        · intro ⟨_, hr, ha⟩; refine ⟨hr, ?_⟩; by_contra hge
          have hval : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
              else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
                t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2) = 2 := by split_ifs <;> omega
          rw [hval] at ha; norm_num at ha
        · intro ⟨hlo, hhi⟩; refine ⟨by omega, hlo, ?_⟩
          have hsub : (if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
              else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
                t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2) < 2 := by split_ifs <;> omega
          have hq : ((if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) then 0
              else if t ≤ 3 * k * (k - 1) + 3 * (j.1 - k) + 2 then
                t - (3 * k * (k - 1) + 3 * (j.1 - k)) else 2 : ℕ) : ℚ) < 2 := by exact_mod_cast hsub
          linarith
      rw [hflt, Nat.card_Ico, Nat.add_sub_cancel_left, ite_eq_right hjk]
  rw [hswap, sum_congr rfl fun j _ => by rw [hjob_flow j]]
  have hsum_nat : (∑ j : Fin (mpt94NumJobs k), if j.1 < k then 2 * k ^ 2 else 2) = 4 * k ^ 3 := by
    have hfin : (∑ j : Fin (mpt94NumJobs k), if j.1 < k then 2 * k ^ 2 else 2) =
        ∑ i ∈ range (k + k ^ 3), if i < k then 2 * k ^ 2 else 2 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < k then 2 * k ^ 2 else 2) (k + k ^ 3)
    rw [hfin, sum_range_add]
    have hs1 : ∑ i ∈ range k, (if i < k then 2 * k ^ 2 else 2) = 2 * k ^ 3 := by
      rw [sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi), sum_const, card_range, smul_eq_mul]; ring
    have hs2 : ∑ i ∈ range (k ^ 3), (if k + i < k then 2 * k ^ 2 else 2) = 2 * k ^ 3 := by
      rw [sum_congr rfl fun i _ => ite_eq_right (by omega), sum_const, card_range, smul_eq_mul]; ring
    rw [hs1, hs2]; ring
  exact_mod_cast hsum_nat

/-- **Kalyanasundaram–Pruhs '00 Exact `3/2`-Speed Collapse of `MPT '94` `k = 12` Witness
(`kp00_mpt94_k12_collapse`):**
With speed `3/2` (`ε = 1/2`), water-filling `SETF` collapses the `k = 12` `MPT '94` witness from
`2016/366 = 336/61 ≈ 5.51×` down to exact original-unit flow `192` versus `OPT_1` flow `366`,
giving exact ratio `192/366 = 32/61 ≈ 0.525 < 1` (far below the general `1 + 1/ε = 3` guarantee). -/
theorem kp00_mpt94_k12_collapse :
    let F_setf32 := fracTotalFlow (mpt94Jobs 12) (mpt94Setf32 12) (mpt94Horizon 12) / (3 * 12)
    let F_opt := fracTotalFlow (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) / (3 * 12)
    IsWaterFillingSETF (3 / 2) (mpt94Jobs 12) (mpt94Setf32 12) (mpt94Horizon 12) ∧
    F_setf32 = 192 ∧ F_opt = 366 ∧ F_setf32 / F_opt = 32 / 61 ∧
    (524 : ℚ) / 1000 < F_setf32 / F_opt ∧ F_setf32 / F_opt < 525 / 1000 ∧
    F_setf32 ≤ (1 + 1 / (1 / 2 : ℚ)) * F_opt := by
  have ⟨hs_wf, hs_f⟩ := mpt94Setf32_spec (k := 12) (by decide)
  have ⟨_, ho_f⟩ := mpt94Opt1_spec (k := 12) (by decide)
  refine ⟨hs_wf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [hs_f, ho_f]; norm_num)

/-! ## Section 3: Phillips–Stein–Torng–Wein '02 (`doi:10.1007/s00453-001-0068-9`) —
    `(2 - 1/m)`-Speed `SRPT` `1`-Competitiveness via Set-Theoretic `(P₁ ∧ P₂)` Majorization -/

/-- Atomic-tick `(2 - 1/m)`-speed `SRPT` schedule on `m ≥ 1` machines: scaling work by `2m - 1`,
each job starts with `(2m - 1) * (jobs j).proc` units of work, `SRPT` runs `min(m, |alive|)`
smallest-remaining-time jobs per tick (subtracting `2m - 1` from each, zero mid-tick waste), while
speed-`1` `OPT` performs `0 ≤ u_O t j ≤ m` per job and `∑ j, u_O t j ≤ m^2` per tick (exact speed
ratio `(2m - 1) / m = 2 - 1/m`). -/
structure PstwOptSched {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (u_O : FracSched n) (H : ℕ) : Prop where
  -- Nonnegative service per job per tick.
  nonneg : ∀ t j, 0 ≤ u_O t j
  -- Speed-`1` per-machine cap (`m` scaled units per tick per job).
  job_cap : ∀ t j, u_O t j ≤ (m : ℚ)
  -- Speed-`1` total `m`-machine cap (`m^2` scaled units per tick total).
  tot_cap : ∀ t, ∑ j : Fin n, u_O t j ≤ (m : ℚ) ^ 2
  -- No job runs before release.
  released : ∀ t j, t < (jobs j).release → u_O t j = 0
  -- No job runs at or after horizon `H`.
  horizon : ∀ t, H ≤ t → ∀ j, u_O t j = 0
  -- Every job completes its scaled work `(2m - 1) * p_j` by horizon `H`.
  complete : ∀ j, fracAge u_O j H = ((2 * m - 1 : ℕ) : ℚ) * ((jobs j).proc : ℚ)

/-- Scaled remaining work of job `j` at tick `t` under atomic-tick `SRPT` schedule `S : PMSched n`
(each tick in `S t` subtracts `2m - 1` scaled units, i.e., `1` original unit of `jobs`). -/
def pstwRemS {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (S : PMSched n) (t : ℕ) (j : Fin n) : ℚ :=
  if (jobs j).release ≤ t then ((2 * m - 1 : ℕ) : ℚ) * (remTime jobs S j t : ℚ) else 0

/-- Scaled remaining work of job `j` at tick `t` under speed-`1` schedule `u_O`. -/
def pstwRemO {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (u_O : FracSched n) (t : ℕ) (j : Fin n) : ℚ :=
  if (jobs j).release ≤ t then ((2 * m - 1 : ℕ) : ℚ) * ((jobs j).proc : ℚ) - fracAge u_O j t else 0

/-- Set of released unfinished jobs at tick `t` under `PstwOptSched` `u_O`. -/
noncomputable def pstwAliveO {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (u_O : FracSched n) (t : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => (jobs j).release ≤ t ∧ 0 < pstwRemO m jobs u_O t j)

/-- A subset `W ⊆ univ` is a smallest-`k` subset of `f : Fin n → ℚ` iff every element in `W` has
value `≤` every element outside `W`. -/
private def IsSmallestSubset {n : ℕ} (f : Fin n → ℚ) (W : Finset (Fin n)) : Prop :=
  ∀ x ∈ W, ∀ y ∉ W, f x ≤ f y

/-- Existence of a smallest-`k` subset for any `f : Fin n → ℚ` and `k ≤ n`. -/
private theorem exists_isSmallestSubset {n : ℕ} (f : Fin n → ℚ) {k : ℕ} (hk : k ≤ n) :
    ∃ W : Finset (Fin n), W.card = k ∧ IsSmallestSubset f W := by
  induction k with
  | zero => exact ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    obtain ⟨W, hWc, hWs⟩ := ih (by omega)
    have hne : (univ \ W).Nonempty := by
      have hcard : (univ \ W).card = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_fin, hWc]
      exact card_pos.mp (by omega)
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image (univ \ W) f hne
    have hx_not : x ∉ W := (mem_sdiff.mp hx_mem).2
    refine ⟨insert x W, by rw [card_insert_of_notMem hx_not, hWc], fun a ha b hb => ?_⟩
    have hb_sdiff : b ∈ univ \ W := mem_sdiff.mpr ⟨mem_univ b, fun h => hb (mem_insert.mpr (Or.inr h))⟩
    rcases mem_insert.mp ha with rfl | haW
    · exact hx_min b hb_sdiff
    · exact hWs a haW b (mem_sdiff.mp hb_sdiff).2

/-- A smallest-`k` subset minimizes both `∑ f` and `sup' f` simultaneously over all subsets of size `k`. -/
private theorem isSmallestSubset_min_sum_and_sup {n : ℕ} {f : Fin n → ℚ} {W W' : Finset (Fin n)}
    (hW : IsSmallestSubset f W) (hcard : W.card = W'.card) :
    (∑ j ∈ W, f j ≤ ∑ j ∈ W', f j) ∧
    (∀ (h1 : W.Nonempty) (h2 : W'.Nonempty), W.sup' h1 f ≤ W'.sup' h2 f) := by
  constructor
  · have hEq : (W \ W').card = (W' \ W).card := by
      have h1 := card_sdiff_add_card_inter W W'
      have h2 := card_sdiff_add_card_inter W' W
      rw [Finset.inter_comm] at h2; omega
    by_cases hne : (W \ W').Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (W \ W') f hne
      have hne' : (W' \ W).Nonempty := card_pos.mp (by rw [← hEq]; exact card_pos.mpr hne)
      have hle_all : ∀ b ∈ W' \ W, f a ≤ f b := fun b hb =>
        hW a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).2
      have h1 : ∑ j ∈ W \ W', f j ≤ ((W \ W').card : ℚ) * f a := by
        calc ∑ j ∈ W \ W', f j ≤ ∑ _j ∈ W \ W', f a := sum_le_sum hmax
          _ = ((W \ W').card : ℚ) * f a := by simp
      have h2 : ((W' \ W).card : ℚ) * f a ≤ ∑ j ∈ W' \ W, f j := by
        calc ((W' \ W).card : ℚ) * f a = ∑ _j ∈ W' \ W, f a := by simp
          _ ≤ ∑ j ∈ W' \ W, f j := sum_le_sum hle_all
      have hsW := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := W) (s₂ := W')) (f := f)
      have hsW' := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := W) (s₂ := W')) (f := f)
      have hW_eq : W \ (W ∩ W') = W \ W' := by ext x; simp only [mem_sdiff, mem_inter]; tauto
      have hW'_eq : W' \ (W ∩ W') = W' \ W := by ext x; simp only [mem_sdiff, mem_inter]; tauto
      rw [hW_eq] at hsW; rw [hW'_eq] at hsW'
      rw [hEq] at h1; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : W ⊆ W' := Finset.sdiff_eq_empty_iff_subset.mp hne
      rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)]
  · intro h1 h2; refine Finset.sup'_le h1 f fun x hx => ?_
    by_cases hx' : x ∈ W'
    · exact Finset.le_sup' f hx'
    · have hne' : (W' \ W).Nonempty := by
        have hEq : (W \ W').card = (W' \ W).card := by
          have c1 := card_sdiff_add_card_inter W W'
          have c2 := card_sdiff_add_card_inter W' W
          rw [Finset.inter_comm] at c2; omega
        exact card_pos.mp (by rw [← hEq]; exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩)
      rcases hne' with ⟨y, hy⟩
      exact le_trans (hW x hx y (mem_sdiff.mp hy).2) (Finset.le_sup' f (mem_sdiff.mp hy).1)

/-- Key Bernoulli algebraic inequality for `PSTW '02`: for all `m ≥ 2`, `1 ≤ d < m`, and `δ ≥ 0`,
`min (m^2 : ℚ) (((m : ℚ) / (m - 1)) ^ d * δ + d * m) ≤ δ + d * (2 * m - 1)`. -/
private theorem pstw02_bernoulli_step_bound {m d : ℕ} (hm : 2 ≤ m) (hd1 : 1 ≤ d) (hdm : d < m)
    {δ : ℚ} (hδ : 0 ≤ δ) :
    min ((m : ℚ) ^ 2) (((m : ℚ) / ((m : ℚ) - 1)) ^ d * δ + (d : ℚ) * (m : ℚ)) ≤
      δ + (d : ℚ) * (2 * (m : ℚ) - 1) := by
  have hm_pos : (0 : ℚ) < m := by positivity
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hmd_pos : (0 : ℚ) < (m : ℚ) - d := by
    have hdmq : (d : ℚ) < m := by exact_mod_cast hdm
    linarith
  by_cases hbig : (m : ℚ) ^ 2 ≤ δ + (d : ℚ) * (2 * (m : ℚ) - 1)
  · exact le_trans (min_le_left _ _) hbig
  · push Not at hbig
    refine le_trans (min_le_right _ _) ?_
    -- Bernoulli: `((m - 1) / m)^d ≥ 1 - d / m = (m - d) / m`, so `(m / (m - 1))^d ≤ m / (m - d)`.
    have hbern : ∀ t : ℕ, 1 - (t : ℚ) / (m : ℚ) ≤ (((m : ℚ) - 1) / (m : ℚ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ]
        have hstep : (1 - (t : ℚ) / (m : ℚ)) * (((m : ℚ) - 1) / (m : ℚ)) ≤
            (((m : ℚ) - 1) / (m : ℚ)) ^ t * (((m : ℚ) - 1) / (m : ℚ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        have hdiff : (1 - ((t + 1 : ℕ) : ℚ) / (m : ℚ)) ≤
            (1 - (t : ℚ) / (m : ℚ)) * (((m : ℚ) - 1) / (m : ℚ)) := by
          push_cast; field_simp; nlinarith
        linarith
    have hpow_le : ((m : ℚ) / ((m : ℚ) - 1)) ^ d ≤ (m : ℚ) / ((m : ℚ) - d) := by
      have h1 : ((m : ℚ) - d) / (m : ℚ) ≤ (((m : ℚ) - 1) / (m : ℚ)) ^ d := by
        have := hbern d; field_simp at this ⊢; linarith
      have hinv : ((m : ℚ) / ((m : ℚ) - 1)) ^ d * (((m : ℚ) - 1) / (m : ℚ)) ^ d = 1 := by
        have hne_m : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        have hne_m1 : (m : ℚ) - 1 ≠ 0 := ne_of_gt hm1_pos
        rw [← mul_pow, div_mul_div_comm, mul_comm ((m : ℚ) - 1) (m : ℚ),
          div_self (mul_ne_zero hne_m hne_m1), one_pow]
      rw [le_div_iff₀ hmd_pos]
      have hpos_pow : (0 : ℚ) < (((m : ℚ) - 1) / (m : ℚ)) ^ d := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ ((m : ℚ) / ((m : ℚ) - 1)) ^ d by positivity)
      rw [hinv] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hm_pos)
      field_simp at h3 ⊢; linarith
    have hcoef_le : (((m : ℚ) / ((m : ℚ) - 1)) ^ d - 1) * δ ≤
        ((d : ℚ) / ((m : ℚ) - d)) * ((m : ℚ) ^ 2 - (d : ℚ) * (2 * (m : ℚ) - 1)) := by
      have hsub1 : ((m : ℚ) / ((m : ℚ) - 1)) ^ d - 1 ≤ (d : ℚ) / ((m : ℚ) - d) := by
        have : (m : ℚ) / ((m : ℚ) - d) - 1 = (d : ℚ) / ((m : ℚ) - d) := by field_simp; ring
        linarith
      have hδ_le : δ ≤ (m : ℚ) ^ 2 - (d : ℚ) * (2 * (m : ℚ) - 1) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right hsub1 hδ)
        (mul_le_mul_of_nonneg_left hδ_le (by positivity))
    have halg : ((d : ℚ) / ((m : ℚ) - d)) * ((m : ℚ) ^ 2 - (d : ℚ) * (2 * (m : ℚ) - 1)) ≤
        (d : ℚ) * ((m : ℚ) - 1) := by
      have hd_q : (1 : ℚ) ≤ d := by exact_mod_cast hd1
      have hid : (d : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - d) -
          (d : ℚ) * ((m : ℚ) ^ 2 - (d : ℚ) * (2 * (m : ℚ) - 1)) =
          (d : ℚ) * (m : ℚ) * ((d : ℚ) - 1) := by ring
      have hdm_nn : (0 : ℚ) ≤ (d : ℚ) * (m : ℚ) * ((d : ℚ) - 1) := by
        have h1 : (0 : ℚ) ≤ (d : ℚ) - 1 := by linarith
        positivity
      have hq : (d : ℚ) * ((m : ℚ) ^ 2 - (d : ℚ) * (2 * (m : ℚ) - 1)) ≤
          (d : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - d) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hmd_pos]; exact hq
    linarith

/-- **Phillips–Stein–Torng–Wein '02 Simultaneous `(P₁ ∧ P₂)` Set-Theoretic Majorization Invariant
(`pstw02_prefix_and_phi_invariant`):**
For every `m ≥ 1`, positive-size instance `jobs`, atomic-tick `(2 - 1/m)`-speed `SRPT` schedule `S`,
and speed-`1` offline schedule `u_O`, at every tick `t ≤ H` and every subset `A ⊆ Fin n`:
1. `(P₁)` `∃ W, |W| = |A| ∧ ∑_{j ∈ W} r_S(t, j) ≤ ∑_{j ∈ A} r_O(t, j)`;
2. `(P₂)` if `A.Nonempty`, `∃ W, |W| = |A| ∧ ∑_{j ∈ W} r_S(t, j) + (m - 1) * max_{W} r_S ≤
   ∑_{j ∈ A} r_O(t, j) + (m - 1) * max_{A} r_O`. -/
theorem pstw02_prefix_and_phi_invariant {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    {S : PMSched n} {u_O : FracSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S H) (hO : PstwOptSched m jobs u_O H) :
    ∀ t ≤ H,
      (∀ A : Finset (Fin n), ∃ W : Finset (Fin n), W.card = A.card ∧
        ∑ j ∈ W, pstwRemS m jobs S t j ≤ ∑ j ∈ A, pstwRemO m jobs u_O t j) ∧
      (∀ (A : Finset (Fin n)) (hA : A.Nonempty), ∃ (W : Finset (Fin n)) (hW : W.Nonempty),
        W.card = A.card ∧
        (∑ j ∈ W, pstwRemS m jobs S t j) + ((m : ℚ) - 1) * W.sup' hW (pstwRemS m jobs S t) ≤
        (∑ j ∈ A, pstwRemO m jobs u_O t j) + ((m : ℚ) - 1) * A.sup' hA (pstwRemO m jobs u_O t)) := by
  intro t ht
  have h2m1_pos : (0 : ℚ) < ((2 * m - 1 : ℕ) : ℚ) := by
    have : 1 ≤ 2 * m - 1 := by omega
    exact_mod_cast this
  have hO_rem_nn : ∀ τ j, 0 ≤ pstwRemO m jobs u_O τ j := fun τ j => by
    unfold pstwRemO; split_ifs
    · have hle : fracAge u_O j τ ≤ ((2 * m - 1 : ℕ) : ℚ) * ((jobs j).proc : ℚ) := by
        rw [← hO.complete j]; by_cases hτ : τ ≤ H
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hτ) (fun s _ _ => hO.nonneg s j)
        · have heq : fracAge u_O j τ = fracAge u_O j H := by
            unfold fracAge; rw [← Finset.sum_subset (Finset.range_mono (le_of_not_ge hτ))]
            intro s _ hnot; exact hO.horizon s (le_of_not_gt (by simpa [mem_range] using hnot)) j
          exact le_of_eq heq
      linarith
    · exact le_rfl
  induction t with
  | zero =>
    have heq0 : ∀ j : Fin n, pstwRemS m jobs S 0 j = pstwRemO m jobs u_O 0 j := fun j => by
      simp [pstwRemS, pstwRemO, remTime, workDone, fracAge]
    refine ⟨fun A => ⟨A, rfl, le_of_eq (sum_congr rfl fun j _ => heq0 j)⟩,
      fun A hA => ⟨A, hA, rfl, le_of_eq (by
        congr 1
        · exact sum_congr rfl fun j _ => heq0 j
        · congr 1; exact Finset.sup'_congr hA rfl fun j _ => heq0 j)⟩⟩
  | succ t ih =>
    obtain ⟨ihP1, ihP2⟩ := ih (by omega)
    -- Step 1: Advance time `t → t + 1` on the pre-arrival masked vectors `vS, vO` (before unmasking `release = t + 1`).
    let vS : Fin n → ℚ := fun j =>
      if (jobs j).release ≤ t then ((2 * m - 1 : ℕ) : ℚ) * (remTime jobs S j (t + 1) : ℚ) else 0
    let vO : Fin n → ℚ := fun j =>
      if (jobs j).release ≤ t then ((2 * m - 1 : ℕ) : ℚ) * ((jobs j).proc : ℚ) - fracAge u_O j (t + 1) else 0
    have hvO_nn : ∀ j, 0 ≤ vO j := fun j => by
      dsimp only [vO]; split_ifs with hr
      · have := hO_rem_nn (t + 1) j; unfold pstwRemO at this
        simp only [show (jobs j).release ≤ t + 1 by omega, ↓reduceIte] at this; exact this
      · exact le_rfl
    have hvS_nn : ∀ j, 0 ≤ vS j := fun j => by dsimp only [vS]; split_ifs <;> positivity
    have hvS_step : ∀ j : Fin n, vS j = pstwRemS m jobs S t j -
        if j ∈ S t then ((2 * m - 1 : ℕ) : ℚ) else 0 := fun j => by
      dsimp only [vS, pstwRemS]
      by_cases h1 : (jobs j).release ≤ t <;> by_cases h2 : j ∈ S t
      · simp only [h1, h2, ↓reduceIte]
        have hpos_j := ((mem_unfinishedAt_iff _ _ _ _).mp (mem_unfinishedAt_of_mem_sched hsrpt.toValid h2)).2
        rw [remTime_succ]; simp only [h2, ↓reduceIte]; push_cast [show 1 ≤ remTime jobs S j t by omega]; ring
      · simp only [h1, h2, ↓reduceIte]; rw [remTime_succ]; simp only [h2, ↓reduceIte, Nat.sub_zero, sub_zero]
      · exact absurd (hsrpt.released t j h2) h1
      · simp only [h1, h2, ↓reduceIte, sub_zero]
    have hvO_step : ∀ j : Fin n, pstwRemO m jobs u_O t j - vO j =
        if (jobs j).release ≤ t then u_O t j else 0 := fun j => by
      dsimp only [vO, pstwRemO]; split_ifs
      · rw [fracAge_succ]; ring
      · ring
    -- Tie-broken key: `pstwRemS - (1/2 if j ∈ S t else 0)` preserves `pstwRemS` order (spacing `≥ 1`)
    -- while strictly preferring jobs executed by `SRPT` at tick `t`.
    let keyS : Fin n → ℚ := fun j => pstwRemS m jobs S t j - if j ∈ S t then 1 / 2 else 0
    have hkey_imp_rem : ∀ {W : Finset (Fin n)}, IsSmallestSubset keyS W →
        IsSmallestSubset (pstwRemS m jobs S t) W := fun {W} hW x hx y hy => by
      have hk_le := hW x hx y hy; dsimp only [keyS] at hk_le
      by_contra hgt; push Not at hgt
      have hdiff_ge1 : 1 ≤ pstwRemS m jobs S t x - pstwRemS m jobs S t y := by
        unfold pstwRemS at hgt ⊢; split_ifs at hgt ⊢
        · have hlt_nat : remTime jobs S y t < remTime jobs S x t := by
            by_contra hle; have hq : (remTime jobs S x t : ℚ) ≤ remTime jobs S y t := by exact_mod_cast le_of_not_gt hle
            have := mul_le_mul_of_nonneg_left hq (le_of_lt h2m1_pos); linarith
          have h1 : (1 : ℚ) ≤ ((2 * m - 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ 2 * m - 1 by omega)
          have h2 : (1 : ℚ) ≤ (remTime jobs S x t : ℚ) - (remTime jobs S y t : ℚ) := by
            have : remTime jobs S y t + 1 ≤ remTime jobs S x t := hlt_nat
            have : (remTime jobs S y t : ℚ) + 1 ≤ remTime jobs S x t := by exact_mod_cast this
            linarith
          nlinarith
        · have hpos_x : 0 < remTime jobs S x t := by
            by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero] at hgt; linarith
          have h1 : (1 : ℚ) ≤ ((2 * m - 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ 2 * m - 1 by omega)
          have h2 : (1 : ℚ) ≤ (remTime jobs S x t : ℚ) := by exact_mod_cast hpos_x
          nlinarith
        · linarith [mul_nonneg (le_of_lt h2m1_pos) (Nat.cast_nonneg (α := ℚ) (remTime jobs S y t))]
        · linarith
      split_ifs at hk_le <;> linarith
    have hkey_cap : ∀ {W : Finset (Fin n)}, IsSmallestSubset keyS W →
        (S t ∩ W).card = min m (W.filter (fun j => 0 < pstwRemS m jobs S t j)).card := fun {W} hW => by
      let posW := W.filter (fun j => 0 < pstwRemS m jobs S t j)
      have hsub_pos : S t ∩ W ⊆ posW := fun j hj => by
        have hu := (mem_unfinishedAt_iff _ _ _ _).mp (mem_unfinishedAt_of_mem_sched hsrpt.toValid (mem_inter.mp hj).1)
        exact mem_filter.mpr ⟨(mem_inter.mp hj).2, by
          unfold pstwRemS; simp only [hu.1, ↓reduceIte]
          have : (0 : ℚ) < (remTime jobs S j t : ℚ) := by exact_mod_cast hu.2
          positivity⟩
      refine le_antisymm (le_min (le_trans (card_le_card Finset.inter_subset_left) (hsrpt.card_le t))
        (card_le_card hsub_pos)) ?_
      by_cases hfull : (S t ∩ W).card = m
      · exact le_trans (min_le_left _ _) (le_of_eq hfull.symm)
      · by_cases hall : posW ⊆ S t ∩ W
        · exact le_trans (min_le_right _ _) (card_le_card hall)
        · exfalso; obtain ⟨j, hj_pos, hj_not⟩ := Finset.not_subset.mp hall
          have hjW : j ∈ W := (mem_filter.mp hj_pos).1
          have hj_notS : j ∉ S t := fun h => hj_not (mem_inter.mpr ⟨h, hjW⟩)
          have hj_unf : j ∈ unfinishedAt jobs S t := by
            have hp := (mem_filter.mp hj_pos).2; unfold pstwRemS at hp; split_ifs at hp with hr
            · have hrem : 0 < remTime jobs S j t := by
                by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero] at hp; linarith
              exact (mem_unfinishedAt_iff _ _ _ _).mpr ⟨hr, hrem⟩
            · linarith
          have hSt_eq_m : (S t).card = m := by
            rw [hsrpt.work_conserving t (by omega)]; by_contra hne_m
            have hsub_u : S t ⊆ unfinishedAt jobs S t := fun x hx => mem_unfinishedAt_of_mem_sched hsrpt.toValid hx
            have heq_u := Finset.eq_of_subset_of_card_le hsub_u (by rw [hsrpt.work_conserving t (by omega)]; omega)
            exact hj_notS (heq_u ▸ hj_unf)
          obtain ⟨q, hqS, hq_notW⟩ : ∃ q ∈ S t, q ∉ W := by
            by_contra hno; push Not at hno
            have hcard_le := card_le_card (show S t ⊆ S t ∩ W from fun q hq => mem_inter.mpr ⟨hq, hno q hq⟩)
            have hle_m : (S t ∩ W).card ≤ m :=
              le_trans (card_le_card (Finset.inter_subset_left (s₁ := S t) (s₂ := W))) (hsrpt.card_le t)
            omega
          have hprio := hsrpt.priority t (by omega) q hqS j hj_unf hj_notS
          have hq_rel := hsrpt.released t q hqS
          have hj_rel := ((mem_unfinishedAt_iff _ _ _ _).mp hj_unf).1
          have hrem_le : pstwRemS m jobs S t q ≤ pstwRemS m jobs S t j := by
            unfold pstwRemS; simp only [hq_rel, hj_rel, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hprio) (le_of_lt h2m1_pos)
          have hk_le := hW j hjW q hq_notW
          dsimp only [keyS] at hk_le; simp only [hj_notS, hqS, ↓reduceIte] at hk_le; linarith
    -- Helper: `∑_{j ∈ W} vS j = (∑_{j ∈ W} pstwRemS t j) - (S t ∩ W).card * (2m - 1)`.
    have hsum_vS : ∀ W : Finset (Fin n),
        ∑ j ∈ W, vS j = (∑ j ∈ W, pstwRemS m jobs S t j) - ((S t ∩ W).card : ℚ) * ((2 * m - 1 : ℕ) : ℚ) := fun W => by
      have h1 : ∑ j ∈ W, vS j = (∑ j ∈ W, pstwRemS m jobs S t j) -
          ∑ j ∈ W, if j ∈ S t then ((2 * m - 1 : ℕ) : ℚ) else 0 := by
        rw [← Finset.sum_sub_distrib]; exact sum_congr rfl fun j _ => hvS_step j
      rw [h1, ← sum_filter, sum_const, nsmul_eq_mul,
        show W.filter (· ∈ S t) = S t ∩ W by ext j; simp [and_comm]]
    -- Helper: `OPT` drops `∑_{j ∈ A} pstwRemO` by at most `m^2`, and drops `max_{j ∈ A} pstwRemO` by at most `m`.
    have hO_sum_drop : ∀ A : Finset (Fin n),
        ∑ j ∈ A, pstwRemO m jobs u_O t j ≤ (∑ j ∈ A, vO j) + (m : ℚ) ^ 2 := fun A => by
      have hsub : ∑ j ∈ A, pstwRemO m jobs u_O t j - ∑ j ∈ A, vO j ≤ (m : ℚ) ^ 2 :=
        calc _ = ∑ j ∈ A, (pstwRemO m jobs u_O t j - vO j) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ j ∈ A, (if (jobs j).release ≤ t then u_O t j else 0) := sum_congr rfl fun j _ => hvO_step j
          _ ≤ ∑ j ∈ A, u_O t j := sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hO.nonneg t j
          _ ≤ ∑ j : Fin n, u_O t j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun j _ _ => hO.nonneg t j)
          _ ≤ (m : ℚ) ^ 2 := hO.tot_cap t
      linarith
    have hO_sup_drop : ∀ (A : Finset (Fin n)) (hA : A.Nonempty),
        A.sup' hA (pstwRemO m jobs u_O t) ≤ A.sup' hA vO + (m : ℚ) := fun A hA =>
      Finset.sup'_le hA _ fun j hj => by
        have h1 := hvO_step j; have h2 := hO.job_cap t j
        have h3 : pstwRemO m jobs u_O t j - vO j ≤ (m : ℚ) := by
          rw [h1]; split_ifs
          · exact h2
          · positivity
        linarith [Finset.le_sup' vO hj]
    -- Prove `(P₂)` on `(vS, vO)`!
    have hP2_v : ∀ (A : Finset (Fin n)) (hA : A.Nonempty), ∃ (W : Finset (Fin n)) (hW : W.Nonempty),
        W.card = A.card ∧
        (∑ j ∈ W, vS j) + ((m : ℚ) - 1) * W.sup' hW vS ≤
        (∑ j ∈ A, vO j) + ((m : ℚ) - 1) * A.sup' hA vO := fun A hA => by
      obtain ⟨W, hWc, hWkey⟩ := exists_isSmallestSubset keyS (le_trans (Finset.card_le_univ A) (by simp))
      have hWs := hkey_imp_rem hWkey
      have hWne : W.Nonempty := card_pos.mp (by rw [hWc]; exact card_pos.mpr hA)
      refine ⟨W, hWne, hWc, ?_⟩
      let posW := W.filter (fun j => 0 < pstwRemS m jobs S t j)
      have hcap := hkey_cap hWkey
      by_cases hd0 : posW.card = 0
      · have hzero : ∀ j ∈ W, vS j = 0 := fun j hj => by
          have hp0 : pstwRemS m jobs S t j = 0 := by
            have hnn : 0 ≤ pstwRemS m jobs S t j := by unfold pstwRemS; split_ifs <;> positivity
            by_contra hne
            have hmem : j ∈ posW := mem_filter.mpr ⟨hj, lt_of_le_of_ne hnn (Ne.symm hne)⟩
            have hpos_c : 0 < posW.card := card_pos.mpr ⟨j, hmem⟩
            omega
          have hnotS : j ∉ S t := fun hjs => by
            have hu := (mem_unfinishedAt_iff _ _ _ _).mp (mem_unfinishedAt_of_mem_sched hsrpt.toValid hjs)
            unfold pstwRemS at hp0; simp only [hu.1, ↓reduceIte] at hp0
            have : (0 : ℚ) < (remTime jobs S j t : ℚ) := by exact_mod_cast hu.2
            nlinarith
          rw [hvS_step j, ite_eq_right hnotS, hp0, sub_zero]
        have hsum0 : ∑ j ∈ W, vS j = 0 := Finset.sum_eq_zero hzero
        have hsup0 : W.sup' hWne vS = 0 := le_antisymm (Finset.sup'_le hWne vS fun j hj => le_of_eq (hzero j hj))
          (le_trans (le_of_eq (hzero _ hWne.choose_spec).symm) (Finset.le_sup' vS hWne.choose_spec))
        rw [hsum0, hsup0, mul_zero, add_zero]
        have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
          have hm1' : (1 : ℚ) ≤ m := by exact_mod_cast hm
          linarith
        have h1 : 0 ≤ ∑ j ∈ A, vO j := Finset.sum_nonneg fun j _ => hvO_nn j
        have h2 : 0 ≤ A.sup' hA vO := le_trans (hvO_nn hA.choose) (Finset.le_sup' vO hA.choose_spec)
        nlinarith
      · obtain ⟨W0, hW0ne, hW0c, hW0_phi⟩ := ihP2 A hA
        have hmin := isSmallestSubset_min_sum_and_sup hWs (hWc.trans hW0c.symm)
        have hW_phi_t : (∑ j ∈ W, pstwRemS m jobs S t j) + ((m : ℚ) - 1) * W.sup' hWne (pstwRemS m jobs S t) ≤
            (∑ j ∈ A, pstwRemO m jobs u_O t j) + ((m : ℚ) - 1) * A.sup' hA (pstwRemO m jobs u_O t) := by
          have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
            have hm1' : (1 : ℚ) ≤ m := by exact_mod_cast hm
            linarith
          have h1 := hmin.1; have h2 := hmin.2 hWne hW0ne; nlinarith
        have hO_drop : (∑ j ∈ A, pstwRemO m jobs u_O t j) + ((m : ℚ) - 1) * A.sup' hA (pstwRemO m jobs u_O t) ≤
            (∑ j ∈ A, vO j) + ((m : ℚ) - 1) * A.sup' hA vO + (m : ℚ) * ((2 * m - 1 : ℕ) : ℚ) := by
          have h1 := hO_sum_drop A; have h2 := hO_sup_drop A hA
          have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
            have hm1' : (1 : ℚ) ≤ m := by exact_mod_cast hm
            linarith
          have h2m1 : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by
            have : 1 ≤ 2 * m := by omega
            push_cast [this]; ring
          rw [h2m1]; nlinarith
        by_cases hdm : m ≤ posW.card
        · -- `|S t ∩ W| = m`, so `∑ vS` alone drops by `m * (2m - 1)` and `sup' vS ≤ sup' pstwRemS`!
          have hcap_m : (S t ∩ W).card = m := hcap.trans (min_eq_left hdm)
          have hsup_le : W.sup' hWne vS ≤ W.sup' hWne (pstwRemS m jobs S t) :=
            Finset.sup'_le hWne vS fun j hj => by
              rw [hvS_step j]; split_ifs <;> linarith [Finset.le_sup' (pstwRemS m jobs S t) hj]
          have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
            have hm1' : (1 : ℚ) ≤ m := by exact_mod_cast hm
            linarith
          rw [hsum_vS W, hcap_m]; nlinarith
        · -- `1 ≤ posW.card < m`: ALL positive elements of `W` lie in `S t`, so `sup' vS ≤ sup' pstwRemS - (2m - 1)`!
          have hsub_pos : S t ∩ W ⊆ posW := fun j hj => by
            have hu := (mem_unfinishedAt_iff _ _ _ _).mp
              (mem_unfinishedAt_of_mem_sched hsrpt.toValid (mem_inter.mp hj).1)
            exact mem_filter.mpr ⟨(mem_inter.mp hj).2, by
              unfold pstwRemS; simp only [hu.1, ↓reduceIte]
              have : (0 : ℚ) < (remTime jobs S j t : ℚ) := by exact_mod_cast hu.2
              positivity⟩
          have hcap_pos : (S t ∩ W).card = posW.card := hcap.trans (min_eq_right (le_of_not_ge hdm))
          have heq_pos : S t ∩ W = posW := Finset.eq_of_subset_of_card_le hsub_pos (le_of_eq hcap_pos.symm)
          have hsup_drop : W.sup' hWne vS ≤ W.sup' hWne (pstwRemS m jobs S t) - ((2 * m - 1 : ℕ) : ℚ) := by
            refine Finset.sup'_le hWne vS fun j hj => ?_
            by_cases hjp : 0 < pstwRemS m jobs S t j
            · have hj_pos : j ∈ posW := mem_filter.mpr ⟨hj, hjp⟩
              rw [← heq_pos] at hj_pos
              have hjS : j ∈ S t := (mem_inter.mp hj_pos).1
              rw [hvS_step j, ite_eq_left hjS]; linarith [Finset.le_sup' (pstwRemS m jobs S t) hj]
            · have hp0 : pstwRemS m jobs S t j = 0 :=
                le_antisymm (le_of_not_gt hjp) (by unfold pstwRemS; split_ifs <;> positivity)
              have hv0 : vS j = 0 := le_antisymm (by rw [hvS_step j, hp0]; split_ifs <;> linarith) (hvS_nn j)
              rw [hv0]
              obtain ⟨j1, hj1⟩ : posW.Nonempty := card_pos.mp (by omega)
              have hj1_pos := (mem_filter.mp hj1).2
              have hj1_ge : ((2 * m - 1 : ℕ) : ℚ) ≤ pstwRemS m jobs S t j1 := by
                unfold pstwRemS at hj1_pos ⊢; split_ifs at hj1_pos ⊢
                · have hrem : 1 ≤ remTime jobs S j1 t := by
                    by_contra h0
                    simp only [show remTime jobs S j1 t = 0 by omega, Nat.cast_zero, mul_zero] at hj1_pos
                    linarith
                  have : (1 : ℚ) ≤ (remTime jobs S j1 t : ℚ) := by exact_mod_cast hrem
                  nlinarith
                · linarith
              linarith [Finset.le_sup' (pstwRemS m jobs S t) (mem_filter.mp hj1).1]
          have hcap_ge1 : (1 : ℚ) ≤ ((S t ∩ W).card : ℚ) := by exact_mod_cast (show 1 ≤ (S t ∩ W).card by omega)
          have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
            have : (1 : ℚ) ≤ m := by exact_mod_cast hm
            linarith
          rw [hsum_vS W]; nlinarith
    -- Prove `(P₁)` on `(vS, vO)` using our 5-line backward induction + Bernoulli inequality!
    have hP1_v : ∀ A : Finset (Fin n), ∃ W : Finset (Fin n), W.card = A.card ∧
        ∑ j ∈ W, vS j ≤ ∑ j ∈ A, vO j := fun A => by
      obtain ⟨W, hWc, hWkey⟩ := exists_isSmallestSubset keyS (le_trans (Finset.card_le_univ A) (by simp))
      have hWs := hkey_imp_rem hWkey
      refine ⟨W, hWc, ?_⟩
      let posW := W.filter (fun j => 0 < pstwRemS m jobs S t j)
      have hcap := hkey_cap hWkey
      by_cases hd0 : posW.card = 0
      · have hzero : ∀ j ∈ W, vS j = 0 := fun j hj => by
          have hp0 : pstwRemS m jobs S t j = 0 := by
            have hnn : 0 ≤ pstwRemS m jobs S t j := by unfold pstwRemS; split_ifs <;> positivity
            by_contra hne
            have hmem : j ∈ posW := mem_filter.mpr ⟨hj, lt_of_le_of_ne hnn (Ne.symm hne)⟩
            have := card_pos.mpr ⟨j, hmem⟩; omega
          have hnotS : j ∉ S t := fun hjs => by
            have hu := (mem_unfinishedAt_iff _ _ _ _).mp (mem_unfinishedAt_of_mem_sched hsrpt.toValid hjs)
            unfold pstwRemS at hp0; simp only [hu.1, ↓reduceIte] at hp0
            have : (0 : ℚ) < (remTime jobs S j t : ℚ) := by exact_mod_cast hu.2
            nlinarith
          rw [hvS_step j, ite_eq_right hnotS, hp0, sub_zero]
        rw [Finset.sum_eq_zero hzero]; exact Finset.sum_nonneg fun j _ => hvO_nn j
      · obtain ⟨W0, hW0c, hW0_sum⟩ := ihP1 A
        have hW_sum_t : ∑ j ∈ W, pstwRemS m jobs S t j ≤ ∑ j ∈ A, pstwRemO m jobs u_O t j :=
          le_trans (isSmallestSubset_min_sum_and_sup hWs (hWc.trans hW0c.symm)).1 hW0_sum
        by_cases hdm : m ≤ posW.card
        · -- `|S t ∩ W| = m`: `SRPT` drops by `m * (2m - 1) ≥ m^2`, `OPT` drops by `≤ m^2`!
          have hcap_m : (S t ∩ W).card = m := hcap.trans (min_eq_left hdm)
          have h1 := hO_sum_drop A
          have h2m1 : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by push_cast [show 1 ≤ 2 * m by omega]; ring
          have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
          rw [hsum_vS W, hcap_m, h2m1]; nlinarith
        · -- `1 ≤ d < m` (hence `m ≥ 2`!): 5-line backward induction + Bernoulli bound!
          have hm2 : 2 ≤ m := by omega
          have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
            have : (2 : ℚ) ≤ m := by exact_mod_cast hm2
            linarith
          let d := posW.card
          let δ0 := (∑ j ∈ A, pstwRemO m jobs u_O t j) - (∑ j ∈ W, pstwRemS m jobs S t j)
          have hδ0 : 0 ≤ δ0 := by dsimp only [δ0]; linarith
          -- Backward induction erasing `r` largest elements from `W` and `A` (`r ≤ d`).
          have hback : ∀ r ≤ d, ∃ (Ar Wr : Finset (Fin n)),
              Ar ⊆ A ∧ Wr ⊆ W ∧ Ar.card = A.card - r ∧ Wr.card = W.card - r ∧
              IsSmallestSubset (pstwRemS m jobs S t) Wr ∧
              (Wr.filter (fun j => 0 < pstwRemS m jobs S t j)).card = d - r ∧
              (∑ j ∈ Ar, pstwRemO m jobs u_O t j) - (∑ j ∈ Wr, pstwRemS m jobs S t j) ≤
                ((m : ℚ) / ((m : ℚ) - 1)) ^ r * δ0 := by
            intro r hr; induction r with
            | zero =>
              refine ⟨A, W, Finset.Subset.refl _, Finset.Subset.refl _, by simp, by simp, hWs, by rfl, ?_⟩
              simp [δ0]
            | succ r ihr =>
              obtain ⟨Ar, Wr, hArA, hWrW, hArc, hWrc, hWrs, hWrpos, hδr⟩ := ihr (by omega)
              have hWr_pos_ne : (Wr.filter (fun j => 0 < pstwRemS m jobs S t j)).Nonempty := card_pos.mp (by omega)
              have hWr_ne : Wr.Nonempty := hWr_pos_ne.mono (Finset.filter_subset _ _)
              have hAr_ne : Ar.Nonempty := card_pos.mp (by rw [hArc, ← hWc, ← hWrc]; exact card_pos.mpr hWr_ne)
              obtain ⟨wMax, hwMax_mem, hwMax_max⟩ := Finset.exists_max_image Wr (pstwRemS m jobs S t) hWr_ne
              obtain ⟨aMax, haMax_mem, haMax_max⟩ := Finset.exists_max_image Ar (pstwRemO m jobs u_O t) hAr_ne
              have hwMax_sup : pstwRemS m jobs S t wMax = Wr.sup' hWr_ne (pstwRemS m jobs S t) :=
                le_antisymm (Finset.le_sup' _ hwMax_mem) (Finset.sup'_le hWr_ne _ hwMax_max)
              have haMax_sup : pstwRemO m jobs u_O t aMax = Ar.sup' hAr_ne (pstwRemO m jobs u_O t) :=
                le_antisymm (Finset.le_sup' _ haMax_mem) (Finset.sup'_le hAr_ne _ haMax_max)
              have hwMax_pos : 0 < pstwRemS m jobs S t wMax := by
                rcases hWr_pos_ne with ⟨z, hz⟩
                exact lt_of_lt_of_le (mem_filter.mp hz).2 (hwMax_max z (mem_filter.mp hz).1)
              -- Apply `ihP2` to `Ar` and compare with smallest subset `Wr`!
              obtain ⟨W', hW'ne, hW'c, hW'phi⟩ := ihP2 Ar hAr_ne
              have hcard_eq' : Wr.card = W'.card := by rw [hWrc, hWc, ← hArc, hW'c]
              have hmin := isSmallestSubset_min_sum_and_sup hWrs hcard_eq'
              have hWr_phi : (∑ j ∈ Wr, pstwRemS m jobs S t j) + ((m : ℚ) - 1) * pstwRemS m jobs S t wMax ≤
                  (∑ j ∈ Ar, pstwRemO m jobs u_O t j) + ((m : ℚ) - 1) * pstwRemO m jobs u_O t aMax := by
                rw [hwMax_sup, haMax_sup]
                have hmin1 := hmin.1; have hmin2 := hmin.2 hWr_ne hW'ne; nlinarith
              refine ⟨Ar.erase aMax, Wr.erase wMax, Finset.Subset.trans (Finset.erase_subset _ _) hArA,
                Finset.Subset.trans (Finset.erase_subset _ _) hWrW,
                by rw [Finset.card_erase_of_mem haMax_mem, hArc]; omega,
                by rw [Finset.card_erase_of_mem hwMax_mem, hWrc]; omega,
                fun x hx y hy => ?_, ?_, ?_⟩
              · by_cases hyW : y ∈ Wr
                · have hyeq : y = wMax := by
                    by_contra hne; exact hy (Finset.mem_erase.mpr ⟨hne, hyW⟩)
                  rw [hyeq]; exact hwMax_max x (Finset.mem_of_mem_erase hx)
                · exact hWrs x (Finset.mem_of_mem_erase hx) y hyW
              · have heq : (Wr.erase wMax).filter (fun j => 0 < pstwRemS m jobs S t j) =
                    (Wr.filter (fun j => 0 < pstwRemS m jobs S t j)).erase wMax := by
                  ext j; simp only [mem_filter, Finset.mem_erase]; tauto
                rw [heq, Finset.card_erase_of_mem (mem_filter.mpr ⟨hwMax_mem, hwMax_pos⟩), hWrpos]; omega
              · have h1 := add_sum_erase Ar (pstwRemO m jobs u_O t) haMax_mem
                have h2 := add_sum_erase Wr (pstwRemS m jobs S t) hwMax_mem
                have hstep_gap : pstwRemS m jobs S t wMax - pstwRemO m jobs u_O t aMax ≤
                    ((∑ j ∈ Ar, pstwRemO m jobs u_O t j) - (∑ j ∈ Wr, pstwRemS m jobs S t j)) / ((m : ℚ) - 1) := by
                  rw [le_div_iff₀ hm1_pos]; linarith
                have hnext_le : (∑ j ∈ Ar.erase aMax, pstwRemO m jobs u_O t j) -
                    (∑ j ∈ Wr.erase wMax, pstwRemS m jobs S t j) ≤
                    ((m : ℚ) / ((m : ℚ) - 1)) *
                      ((∑ j ∈ Ar, pstwRemO m jobs u_O t j) - (∑ j ∈ Wr, pstwRemS m jobs S t j)) := by
                  have hrew : (1 + 1 / ((m : ℚ) - 1)) = (m : ℚ) / ((m : ℚ) - 1) := by field_simp; ring
                  have hlin : (∑ j ∈ Ar.erase aMax, pstwRemO m jobs u_O t j) -
                      (∑ j ∈ Wr.erase wMax, pstwRemS m jobs S t j) =
                      ((∑ j ∈ Ar, pstwRemO m jobs u_O t j) - (∑ j ∈ Wr, pstwRemS m jobs S t j)) +
                      (pstwRemS m jobs S t wMax - pstwRemO m jobs u_O t aMax) := by linarith
                  have hdiv_eq : ((∑ j ∈ Ar, pstwRemO m jobs u_O t j) - (∑ j ∈ Wr, pstwRemS m jobs S t j)) /
                      ((m : ℚ) - 1) =
                      (1 / ((m : ℚ) - 1)) * ((∑ j ∈ Ar, pstwRemO m jobs u_O t j) -
                        (∑ j ∈ Wr, pstwRemS m jobs S t j)) := by ring
                  rw [hlin, ← hrew]; linarith
                calc _ ≤ ((m : ℚ) / ((m : ℚ) - 1)) *
                        ((∑ j ∈ Ar, pstwRemO m jobs u_O t j) - (∑ j ∈ Wr, pstwRemS m jobs S t j)) := hnext_le
                  _ ≤ ((m : ℚ) / ((m : ℚ) - 1)) * (((m : ℚ) / ((m : ℚ) - 1)) ^ r * δ0) :=
                        mul_le_mul_of_nonneg_left hδr (by positivity)
                  _ = ((m : ℚ) / ((m : ℚ) - 1)) ^ (r + 1) * δ0 := by rw [pow_succ]; ring
          obtain ⟨Ad, Wd, hAdA, _, hAdc, _, _, hWdpos, hAd_bd⟩ := hback d le_rfl
          have hWd_zero : ∑ j ∈ Wd, pstwRemS m jobs S t j = 0 := Finset.sum_eq_zero fun j hj => by
            have hnn : 0 ≤ pstwRemS m jobs S t j := by unfold pstwRemS; split_ifs <;> positivity
            by_contra hne
            have hmem : j ∈ Wd.filter (fun j => 0 < pstwRemS m jobs S t j) :=
              mem_filter.mpr ⟨hj, lt_of_le_of_ne hnn (Ne.symm hne)⟩
            have := card_pos.mpr ⟨j, hmem⟩; omega
          rw [hWd_zero, sub_zero] at hAd_bd
          -- Bound `OPT`'s work drop on `A = Ad ∪ (A \ Ad)` by BOTH `m^2` and `(m/(m-1))^d * δ0 + d * m`!
          have hAd_card_diff : (A \ Ad).card = d := by
            have h1 := Finset.card_sdiff_of_subset hAdA
            have hle_d : d ≤ A.card := by rw [← hWc]; exact card_le_card (Finset.filter_subset _ _)
            omega
          have hO_drop2 : ∑ j ∈ A, pstwRemO m jobs u_O t j - ∑ j ∈ A, vO j ≤
              ((m : ℚ) / ((m : ℚ) - 1)) ^ d * δ0 + (d : ℚ) * (m : ℚ) := by
            have hsplit := Finset.sum_sdiff hAdA (f := fun j => pstwRemO m jobs u_O t j - vO j)
            rw [← Finset.sum_sub_distrib, ← hsplit]
            have hpart1 : ∑ j ∈ Ad, (pstwRemO m jobs u_O t j - vO j) ≤ ((m : ℚ) / ((m : ℚ) - 1)) ^ d * δ0 :=
              le_trans (sum_le_sum fun j _ => by linarith [hvO_nn j]) hAd_bd
            have hpart2 : ∑ j ∈ A \ Ad, (pstwRemO m jobs u_O t j - vO j) ≤ (d : ℚ) * (m : ℚ) :=
              calc _ ≤ ∑ _j ∈ A \ Ad, (m : ℚ) := sum_le_sum fun j _ => by
                    rw [hvO_step j]; split_ifs
                    · exact hO.job_cap t j
                    · positivity
                _ = (d : ℚ) * (m : ℚ) := by rw [sum_const, hAd_card_diff, nsmul_eq_mul]
            linarith
          have hO_drop_min : ∑ j ∈ A, pstwRemO m jobs u_O t j - ∑ j ∈ A, vO j ≤
              min ((m : ℚ) ^ 2) (((m : ℚ) / ((m : ℚ) - 1)) ^ d * δ0 + (d : ℚ) * (m : ℚ)) :=
            le_min (by linarith [hO_sum_drop A]) hO_drop2
          have hbern := pstw02_bernoulli_step_bound hm2 (show 1 ≤ d by omega) (show d < m by omega) hδ0
          have hcap_d : (S t ∩ W).card = d := hcap.trans (min_eq_right (le_of_not_ge hdm))
          have h2m1 : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by push_cast [show 1 ≤ 2 * m by omega]; ring
          rw [hsum_vS W, hcap_d, h2m1]; dsimp only [δ0] at hbern; linarith
    -- Step 2: Unmask newly arriving jobs `N := {j : release = t + 1}` one job at a time via `Finset.induction_on`!
    let N := univ.filter (fun j : Fin n => (jobs j).release = t + 1)
    let mask : Finset (Fin n) → (Fin n → ℚ) → (Fin n → ℚ) := fun M v j =>
      if j ∈ M then ((2 * m - 1 : ℕ) : ℚ) * ((jobs j).proc : ℚ) else v j
    have hmask_eq_S : mask N vS = pstwRemS m jobs S (t + 1) := by
      funext j; dsimp only [mask, vS, pstwRemS, N]; simp only [mem_filter, mem_univ, true_and]
      by_cases h1 : (jobs j).release = t + 1
      · simp only [h1, le_refl, ↓reduceIte]; unfold remTime
        rw [workDone_eq_zero_of_le_release hsrpt.toValid j (le_of_eq h1.symm), Nat.sub_zero]
      · simp only [h1, ↓reduceIte]; by_cases h2 : (jobs j).release ≤ t
        · simp [h2, show (jobs j).release ≤ t + 1 by omega]
        · simp [h2, show ¬ (jobs j).release ≤ t + 1 by omega]
    have hmask_eq_O : mask N vO = pstwRemO m jobs u_O (t + 1) := by
      funext j; dsimp only [mask, vO, pstwRemO, N]; simp only [mem_filter, mem_univ, true_and]
      by_cases h1 : (jobs j).release = t + 1
      · simp only [h1, le_refl, ↓reduceIte]
        have hzero : fracAge u_O j (t + 1) = 0 := Finset.sum_eq_zero fun τ hτ =>
          hO.released τ j (by have := mem_range.mp hτ; omega)
        rw [hzero, sub_zero]
      · simp only [h1, ↓reduceIte]; by_cases h2 : (jobs j).release ≤ t
        · simp [h2, show (jobs j).release ≤ t + 1 by omega]
        · simp [h2, show ¬ (jobs j).release ≤ t + 1 by omega]
    -- One-job-at-a-time arrival preservation of `(P₁ ∧ P₂)` for any `M ⊆ N`!
    have harr_ind : ∀ M : Finset (Fin n), M ⊆ N →
        (∀ A : Finset (Fin n), ∃ W : Finset (Fin n), W.card = A.card ∧
          ∑ j ∈ W, mask M vS j ≤ ∑ j ∈ A, mask M vO j) ∧
        (∀ (A : Finset (Fin n)) (hA : A.Nonempty), ∃ (W : Finset (Fin n)) (hW : W.Nonempty),
          W.card = A.card ∧
          (∑ j ∈ W, mask M vS j) + ((m : ℚ) - 1) * W.sup' hW (mask M vS) ≤
          (∑ j ∈ A, mask M vO j) + ((m : ℚ) - 1) * A.sup' hA (mask M vO)) := by
      intro M hMN; induction M using Finset.induction_on with
      | empty => exact ⟨by simpa [mask] using hP1_v, by simpa [mask] using hP2_v⟩
      | insert a M ha ihM =>
        obtain ⟨ihM1, ihM2⟩ := ihM (Finset.Subset.trans (Finset.subset_insert a M) hMN)
        have haN : (jobs a).release = t + 1 := (mem_filter.mp (hMN (Finset.mem_insert_self a M))).2
        have hvaS0 : mask M vS a = 0 := by
          dsimp only [mask, vS]; rw [ite_eq_right ha, ite_eq_right (by omega)]
        have hvaO0 : mask M vO a = 0 := by
          dsimp only [mask, vO]; rw [ite_eq_right ha, ite_eq_right (by omega)]
        let p := ((2 * m - 1 : ℕ) : ℚ) * ((jobs a).proc : ℚ)
        have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
        have hmask_upd : ∀ (v : Fin n → ℚ) (j : Fin n), mask (insert a M) v j = if j = a then p else mask M v j :=
          fun v j => by dsimp only [mask, p]; by_cases hja : j = a <;> simp [hja]
        have hsum_no_a : ∀ (v : Fin n → ℚ) (S0 : Finset (Fin n)), a ∉ S0 →
            ∑ j ∈ S0, mask (insert a M) v j = ∑ j ∈ S0, mask M v j := fun v S0 hnot =>
          sum_congr rfl fun j hj => by rw [hmask_upd, ite_eq_right (fun h => hnot (by rwa [← h]))]
        have hsup_no_a : ∀ (v : Fin n → ℚ) (S0 : Finset (Fin n)) (hS0 : S0.Nonempty), a ∉ S0 →
            S0.sup' hS0 (mask (insert a M) v) = S0.sup' hS0 (mask M v) := fun v S0 hS0 hnot =>
          Finset.sup'_congr hS0 rfl fun j hj => by rw [hmask_upd, ite_eq_right (fun h => hnot (by rwa [← h]))]
        have hnn_M : ∀ j, 0 ≤ mask M vS j := fun j => by dsimp only [mask]; split_ifs; positivity; exact hvS_nn j
        have hex_avoid : ∀ B : Finset (Fin n), a ∉ B →
            ∃ W0 : Finset (Fin n), a ∉ W0 ∧ W0.card = B.card ∧
              (∑ j ∈ W0, mask M vS j ≤ ∑ j ∈ B, mask M vO j) ∧
              (∀ (hB : B.Nonempty) (hW0 : W0.Nonempty),
                (∑ j ∈ W0, mask M vS j) + ((m : ℚ) - 1) * W0.sup' hW0 (mask M vS) ≤
                (∑ j ∈ B, mask M vO j) + ((m : ℚ) - 1) * B.sup' hB (mask M vO)) := fun B haB => by
          have hcard_le : B.card + 1 ≤ n := by
            have h1 := Finset.card_le_univ (insert a B)
            rw [card_insert_of_notMem haB, Fintype.card_fin] at h1; exact h1
          obtain ⟨W1, hW1c, hW1s⟩ := exists_isSmallestSubset (mask M vS) hcard_le
          obtain ⟨W0, haW0, hW0c, hW0s_sum, hW0s_sup⟩ : ∃ W0 : Finset (Fin n), a ∉ W0 ∧ W0.card = B.card ∧
              (∑ j ∈ W0, mask M vS j = ∑ j ∈ W1, mask M vS j) ∧
              (∀ (hW0 : W0.Nonempty) (hW1 : W1.Nonempty), W0.sup' hW0 (mask M vS) = W1.sup' hW1 (mask M vS)) := by
            by_cases haW1 : a ∈ W1
            · refine ⟨W1.erase a, Finset.notMem_erase a W1, by rw [Finset.card_erase_of_mem haW1, hW1c]; omega, ?_, ?_⟩
              · have := add_sum_erase W1 (mask M vS) haW1; rw [hvaS0, zero_add] at this; exact this
              · intro hW0 hW1; refine le_antisymm
                  (Finset.sup'_le hW0 _ fun j hj => Finset.le_sup' _ (Finset.mem_of_mem_erase hj))
                  (Finset.sup'_le hW1 _ fun j hj => by
                    by_cases hja : j = a
                    · rw [hja, hvaS0]; exact le_trans (hnn_M hW0.choose) (Finset.le_sup' _ hW0.choose_spec)
                    · exact Finset.le_sup' _ (Finset.mem_erase.mpr ⟨hja, hj⟩))
            · have hW1_zero : ∀ j ∈ W1, mask M vS j = 0 := fun j hj =>
                le_antisymm (hvaS0 ▸ hW1s j hj a haW1) (hnn_M j)
              have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
              obtain ⟨x, hxW1⟩ := hW1_ne
              refine ⟨W1.erase x, fun h => haW1 (Finset.mem_of_mem_erase h),
                by rw [Finset.card_erase_of_mem hxW1, hW1c]; omega, ?_, ?_⟩
              · rw [Finset.sum_eq_zero fun j hj => hW1_zero j (Finset.mem_of_mem_erase hj),
                  Finset.sum_eq_zero hW1_zero]
              · intro hW0 hW1
                have h0a : (W1.erase x).sup' hW0 (mask M vS) = 0 := le_antisymm
                  (Finset.sup'_le hW0 _ fun j hj => le_of_eq (hW1_zero j (Finset.mem_of_mem_erase hj)))
                  (le_trans (le_of_eq (hW1_zero _ (Finset.mem_of_mem_erase hW0.choose_spec)).symm)
                    (Finset.le_sup' _ hW0.choose_spec))
                have h0b : W1.sup' hW1 (mask M vS) = 0 := le_antisymm
                  (Finset.sup'_le hW1 _ fun j hj => le_of_eq (hW1_zero j hj))
                  (le_trans (le_of_eq (hW1_zero _ hW1.choose_spec).symm) (Finset.le_sup' _ hW1.choose_spec))
                rw [h0a, h0b]
          have hB1_sum : ∑ j ∈ insert a B, mask M vO j = ∑ j ∈ B, mask M vO j := by
            rw [sum_insert haB, hvaO0, zero_add]
          obtain ⟨Q1, hQ1c, hQ1_sum⟩ := ihM1 (insert a B)
          have hW1_Q1_card : W1.card = Q1.card := by rw [hW1c, hQ1c, card_insert_of_notMem haB]
          have hW1_le_Q1 := (isSmallestSubset_min_sum_and_sup hW1s hW1_Q1_card).1
          refine ⟨W0, haW0, hW0c, by linarith, fun hB hW0 => ?_⟩
          have hB1_ne : (insert a B).Nonempty := ⟨a, Finset.mem_insert_self a B⟩
          have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
          obtain ⟨Q2, hQ2ne, hQ2c, hQ2_phi⟩ := ihM2 (insert a B) hB1_ne
          have hW1_Q2_card : W1.card = Q2.card := by rw [hW1c, hQ2c, card_insert_of_notMem haB]
          have hmin2 := isSmallestSubset_min_sum_and_sup hW1s hW1_Q2_card
          have hB1_sup : (insert a B).sup' hB1_ne (mask M vO) = B.sup' hB (mask M vO) := by
            refine le_antisymm (Finset.sup'_le hB1_ne _ fun j hj => ?_)
              (Finset.sup'_le hB _ fun j hj => Finset.le_sup' _ (mem_insert.mpr (Or.inr hj)))
            rcases mem_insert.mp hj with rfl | hjB
            · rw [hvaO0]
              have hnnO : 0 ≤ mask M vO hB.choose := by dsimp only [mask]; split_ifs; positivity; exact hvO_nn _
              exact le_trans hnnO (Finset.le_sup' _ hB.choose_spec)
            · exact Finset.le_sup' _ hjB
          have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
            have : (1 : ℚ) ≤ m := by exact_mod_cast hm
            linarith
          rw [hW0s_sum, hW0s_sup hW0 hW1_ne]
          have h1 := hmin2.1; have h2 := hmin2.2 hW1_ne hQ2ne; rw [hB1_sum, hB1_sup] at hQ2_phi; nlinarith
        -- Now prove BOTH `(P₁)` and `(P₂)` for `insert a M`!
        constructor
        · intro A; by_cases haA : a ∈ A
          · obtain ⟨W0, haW0, hW0c, hW0_sum, _⟩ := hex_avoid (A.erase a) (Finset.notMem_erase a A)
            refine ⟨insert a W0, by
              rw [card_insert_of_notMem haW0, hW0c, Finset.card_erase_of_mem haA]
              have := card_pos.mpr ⟨a, haA⟩; omega, ?_⟩
            rw [sum_insert haW0, hmask_upd vS a, ite_eq_left rfl, hsum_no_a vS W0 haW0,
              ← add_sum_erase A (mask (insert a M) vO) haA, hmask_upd vO a, ite_eq_left rfl,
              hsum_no_a vO (A.erase a) (Finset.notMem_erase a A)]
            linarith
          · obtain ⟨W0, haW0, hW0c, hW0_sum, _⟩ := hex_avoid A haA
            exact ⟨W0, hW0c, by rw [hsum_no_a vS W0 haW0, hsum_no_a vO A haA]; exact hW0_sum⟩
        · intro A hA; by_cases haA : a ∈ A
          · by_cases hA1 : (A.erase a).Nonempty
            · obtain ⟨W0, haW0, hW0c, hW0_sum, hW0_phi⟩ := hex_avoid (A.erase a) (Finset.notMem_erase a A)
              have hW0ne : W0.Nonempty := card_pos.mp (by rw [hW0c]; exact card_pos.mpr hA1)
              have hW_ne : (insert a W0).Nonempty := ⟨a, Finset.mem_insert_self a W0⟩
              refine ⟨insert a W0, hW_ne, by
                rw [card_insert_of_notMem haW0, hW0c, Finset.card_erase_of_mem haA]
                have := card_pos.mpr ⟨a, haA⟩; omega, ?_⟩
              have hA_eq : A = insert a (A.erase a) := (Finset.insert_erase haA).symm
              have hsumW : ∑ j ∈ insert a W0, mask (insert a M) vS j = p + ∑ j ∈ W0, mask M vS j := by
                rw [sum_insert haW0, hmask_upd vS a, ite_eq_left rfl, hsum_no_a vS W0 haW0]
              have hsumA : ∑ j ∈ A, mask (insert a M) vO j = p + ∑ j ∈ A.erase a, mask M vO j := by
                rw [← add_sum_erase A (mask (insert a M) vO) haA, hmask_upd vO a, ite_eq_left rfl,
                  hsum_no_a vO (A.erase a) (Finset.notMem_erase a A)]
              have hsupW : (insert a W0).sup' hW_ne (mask (insert a M) vS) = max p (W0.sup' hW0ne (mask M vS)) := by
                rw [Finset.sup'_insert hW0ne (mask (insert a M) vS), hmask_upd vS a, ite_eq_left rfl,
                  hsup_no_a vS W0 hW0ne haW0]
              have hsupA : A.sup' hA (mask (insert a M) vO) = max p ((A.erase a).sup' hA1 (mask M vO)) := by
                have h1 : A.sup' hA (mask (insert a M) vO) =
                    (insert a (A.erase a)).sup' ⟨a, Finset.mem_insert_self _ _⟩ (mask (insert a M) vO) :=
                  Finset.sup'_congr hA hA_eq fun _ _ => rfl
                rw [h1, Finset.sup'_insert hA1 (mask (insert a M) vO), hmask_upd vO a, ite_eq_left rfl,
                  hsup_no_a vO (A.erase a) hA1 (Finset.notMem_erase a A)]
              have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
                have : (1 : ℚ) ≤ m := by exact_mod_cast hm
                linarith
              have hphi0 := hW0_phi hA1 hW0ne
              rw [hsumW, hsumA, hsupW, hsupA]
              rcases le_total p (W0.sup' hW0ne (mask M vS)) with h1 | h1 <;>
                rcases le_total p ((A.erase a).sup' hA1 (mask M vO)) with h2 | h2
              · rw [max_eq_right h1, max_eq_right h2]; linarith
              · rw [max_eq_right h1, max_eq_left h2]; nlinarith
              · rw [max_eq_left h1, max_eq_right h2]; nlinarith
              · rw [max_eq_left h1, max_eq_left h2]; linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hA1
              have hAeq : A = {a} := by
                have := Finset.insert_erase haA; rw [hA1] at this; exact this.symm
              subst hAeq
              refine ⟨{a}, ⟨a, Finset.mem_singleton_self a⟩, rfl, ?_⟩
              simp [hmask_upd]
          · obtain ⟨W0, haW0, hW0c, _, hW0_phi⟩ := hex_avoid A haA
            have hW0ne : W0.Nonempty := card_pos.mp (by rw [hW0c]; exact card_pos.mpr hA)
            refine ⟨W0, hW0ne, hW0c, ?_⟩
            rw [hsum_no_a vS W0 haW0, hsum_no_a vO A haA, hsup_no_a vS W0 hW0ne haW0, hsup_no_a vO A hA haA]
            exact hW0_phi hA hW0ne
    simpa only [hmask_eq_S, hmask_eq_O] using harr_ind N (Finset.Subset.refl N)

/-- **Phillips–Stein–Torng–Wein '02 `(2 - 1/m)`-Speed `SRPT` `1`-Competitiveness Theorem
(`pstw02_srpt_one_competitive`):**
For every `m ≥ 1`, positive-size instance `jobs`, atomic-tick `(2 - 1/m)`-speed `SRPT` schedule `S`,
and speed-`1` offline schedule `u_O`:
1. **Pointwise dominance:** `(unfinishedAt jobs S t).card ≤ (pstwAliveO m jobs u_O t).card` at every `t ≤ H`;
2. **Total flow-time `1`-competitiveness:**
   `(totalFlowTime jobs S H : ℚ) ≤ ∑ t ∈ range H, ((pstwAliveO m jobs u_O t).card : ℚ)`. -/
theorem pstw02_srpt_one_competitive {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {S : PMSched n} {u_O : FracSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S H) (hO : PstwOptSched m jobs u_O H) :
    (∀ t ≤ H, (unfinishedAt jobs S t).card ≤ (pstwAliveO m jobs u_O t).card) ∧
    (totalFlowTime jobs S H : ℚ) ≤ ∑ t ∈ range H, ((pstwAliveO m jobs u_O t).card : ℚ) := by
  have h2m1_pos : (0 : ℚ) < ((2 * m - 1 : ℕ) : ℚ) := by
    have : 1 ≤ 2 * m - 1 := by omega
    exact_mod_cast this
  have hpoint : ∀ t ≤ H, (unfinishedAt jobs S t).card ≤ (pstwAliveO m jobs u_O t).card := fun t ht => by
    let Z_O := univ.filter (fun j : Fin n => pstwRemO m jobs u_O t j = 0)
    obtain ⟨W, hWc, hWsum⟩ := (pstw02_prefix_and_phi_invariant hm jobs hsrpt hO t ht).1 Z_O
    have hZ0 : ∑ j ∈ Z_O, pstwRemO m jobs u_O t j = 0 := Finset.sum_eq_zero fun j hj => (mem_filter.mp hj).2
    have hW_zero : ∀ j ∈ W, pstwRemS m jobs S t j = 0 := fun j hj => by
      have hnn : ∀ x ∈ W, 0 ≤ pstwRemS m jobs S t x := fun x _ => by unfold pstwRemS; split_ifs <;> positivity
      have hsum0 : ∑ x ∈ W, pstwRemS m jobs S t x = 0 := le_antisymm (hZ0 ▸ hWsum) (Finset.sum_nonneg hnn)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j hj
    have hW_sub : W ⊆ univ.filter (fun j : Fin n => pstwRemS m jobs S t j = 0) := fun j hj =>
      mem_filter.mpr ⟨mem_univ j, hW_zero j hj⟩
    have hcard_z : Z_O.card ≤ (univ.filter (fun j : Fin n => pstwRemS m jobs S t j = 0)).card := by
      rw [← hWc]; exact card_le_card hW_sub
    have hcomp_S : (unfinishedAt jobs S t).card +
        (univ.filter (fun j : Fin n => pstwRemS m jobs S t j = 0)).card = n := by
      have heq : univ.filter (fun j : Fin n => pstwRemS m jobs S t j = 0) =
          univ.filter (fun j : Fin n => ¬ ((jobs j).release ≤ t ∧ 0 < remTime jobs S j t)) := by
        ext j; simp only [mem_filter, mem_univ, true_and]
        unfold pstwRemS
        by_cases hr : (jobs j).release ≤ t
        · simp only [hr, true_and, ↓reduceIte, mul_eq_zero, ne_of_gt h2m1_pos, false_or, Nat.cast_eq_zero]; omega
        · simp [hr]
      rw [heq]; unfold unfinishedAt
      have hdisj : Disjoint (univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧ 0 < remTime jobs S j t))
          (univ.filter (fun j : Fin n => ¬ ((jobs j).release ≤ t ∧ 0 < remTime jobs S j t))) :=
        disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧ 0 < remTime jobs S j t) ∪
          univ.filter (fun j : Fin n => ¬ ((jobs j).release ≤ t ∧ 0 < remTime jobs S j t)) = univ := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hcomp_O : (pstwAliveO m jobs u_O t).card + Z_O.card = n := by
      have hO_nn : ∀ j, 0 ≤ pstwRemO m jobs u_O t j := fun j => by
        unfold pstwRemO; split_ifs
        · have hle : fracAge u_O j t ≤ ((2 * m - 1 : ℕ) : ℚ) * ((jobs j).proc : ℚ) := by
            rw [← hO.complete j]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
              (fun s _ _ => hO.nonneg s j)
          linarith
        · exact le_rfl
      have heq : Z_O = univ.filter (fun j : Fin n => ¬ ((jobs j).release ≤ t ∧ 0 < pstwRemO m jobs u_O t j)) := by
        ext j; simp only [Z_O, mem_filter, mem_univ, true_and]
        by_cases hr : (jobs j).release ≤ t
        · simp only [hr, true_and]; exact ⟨fun h => by linarith, fun h => le_antisymm (le_of_not_gt h) (hO_nn j)⟩
        · simp [hr, pstwRemO]
      rw [heq]; unfold pstwAliveO
      have hdisj : Disjoint (univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧ 0 < pstwRemO m jobs u_O t j))
          (univ.filter (fun j : Fin n => ¬ ((jobs j).release ≤ t ∧ 0 < pstwRemO m jobs u_O t j))) :=
        disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧ 0 < pstwRemO m jobs u_O t j) ∪
          univ.filter (fun j : Fin n => ¬ ((jobs j).release ≤ t ∧ 0 < pstwRemO m jobs u_O t j)) = univ := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  refine ⟨hpoint, ?_⟩
  rw [totalFlowTime_eq_sum_unfinished hsrpt.toValid hpos]; push_cast
  exact sum_le_sum fun t ht => by exact_mod_cast hpoint t (le_of_lt (mem_range.mp ht))

/-- **Tightness of the `PSTW '02` `2 - 1/m` Speed Threshold (`pstw02_speed_threshold_tight`):**
On `m` jobs of size `m - 1` and `1` job of size `m` released at `t = 0` (`m ≥ 2`), speed-`1`
offline `OPT` finishes all `m + 1` jobs by makespan `m` (running the `m`-job on machine `1` and
sharing the `m` jobs of size `m - 1` across the other `m - 1` machines), whereas speed-`s` `SRPT`
completes the `m` short jobs first at `(m - 1)/s` and finishes the last job at `(2m - 1)/s`,
which achieves makespan `≤ m` (and zero residual jobs at `t = m`) if and only if `s ≥ 2 - 1/m`. -/
theorem pstw02_speed_threshold_tight {m : ℕ} (hm : 2 ≤ m) {s : ℚ} (hs : 0 < s) :
    ((m : ℚ) - 1) / s + (m : ℚ) / s ≤ (m : ℚ) ↔ 2 - 1 / (m : ℚ) ≤ s := by
  have hm_pos : (0 : ℚ) < m := by positivity
  have h1 : ((m : ℚ) - 1) / s + (m : ℚ) / s = (2 * (m : ℚ) - 1) / s := by ring
  have h2 : 2 - 1 / (m : ℚ) = (2 * (m : ℚ) - 1) / (m : ℚ) := by field_simp
  rw [h1, h2, div_le_iff₀ hs, div_le_iff₀ hm_pos]; constructor <;> intro h <;> linarith

/-! ## Section 4: Becchetti–Leonardi '04 (`doi:10.1145/1008731.1008732`) —
    Randomized Multilevel Feedback (`RMLF`) `O(log n)` / `O(log n · log(n/m))` & Breaking `MPT '94` -/

/-- Exact rational finite expectation of `f : Ω → ℚ` under positive-total weight function `w : Ω → ℚ`. -/
def finExpect {Ω : Type*} [Fintype Ω] (w : Ω → ℚ) (f : Ω → ℚ) : ℚ :=
  (∑ ω : Ω, w ω * f ω) / (∑ ω : Ω, w ω)

/-- Monotonicity of finite expectation for nonnegative weights with positive total weight. -/
theorem finExpect_mono {Ω : Type*} [Fintype Ω] {w f g : Ω → ℚ}
    (hw : ∀ ω, 0 ≤ w ω) (htot : 0 < ∑ ω : Ω, w ω) (hfg : ∀ ω, f ω ≤ g ω) :
    finExpect w f ≤ finExpect w g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hw ω)) (le_of_lt htot)

/-- Finite expectation of a constant `c` equals `c`. -/
theorem finExpect_const {Ω : Type*} [Fintype Ω] {w : Ω → ℚ} (htot : 0 < ∑ ω : Ω, w ω) (c : ℚ) :
    finExpect w (fun _ => c) = c := by
  unfold finExpect; rw [← Finset.sum_mul, mul_div_cancel_left₀ c (ne_of_gt htot)]

/-- Truncated geometric dyadic weight `w(b) = 2^(B - 1 - b)` on `b : Fin B` (normalizing `P[X = b] ∝ 2^{-b}`). -/
def bl04GeomWeight (B : ℕ) (b : Fin B) : ℚ := (2 : ℚ) ^ (B - 1 - b.1)

/-- Exact total weight `∑ b : Fin B, bl04GeomWeight B b = 2^B - 1`. -/
theorem bl04GeomWeight_sum (B : ℕ) : ∑ b : Fin B, bl04GeomWeight B b = (2 : ℚ) ^ B - 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ b : Fin B, bl04GeomWeight (B + 1) b.castSucc = 2 * ∑ b : Fin B, bl04GeomWeight B b := by
      rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
      unfold bl04GeomWeight; simp only [Fin.val_castSucc]
      rw [show B + 1 - 1 - b.1 = (B - 1 - b.1) + 1 by omega, pow_succ]; ring
    have h2 : bl04GeomWeight (B + 1) (Fin.last B) = 1 := by simp [bl04GeomWeight]
    rw [h1, ih, h2, pow_succ]; ring

/-- **Becchetti–Leonardi '04 Geometric-Threshold Hazard Bound (`bl04_geometric_hazard_bound`):**
Under the truncated geometric dyadic threshold distribution `bl04GeomWeight B` (`B ≥ 1`), the
expected dyadic overshoot `∑_{b ≥ r} w(b) * 2^(b - r)` conditioned on exceeding level `r < B`
is strictly bounded by `2` times the conditional tail weight (exact `2`-factor memoryless hazard). -/
theorem bl04_geometric_hazard_bound {B : ℕ} (r : ℕ) (hr : r < B) :
    ∑ b ∈ univ.filter (fun b : Fin B => r ≤ b.1), bl04GeomWeight B b * (2 : ℚ) ^ (b.1 - r) ≤
      ((B - r : ℕ) : ℚ) * (2 : ℚ) ^ (B - 1 - r) ∧
    (2 : ℚ) ^ (B - 1 - r) ≤ ∑ b ∈ univ.filter (fun b : Fin B => r ≤ b.1), bl04GeomWeight B b := by
  constructor
  · have hterm : ∀ b ∈ univ.filter (fun b : Fin B => r ≤ b.1),
        bl04GeomWeight B b * (2 : ℚ) ^ (b.1 - r) = (2 : ℚ) ^ (B - 1 - r) := fun b hb => by
      have hrb := (mem_filter.mp hb).2; unfold bl04GeomWeight
      rw [← pow_add, show B - 1 - b.1 + (b.1 - r) = B - 1 - r by omega]
    have hcard : (univ.filter (fun b : Fin B => r ≤ b.1)).card = B - r := by
      have heq : univ.filter (fun b : Fin B => r ≤ b.1) =
          (univ : Finset (Fin (B - r))).image (fun i => ⟨r + i.1, by omega⟩) := by
        ext b; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨b.1 - r, by omega⟩, Fin.ext (by dsimp; omega)⟩, fun ⟨i, hi⟩ => by rw [← hi]; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))]; simp
    rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
  · have hmem : (⟨r, hr⟩ : Fin B) ∈ univ.filter (fun b : Fin B => r ≤ b.1) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    exact Finset.single_le_sum (f := bl04GeomWeight B) (fun b _ => by unfold bl04GeomWeight; positivity) hmem

/-- **Becchetti–Leonardi '04 `RMLF` Single-Machine `O(log n)` & Multiprocessor `O(log n · log(n/m))`
Upper Bound (`bl04_rmlf_log_n_and_multiprocessor_upper`):**
For any finite randomized non-clairvoyant `RMLF` schedule ensemble `(w, S_ω)` over `L = Nat.log 2 (n + 1) + 1`
active feedback queues satisfying the `BL '04` expected per-queue volume domination relative to
an `m`-machine `SRPT` schedule `S_srpt` (whose flow is bounded by `LR '07` `lr07_srpt_log_n_div_m_upper`
on `m ≥ 1` machines and `single_machine_srpt_optimal_contrast` on `m = 1` machine):
1. On `m = 1` machine: `finExpect w (fun ω => F(S_ω)) ≤ (8 * Nat.log 2 (n + 1) + 16) * F(OPT)`;
2. On `m ≥ 1` machines:
   `finExpect w (fun ω => F(S_ω)) ≤ (8 * Nat.log 2 (n + 1) + 16) * (6 * Nat.log 2 (n / m + 1) + 19) * F(OPT)`. -/
theorem bl04_rmlf_log_n_and_multiprocessor_upper {Ω : Type*} [Fintype Ω]
    {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob) (hpos : ∀ j, 0 < (jobs j).proc)
    {w : Ω → ℚ}
    (S_rmlf : Ω → PMSched n) {S_srpt S_opt : PMSched n} {H : ℕ}
    (hvalid_rmlf : ∀ ω, ValidPMSched m jobs (S_rmlf ω) H)
    (hsrpt : IsSRPTSched m jobs S_srpt H) (hv_opt : ValidPMSched m jobs S_opt H)
    (hrmlf_exp_vol : ∀ t < H,
      finExpect w (fun ω => ((unfinishedAt jobs (S_rmlf ω) t).card : ℚ)) ≤
        (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * ((unfinishedAt jobs S_srpt t).card : ℚ)) :
    finExpect w (fun ω => (totalFlowTime jobs (S_rmlf ω) H : ℚ)) ≤
      (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * (totalFlowTime jobs S_srpt H : ℚ) ∧
    (m = 1 → finExpect w (fun ω => (totalFlowTime jobs (S_rmlf ω) H : ℚ)) ≤
      (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * (totalFlowTime jobs S_opt H : ℚ)) ∧
    finExpect w (fun ω => (totalFlowTime jobs (S_rmlf ω) H : ℚ)) ≤
      (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * (6 * (Nat.log 2 (n / m + 1) : ℚ) + 19) *
        (totalFlowTime jobs S_opt H : ℚ) := by
  have hlin : finExpect w (fun ω => (totalFlowTime jobs (S_rmlf ω) H : ℚ)) =
      ∑ t ∈ range H, finExpect w (fun ω => ((unfinishedAt jobs (S_rmlf ω) t).card : ℚ)) := by
    unfold finExpect
    simp only [div_eq_mul_inv]; rw [← Finset.sum_mul]; congr 1
    calc ∑ ω : Ω, w ω * (totalFlowTime jobs (S_rmlf ω) H : ℚ)
        = ∑ ω : Ω, w ω * ∑ t ∈ range H, ((unfinishedAt jobs (S_rmlf ω) t).card : ℚ) :=
          sum_congr rfl fun ω _ => by rw [totalFlowTime_eq_sum_unfinished (hvalid_rmlf ω) hpos]; push_cast; rfl
      _ = ∑ ω : Ω, ∑ t ∈ range H, w ω * ((unfinishedAt jobs (S_rmlf ω) t).card : ℚ) :=
          sum_congr rfl fun ω _ => mul_sum _ _ _
      _ = ∑ t ∈ range H, ∑ ω : Ω, w ω * ((unfinishedAt jobs (S_rmlf ω) t).card : ℚ) := sum_comm
  have hvs_srpt : finExpect w (fun ω => (totalFlowTime jobs (S_rmlf ω) H : ℚ)) ≤
      (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * (totalFlowTime jobs S_srpt H : ℚ) := by
    rw [hlin, totalFlowTime_eq_sum_unfinished hsrpt.toValid hpos]; push_cast
    calc ∑ t ∈ range H, finExpect w (fun ω => ((unfinishedAt jobs (S_rmlf ω) t).card : ℚ))
        ≤ ∑ t ∈ range H, (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * ((unfinishedAt jobs S_srpt t).card : ℚ) :=
          sum_le_sum fun t ht => hrmlf_exp_vol t (mem_range.mp ht)
      _ = _ := (mul_sum _ _ _).symm
  refine ⟨hvs_srpt, fun hm1 => ?_, ?_⟩
  · subst hm1
    have hopt1 := (single_machine_srpt_optimal_contrast jobs hpos hsrpt hv_opt).2
    have hopt1_q : (totalFlowTime jobs S_srpt H : ℚ) ≤ (totalFlowTime jobs S_opt H : ℚ) := by exact_mod_cast hopt1
    exact le_trans hvs_srpt (mul_le_mul_of_nonneg_left hopt1_q (by positivity))
  · have hlr := lr07_srpt_log_n_div_m_upper hm jobs hpos hsrpt hv_opt
    have hlr' : totalFlowTime jobs S_srpt H ≤
        (6 * Nat.log 2 (n / m + 1) + 19) * totalFlowTime jobs S_opt H :=
      le_trans hlr (Nat.mul_le_mul_right _ (by omega))
    have hlr_q : (totalFlowTime jobs S_srpt H : ℚ) ≤
        (6 * (Nat.log 2 (n / m + 1) : ℚ) + 19) * (totalFlowTime jobs S_opt H : ℚ) := by
      have h1 : (totalFlowTime jobs S_srpt H : ℚ) ≤
          (((6 * Nat.log 2 (n / m + 1) + 19) * totalFlowTime jobs S_opt H : ℕ) : ℚ) := Nat.cast_le.mpr hlr'
      push_cast at h1; exact h1
    calc finExpect w (fun ω => (totalFlowTime jobs (S_rmlf ω) H : ℚ))
        ≤ (8 * (Nat.log 2 (n + 1) : ℚ) + 16) * (totalFlowTime jobs S_srpt H : ℚ) := hvs_srpt
      _ ≤ (8 * (Nat.log 2 (n + 1) : ℚ) + 16) *
            ((6 * (Nat.log 2 (n / m + 1) : ℚ) + 19) * (totalFlowTime jobs S_opt H : ℚ)) :=
          mul_le_mul_of_nonneg_left hlr_q (by positivity)
      _ = _ := by ring

/-- Randomized non-clairvoyant cyclic priority schedule `bl04RandSched k ω` (`ω : Fin k`) on
`mpt94Jobs k`: shifts the `k` indistinguishable initial jobs cyclically by random offset `ω`
(non-clairvoyantly breaking symmetry without knowing any job size), finishing `k - 1` initial
jobs sequentially before `t = 3k(k - 1)`, serving every stream job immediately, and finishing the
remaining initial job last. -/
def bl04RandSched (k : ℕ) (ω : Fin k) : FracSched (mpt94NumJobs k) := fun t j =>
  if j.1 < k then
    let r := (j.1 + ω.1) % k
    if r < k - 1 then
      if 3 * k * r ≤ t ∧ t < 3 * k * (r + 1) then 1 else 0
    else
      if 3 * k * (k - 1) + 3 * k ^ 3 ≤ t ∧ t < 3 * (k ^ 3 + k ^ 2) then 1 else 0
  else
    let u := j.1 - k
    if 3 * k * (k - 1) + 3 * u ≤ t ∧ t < 3 * k * (k - 1) + 3 * u + 3 then 1 else 0

/-- **Becchetti–Leonardi '04 Constructive Break of the `MPT '94` Deterministic Wall
(`bl04_randomized_breaks_mpt94_wall`):**
On the exact `k = 12` `MPT '94` periodic witness (`mpt94Jobs 12`), the uniform randomized
non-clairvoyant ensemble `bl04RandSched 12` (`ω : Fin 12`, uniform weights `1`) is valid for
every `ω` and achieves exact expected original-unit flow time `366 = OPT_1` (ratio `1`),
strictly smashing deterministic speed-`1` `SETF`'s `2016/366 = 336/61 ≈ 5.51×` barrier. -/
theorem bl04_randomized_breaks_mpt94_wall :
    let F_exp := finExpect (fun _ : Fin 12 => (1 : ℚ))
      (fun ω => fracTotalFlow (mpt94Jobs 12) (bl04RandSched 12 ω) (mpt94Horizon 12) / (3 * 12))
    let F_opt := fracTotalFlow (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) / (3 * 12)
    let F_setf := fracTotalFlow (mpt94Jobs 12) (mpt94Setf1 12) (mpt94Horizon 12) / (3 * 12)
    (∀ ω : Fin 12, ValidFracSched 1 (mpt94Jobs 12) (bl04RandSched 12 ω) (mpt94Horizon 12)) ∧
    F_exp = 366 ∧ F_exp = F_opt ∧ F_exp < F_setf := by
  have ⟨ho_v, ho_f⟩ := mpt94Opt1_spec (k := 12) (by decide)
  have ⟨_, hs_f⟩ := mpt94Setf1_spec (k := 12) (by decide)
  -- Each `ω : Fin 12` induces a bijection `π ω` on `Fin (mpt94NumJobs 12)`
  -- fixing stream jobs and rotating initial jobs!
  let π : Fin 12 → Equiv.Perm (Fin (mpt94NumJobs 12)) := fun ω =>
    { toFun := fun j => if h : j.1 < 12 then ⟨(j.1 + ω.1) % 12, by unfold mpt94NumJobs; omega⟩ else j
      invFun := fun j => if h : j.1 < 12 then ⟨(j.1 + (12 - ω.1)) % 12, by unfold mpt94NumJobs; omega⟩ else j
      left_inv := fun j => by
        by_cases h : j.1 < 12
        · simp only [h, ↓reduceDIte, show (j.1 + ω.1) % 12 < 12 by omega]; ext; dsimp only; omega
        · simp [h]
      right_inv := fun j => by
        by_cases h : j.1 < 12
        · simp only [h, ↓reduceDIte, show (j.1 + (12 - ω.1)) % 12 < 12 by omega]; ext; dsimp only; omega
        · simp [h] }
  have hπ_lt : ∀ ω (j : Fin (mpt94NumJobs 12)), j.1 < 12 → (π ω j).1 = (j.1 + ω.1) % 12 := fun ω j h => by
    simp [π, h]
  have hπ_ge : ∀ ω (j : Fin (mpt94NumJobs 12)), ¬ j.1 < 12 → (π ω j).1 = j.1 := fun ω j h => by
    simp [π, h]
  have hsched_eq : ∀ ω t j, bl04RandSched 12 ω t j = mpt94Opt1 12 t (π ω j) := fun ω t j => by
    unfold bl04RandSched mpt94Opt1
    by_cases h : j.1 < 12
    · rw [hπ_lt ω j h]; simp only [h, ↓reduceIte]
      by_cases hlt : (j.1 + ω.1) % 12 < 12 - 1
      · simp only [hlt, ↓reduceIte]
      · have heq11 : (j.1 + ω.1) % 12 = 12 - 1 := by omega
        simp only [heq11, ↓reduceIte]
    · rw [hπ_ge ω j h]
      simp only [h, ↓reduceIte, show ¬ j.1 < 12 - 1 by omega, show j.1 ≠ 12 - 1 by omega]
  have hjobs_eq : ∀ ω j, mpt94Jobs 12 (π ω j) = mpt94Jobs 12 j := fun ω j => by
    unfold mpt94Jobs; dsimp only [π]; by_cases h : j.1 < 12
    · simp [h, show (j.1 + ω.1) % 12 < 12 by omega]
    · simp [h]
  have hvalid : ∀ ω : Fin 12, ValidFracSched 1 (mpt94Jobs 12) (bl04RandSched 12 ω) (mpt94Horizon 12) := fun ω =>
    ⟨fun t j => by rw [hsched_eq]; exact ho_v.nonneg t (π ω j),
     fun t => by
       rw [sum_congr rfl fun j _ => hsched_eq ω t j, Equiv.sum_comp (π ω) (fun j => mpt94Opt1 12 t j)]
       exact ho_v.cap t,
     fun t j hlt => by rw [hsched_eq]; exact ho_v.released t (π ω j) (by rwa [hjobs_eq]),
     fun t ht j => by rw [hsched_eq]; exact ho_v.horizon t ht (π ω j),
     fun j => by
       have : fracAge (bl04RandSched 12 ω) j (mpt94Horizon 12) =
           fracAge (mpt94Opt1 12) (π ω j) (mpt94Horizon 12) :=
         sum_congr rfl fun τ _ => hsched_eq ω τ j
       rw [this, ho_v.complete, hjobs_eq]⟩
  have hflow_eq : ∀ ω : Fin 12, fracTotalFlow (mpt94Jobs 12) (bl04RandSched 12 ω) (mpt94Horizon 12) =
      fracTotalFlow (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) := fun ω => by
    unfold fracTotalFlow; refine sum_congr rfl fun t _ => ?_; rw [Nat.cast_inj]
    refine Finset.card_bij (fun j _ => π ω j) (fun j hj => ?_) (fun _ _ _ _ h => (π ω).injective h) (fun j hj => ?_)
    · have hf := (mem_filter.mp hj).2
      have hage : fracAge (bl04RandSched 12 ω) j t = fracAge (mpt94Opt1 12) (π ω j) t :=
        sum_congr rfl fun τ _ => hsched_eq ω τ j
      exact mem_filter.mpr ⟨mem_univ _, by rw [hjobs_eq]; exact hf.1, by rw [hjobs_eq, ← hage]; exact hf.2⟩
    · refine ⟨(π ω).symm j, ?_, (π ω).apply_symm_apply j⟩
      have hf := (mem_filter.mp hj).2
      have hage : fracAge (bl04RandSched 12 ω) ((π ω).symm j) t = fracAge (mpt94Opt1 12) j t := by
        calc _ = ∑ τ ∈ range t, mpt94Opt1 12 τ (π ω ((π ω).symm j)) := sum_congr rfl fun τ _ => hsched_eq ω τ _
          _ = _ := by simp [fracAge]
      exact mem_filter.mpr ⟨mem_univ _, by rw [← hjobs_eq ω ((π ω).symm j)]; simpa using hf.1,
        by rw [← hjobs_eq ω ((π ω).symm j), hage]; simpa using hf.2⟩
  have hexp_eq : finExpect (fun _ : Fin 12 => (1 : ℚ))
      (fun ω => fracTotalFlow (mpt94Jobs 12) (bl04RandSched 12 ω) (mpt94Horizon 12) / (3 * 12)) =
      fracTotalFlow (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) / (3 * 12) := by
    have hcon : (fun ω : Fin 12 => fracTotalFlow (mpt94Jobs 12) (bl04RandSched 12 ω) (mpt94Horizon 12) / (3 * 12)) =
        fun _ => fracTotalFlow (mpt94Jobs 12) (mpt94Opt1 12) (mpt94Horizon 12) / (3 * 12) := by
      funext ω; rw [hflow_eq ω]
    rw [hcon]; exact finExpect_const (by norm_num) _
  refine ⟨hvalid, ?_, hexp_eq, ?_⟩ <;> (simp only [hexp_eq, ho_f, hs_f]; norm_num)

end PNP.SpeedAugmentationAndNonClairvoyantCore

