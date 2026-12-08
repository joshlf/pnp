/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-!
# Multiprocessor `SRPT` Flow Time, Non-Migratory Dispatch, & Preemptive/Parallel `NP`-Completeness

1. **Discrete-Time Preemptive Multiprocessor Model & `m = 1` `SRPT` Contrast (`Section 1`):**
   Defines `FlowJob`, `PMSched`, `ValidPMSched`, `NonMigratoryPMSched`, `IsSRPTSched`, and
   executable `srptRun`; proves `totalFlowTime_eq_sum_unfinished` and `single_machine_srpt_optimal_contrast`.
   **Prior-Art Credit & Deduction:** Single-machine preemptive `SRPT` optimality (`Schrage '68`) was
   previously mechanized in `facebookresearch/atlas-lean` (`2ad3174227de761d00a1151ad6bd8703c5eaef53`,
   `CSLibExt/Scheduling/SingleMachine/Preemptive.lean`); we credit and deduct it as prior art and
   include it solely as the baseline contrast for `m ≥ 2`.
2. **Leonardi–Raz '07 Tight `Θ(log(min(n/m, P)))` Multiprocessor `SRPT` Analysis (`Section 2`):**
   S. Leonardi & D. Raz, *J. Comput. System Sci.* **73**(6):875–891, 2007
   (`doi:10.1016/j.jcss.2006.10.018`). Proves the `m = 2` break (`16 + 3k > 16 + 2k`, `lr07_m2_srpt_break`),
   exact cascade checkpoints `53/34 → 193/106 → 334/161 → 845129/236194 > 7/2` (`lr07_cascade_exact_checkpoints`),
   general `Ω(log(min(n/m, P)))` lower bound (`lr07_cascade_general_lower_bound`), and matching
   `O(log(min(n/m, P)))` upper bound (`srpt_volume_le_opt_add_mx`, `lr07_srpt_log_min_upper`).
3. **Awerbuch–Azar–Leonardi–Regev '02 Non-Migratory Dispatch (`Section 3`):**
   B. Awerbuch, Y. Azar, S. Leonardi, & O. Regev, *SIAM J. Comput.* **31**(5):1370–1382, 2002
   (`doi:10.1137/s009753970037446x`). Constructs immediate dispatch + local `SRPT` (`aalr02Sched`),
   proving zero migration (`NonMigratoryPMSched`) and `O(log(min(n, P)))` flow (`aalr02_non_migratory_log_min_upper`).
4. **Labetoulle–Lawler–Lenstra–Rinnooy Kan '84 Strong `NP`-Completeness (`Section 4`):**
   J. Labetoulle, E. L. Lawler, J. K. Lenstra, & A. H. G. Rinnooy Kan, in *Progress in Combinatorial
   Optimization*, Academic Press, pp. 245–261, 1984 (`doi:10.1016/b978-0-12-566780-7.50020-9`).
   Discharges `facebookresearch/atlas-lean` `PreemptiveWeightedCompletionTimeWithReleaseTimesWanted.lean`
   (`1 | r_j, pmtn | ∑ w_j C_j`, `lllrk84_3sat_to_pwcr_strong_np_complete`) and
   `ParallelProcessorTotalFlowTimeWanted.lean` (`P | r_j | ∑ F_j`, `lllrk84_3sat_to_pptf_strong_np_complete`).
-/

namespace PNP.MultiprocessorSRPTFlowTimeCore
open Finset (mem_filter mem_Ico mem_range mem_univ mem_singleton mem_insert mem_union mem_biUnion mem_inter mem_sdiff
  mem_union_left mem_union_right disjoint_left disjoint_filter_filter disjoint_singleton disjoint_singleton_left
  disjoint_singleton_right disjoint_sdiff_inter sdiff_union_inter sum_congr sum_le_sum sum_le_sum_of_subset
  sum_add_distrib mul_sum sum_union sum_comm sum_filter sum_range_succ sum_range_add sum_boole sum_const sum_insert
  sum_ite_mem sum_biUnion card_le_card card_eq_sum_ones card_pos card_union_of_disjoint card_biUnion card_biUnion_le
  card_insert_of_notMem card_pair card_singleton card_range card_empty card_eq_zero card_union_le card_le_two
  card_sdiff_add_card_inter card_filter card_image_of_injective filter_union filter_singleton filter_empty add_sum_erase
  le_sup sup_le sup_singleton not_nonempty_iff_eq_empty eq_empty_iff_forall_notMem sdiff_eq_empty_iff_subset
  eq_of_subset_of_card_le Ico range univ)

open PNP.GJ78StrongNP
open scoped BigOperators
private theorem pow2_pos (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by decide)
private theorem pow3_pos (n : ℕ) : 0 < 3 ^ n := Nat.pow_pos (by decide)
private theorem pow2_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
private theorem pow3_le {a b : ℕ} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) h
private theorem pow3_succ_mul (n : ℕ) : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ, Nat.mul_comm]
private theorem pow2_succ_mul (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
private theorem rat_two_pow_pos (n : ℕ) : (0 : ℚ) < (2 : ℚ) ^ n := pow_pos (by decide) n
private theorem rat_two_pow_ne (n : ℕ) : (2 : ℚ) ^ n ≠ 0 := ne_of_gt (rat_two_pow_pos n)
private theorem sum_card_eq_sum_filter {α β : Type*} [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α → Finset β) (hsub : ∀ a ∈ S, f a ⊆ U) :
    ∑ a ∈ S, (f a).card = ∑ b ∈ U, (S.filter (fun a => b ∈ f a)).card := by
  have h1 : ∑ a ∈ S, (f a).card = ∑ a ∈ S, ∑ b ∈ U, if b ∈ f a then 1 else 0 :=
    sum_congr rfl fun a ha => by rw [card_eq_sum_ones, sum_ite_mem, Finset.inter_eq_right.mpr (hsub a ha)]
  rw [h1, sum_comm]; exact sum_congr rfl fun b _ => by rw [card_eq_sum_ones, sum_filter]
private theorem Ico_filter_lt_card (a b t : ℕ) :
    ((Ico a b).filter (· < t)).card = if t ≤ a then 0 else min t b - a := by
  rw [show (Ico a b).filter (· < t) = Ico a (min t b) by
    ext x; simp only [mem_filter, mem_Ico]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.1, lt_min h2 h1.2⟩,
      fun h => ⟨⟨h.1, (lt_min_iff.mp h.2).2⟩, (lt_min_iff.mp h.2).1⟩⟩, Nat.card_Ico]
  split_ifs with h <;> [exact Nat.sub_eq_zero_of_le (le_trans (min_le_left t b) h); rfl]
private theorem Ico_filter_lt_card_sub (a b t : ℕ) :
    ((Ico a b).filter (· < t)).card = if t ≤ a then 0 else min (t - a) (b - a) := by
  rw [Ico_filter_lt_card]; split_ifs with h <;>
    [rfl; (rcases le_total t b with htb | htb <;> simp only [min_eq_left, min_eq_right, htb, Nat.sub_le_sub_right _ a])]
private theorem ico_win_zero {a w t : ℕ} (h : t ≤ a) :
    (if t ≤ a then 0 else min (t - a) w) = 0 := by simp only [h, ↓reduceIte]
private theorem ico_win_full {a w t : ℕ} (h : a + w ≤ t) :
    (if t ≤ a then 0 else min (t - a) w) = w := by
  by_cases hta : t ≤ a <;>
    [(simp only [hta, ↓reduceIte]; omega); simp only [hta, ↓reduceIte, min_eq_right (by omega : w ≤ t - a)]]
private theorem ico_win_mid {a w t : ℕ} (h1 : a < t) (h2 : t - a ≤ w) :
    (if t ≤ a then 0 else min (t - a) w) = t - a := by
  simp only [Nat.not_le_of_lt h1, ↓reduceIte, min_eq_left h2]

/-! ## Section 1: Discrete-Time Preemptive Multiprocessor Model & `m = 1` `SRPT` Contrast -/
/-- A discrete-time scheduling job with integer release time `release` and processing time `proc`. -/
structure FlowJob where
  -- Release time `r_j ∈ ℕ`.
  release : ℕ
  -- Processing time `p_j ∈ ℕ` (positive for well-formed instances).
  proc : ℕ
  deriving DecidableEq, Repr
/-- A discrete-time preemptive multiprocessor schedule `S : ℕ → Finset (Fin n)`:
`S t` is the set of jobs executing during unit time slot `[t, t + 1)`. -/
abbrev PMSched (n : ℕ) := ℕ → Finset (Fin n)
/-- Validity of a preemptive `m`-machine schedule `S` over horizon `H`:
at most `m` jobs run per slot, no job runs before release, no job runs at or after `H`,
and every job `j` receives exactly `(jobs j).proc` unit slots of service. -/
structure ValidPMSched {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (S : PMSched n) (H : ℕ) : Prop where
  -- At most `m` machines run simultaneously in any time slot.
  card_le : ∀ t, (S t).card ≤ m
  -- Every job executing at slot `t` has already been released.
  released : ∀ t, ∀ j ∈ S t, (jobs j).release ≤ t
  -- All work finishes strictly before horizon `H`.
  horizon : ∀ t, H ≤ t → S t = ∅
  -- Every job `j` executes in exactly `(jobs j).proc` slots before `H`.
  complete : ∀ j, ((range H).filter (fun t => j ∈ S t)).card = (jobs j).proc
/-- A non-migratory `m`-machine schedule: each job `j` is permanently assigned to machine
`assign j : Fin m`, and at most one job assigned to each machine executes in any slot `t`. -/
structure NonMigratoryPMSched {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob)
    (assign : Fin n → Fin m) (S : PMSched n) (H : ℕ) : Prop where
  -- At most one job assigned to machine `i` executes during slot `t`.
  machine_cap : ∀ t (i : Fin m), ((S t).filter (fun j => assign j = i)).card ≤ 1
  -- Every job executing at slot `t` has already been released.
  released : ∀ t, ∀ j ∈ S t, (jobs j).release ≤ t
  -- All work finishes strictly before horizon `H`.
  horizon : ∀ t, H ≤ t → S t = ∅
  -- Every job `j` executes in exactly `(jobs j).proc` slots before `H`.
  complete : ∀ j, ((range H).filter (fun t => j ∈ S t)).card = (jobs j).proc
/-- Every non-migratory schedule is in particular a valid preemptive `m`-machine schedule. -/
theorem NonMigratoryPMSched.toValid {n m : ℕ} {jobs : Fin n → FlowJob}
    {assign : Fin n → Fin m} {S : PMSched n} {H : ℕ}
    (h : NonMigratoryPMSched m jobs assign S H) : ValidPMSched m jobs S H where
  card_le t := by
    have hpart : (S t).card = ∑ i : Fin m, ((S t).filter (fun j => assign j = i)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := assign) (s := S t) (t := (univ : Finset (Fin m)))
        (fun _ _ => mem_univ _))
    rw [hpart]; exact le_trans (sum_le_sum fun i _ => h.machine_cap t i)
      (by simp only [sum_const, Finset.card_fin, smul_eq_mul, mul_one, le_refl])
  released := h.released; horizon := h.horizon; complete := h.complete
/-- Cumulative processing received by job `j` strictly before time `t` under schedule `S`. -/
def workDone {n : ℕ} (S : PMSched n) (j : Fin n) (t : ℕ) : ℕ := ((range t).filter (fun u => j ∈ S u)).card
/-- Remaining processing time of job `j` at time `t` under schedule `S`. -/
def remTime {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (j : Fin n) (t : ℕ) : ℕ := (jobs j).proc - workDone S j t
/-- Set of released, unfinished jobs at time `t` under schedule `S`. -/
def unfinishedAt {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (t : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => (jobs j).release ≤ t ∧ 0 < remTime jobs S j t)
/-- Completion time of job `j` under schedule `S` within horizon `H`:
one plus the last unit slot in which `j` runs (`0` if `j` never runs). -/
def completionTime {n : ℕ} (S : PMSched n) (H : ℕ) (j : Fin n) : ℕ := ((range H).filter (fun u => j ∈ S u)).sup id + 1
/-- Flow time `C_j - r_j` of job `j` under schedule `S` within horizon `H`. -/
def flowTime {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (H : ℕ) (j : Fin n) : ℕ :=
  completionTime S H j - (jobs j).release
/-- Total flow time `∑_j (C_j - r_j)` of schedule `S` within horizon `H`. -/
def totalFlowTime {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (H : ℕ) : ℕ := ∑ j : Fin n, flowTime jobs S H j
/-- Step update of `workDone` from `t` to `t + 1`. -/
theorem workDone_succ {n : ℕ} (S : PMSched n) (j : Fin n) (t : ℕ) :
    workDone S j (t + 1) = workDone S j t + if j ∈ S t then 1 else 0 := by
  unfold workDone; rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · rfl
/-- `workDone` is monotonically non-decreasing in time. -/
theorem workDone_mono {n : ℕ} (S : PMSched n) (j : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    workDone S j t₁ ≤ workDone S j t₂ := card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
/-- `workDone` is zero before a job's release time under any valid schedule. -/
theorem workDone_eq_zero_of_le_release {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) (j : Fin n) {t : ℕ} (ht : t ≤ (jobs j).release) : workDone S j t = 0 := by
  unfold workDone; rw [card_eq_zero, Finset.filter_eq_empty_iff]; intro u hu hj
  have hru := hv.released u j hj; rw [mem_range] at hu; omega
/-- For any valid schedule, `workDone S j t ≤ (jobs j).proc` for every time `t`. -/
theorem workDone_le_proc {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) (j : Fin n) (t : ℕ) : workDone S j t ≤ (jobs j).proc := by
  rw [← hv.complete j]; unfold workDone; refine card_le_card fun u hu => ?_
  simp only [mem_filter, mem_range] at hu ⊢; refine ⟨?_, hu.2⟩; by_contra hge
  have hempty := hv.horizon u (Nat.le_of_not_lt hge); rw [hempty] at hu; exact Finset.notMem_empty j hu.2
/-- Step update of `remTime` from `t` to `t + 1`. -/
theorem remTime_succ {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (j : Fin n) (t : ℕ) :
    remTime jobs S j (t + 1) = remTime jobs S j t - if j ∈ S t then 1 else 0 := by
  unfold remTime; rw [workDone_succ]; omega
/-- Membership characterization for `unfinishedAt`. -/
theorem mem_unfinishedAt_iff {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (t : ℕ) (j : Fin n) :
    j ∈ unfinishedAt jobs S t ↔ (jobs j).release ≤ t ∧ 0 < remTime jobs S j t := by simp [unfinishedAt]
/-- `remTime` is monotonically non-increasing in time. -/
theorem remTime_antitone {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (j : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    remTime jobs S j t₂ ≤ remTime jobs S j t₁ := Nat.sub_le_sub_left (workDone_mono S j h) _
/-- If a job executes at slot `t`, then it is unfinished at time `t` (`remTime > 0`). -/
theorem mem_unfinishedAt_of_mem_sched {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) {t : ℕ} {j : Fin n} (hj : j ∈ S t) : j ∈ unfinishedAt jobs S t := by
  rw [mem_unfinishedAt_iff]; refine ⟨hv.released t j hj, ?_⟩
  have hle := workDone_le_proc hv j (t + 1); rw [workDone_succ] at hle; simp only [hj, ↓reduceIte] at hle
  unfold remTime; omega
/-- Characterization of when a job `j` with `0 < (jobs j).proc` is unfinished at time `t`:
precisely when `(jobs j).release ≤ t ∧ t < completionTime S H j`. -/
theorem mem_unfinishedAt_iff_release_le_lt_completion {n m : ℕ} {jobs : Fin n → FlowJob}
    {S : PMSched n} {H : ℕ} (hv : ValidPMSched m jobs S H) (j : Fin n) (hpos : 0 < (jobs j).proc) (t : ℕ) :
    j ∈ unfinishedAt jobs S t ↔ (jobs j).release ≤ t ∧ t < completionTime S H j := by
  let T : Finset ℕ := (range H).filter (fun u => j ∈ S u)
  have hTcard : T.card = (jobs j).proc := hv.complete j; have hTne : T.Nonempty := card_pos.mp (by omega)
  have hsup_mem : T.sup id ∈ T := by
    have hmax := Finset.max'_mem T hTne
    rw [le_antisymm (sup_le fun u hu => Finset.le_max' T u hu) (le_sup (f := id) hmax)]; exact hmax
  have hcomp_eq : completionTime S H j = T.sup id + 1 := rfl; rw [mem_unfinishedAt_iff, hcomp_eq]; unfold remTime
  constructor
  · rintro ⟨hr, hrem⟩; refine ⟨hr, ?_⟩; by_contra hge
    have hsub : T ⊆ (range t).filter (fun u => j ∈ S u) := fun u hu => by
      have : u ≤ T.sup id := le_sup (f := id) hu
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hu).2⟩
    have hle : (jobs j).proc ≤ workDone S j t := (by rw [← hTcard]; exact card_le_card hsub); omega
  · rintro ⟨hr, hlt⟩; refine ⟨hr, ?_⟩; have hssub : (range t).filter (fun u => j ∈ S u) ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun u hu => ?_, fun heq => ?_⟩
      · have huf := mem_filter.mp hu; refine mem_filter.mpr ⟨mem_range.mpr ?_, huf.2⟩; by_contra hH
        have hempty := hv.horizon u (Nat.le_of_not_lt hH); rw [hempty] at huf; exact Finset.notMem_empty j huf.2
      · have hmem : T.sup id ∈ (range t).filter (fun u => j ∈ S u) := by rw [heq]; exact hsup_mem
        have hlt_sup := mem_range.mp (mem_filter.mp hmem).1; omega
    have hlt_card : workDone S j t < (jobs j).proc := (by rw [← hTcard]; exact Finset.card_lt_card hssub); omega
/-- Under a valid schedule with positive processing times, `completionTime S H j ≤ H` and
`(jobs j).release + (jobs j).proc ≤ completionTime S H j`. -/
theorem completionTime_bounds {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) (j : Fin n) (hpos : 0 < (jobs j).proc) :
    (jobs j).release + (jobs j).proc ≤ completionTime S H j ∧ completionTime S H j ≤ H := by
  let T : Finset ℕ := (range H).filter (fun u => j ∈ S u)
  have hTcard : T.card = (jobs j).proc := hv.complete j; have hTne : T.Nonempty := card_pos.mp (by omega)
  have hsup_lt : T.sup id < H := by
    have hmax := Finset.max'_mem T hTne
    rw [le_antisymm (sup_le fun u hu => Finset.le_max' T u hu) (le_sup (f := id) hmax)]
    exact mem_range.mp (mem_filter.mp hmax).1
  have hcard_le : (jobs j).proc ≤ (Ico (jobs j).release (T.sup id + 1)).card := by
    rw [← hTcard]; exact card_le_card fun u hu => mem_Ico.mpr
      ⟨hv.released u j (mem_filter.mp hu).2, Nat.lt_succ_of_le (le_sup (f := id) hu)⟩
  rw [Nat.card_Ico] at hcard_le; have hcomp_eq : completionTime S H j = T.sup id + 1 := rfl; rw [hcomp_eq]; omega
/-- **Fundamental Flow-Time Identity (`totalFlowTime_eq_sum_unfinished`):** For any valid schedule `S` with positive
processing times, total flow time equals `∑ t ∈ range H, |unfinishedAt jobs S t|`. -/
theorem totalFlowTime_eq_sum_unfinished {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) (hpos : ∀ j, 0 < (jobs j).proc) :
    totalFlowTime jobs S H = ∑ t ∈ range H, (unfinishedAt jobs S t).card := by
  unfold totalFlowTime; rw [sum_card_eq_sum_filter (range H) univ (unfinishedAt jobs S) (fun _ _ _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_; have hcb := completionTime_bounds hv j (hpos j)
  rw [show (range H).filter (fun t => j ∈ unfinishedAt jobs S t) = Ico (jobs j).release (completionTime S H j) by
    ext t; simp only [mem_filter, mem_range, mem_Ico, mem_unfinishedAt_iff_release_le_lt_completion hv j (hpos j) t]
    omega, Nat.card_Ico]; rfl
/-- Every valid schedule incurs total flow time at least the sum of all job processing times. -/
theorem sum_proc_le_totalFlowTime {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) (hpos : ∀ j, 0 < (jobs j).proc) :
    ∑ j : Fin n, (jobs j).proc ≤ totalFlowTime jobs S H :=
  sum_le_sum fun j _ => by have := completionTime_bounds hv j (hpos j); unfold flowTime; omega
/-- Total processing work performed across all slots `t < H` equals `∑ j, (jobs j).proc`. -/
theorem sum_sched_card_eq_sum_proc {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S H) : ∑ t ∈ range H, (S t).card = ∑ j : Fin n, (jobs j).proc := by
  rw [sum_card_eq_sum_filter (range H) univ S (fun _ _ _ _ => mem_univ _)]
  exact sum_congr rfl fun j _ => hv.complete j
/-- Specification of an `m`-machine Shortest Remaining Processing Time (`SRPT`) schedule:
valid, work-conserving (`|S t| = min m |unfinishedAt t|`), and strictly preferring jobs with
smaller remaining processing time at every slot `t < H`. -/
structure IsSRPTSched {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (S : PMSched n) (H : ℕ) : Prop
    extends ValidPMSched m jobs S H where
  -- Work conservation: all `m` machines run whenever at least `m` jobs are unfinished.
  work_conserving : ∀ t < H, (S t).card = min m (unfinishedAt jobs S t).card
  -- SRPT priority: every executing job has remaining time `≤` every waiting unfinished job.
  priority : ∀ t < H, ∀ j ∈ S t, ∀ k ∈ unfinishedAt jobs S t, k ∉ S t → remTime jobs S j t ≤ remTime jobs S k t
/-- Projection from `IsSRPTSched` to `ValidPMSched`. -/
abbrev IsSRPTSched.toValid {n m : ℕ} {jobs : Fin n → FlowJob} {S : PMSched n} {H : ℕ}
    (h : IsSRPTSched m jobs S H) : ValidPMSched m jobs S H := h.toValidPMSched
/-- Lexicographic order `(rem a, a.1) ≤ (rem b, b.1)` used for deterministic `SRPT` sorting. -/
def srptRel {n : ℕ} (rem : Fin n → ℕ) (a b : Fin n) : Prop := rem a < rem b ∨ (rem a = rem b ∧ a.1 ≤ b.1)
/-- Decidability of `srptRel`. -/
instance srptRel_decidable {n : ℕ} (rem : Fin n → ℕ) : DecidableRel (srptRel rem) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))
/-- Transitivity of `srptRel`. -/
instance srptRel_trans {n : ℕ} (rem : Fin n → ℕ) : IsTrans (Fin n) (srptRel rem) where
  trans _ _ _ h1 h2 := by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩ <;>
      first | exact Or.inl (lt_trans h1 h2) | exact Or.inl (e2 ▸ h1) | exact Or.inl (e1.symm ▸ h2) |
        exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩
/-- Antisymmetry of `srptRel`. -/
instance srptRel_antisymm {n : ℕ} (rem : Fin n → ℕ) : Std.Antisymm (srptRel rem) where
  antisymm a b h1 h2 := by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩ <;>
      [omega; omega; omega; exact Fin.ext (le_antisymm l1 l2)]
/-- Totality of `srptRel`. -/
instance srptRel_total {n : ℕ} (rem : Fin n → ℕ) : Std.Total (srptRel rem) where
  total a b := by
    by_cases h1 : rem a < rem b
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : rem b < rem a
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : a.1 ≤ b.1
        · exact Or.inl (Or.inr ⟨by omega, h3⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
/-- Choose up to `m` active jobs with smallest `(rem j, j.1)` lexicographically. -/
def srptPick {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (rem : Fin n → ℕ) (t : ℕ) : Finset (Fin n) :=
  let active : Finset (Fin n) := univ.filter (fun j => (jobs j).release ≤ t ∧ 0 < rem j)
  ((active.sort (srptRel rem)).take m).toFinset
/-- Constructive executable `SRPT` state transition returning `(remaining times, running set)`
at each time step `t`. -/
def srptExec {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) : ℕ → (Fin n → ℕ) × Finset (Fin n)
  | 0 => let rem0 : Fin n → ℕ := fun j => (jobs j).proc; (rem0, srptPick m jobs rem0 0)
  | t + 1 =>
    let prev := srptExec m jobs t; let remNext : Fin n → ℕ := fun j => if j ∈ prev.2 then prev.1 j - 1 else prev.1 j
    (remNext, srptPick m jobs remNext (t + 1))
/-- Canonical executable `SRPT` schedule `srptRun m jobs H t`. -/
def srptRun {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (H : ℕ) : PMSched n :=
  fun t => if t < H then (srptExec m jobs t).2 else ∅
/-- Key properties of `srptPick`: subset of active jobs, exact cardinality `min m |active|`,
and strict remaining-time priority over all unpicked active jobs. -/
theorem srptPick_spec {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (rem : Fin n → ℕ) (t : ℕ) :
    let active := univ.filter (fun j => (jobs j).release ≤ t ∧ 0 < rem j); srptPick m jobs rem t ⊆ active ∧
    (srptPick m jobs rem t).card = min m active.card ∧
    (∀ j ∈ srptPick m jobs rem t, ∀ k ∈ active, k ∉ srptPick m jobs rem t → rem j ≤ rem k) := by
  intro active; let sorted := active.sort (srptRel rem); have hnodup : sorted.Nodup := active.sort_nodup (srptRel rem)
  have hlen : sorted.length = active.card := active.length_sort (srptRel rem)
  have hmem : ∀ x, x ∈ sorted ↔ x ∈ active := fun x => active.mem_sort (srptRel rem)
  have htake_nodup : (sorted.take m).Nodup := hnodup.take
  have hpick_eq : srptPick m jobs rem t = (sorted.take m).toFinset := rfl; refine ⟨?_, ?_, ?_⟩
  · intro j hj; rw [hpick_eq, List.mem_toFinset] at hj; exact (hmem j).mp (List.mem_of_mem_take hj)
  · rw [hpick_eq, List.toFinset_card_of_nodup htake_nodup, List.length_take, hlen]
  · intro j hj k hk hkn; rw [hpick_eq, List.mem_toFinset] at hj hkn; have hk_sorted : k ∈ sorted := (hmem k).mpr hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj; obtain ⟨idx, hidx, hkeq⟩ := List.mem_iff_getElem.mp hk_sorted
    have hilt : i < m := by rw [List.length_take] at hi; omega
    have hi_sorted : i < sorted.length := (by rw [List.length_take] at hi; omega); have hidx_ge : m ≤ idx := by
      by_contra hlt; have hlt' : idx < m := Nat.lt_of_not_ge hlt; apply hkn
      rw [← hkeq, List.mem_iff_getElem]; exact ⟨idx, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
    have hpair := active.pairwise_sort (srptRel rem)
    have hrel : srptRel rem (sorted[i]'hi_sorted) (sorted[idx]'hidx) :=
      List.pairwise_iff_getElem.mp hpair i idx hi_sorted hidx (by omega)
    rw [List.getElem_take, hkeq] at *; rcases hrel with hlt_r | ⟨heq_r, _⟩
    · exact le_of_lt hlt_r
    · exact le_of_eq heq_r
/-- State invariant: for `t ≤ H`, `(srptExec m jobs t).1 j` equals `remTime jobs (srptRun m jobs H) j t`. -/
theorem srptExec_fst_eq_remTime {n : ℕ} (m : ℕ) (jobs : Fin n → FlowJob) (H : ℕ) :
    ∀ t ≤ H, ∀ j : Fin n, (srptExec m jobs t).1 j = remTime jobs (srptRun m jobs H) j t := by
  intro t ht; induction t with
  | zero => intro j; simp [srptExec, remTime, workDone]
  | succ t ih =>
    intro j; have hprev := ih (by omega) j; have hrun_t : srptRun m jobs H t = (srptExec m jobs t).2 := by
      simp [srptRun, show t < H by omega]
    have hpick_sub := (srptPick_spec m jobs (srptExec m jobs t).1 t).1
    have hrem_pos : j ∈ (srptExec m jobs t).2 → 0 < (srptExec m jobs t).1 j := by
      intro hj; have hj' : j ∈ srptPick m jobs (srptExec m jobs t).1 t := by cases t <;> exact hj
      exact (mem_filter.mp (hpick_sub hj')).2.2
    simp only [srptExec, remTime, workDone_succ, hrun_t]; rw [hprev] at hrem_pos ⊢; unfold remTime at hrem_pos ⊢
    split_ifs with hj <;> [ (have := hrem_pos hj; omega); simp ]
/-- Existence of a valid `IsSRPTSched` schedule (`srptRun`) whenever `m ≥ 1` and horizon `H` is
at least `max_j r_j + ∑_j p_j`. -/
theorem srptRun_isSRPTSched {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (jobs : Fin n → FlowJob) (H : ℕ)
    (hH : ∀ j, (jobs j).release + ∑ k : Fin n, (jobs k).proc ≤ H) : IsSRPTSched m jobs (srptRun m jobs H) H := by
  have hspec : ∀ t < H, srptRun m jobs H t ⊆ unfinishedAt jobs (srptRun m jobs H) t ∧
      (srptRun m jobs H t).card = min m (unfinishedAt jobs (srptRun m jobs H) t).card ∧
      (∀ j ∈ srptRun m jobs H t, ∀ k ∈ unfinishedAt jobs (srptRun m jobs H) t, k ∉ srptRun m jobs H t →
        remTime jobs (srptRun m jobs H) j t ≤ remTime jobs (srptRun m jobs H) k t) := by
    intro t ht; have hrem_eq : (srptExec m jobs t).1 = fun j => remTime jobs (srptRun m jobs H) j t := by
      funext j; exact srptExec_fst_eq_remTime m jobs H t (le_of_lt ht) j
    have hrun : srptRun m jobs H t = srptPick m jobs (srptExec m jobs t).1 t := by
      simp only [srptRun, ht, ↓reduceIte]; cases t <;> rfl
    have hsp := srptPick_spec m jobs (srptExec m jobs t).1 t; rw [← hrun, hrem_eq] at hsp; exact hsp
  have hcard : ∀ t, (srptRun m jobs H t).card ≤ m := fun t => by
    by_cases ht : t < H <;> [ (rw [(hspec t ht).2.1]; exact min_le_left _ _); simp [srptRun, ht] ]
  have hrel : ∀ t, ∀ j ∈ srptRun m jobs H t, (jobs j).release ≤ t := fun t j hj => by
    by_cases ht : t < H <;> [exact ((mem_unfinishedAt_iff _ _ _ _).mp ((hspec t ht).1 hj)).1; simp [srptRun, ht] at hj]
  have hhor : ∀ t, H ≤ t → srptRun m jobs H t = ∅ := fun t ht => by simp [srptRun, show ¬ t < H by omega]
  have hwd_le : ∀ t ≤ H, ∀ j, workDone (srptRun m jobs H) j t ≤ (jobs j).proc := by
    intro t ht; induction t with
    | zero => intro j; simp [workDone]
    | succ t ih =>
      intro j; have hprev := ih (by omega) j; rw [workDone_succ]; split_ifs with hj <;>
        [ (have hp := ((mem_unfinishedAt_iff _ _ _ _).mp ((hspec t (by omega)).1 hj)).2
           unfold remTime at hp; omega); omega ]
  have hcomp : ∀ j, ((range H).filter (fun t => j ∈ srptRun m jobs H t)).card = (jobs j).proc := by
    intro j; change workDone (srptRun m jobs H) j H = (jobs j).proc; have hle := hwd_le H le_rfl j; by_contra hne
    have hlt : workDone (srptRun m jobs H) j H < (jobs j).proc := by omega
    have hbusy : ∀ t, (jobs j).release ≤ t → t < H → 1 ≤ (srptRun m jobs H t).card := by
      intro t hrt ht; have hj_unf : j ∈ unfinishedAt jobs (srptRun m jobs H) t := by
        rw [mem_unfinishedAt_iff]; unfold remTime; have hmono := workDone_mono (srptRun m jobs H) j (le_of_lt ht)
        exact ⟨hrt, by omega⟩
      have hpos_u : 1 ≤ (unfinishedAt jobs (srptRun m jobs H) t).card := card_pos.mpr ⟨j, hj_unf⟩
      rw [(hspec t ht).2.1]; omega
    have hsum_busy : H - (jobs j).release ≤ ∑ t ∈ range H, (srptRun m jobs H t).card := by
      have hsub : Ico (jobs j).release H ⊆ range H := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
      rw [← Nat.card_Ico (jobs j).release H, card_eq_sum_ones]
      exact le_trans (sum_le_sum fun t ht => hbusy t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2) (sum_le_sum_of_subset hsub)
    have hsum_wd : ∑ t ∈ range H, (srptRun m jobs H t).card = ∑ k : Fin n, workDone (srptRun m jobs H) k H := by
      rw [sum_card_eq_sum_filter (range H) univ (srptRun m jobs H) (fun _ _ _ _ => mem_univ _)]; rfl
    have hsum_lt : ∑ k : Fin n, workDone (srptRun m jobs H) k H < ∑ k : Fin n, (jobs k).proc :=
      Finset.sum_lt_sum (fun k _ => hwd_le H le_rfl k) ⟨j, mem_univ j, hlt⟩
    have hHj := hH j; omega
  exact ⟨⟨hcard, hrel, hhor, hcomp⟩, fun t ht => (hspec t ht).2.1, fun t ht => (hspec t ht).2.2⟩

/-! ### Section 1B: Single-Machine `SRPT` Optimality Contrast (`m = 1`, Prior-Art Credit to `atlas-lean`) -/
/-- Effective remaining-time vector of released jobs at time `t` (unreleased jobs masked to `0`). -/
def releasedRem {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (t : ℕ) (j : Fin n) : ℕ :=
  if (jobs j).release ≤ t then remTime jobs S j t else 0
/-- Single-machine `SRPT` subset-sum majorization invariant: at every time `t ≤ H` and every
subset `A ⊆ Fin n`, there exists `W ⊆ Fin n` with `W.card = A.card` and
`∑ j ∈ W, releasedRem jobs S_srpt t j ≤ ∑ j ∈ A, releasedRem jobs S t j`. -/
theorem single_machine_srpt_subset_majorization {n : ℕ} (jobs : Fin n → FlowJob) {S_srpt S : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched 1 jobs S_srpt H) (hv : ValidPMSched 1 jobs S H) :
    ∀ t ≤ H, ∀ A : Finset (Fin n), ∃ W : Finset (Fin n), W.card = A.card ∧
    ∑ j ∈ W, releasedRem jobs S_srpt t j ≤ ∑ j ∈ A, releasedRem jobs S t j := by
  intro t ht; induction t with
  | zero =>
    intro A; refine ⟨A, rfl, le_of_eq (sum_congr rfl fun j _ => ?_)⟩; simp [releasedRem, remTime, workDone]
  | succ t ih =>
    intro A; let A_new := A.filter (fun j => (jobs j).release = t + 1)
    let A_old := A.filter (fun j => (jobs j).release ≠ t + 1)
    let N : Finset (Fin n) := univ.filter (fun j => (jobs j).release = t + 1)
    have hdisj : Disjoint A_old A_new := disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hunion : A_old ∪ A_new = A := by
      ext j; simp only [mem_union, mem_filter, A_old, A_new]; by_cases h : (jobs j).release = t + 1 <;> simp [h]
    have hA_new_sub : A_new ⊆ N := fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2⟩
    have hA_old_disj : Disjoint A_old N := disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
    let vR : Fin n → ℕ := fun j => if (jobs j).release ≤ t then remTime jobs S_srpt j (t + 1) else 0
    let vO : Fin n → ℕ := fun j => if (jobs j).release ≤ t then remTime jobs S j (t + 1) else 0
    obtain ⟨Q, hQcard, hQsum⟩ := ih (by omega) (A_old ∪ N); rw [card_union_of_disjoint hA_old_disj] at hQcard
    have hN0 : ∑ j ∈ N, releasedRem jobs S t j = 0 := Finset.sum_eq_zero fun j hj => by
      have hrj : (jobs j).release = t + 1 := (mem_filter.mp hj).2
      simp [releasedRem, show ¬ (jobs j).release ≤ t by omega]
    rw [sum_union hA_old_disj, hN0, add_zero] at hQsum
    have hQ'_ex : ∃ Q' : Finset (Fin n), Q'.card = A_old.card + N.card ∧ ∑ j ∈ Q', vR j ≤ ∑ j ∈ A_old, vO j := by
      by_cases hzero : ∑ j ∈ Q, releasedRem jobs S_srpt t j = 0
      · refine ⟨Q, hQcard, le_trans (le_of_eq (Finset.sum_eq_zero fun j hj => ?_)) (Nat.zero_le _)⟩
        have hj0 := (Finset.sum_eq_zero_iff.mp hzero) j hj; by_cases hrj : (jobs j).release ≤ t
        · have hrem0 : remTime jobs S_srpt j t = 0 := by simpa [releasedRem, hrj] using hj0
          simp only [vR, hrj, ↓reduceIte]
          exact Nat.le_zero.mp (hrem0 ▸ remTime_antitone jobs S_srpt j (Nat.le_succ t))
        · simp [vR, hrj]
      · obtain ⟨j₁, hj₁Q, hj₁pos⟩ : ∃ j₁ ∈ Q, 0 < releasedRem jobs S_srpt t j₁ := by
          by_contra hall; exact hzero (Finset.sum_eq_zero fun j hj =>
            Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hp => hall ⟨j, hj, hp⟩))
        have hj₁_rel : (jobs j₁).release ≤ t := by
          simp only [releasedRem] at hj₁pos; split_ifs at hj₁pos with h; exact h; omega
        have hj₁_unf : j₁ ∈ unfinishedAt jobs S_srpt t := by
          rw [mem_unfinishedAt_iff]; simp only [releasedRem, hj₁_rel, ↓reduceIte] at hj₁pos; exact ⟨hj₁_rel, hj₁pos⟩
        have hrun_card : (S_srpt t).card = 1 := by
          rw [hsrpt.work_conserving t (by omega)]; have := card_pos.mpr ⟨j₁, hj₁_unf⟩; omega
        obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hrun_card; have hj₀_mem : j₀ ∈ S_srpt t := by rw [hj₀_eq]; simp
        have ⟨hj₀_rel, hj₀_pos⟩ :=
          (mem_unfinishedAt_iff _ _ _ _).mp (mem_unfinishedAt_of_mem_sched hsrpt.toValid hj₀_mem)
        obtain ⟨Q', hQ'card, hj₀Q', hQ'sum⟩ : ∃ Q' : Finset (Fin n), Q'.card = A_old.card + N.card ∧ j₀ ∈ Q' ∧
            ∑ j ∈ Q', releasedRem jobs S_srpt t j ≤ ∑ j ∈ Q, releasedRem jobs S_srpt t j := by
          by_cases hj₀Q : j₀ ∈ Q
          · exact ⟨Q, hQcard, hj₀Q, le_rfl⟩
          · have hprio := hsrpt.priority t (by omega) j₀ hj₀_mem j₁ hj₁_unf
              (by rw [hj₀_eq, mem_singleton]; intro h; exact hj₀Q (h ▸ hj₁Q))
            let Q' := insert j₀ (Q.erase j₁)
            have hj₀_ne : j₀ ∉ Q.erase j₁ := fun h => hj₀Q (Finset.mem_of_mem_erase h)
            have hcardQ' : Q'.card = A_old.card + N.card := by
              rw [card_insert_of_notMem hj₀_ne, Finset.card_erase_of_mem hj₁Q, hQcard]
              have := card_pos.mpr ⟨j₁, hj₁Q⟩; omega
            refine ⟨Q', hcardQ', Finset.mem_insert_self _ _, ?_⟩; rw [sum_insert hj₀_ne]
            have := add_sum_erase Q (releasedRem jobs S_srpt t) hj₁Q
            have : releasedRem jobs S_srpt t j₀ ≤ releasedRem jobs S_srpt t j₁ := by
              simp only [releasedRem, hj₀_rel, hj₁_rel, ↓reduceIte]; exact hprio
            omega
        have hvR_drop : ∑ j ∈ Q', vR j + 1 ≤ ∑ j ∈ Q', releasedRem jobs S_srpt t j := by
          have hstrict : vR j₀ + 1 = releasedRem jobs S_srpt t j₀ := by
            simp only [vR, releasedRem, hj₀_rel, ↓reduceIte, remTime_succ, hj₀_mem]; omega
          have h1 := add_sum_erase Q' vR hj₀Q'; have h2 := add_sum_erase Q' (releasedRem jobs S_srpt t) hj₀Q'
          have h3 : ∑ j ∈ Q'.erase j₀, vR j ≤ ∑ j ∈ Q'.erase j₀, releasedRem jobs S_srpt t j :=
            sum_le_sum fun j _ => by
              simp only [vR, releasedRem]; split_ifs
              · exact remTime_antitone jobs S_srpt j (Nat.le_succ t)
              · exact le_rfl
          omega
        have hO_drop : ∑ j ∈ A_old, releasedRem jobs S t j ≤ (∑ j ∈ A_old, vO j) + 1 := by
          have hs1 : ∑ j ∈ A_old, releasedRem jobs S t j ≤
              ∑ j ∈ A_old, (vO j + if j ∈ S t then 1 else 0) := sum_le_sum fun j _ => by
            simp only [vO, releasedRem]; split_ifs with h1 h2
            · rw [remTime_succ]; simp only [h2, ↓reduceIte]; exact Nat.le_add_of_sub_le le_rfl
            · rw [remTime_succ]; simp only [h2, ↓reduceIte, Nat.sub_zero, Nat.add_zero, le_refl]
            · exact Nat.zero_le _
            · exact Nat.zero_le _
          rw [sum_add_distrib, sum_boole, Nat.cast_id] at hs1; exact le_trans hs1 (Nat.add_le_add_left
            (le_trans (card_le_card fun j hj => (mem_filter.mp hj).2) (hv.card_le t)) _)
        exact ⟨Q', hQ'card, by omega⟩
    rcases hQ'_ex with ⟨Q', hQ'card, hQ'v⟩; have hQ'diff : A_old.card ≤ (Q' \ N).card := by
      have := card_sdiff_add_card_inter Q' N
      have := card_le_card (Finset.inter_subset_right (s₁ := Q') (s₂ := N)); omega
    obtain ⟨W₀, hW₀sub, hW₀card⟩ := Finset.exists_subset_card_eq hQ'diff
    have hW₀_disj_N : Disjoint W₀ N := Finset.disjoint_of_subset_left hW₀sub Finset.sdiff_disjoint
    have hW₀_disj_Anew : Disjoint W₀ A_new := Finset.disjoint_of_subset_right hA_new_sub hW₀_disj_N
    have hpiece_old : ∀ (T : PMSched n) (j : Fin n), (jobs j).release ≠ t + 1 →
        releasedRem jobs T (t + 1) j = if (jobs j).release ≤ t then remTime jobs T j (t + 1) else 0 := fun T j hne => by
      simp only [releasedRem]; by_cases hle : (jobs j).release ≤ t
      · simp [hle, show (jobs j).release ≤ t + 1 by omega]
      · simp [hle, show ¬ (jobs j).release ≤ t + 1 by omega]
    refine ⟨W₀ ∪ A_new, ?_, ?_⟩
    · rw [card_union_of_disjoint hW₀_disj_Anew, hW₀card, ← card_union_of_disjoint hdisj, hunion]
    · rw [sum_union hW₀_disj_Anew, ← hunion, sum_union hdisj]
      have h1 : ∑ j ∈ W₀, releasedRem jobs S_srpt (t + 1) j = ∑ j ∈ W₀, vR j :=
        sum_congr rfl fun j hj => hpiece_old S_srpt j (fun h => disjoint_left.mp hW₀_disj_N hj (by simp [N, h]))
      have h2 : ∑ j ∈ A_old, vO j = ∑ j ∈ A_old, releasedRem jobs S (t + 1) j :=
        sum_congr rfl fun j hj => (hpiece_old S j (mem_filter.mp hj).2).symm
      have h3 : ∑ j ∈ A_new, releasedRem jobs S_srpt (t + 1) j = ∑ j ∈ A_new, releasedRem jobs S (t + 1) j :=
        sum_congr rfl fun j hj => by
          have hrj : (jobs j).release = t + 1 := (mem_filter.mp hj).2
          simp only [releasedRem, hrj, le_refl, ↓reduceIte, remTime,
            workDone_eq_zero_of_le_release hsrpt.toValid j (le_of_eq hrj.symm),
            workDone_eq_zero_of_le_release hv j (le_of_eq hrj.symm)]
      have h4 : ∑ j ∈ W₀, vR j ≤ ∑ j ∈ Q', vR j := sum_le_sum_of_subset (Finset.Subset.trans hW₀sub Finset.sdiff_subset)
      omega
/-- **Single-Machine `SRPT` Optimality Contrast (`single_machine_srpt_optimal_contrast`):** On `m = 1` machine,
every `SRPT` schedule `S_srpt` simultaneously minimizes the number of unfinished jobs at every time `t` and
therefore minimizes total flow time over all valid preemptive single-machine schedules (`Schrage '68`, strictly
credited & deducted as prior art from `atlas-lean` `CSLibExt/Scheduling/SingleMachine/Preemptive.lean`). -/
theorem single_machine_srpt_optimal_contrast {n : ℕ} (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {S_srpt S : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched 1 jobs S_srpt H) (hv : ValidPMSched 1 jobs S H) :
    (∀ t ≤ H, (unfinishedAt jobs S_srpt t).card ≤ (unfinishedAt jobs S t).card) ∧
    totalFlowTime jobs S_srpt H ≤ totalFlowTime jobs S H := by
  have hpoint : ∀ t ≤ H, (unfinishedAt jobs S_srpt t).card ≤ (unfinishedAt jobs S t).card := by
    intro t ht; let Z_S := univ.filter (fun j : Fin n => releasedRem jobs S t j = 0)
    obtain ⟨W, hWcard, hWsum⟩ := single_machine_srpt_subset_majorization jobs hsrpt hv t ht Z_S
    have hZ0 : ∑ j ∈ Z_S, releasedRem jobs S t j = 0 := Finset.sum_eq_zero fun j hj => (mem_filter.mp hj).2
    have hW_sub : W ⊆ univ.filter (fun j : Fin n => releasedRem jobs S_srpt t j = 0) :=
      fun j hj => mem_filter.mpr ⟨mem_univ j, (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hZ0 ▸ hWsum))) j hj⟩
    have hZ_le := hWcard ▸ card_le_card hW_sub; have hcomp : ∀ (T : PMSched n), (unfinishedAt jobs T t).card +
        (univ.filter (fun j : Fin n => releasedRem jobs T t j = 0)).card = n := fun T => by
      have hEq : unfinishedAt jobs T t = univ.filter (fun j : Fin n => ¬ releasedRem jobs T t j = 0) := by
        ext j; rw [mem_unfinishedAt_iff, mem_filter]; simp only [mem_univ, true_and, releasedRem]
        by_cases hr : (jobs j).release ≤ t <;> [ (simp only [hr, ↓reduceIte, true_and]; omega); simp [hr] ]
      rw [hEq, add_comm]; simpa using Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n))) (p := fun j => releasedRem jobs T t j = 0)
    have := hcomp S_srpt; have := hcomp S; dsimp only [Z_S] at hZ_le; omega
  refine ⟨hpoint, ?_⟩
  rw [totalFlowTime_eq_sum_unfinished hsrpt.toValid hpos, totalFlowTime_eq_sum_unfinished hv hpos]
  exact sum_le_sum fun t ht => hpoint t (le_of_lt (mem_range.mp ht))

/-! ## Section 2: Leonardi–Raz '07 (`doi:10.1016/j.jcss.2006.10.018`) — `m = 2` Break, Tight Cascade,
    and Matching `O(log(min(n/m, P)))` Upper Bound -/
/-- Construct a discrete-time schedule from an explicit per-job slot assignment `slots : Fin n → Finset ℕ`. -/
def schedOfSlots {n : ℕ} (slots : Fin n → Finset ℕ) : PMSched n := fun t => univ.filter (fun j => t ∈ slots j)
/-- Membership characterization for `schedOfSlots`. -/
theorem mem_schedOfSlots {n : ℕ} (slots : Fin n → Finset ℕ) (t : ℕ) (j : Fin n) :
    j ∈ schedOfSlots slots t ↔ t ∈ slots j := by
  simp [schedOfSlots]
/-- Under `schedOfSlots slots`, the set of slots before `H` where job `j` runs equals `slots j`
whenever `slots j ⊆ Finset.range H`. -/
theorem schedOfSlots_filter_range {n : ℕ} (slots : Fin n → Finset ℕ) (H : ℕ) (j : Fin n)
    (hsub : slots j ⊆ range H) : (range H).filter (fun t => j ∈ schedOfSlots slots t) = slots j := by
  ext t; simp only [mem_filter, mem_range, mem_schedOfSlots]
  exact ⟨fun h => h.2, fun ht => ⟨mem_range.mp (hsub ht), ht⟩⟩
/-- Under `schedOfSlots slots`, `workDone` equals the count of slots strictly before `t`. -/
theorem workDone_schedOfSlots {n : ℕ} (slots : Fin n → Finset ℕ) (j : Fin n) (t : ℕ) :
    workDone (schedOfSlots slots) j t = ((slots j).filter (· < t)).card := by
  unfold workDone; congr 1; ext u; simp [mem_schedOfSlots, and_comm]
/-- Under `schedOfSlots slots`, if `slots j ⊆ Finset.range H`, every slot in `slots j` is `< c`,
and `c - 1 ∈ slots j` (with `0 < c`), then `completionTime (schedOfSlots slots) H j = c`. -/
theorem completionTime_schedOfSlots_eq {n : ℕ} (slots : Fin n → Finset ℕ) (H : ℕ) (j : Fin n)
    (c : ℕ) (hc : 0 < c) (hsub : slots j ⊆ range H) (hlt : ∀ u ∈ slots j, u < c) (hmem : c - 1 ∈ slots j) :
    completionTime (schedOfSlots slots) H j = c := by
  unfold completionTime; rw [schedOfSlots_filter_range slots H j hsub]; have hsup : (slots j).sup id = c - 1 :=
    le_antisymm (sup_le fun u hu => by change u ≤ c - 1; have := hlt u hu; omega)
      (le_sup (f := id) hmem)
  omega

/-! ### Section 2A: `m = 2` `SRPT` Break Witness (`16 + 3k > 16 + 2k`) -/
/-- Leonardi–Raz '07 `m = 2` break instance (`3 + 2k` jobs): jobs `0, 1, 2` have `(r = 0, p = 4)`, and for each `u <
k`, jobs `3 + 2u` and `3 + 2u + 1` have `(r = 6 + u, p = 1)`. -/
def lr07BreakJobs (k : ℕ) (j : Fin (3 + 2 * k)) : FlowJob := if j.1 < 3 then ⟨0, 4⟩ else ⟨6 + (j.1 - 3) / 2, 1⟩
/-- Every job in `lr07BreakJobs k` has strictly positive processing time. -/
theorem lr07BreakJobs_pos (k : ℕ) (j : Fin (3 + 2 * k)) : 0 < (lr07BreakJobs k j).proc := by
  unfold lr07BreakJobs; split_ifs <;> dsimp only <;> omega
/-- Per-job slot assignment for the optimal `m = 2` schedule on `lr07BreakJobs k`. -/
def lr07BreakOptSlots (k : ℕ) (j : Fin (3 + 2 * k)) : Finset ℕ :=
  if j.1 = 0 then {0, 1, 2, 3}
  else if j.1 = 1 then {0, 1, 4, 5}
  else if j.1 = 2 then {2, 3, 4, 5}
  else {6 + (j.1 - 3) / 2}
/-- Optimal `m = 2` schedule on `lr07BreakJobs k` achieving total flow time `16 + 2k`. -/
abbrev lr07BreakOpt (k : ℕ) : PMSched (3 + 2 * k) := schedOfSlots (lr07BreakOptSlots k)
/-- Per-job slot assignment for the canonical `SRPT` schedule on `lr07BreakJobs k`. -/
def lr07BreakSrptSlots (k : ℕ) (j : Fin (3 + 2 * k)) : Finset ℕ :=
  if j.1 < 2 then {0, 1, 2, 3}
  else if j.1 = 2 then {4, 5, 6 + k, 7 + k}
  else {6 + (j.1 - 3) / 2}
/-- Canonical `SRPT` schedule on `lr07BreakJobs k` incurring exact total flow time `16 + 3k`. -/
abbrev lr07BreakSrpt (k : ℕ) : PMSched (3 + 2 * k) := schedOfSlots (lr07BreakSrptSlots k)
private theorem lr07BreakOptSlots_mem {k : ℕ} {j : Fin (3 + 2 * k)} {u : ℕ} (hu : u ∈ lr07BreakOptSlots k j) :
    (j.1 = 0 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3)) ∨ (j.1 = 1 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5)) ∨
    (j.1 = 2 ∧ (u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5)) ∨ (3 ≤ j.1 ∧ u = 6 + (j.1 - 3) / 2) := by
  unfold lr07BreakOptSlots at hu; split_ifs at hu with h0 h1 h2 <;> simp only [mem_insert, mem_singleton] at hu <;>
    [exact Or.inl ⟨h0, hu⟩; exact Or.inr (Or.inl ⟨h1, hu⟩);
      exact Or.inr (Or.inr (Or.inl ⟨h2, hu⟩)); exact Or.inr (Or.inr (Or.inr ⟨by omega, hu⟩))]
/-- Exact validity and total flow time `16 + 2k` of `lr07BreakOpt k`. -/
theorem lr07BreakOpt_valid_and_flow (k : ℕ) : ValidPMSched 2 (lr07BreakJobs k) (lr07BreakOpt k) (8 + k) ∧
    totalFlowTime (lr07BreakJobs k) (lr07BreakOpt k) (8 + k) = 16 + 2 * k := by
  have hsubH : ∀ j : Fin (3 + 2 * k), lr07BreakOptSlots k j ⊆ range (8 + k) := fun j u hu => by
    rw [mem_range]; rcases lr07BreakOptSlots_mem hu with h | h | h | h <;> omega
  have hv : ValidPMSched 2 (lr07BreakJobs k) (lr07BreakOpt k) (8 + k) := by
    refine ⟨fun t => ?_, fun t j hj => ?_, fun t ht => eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := mem_range.mp (hsubH j ((mem_schedOfSlots _ _ _).mp hj)); omega, fun j => ?_⟩
    · have hpair : ∀ a b : Fin (3 + 2 * k), (∀ j : Fin (3 + 2 * k), t ∈ lr07BreakOptSlots k j → j.1 = a.1 ∨ j.1 = b.1) →
          (lr07BreakOpt k t).card ≤ 2 := fun a b h => le_trans (card_le_card (t := {a, b}) fun j hj => by
        rcases h j ((mem_schedOfSlots _ _ _).mp hj) with h1 | h2 <;>
          [exact mem_insert.mpr (Or.inl (Fin.ext h1)); exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext h2)))])
        card_le_two
      by_cases ht2 : t < 2
      · exact hpair ⟨0, by omega⟩ ⟨1, by omega⟩ fun j hm => by
          dsimp only; rcases lr07BreakOptSlots_mem hm with h | h | h | h <;> omega
      · by_cases ht4 : t < 4
        · exact hpair ⟨0, by omega⟩ ⟨2, by omega⟩ fun j hm => by
            dsimp only; rcases lr07BreakOptSlots_mem hm with h | h | h | h <;> omega
        · by_cases ht6 : t < 6
          · exact hpair ⟨1, by omega⟩ ⟨2, by omega⟩ fun j hm => by
              dsimp only; rcases lr07BreakOptSlots_mem hm with h | h | h | h <;> omega
          · by_cases htk : t - 6 < k
            · exact hpair ⟨3 + 2 * (t - 6), by omega⟩ ⟨3 + 2 * (t - 6) + 1, by omega⟩ fun j hm => by
                dsimp only; rcases lr07BreakOptSlots_mem hm with h | h | h | h <;> omega
            · have hemp : lr07BreakOpt k t = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
                rcases lr07BreakOptSlots_mem ((mem_schedOfSlots _ _ _).mp hj) with h | h | h | h <;> omega
              simp [hemp]
    · rcases lr07BreakOptSlots_mem ((mem_schedOfSlots _ _ _).mp hj) with h | h | h | h <;>
        (unfold lr07BreakJobs; split_ifs <;> dsimp only <;> omega)
    · rw [schedOfSlots_filter_range _ _ _ (hsubH j)]; unfold lr07BreakOptSlots lr07BreakJobs
      by_cases h0 : j.1 = 0 <;> [simp [h0]; by_cases h1 : j.1 = 1 <;> [simp [h1];
        by_cases h2 : j.1 = 2 <;> [simp [h2]; simp [h0, h1, h2, show ¬ j.1 < 3 by omega]]]]
  refine ⟨hv, ?_⟩; unfold totalFlowTime flowTime; have hflow_j : ∀ j : Fin (3 + 2 * k),
      completionTime (lr07BreakOpt k) (8 + k) j - (lr07BreakJobs k j).release =
      if j.1 = 0 then 4 else if j.1 < 3 then 6 else 1 := fun j => by
    unfold completionTime; rw [schedOfSlots_filter_range _ _ _ (hsubH j)]; unfold lr07BreakOptSlots lr07BreakJobs
    by_cases h0 : j.1 = 0 <;> [simp [h0]; by_cases h1 : j.1 = 1 <;> [simp [h1];
      by_cases h2 : j.1 = 2 <;> [simp [h2]; simp [h0, h1, h2, show ¬ j.1 < 3 by omega]]]]
  rw [sum_congr rfl fun j _ => hflow_j j,
    Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 4 else if i < 3 then 6 else 1) (3 + 2 * k), sum_range_add]
  have h1 : ∑ i ∈ range 3, (if i = 0 then 4 else if i < 3 then 6 else 1) = 16 := by decide
  have h2 : ∑ i ∈ range (2 * k), (if 3 + i = 0 then 4 else if 3 + i < 3 then 6 else 1) = 2 * k := by rw [sum_congr
    rfl fun i _ => show (if 3 + i = 0 then 4 else if 3 + i < 3 then 6 else 1) = 1 by split_ifs <;> omega,
    sum_const, card_range, smul_eq_mul, mul_one]
  omega
private theorem lr07BreakSrptSlots_mem {k : ℕ} {j : Fin (3 + 2 * k)} {u : ℕ} (hu : u ∈ lr07BreakSrptSlots k j) :
    (j.1 < 2 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (j.1 = 2 ∧ (u = 4 ∨ u = 5 ∨ u = 6 + k ∨ u = 7 + k)) ∨
    (3 ≤ j.1 ∧ u = 6 + (j.1 - 3) / 2) := by
  unfold lr07BreakSrptSlots at hu; split_ifs at hu with h01 h2 <;> simp only [mem_insert, mem_singleton] at hu <;>
    [exact Or.inl ⟨h01, hu⟩; exact Or.inr (Or.inl ⟨h2, hu⟩); exact Or.inr (Or.inr ⟨by omega, hu⟩)]
/-- **Leonardi–Raz '07 `m = 2` `SRPT` Break Theorem (`lr07_m2_srpt_break`):**
On `lr07BreakJobs k` (`3 + 2k` jobs, `m = 2` machines):
1. `lr07BreakSrpt k` is a valid `IsSRPTSched 2` schedule with exact total flow time `16 + 3k`;
2. `lr07BreakOpt k` is a valid `m = 2` schedule with exact total flow time `16 + 2k`;
3. For every `k ≥ 1`, `SRPT` strictly exceeds `OPT` by `k` (`16 + 3k > 16 + 2k`), approaching `3/2`. -/
theorem lr07_m2_srpt_break (k : ℕ) : IsSRPTSched 2 (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) ∧
    totalFlowTime (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) = 16 + 3 * k ∧
    ValidPMSched 2 (lr07BreakJobs k) (lr07BreakOpt k) (8 + k) ∧
    totalFlowTime (lr07BreakJobs k) (lr07BreakOpt k) (8 + k) = 16 + 2 * k := by
  have hsubH : ∀ j : Fin (3 + 2 * k), lr07BreakSrptSlots k j ⊆ range (8 + k) := fun j u hu => by
    rw [mem_range]; rcases lr07BreakSrptSlots_mem hu with h | h | h <;> omega
  have hrun_eq : ∀ t < 8 + k, lr07BreakSrpt k t = if t < 4 then {⟨0, by omega⟩, ⟨1, by omega⟩}
        else if t < 6 then {⟨2, by omega⟩}
        else if _ : t - 6 < k then {⟨3 + 2 * (t - 6), by omega⟩, ⟨3 + 2 * (t - 6) + 1, by omega⟩}
        else {⟨2, by omega⟩} := fun t ht => by
    ext j; rw [mem_schedOfSlots]; constructor
    · intro hm; rcases lr07BreakSrptSlots_mem hm with h | h | h <;>
        (split_ifs <;> simp only [mem_insert, mem_singleton, Fin.ext_iff] <;> omega)
    · intro hm; unfold lr07BreakSrptSlots; split_ifs at hm ⊢ <;>
        (simp only [mem_insert, mem_singleton, Fin.ext_iff] at hm; simp only [mem_insert, mem_singleton]; omega)
  have hvalid : ValidPMSched 2 (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) := by
    refine ⟨fun t => ?_, fun t j hj => ?_, fun t ht => eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := mem_range.mp (hsubH j ((mem_schedOfSlots _ _ _).mp hj)); omega, fun j => ?_⟩
    · by_cases ht : t < 8 + k <;> [ (rw [hrun_eq t ht]; split_ifs <;> simp);
        simp [eq_empty_iff_forall_notMem.mpr fun j hj => ht (mem_range.mp (hsubH j ((mem_schedOfSlots _ _ _).mp hj)))]]
    · rcases lr07BreakSrptSlots_mem ((mem_schedOfSlots _ _ _).mp hj) with h | h | h <;>
        (unfold lr07BreakJobs; split_ifs <;> dsimp only <;> omega)
    · rw [schedOfSlots_filter_range _ _ _ (hsubH j)]; unfold lr07BreakSrptSlots lr07BreakJobs; by_cases h01 : j.1 < 2
      · simp [h01, show j.1 < 3 by omega]
      · by_cases h2 : j.1 = 2
        · simp only [h2, show ¬ (2 < 2) by decide, show 2 < 3 by decide, ↓reduceIte]
          rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_pair (by omega)]
        · simp [h01, h2, show ¬ j.1 < 3 by omega]
  have hwd : ∀ j (t : ℕ), workDone (lr07BreakSrpt k) j t = if j.1 < 2 then min t 4
      else if j.1 = 2 then if t ≤ 4 then 0 else if t ≤ 6 then t - 4 else if t ≤ 6 + k then 2 else min (t - (4 + k)) 4
      else if 6 + (j.1 - 3) / 2 < t then 1 else 0 := fun j t => by
    rw [workDone_schedOfSlots]; unfold lr07BreakSrptSlots; by_cases h01 : j.1 < 2
    · simp only [h01, ↓reduceIte]; rw [show ({0, 1, 2, 3} : Finset ℕ) = Ico 0 4 by decide,
        Ico_filter_lt_card_sub]; split_ifs <;> omega
    · by_cases h2 : j.1 = 2
      · simp only [h2, show ¬ (2 < 2) by decide, ↓reduceIte]
        rw [show ({4, 5, 6 + k, 7 + k} : Finset ℕ) = Ico 4 6 ∪ Ico (6 + k) (8 + k) by
          ext x; simp only [mem_insert, mem_singleton, mem_union, mem_Ico]; omega, filter_union,
          card_union_of_disjoint (disjoint_filter_filter (disjoint_left.mpr fun x h1 h2 => by
            rw [mem_Ico] at h1 h2; omega)), Ico_filter_lt_card, Ico_filter_lt_card]; split_ifs <;> omega
      · simp only [h01, h2, ↓reduceIte, filter_singleton]; split_ifs <;> simp
  have hu_only2 : ∀ t, ((4 ≤ t ∧ t < 6) ∨ (6 + k ≤ t ∧ t < 8 + k)) →
      unfinishedAt (lr07BreakJobs k) (lr07BreakSrpt k) t = {⟨2, by omega⟩} := fun t ht => by
    ext j; rw [mem_unfinishedAt_iff]; unfold remTime; rw [hwd]; unfold lr07BreakJobs
    simp only [mem_singleton, Fin.ext_iff]; by_cases hj2 : j.1 < 2
    · simp only [hj2, show j.1 < 3 by omega, ↓reduceIte]; omega
    · by_cases hj2e : j.1 = 2
      · simp only [hj2e, show ¬ (2 < 2) by decide, show 2 < 3 by decide, ↓reduceIte, iff_true]; split_ifs <;> omega
      · simp only [hj2, hj2e, show ¬ j.1 < 3 by omega, ↓reduceIte, iff_false]
        rcases ht with ⟨_, _⟩ | ⟨_, _⟩
        · omega
        · simp only [show 6 + (j.1 - 3) / 2 < t by omega, ↓reduceIte]; omega
  have hsrpt : IsSRPTSched 2 (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) := by
    refine ⟨hvalid, fun t ht => ?_, fun t ht j hj l hl hlnot => ?_⟩
    · have hcu := card_le_card (s := lr07BreakSrpt k t) (fun j hj => mem_unfinishedAt_of_mem_sched hvalid hj)
      rw [hrun_eq t ht] at hcu ⊢; by_cases ht4 : t < 4
      · simp only [ht4, ↓reduceIte] at hcu ⊢; rw [card_pair (by simp [Fin.ext_iff])] at hcu ⊢; omega
      · by_cases ht6 : t < 6
        · simp only [ht4, ht6, ↓reduceIte, card_singleton, hu_only2 t (Or.inl ⟨by omega, ht6⟩)]; decide
        · by_cases htk : t - 6 < k
          · simp only [ht4, ht6, htk, ↓reduceDIte, ↓reduceIte] at hcu ⊢
            rw [card_pair (by simp [Fin.ext_iff])] at hcu ⊢; omega
          · simp only [ht4, ht6, htk, ↓reduceDIte, ↓reduceIte, card_singleton,
              hu_only2 t (Or.inr ⟨by omega, ht⟩)]; decide
    · rw [hrun_eq t ht] at hj hlnot; obtain ⟨hl_rel, hl_rem⟩ := (mem_unfinishedAt_iff _ _ _ _).mp hl
      unfold remTime at hl_rem ⊢; rw [hwd l t] at hl_rem ⊢; rw [hwd j t]; unfold lr07BreakJobs at hl_rel hl_rem ⊢
      by_cases ht4 : t < 4
      · simp only [ht4, ↓reduceIte, mem_insert, mem_singleton, Fin.ext_iff] at hj hlnot
        simp only [show j.1 < 2 by omega, show j.1 < 3 by omega, ↓reduceIte]
        by_cases hl2 : l.1 < 2
        · omega
        · by_cases hl2e : l.1 = 2
          · simp only [hl2e, show ¬(2 < 2) by decide, show 2 < 3 by decide, ↓reduceIte] at hl_rem ⊢; split_ifs <;> omega
          · simp only [show ¬ l.1 < 3 by omega, ↓reduceIte] at hl_rel; omega
      · by_cases ht6 : t < 6
        · have hl2 : l = ⟨2, by omega⟩ := mem_singleton.mp (hu_only2 t (Or.inl ⟨by omega, ht6⟩) ▸ hl)
          simp only [ht4, ht6, ↓reduceIte, mem_singleton] at hlnot; exact absurd hl2 hlnot
        · by_cases htk : t - 6 < k
          · simp only [ht4, ht6, htk, ↓reduceDIte, ↓reduceIte, mem_insert, mem_singleton, Fin.ext_iff] at hj hlnot
            simp only [show ¬ j.1 < 2 by omega, show j.1 ≠ 2 by omega, show ¬ j.1 < 3 by omega,
              show 6 + (j.1 - 3) / 2 = t by omega, show ¬ t < t by omega, ↓reduceIte]; omega
          · have hl2 : l = ⟨2, by omega⟩ := mem_singleton.mp (hu_only2 t (Or.inr ⟨by omega, ht⟩) ▸ hl)
            simp only [ht4, ht6, htk, ↓reduceDIte, ↓reduceIte, mem_singleton] at hlnot; exact absurd hl2 hlnot
  have hflow_srpt : totalFlowTime (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) = 16 + 3 * k := by
    unfold totalFlowTime flowTime; have hflow_j : ∀ j : Fin (3 + 2 * k),
        completionTime (lr07BreakSrpt k) (8 + k) j - (lr07BreakJobs k j).release =
        if j.1 < 2 then 4 else if j.1 = 2 then 8 + k else 1 := fun j => by
      by_cases h01 : j.1 < 2
      · rw [completionTime_schedOfSlots_eq (lr07BreakSrptSlots k) (8 + k) j 4 (by decide) (hsubH j)
          (fun u hu => by simp only [lr07BreakSrptSlots, h01, ↓reduceIte, mem_insert, mem_singleton] at hu; omega)
          (by simp [lr07BreakSrptSlots, h01])]; simp [lr07BreakJobs, h01, show j.1 < 3 by omega]
      · by_cases h2 : j.1 = 2
        · rw [completionTime_schedOfSlots_eq (lr07BreakSrptSlots k) (8 + k) j (8 + k) (by omega) (hsubH j)
            (fun u hu => by simp only [lr07BreakSrptSlots, h2, show ¬ (2 < 2) by decide, ↓reduceIte,
              mem_insert, mem_singleton] at hu; omega)
            (by simp only [lr07BreakSrptSlots, h2, show ¬ (2 < 2) by decide, ↓reduceIte,
              mem_insert, mem_singleton]; omega)]; simp [lr07BreakJobs, h2]
        · rw [completionTime_schedOfSlots_eq (lr07BreakSrptSlots k) (8 + k) j (6 + (j.1 - 3) / 2 + 1)
            (by omega) (hsubH j)
            (fun u hu => by simp only [lr07BreakSrptSlots, h01, h2, ↓reduceIte, mem_singleton] at hu; omega)
            (by simp [lr07BreakSrptSlots, h01, h2])]; simp [lr07BreakJobs, h01, h2, show ¬ j.1 < 3 by omega]
    rw [sum_congr rfl fun j _ => hflow_j j,
      Fin.sum_univ_eq_sum_range (fun i => if i < 2 then 4 else if i = 2 then 8 + k else 1) (3 + 2 * k), sum_range_add]
    have h1 : ∑ i ∈ range 3, (if i < 2 then 4 else if i = 2 then 8 + k else 1) = 16 + k := by
      simp [sum_range_succ]; omega
    have h2 : ∑ i ∈ range (2 * k), (if 3 + i < 2 then 4 else if 3 + i = 2 then 8 + k else 1) = 2 * k := by
      rw [sum_congr rfl fun i _ => show (if 3 + i < 2 then 4 else if 3 + i = 2 then 8 + k else 1) = 1 by
        split_ifs <;> omega, sum_const, card_range, smul_eq_mul, mul_one]
    omega
  exact ⟨hsrpt, hflow_srpt, (lr07BreakOpt_valid_and_flow k).1, (lr07BreakOpt_valid_and_flow k).2⟩

/-! ### Section 2B: Leonardi–Raz '07 Tight `Θ(log(min(n/m, P)))` Cascade (`1.559 → 1.821 → 2.075 → >7/2`) -/
/-- Stage processing time `p_i = 4 · 3^(k - 1 - i)` in the Leonardi–Raz '07 cascade. -/
def lr07StageSize (k i : ℕ) : ℕ := 4 * 3 ^ (k - 1 - i)
/-- Stage release time `t_i = 3 · (3^k - 3^(k - i))` in the Leonardi–Raz '07 cascade. -/
def lr07StageStart (k i : ℕ) : ℕ := 3 * (3 ^ k - 3 ^ (k - i))
/-- Tail length `T = 4 · 3^k` (emitting `2` unit jobs per tick for `T` ticks) in the cascade. -/
def lr07TailLen (k : ℕ) : ℕ := 4 * 3 ^ k
/-- Leftover remaining processing time `d_r` (`d_0 = 2`, `d_r = 4 · 3^(r - 1)` for `r ≥ 1`). -/
def lr07DrainStep (r : ℕ) : ℕ := if r = 0 then 2 else 4 * 3 ^ (r - 1)
/-- Exact post-tail completion offset of the `r`-th leftover job on `m = 2` alternating machines. -/
def lr07DrainEnd : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | r + 2 => lr07DrainEnd r + lr07DrainStep (r + 2)
/-- Exact post-tail start offset of the `r`-th leftover job during the drain phase. -/
def lr07DrainStart (r : ℕ) : ℕ := if r < 2 then 0 else lr07DrainEnd (r - 2)
/-- Simultaneous monotonicity and `SRPT` non-preemption invariant of `lr07DrainEnd`. -/
theorem lr07DrainEnd_inv (r : ℕ) :
    lr07DrainEnd r < lr07DrainEnd (r + 1) ∧
    lr07DrainEnd (r + 1) - lr07DrainEnd r < lr07DrainStep (r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hstep : lr07DrainEnd (r + 2) = lr07DrainEnd r + lr07DrainStep (r + 2) := rfl
    have hpow : lr07DrainStep (r + 2) < lr07DrainStep (r + 3) := by
      unfold lr07DrainStep; simp only [show r + 2 ≠ 0 by omega, show r + 3 ≠ 0 by omega, ↓reduceIte]
      have hpos : 0 < 3 ^ (r + 1) := pow3_pos (r + 1)
      have hmul : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := pow3_succ_mul (r + 1)
      rw [show r + 2 - 1 = r + 1 by omega, show r + 3 - 1 = r + 2 by omega, hmul]; omega
    change lr07DrainEnd (r + 1) < lr07DrainEnd (r + 2) ∧
      lr07DrainEnd (r + 2) - lr07DrainEnd (r + 1) < lr07DrainStep (r + 3)
    omega
/-- `lr07DrainEnd` is strictly increasing. -/
theorem lr07DrainEnd_strictMono : StrictMono lr07DrainEnd := strictMono_nat_of_lt_succ fun r => (lr07DrainEnd_inv r).1
/-- Relation between `lr07DrainStart`, `lr07DrainStep`, and `lr07DrainEnd`. -/
theorem lr07DrainStart_add_step (r : ℕ) : lr07DrainStart r + lr07DrainStep r = lr07DrainEnd r := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | r + 2 => simp [lr07DrainStart, lr07DrainEnd]
/-- Stage start recurrence: `lr07StageStart k (i + 1) = lr07StageStart k i + 6 * 3^(k - 1 - i)`. -/
theorem lr07StageStart_succ {k i : ℕ} (hi : i < k) :
    lr07StageStart k (i + 1) = lr07StageStart k i + 6 * 3 ^ (k - 1 - i) := by
  unfold lr07StageStart; have hpow : 3 ^ (k - i) = 3 * 3 ^ (k - 1 - i) := by
    rw [show k - i = (k - 1 - i) + 1 by omega, pow3_succ_mul]
  have hle1 : 3 ^ (k - i) ≤ 3 ^ k := pow3_le (by omega); have hle2 : 3 ^ (k - 1 - i) ≤ 3 ^ k := pow3_le (by omega)
  rw [show k - (i + 1) = k - 1 - i by omega]; omega
/-- Monotonicity of `lr07StageStart k` in stage index `i ≤ k`. -/
theorem lr07StageStart_mono (k : ℕ) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (h2k : i₂ ≤ k) :
    lr07StageStart k i₁ ≤ lr07StageStart k i₂ := by
  unfold lr07StageStart; have hle : 3 ^ (k - i₂) ≤ 3 ^ (k - i₁) := pow3_le (by omega); omega
/-- Uniqueness of the stage interval `[t_a, t_{a + 1})` containing a tick `t`. -/
private theorem lr07_stage_eq_of_mem {k a b t : ℕ} (ha : a < k) (hb : b < k)
    (ha1 : lr07StageStart k a ≤ t) (ha2 : t < lr07StageStart k (a + 1))
    (hb1 : lr07StageStart k b ≤ t) (hb2 : t < lr07StageStart k (b + 1)) : a = b := by
  by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
  · have := lr07StageStart_mono k (show a + 1 ≤ b by omega) (by omega); omega
  · have := lr07StageStart_mono k (show b + 1 ≤ a by omega) (by omega); omega
/-- Exact stage localization: every slot `u < lr07StageStart k k` lies in `[t_i, t_{i + 1})` for
a unique `i < k`. -/
theorem exists_unique_lr07_stage {k u : ℕ} (hu : u < lr07StageStart k k) :
    ∃ i < k, lr07StageStart k i ≤ u ∧ u < lr07StageStart k (i + 1) := by
  have hk_pos : 0 < k := by by_contra h0; have hk0 : k = 0 := (by omega); simp [hk0, lr07StageStart] at hu
  have hex : ∃ i ≤ k, u < lr07StageStart k i := ⟨k, le_rfl, hu⟩
  set m := Nat.find hex; have hm_spec : m ≤ k ∧ u < lr07StageStart k m := Nat.find_spec hex; have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := (by omega); have := hm_spec.2; rw [hm0] at this; simp [lr07StageStart] at this
  have hprev : ¬ u < lr07StageStart k (m - 1) := fun hlt => Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, hlt⟩
  refine ⟨m - 1, by omega, by omega, ?_⟩; rw [show m - 1 + 1 = m by omega]; exact hm_spec.2
/-- Total job count `3k + 2T` in the `k`-stage Leonardi–Raz '07 cascade. -/
def lr07CascadeNumJobs (k : ℕ) : ℕ := 3 * k + 2 * lr07TailLen k
/-- Common valid schedule horizon for the `k`-stage cascade (`t_k + T + drainEnd(k - 1)`). -/
def lr07CascadeHorizon (k : ℕ) : ℕ := lr07StageStart k k + lr07TailLen k + if k = 0 then 0 else lr07DrainEnd (k - 1)
/-- The `k`-stage Leonardi–Raz '07 cascade job instance on `m = 2` machines. -/
def lr07CascadeJobs (k : ℕ) (j : Fin (lr07CascadeNumJobs k)) : FlowJob :=
  if j.1 < 3 * k then ⟨lr07StageStart k (j.1 / 3), lr07StageSize k (j.1 / 3)⟩
  else ⟨lr07StageStart k k + (j.1 - 3 * k) / 2, 1⟩
/-- Every job in `lr07CascadeJobs k` has strictly positive processing time. -/
theorem lr07CascadeJobs_pos (k : ℕ) (j : Fin (lr07CascadeNumJobs k)) : 0 < (lr07CascadeJobs k j).proc := by
  unfold lr07CascadeJobs lr07StageSize; by_cases hj : j.1 < 3 * k
  · simp only [hj, ↓reduceIte]; exact Nat.mul_pos (by decide) (pow3_pos _)
  · simp only [hj, ↓reduceIte]; exact Nat.zero_lt_one
/-- Per-job slot assignment for the optimal `m = 2` schedule on `lr07CascadeJobs k`. -/
def lr07CascadeOptSlots (k : ℕ) (j : Fin (lr07CascadeNumJobs k)) : Finset ℕ :=
  if j.1 < 3 * k then
    let i := j.1 / 3; let t := lr07StageStart k i; let h := 2 * 3 ^ (k - 1 - i); if j.1 % 3 = 0 then Ico t (t + 2 * h)
    else if j.1 % 3 = 1 then Ico t (t + h) ∪ Ico (t + 2 * h) (t + 3 * h)
    else Ico (t + h) (t + 3 * h)
  else {lr07StageStart k k + (j.1 - 3 * k) / 2}
/-- Optimal `m = 2` schedule on `lr07CascadeJobs k`. -/
abbrev lr07CascadeOpt (k : ℕ) : PMSched (lr07CascadeNumJobs k) := schedOfSlots (lr07CascadeOptSlots k)
/-- Per-job slot assignment for the `SRPT` schedule on `lr07CascadeJobs k`. -/
def lr07CascadeSrptSlots (k : ℕ) (j : Fin (lr07CascadeNumJobs k)) : Finset ℕ :=
  if j.1 < 3 * k then
    let i := j.1 / 3; let t := lr07StageStart k i; let p := lr07StageSize k i
    let base := lr07StageStart k k + lr07TailLen k; let r := k - 1 - i; if j.1 % 3 < 2 then Ico t (t + p)
    else if i + 1 < k then Ico (t + p) (lr07StageStart k (i + 1)) ∪
      Ico (lr07StageStart k (i + 1) + lr07StageSize k (i + 1)) (lr07StageStart k (i + 2)) ∪
      Ico (base + lr07DrainStart r) (base + lr07DrainEnd r)
    else Ico (t + p) (lr07StageStart k k) ∪ Ico (base + lr07DrainStart 0) (base + lr07DrainEnd 0)
  else {lr07StageStart k k + (j.1 - 3 * k) / 2}
/-- Explicit `SRPT` schedule on `lr07CascadeJobs k`. -/
abbrev lr07CascadeSrpt (k : ℕ) : PMSched (lr07CascadeNumJobs k) := schedOfSlots (lr07CascadeSrptSlots k)
/-- Exact closed-form total flow time of `lr07CascadeSrpt k`. -/
def lr07CascadeSrptFlow (k : ℕ) : ℕ := 4 * (3 ^ k - 1) + 8 * 3 ^ k +
  ∑ j ∈ range k, (lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j) - lr07StageStart k j)
/-- Geometric sum helper: `∑ i ∈ range k, 2 * 3^(k - 1 - i) = 3^k - 1`. -/
theorem sum_two_mul_three_pow_rev (k : ℕ) : ∑ i ∈ range k, 2 * 3 ^ (k - 1 - i) = 3 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]; have hshift : ∑ i ∈ range k, 2 * 3 ^ (k + 1 - 1 - i) =
        3 * ∑ i ∈ range k, 2 * 3 ^ (k - 1 - i) := by
      rw [mul_sum]; refine sum_congr rfl fun i hi => ?_; have hilt := mem_range.mp hi
      rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow3_succ_mul, Nat.mul_left_comm]
    rw [hshift, ih, show k + 1 - 1 - k = 0 by omega, pow_zero, pow_succ]
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide); omega
/-- Grouping helper for 3-job-per-stage sums over `range (3 * m)`. -/
private theorem sum_range_three_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ x ∈ range (3 * m), f x = ∑ i ∈ range m, (f (3 * i) + f (3 * i + 1) + f (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [show 3 * (m + 1) = 3 * m + 3 by rw [Nat.mul_add, Nat.mul_one],
      sum_range_succ, sum_range_succ, sum_range_succ, ihm, sum_range_succ]
    simp only [Nat.add_assoc]
private theorem lr07CascadeOptSlots_stage {k : ℕ} {j : Fin (lr07CascadeNumJobs k)} {u : ℕ}
    (hj : j.1 < 3 * k) (hu : u ∈ lr07CascadeOptSlots k j) :
    lr07StageStart k (j.1 / 3) ≤ u ∧ u < lr07StageStart k (j.1 / 3 + 1) := by
  unfold lr07CascadeOptSlots at hu; simp only [hj, ↓reduceIte] at hu
  have := lr07StageStart_succ (show j.1 / 3 < k by omega); split_ifs at hu
  · rw [mem_Ico] at hu; omega
  · rcases mem_union.mp hu with h1 | h2 <;> (rw [mem_Ico] at *; omega)
  · rw [mem_Ico] at hu; omega
/-- Exact validity and total flow time `16 * 3^k - 8` of `lr07CascadeOpt k` for all `k ≥ 1`. -/
theorem lr07CascadeOpt_valid_and_flow {k : ℕ} (hk : 1 ≤ k) :
    ValidPMSched 2 (lr07CascadeJobs k) (lr07CascadeOpt k) (lr07CascadeHorizon k) ∧
    totalFlowTime (lr07CascadeJobs k) (lr07CascadeOpt k) (lr07CascadeHorizon k) = 16 * 3 ^ k - 8 := by
  have _ := hk
  have hsubH : ∀ j : Fin (lr07CascadeNumJobs k), lr07CascadeOptSlots k j ⊆ range (lr07CascadeHorizon k) :=
    fun j u hu => by
      rw [mem_range]; unfold lr07CascadeHorizon; by_cases hj : j.1 < 3 * k
      · have := lr07CascadeOptSlots_stage hj hu
        have := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl; omega
      · unfold lr07CascadeOptSlots at hu; simp only [hj, ↓reduceIte, mem_singleton] at hu
        have hjlt := j.2; unfold lr07CascadeNumJobs at hjlt; omega
  have hv : ValidPMSched 2 (lr07CascadeJobs k) (lr07CascadeOpt k) (lr07CascadeHorizon k) := by
    refine ⟨?_, ?_, fun t ht => eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := mem_range.mp (hsubH j ((mem_schedOfSlots _ _ _).mp hj)); omega, fun j => ?_⟩
    · intro t; have hle2 : ∀ a b : Fin (lr07CascadeNumJobs k), (∀ j ∈ lr07CascadeOpt k t, j = a ∨ j = b) →
          (lr07CascadeOpt k t).card ≤ 2 := fun a b h =>
        le_trans (card_le_card (t := {a, b}) fun j hj => by rcases h j hj with rfl | rfl <;> simp) card_le_two
      by_cases ht1 : t < lr07StageStart k k
      · obtain ⟨i, hi, hge, hlt⟩ := exists_unique_lr07_stage ht1
        have hmem_stage : ∀ j ∈ lr07CascadeOpt k t, j.1 < 3 * k ∧ j.1 / 3 = i := fun j hj => by
          have hm := (mem_schedOfSlots _ _ _).mp hj; by_cases hj3 : j.1 < 3 * k
          · have hb := lr07CascadeOptSlots_stage hj3 hm
            exact ⟨hj3, lr07_stage_eq_of_mem (by omega) hi hb.1 hb.2 hge hlt⟩
          · unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, mem_singleton] at hm; omega
        have hslot : ∀ {a b : Fin (lr07CascadeNumJobs k)},
            (∀ j : Fin (lr07CascadeNumJobs k), j.1 < 3 * k → j.1 / 3 = i →
              t ∈ lr07CascadeOptSlots k j → j.1 = a.1 ∨ j.1 = b.1) →
            (lr07CascadeOpt k t).card ≤ 2 := fun {a b} hp => hle2 a b fun j hj => by
          obtain ⟨hj3, heqi⟩ := hmem_stage j hj
          rcases hp j hj3 heqi ((mem_schedOfSlots _ _ _).mp hj) with h | h <;> simp [Fin.ext_iff, h]
        by_cases h1 : t < lr07StageStart k i + 2 * 3 ^ (k - 1 - i)
        · exact hslot (a := ⟨3 * i, by unfold lr07CascadeNumJobs; omega⟩)
            (b := ⟨3 * i + 1, by unfold lr07CascadeNumJobs; omega⟩) fun j hj3 heqi hm => by
            dsimp only; unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, heqi] at hm
            split_ifs at hm <;> [omega; omega; (rw [mem_Ico] at hm; omega)]
        · by_cases h2 : t < lr07StageStart k i + 4 * 3 ^ (k - 1 - i)
          · exact hslot (a := ⟨3 * i, by unfold lr07CascadeNumJobs; omega⟩)
              (b := ⟨3 * i + 2, by unfold lr07CascadeNumJobs; omega⟩) fun j hj3 heqi hm => by
              dsimp only; unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, heqi] at hm
              split_ifs at hm <;> [omega; (rcases mem_union.mp hm with ha | hb <;> (rw [mem_Ico] at *; omega)); omega]
          · exact hslot (a := ⟨3 * i + 1, by unfold lr07CascadeNumJobs; omega⟩)
              (b := ⟨3 * i + 2, by unfold lr07CascadeNumJobs; omega⟩) fun j hj3 heqi hm => by
              dsimp only; unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, heqi] at hm
              split_ifs at hm <;> [(rw [mem_Ico] at hm; omega); omega; omega]
      · by_cases ht2 : t < lr07StageStart k k + lr07TailLen k
        · let u := t - lr07StageStart k k; exact hle2 ⟨3 * k + 2 * u, by unfold lr07CascadeNumJobs; omega⟩
            ⟨3 * k + 2 * u + 1, by unfold lr07CascadeNumJobs; omega⟩ fun j hj => by
            have hm := (mem_schedOfSlots _ _ _).mp hj; by_cases hj3 : j.1 < 3 * k
            · have := lr07CascadeOptSlots_stage hj3 hm
              have := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl; omega
            · unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, mem_singleton] at hm
              simp only [Fin.ext_iff, u]; omega
        · have hemp : lr07CascadeOpt k t = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
            have hm := (mem_schedOfSlots _ _ _).mp hj; by_cases hj3 : j.1 < 3 * k
            · have := lr07CascadeOptSlots_stage hj3 hm
              have := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl; omega
            · unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, mem_singleton] at hm
              have hjlt := j.2; unfold lr07CascadeNumJobs at hjlt; omega
          simp [hemp]
    · intro t j hj; have hm := (mem_schedOfSlots _ _ _).mp hj; unfold lr07CascadeJobs; by_cases hj3 : j.1 < 3 * k
      · simp only [hj3, ↓reduceIte]; exact (lr07CascadeOptSlots_stage hj3 hm).1
      · unfold lr07CascadeOptSlots at hm; simp only [hj3, ↓reduceIte, mem_singleton] at hm ⊢; omega
    · rw [schedOfSlots_filter_range _ _ _ (hsubH j)]; unfold lr07CascadeOptSlots lr07CascadeJobs lr07StageSize
      by_cases hj3 : j.1 < 3 * k
      · simp only [hj3, ↓reduceIte]; split_ifs
        · rw [Nat.card_Ico]; omega
        · rw [card_union_of_disjoint (disjoint_left.mpr fun x hx1 hx2 => by rw [mem_Ico] at hx1 hx2; omega),
            Nat.card_Ico, Nat.card_Ico]; omega
        · rw [Nat.card_Ico]; omega
      · simp [hj3]
  refine ⟨hv, ?_⟩; unfold totalFlowTime flowTime; have hflow_j : ∀ j : Fin (lr07CascadeNumJobs k),
      completionTime (lr07CascadeOpt k) (lr07CascadeHorizon k) j - (lr07CascadeJobs k j).release =
      if j.1 < 3 * k then if j.1 % 3 = 0 then 4 * 3 ^ (k - 1 - j.1 / 3) else 6 * 3 ^ (k - 1 - j.1 / 3)
      else 1 := fun j => by
    by_cases hj3 : j.1 < 3 * k
    · simp only [hj3, ↓reduceIte]; have hpow : 0 < 3 ^ (k - 1 - j.1 / 3) := pow3_pos _
      by_cases hm0 : j.1 % 3 = 0
      · simp only [hm0, ↓reduceIte]
        rw [completionTime_schedOfSlots_eq (lr07CascadeOptSlots k) (lr07CascadeHorizon k) j
          (lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3)) (by omega) (hsubH j)
          (fun u hu => by simp only [lr07CascadeOptSlots, hj3, hm0, ↓reduceIte, mem_Ico] at hu; omega)
          (by simp only [lr07CascadeOptSlots, hj3, hm0, ↓reduceIte, mem_Ico]; omega)]; simp [lr07CascadeJobs, hj3]
      · simp only [hm0, ↓reduceIte]
        rw [completionTime_schedOfSlots_eq (lr07CascadeOptSlots k) (lr07CascadeHorizon k) j
          (lr07StageStart k (j.1 / 3) + 6 * 3 ^ (k - 1 - j.1 / 3)) (by omega) (hsubH j)
          (fun u hu => by
            simp only [lr07CascadeOptSlots, hj3, hm0, ↓reduceIte] at hu; split_ifs at hu
            · rcases mem_union.mp hu with h1 | h2 <;> (rw [mem_Ico] at *; omega)
            · rw [mem_Ico] at hu; omega)
          (by simp only [lr07CascadeOptSlots, hj3, hm0, ↓reduceIte]; split_ifs
              · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, by omega⟩)
              · exact mem_Ico.mpr ⟨by omega, by omega⟩)]; simp [lr07CascadeJobs, hj3]
    · simp only [hj3, ↓reduceIte]; rw [completionTime_schedOfSlots_eq (lr07CascadeOptSlots k) (lr07CascadeHorizon k) j
        (lr07StageStart k k + (j.1 - 3 * k) / 2 + 1) (by omega) (hsubH j)
        (fun u hu => by simp only [lr07CascadeOptSlots, hj3, ↓reduceIte, mem_singleton] at hu; omega)
        (by simp [lr07CascadeOptSlots, hj3])]; simp [lr07CascadeJobs, hj3]
  rw [sum_congr rfl fun j _ => hflow_j j]
  change ∑ j : Fin (3 * k + 2 * lr07TailLen k), _ = _
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < 3 * k then
    if x % 3 = 0 then 4 * 3 ^ (k - 1 - x / 3) else 6 * 3 ^ (k - 1 - x / 3) else 1) (3 * k + 2 * lr07TailLen k),
    sum_range_add]
  have htail : ∑ x ∈ range (2 * lr07TailLen k),
      (if 3 * k + x < 3 * k then if (3 * k + x) % 3 = 0 then 4 * 3 ^ (k - 1 - (3 * k + x) / 3)
        else 6 * 3 ^ (k - 1 - (3 * k + x) / 3) else 1) = 2 * lr07TailLen k := by
    rw [sum_congr rfl fun x _ => show (if 3 * k + x < 3 * k then if (3 * k + x) % 3 = 0 then
        4 * 3 ^ (k - 1 - (3 * k + x) / 3) else 6 * 3 ^ (k - 1 - (3 * k + x) / 3) else 1) = 1 by
      split_ifs <;> omega, sum_const, card_range, smul_eq_mul, mul_one]
  have hmain : ∑ x ∈ range (3 * k), (if x < 3 * k then if x % 3 = 0 then 4 * 3 ^ (k - 1 - x / 3)
      else 6 * 3 ^ (k - 1 - x / 3) else 1) = 8 * (2 * ∑ i ∈ range k, 3 ^ (k - 1 - i)) := by
    rw [sum_congr rfl fun x hx => show (if x < 3 * k then if x % 3 = 0 then 4 * 3 ^ (k - 1 - x / 3)
        else 6 * 3 ^ (k - 1 - x / 3) else 1) =
        if x % 3 = 0 then 4 * 3 ^ (k - 1 - x / 3) else 6 * 3 ^ (k - 1 - x / 3) by simp [mem_range.mp hx],
      sum_range_three_mul, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by
      have h0 : (3 * i) % 3 = 0 ∧ (3 * i) / 3 = i := ⟨by omega, by omega⟩
      have h1 : (3 * i + 1) % 3 ≠ 0 ∧ (3 * i + 1) / 3 = i := ⟨by omega, by omega⟩
      have h2 : (3 * i + 2) % 3 ≠ 0 ∧ (3 * i + 2) / 3 = i := ⟨by omega, by omega⟩
      simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, ↓reduceIte]; omega
  rw [htail, hmain, mul_sum, sum_two_mul_three_pow_rev k]; unfold lr07TailLen
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide); omega
/-- Exact characterization of the running job set `lr07CascadeSrpt k t` in each of the three
phases (stages, tail, and alternating drain). -/
private theorem lr07CascadeSrpt_phase_spec {k : ℕ} (hk : 1 ≤ k) :
    (∀ (i : ℕ) (hi : i < k) (t : ℕ), lr07StageStart k i ≤ t → t < lr07StageStart k (i + 1) → lr07CascadeSrpt k t =
    if t < lr07StageStart k i + lr07StageSize k i then {⟨3 * i, by unfold lr07CascadeNumJobs; omega⟩,
    ⟨3 * i + 1, by unfold lr07CascadeNumJobs; omega⟩} else if i = 0 then {⟨2, by unfold lr07CascadeNumJobs; omega⟩}
    else {⟨3 * i + 2, by unfold lr07CascadeNumJobs; omega⟩,
    ⟨3 * (i - 1) + 2, by unfold lr07CascadeNumJobs; omega⟩}) ∧
    (∀ (t : ℕ) (_hge : lr07StageStart k k ≤ t) (_ht2 : t < lr07StageStart k k + lr07TailLen k), lr07CascadeSrpt k t =
    {⟨3 * k + 2 * (t - lr07StageStart k k), by unfold lr07CascadeNumJobs; omega⟩,
    ⟨3 * k + 2 * (t - lr07StageStart k k) + 1, by unfold lr07CascadeNumJobs; omega⟩}) ∧
    (∀ t, lr07StageStart k k + lr07TailLen k ≤ t → ∀ j, j ∈ lr07CascadeSrpt k t ↔ j.1 < 3 * k ∧ j.1 % 3 = 2 ∧
    lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3) ≤ t ∧
    t < lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j.1 / 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi t hge hlt
    have hnext := lr07StageStart_succ hi; have hle_k := lr07StageStart_mono k (show i + 1 ≤ k by omega) le_rfl
    ext j; rw [mem_schedOfSlots]; unfold lr07CascadeSrptSlots; constructor
    · intro hmem; by_cases hj3 : j.1 < 3 * k
      · simp only [hj3, ↓reduceIte] at hmem; have hnext' := lr07StageStart_succ (show j.1 / 3 < k by omega)
        split_ifs at hmem with hm2 hi1
        · rw [mem_Ico] at hmem; have heqi := lr07_stage_eq_of_mem (show j.1 / 3 < k by omega) hi hmem.1
            (by unfold lr07StageSize at hmem; omega) hge hlt
          rw [heqi] at hmem; split_ifs <;> simp only [mem_insert, mem_singleton, Fin.ext_iff] <;> omega
        · rcases mem_union.mp hmem with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2
            · rw [mem_Ico] at h1; have heqi := lr07_stage_eq_of_mem (show j.1 / 3 < k by omega) hi
                (by omega) h1.2 hge hlt
              rw [heqi] at h1; split_ifs <;> simp only [mem_insert, mem_singleton, Fin.ext_iff] <;> omega
            · rw [mem_Ico] at h2; have heqi := lr07_stage_eq_of_mem hi1 hi (by omega) h2.2 hge hlt; rw [heqi] at h2
              split_ifs <;> simp only [mem_insert, mem_singleton, Fin.ext_iff] <;> omega
          · rw [mem_Ico] at h3; omega
        · rcases mem_union.mp hmem with h1 | h2
          · rw [mem_Ico] at h1; have heqi := lr07_stage_eq_of_mem (show j.1 / 3 < k by omega) hi
              (by omega) (by rw [show j.1 / 3 + 1 = k by omega]; exact h1.2) hge hlt
            rw [heqi] at h1; split_ifs <;> simp only [mem_insert, mem_singleton, Fin.ext_iff] <;> omega
          · rw [mem_Ico] at h2; omega
      · simp only [hj3, ↓reduceIte, mem_singleton] at hmem; omega
    · intro hmem; split_ifs at hmem with hp hi0
      · rcases mem_insert.mp hmem with rfl | h'
        · simp only [show 3 * i < 3 * k by omega, show (3 * i) % 3 < 2 by omega, ↓reduceIte,
            show (3 * i) / 3 = i by omega, mem_Ico]; exact ⟨hge, hp⟩
        · rw [mem_singleton.mp h']; simp only [show 3 * i + 1 < 3 * k by omega, show (3 * i + 1) % 3 < 2 by omega,
            ↓reduceIte, show (3 * i + 1) / 3 = i by omega, mem_Ico]; exact ⟨hge, hp⟩
      · rw [mem_singleton.mp hmem]; subst hi0
        simp only [show 2 < 3 * k by omega, show ¬ 2 % 3 < 2 by decide, ↓reduceIte, show 2 / 3 = 0 by decide]
        split_ifs with hk1
        · exact mem_union_left _ (mem_union_left _ (mem_Ico.mpr ⟨by omega, hlt⟩))
        · have hk_eq : k = 1 := (by omega); exact mem_union_left _ (mem_Ico.mpr ⟨by omega,
            by rw [show lr07StageStart k k = lr07StageStart k (0 + 1) by rw [hk_eq]]; exact hlt⟩)
      · rcases mem_insert.mp hmem with rfl | h'
        · simp only [show 3 * i + 2 < 3 * k by omega, show ¬ (3 * i + 2) % 3 < 2 by omega,
            ↓reduceIte, show (3 * i + 2) / 3 = i by omega]
          split_ifs with hi1
          · exact mem_union_left _ (mem_union_left _ (mem_Ico.mpr ⟨by omega, hlt⟩))
          · have hkeq : i + 1 = k := (by omega); exact mem_union_left _ (mem_Ico.mpr ⟨by omega,
              by rw [show lr07StageStart k k = lr07StageStart k (i + 1) by rw [hkeq]]; exact hlt⟩)
        · rw [mem_singleton.mp h']
          simp only [show 3 * (i - 1) + 2 < 3 * k by omega, show ¬ (3 * (i - 1) + 2) % 3 < 2 by omega,
            ↓reduceIte, show (3 * (i - 1) + 2) / 3 = i - 1 by omega, show i - 1 + 1 < k by omega,
            show i - 1 + 2 = i + 1 by omega]
          rw [show i - 1 + 1 = i by omega]; exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega, hlt⟩))
  · intro t hge hlt; ext j; rw [mem_schedOfSlots]; unfold lr07CascadeSrptSlots
    simp only [mem_insert, mem_singleton, Fin.ext_iff]; by_cases hj3 : j.1 < 3 * k
    · simp only [hj3, ↓reduceIte]; have hnext' := lr07StageStart_succ (show j.1 / 3 < k by omega)
      have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl
      refine ⟨fun hm => ?_, fun hm => by omega⟩
      split_ifs at hm with hm2 hi1
      · rw [mem_Ico] at hm; unfold lr07StageSize at hm; omega
      · have hle_k2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
        rcases mem_union.mp hm with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2 <;> (rw [mem_Ico] at *; omega)
        · rw [mem_Ico] at h3; omega
      · rcases mem_union.mp hm with h1 | h2 <;> (rw [mem_Ico] at *; omega)
    · simp only [hj3, ↓reduceIte, mem_singleton]; omega
  · intro t hge j; rw [mem_schedOfSlots]; unfold lr07CascadeSrptSlots; by_cases hj3 : j.1 < 3 * k
    · simp only [hj3, ↓reduceIte]; have hnext' := lr07StageStart_succ (show j.1 / 3 < k by omega)
      have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl; split_ifs with hm2 hi1
      · rw [mem_Ico]; unfold lr07StageSize; omega
      · have hle_k2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
        simp only [mem_union, mem_Ico]; refine ⟨?_, fun ⟨_, _, h1, h2⟩ => Or.inr ⟨h1, h2⟩⟩
        rintro ((h1 | h2) | h3) <;> [omega; omega; exact ⟨trivial, by omega, h3.1, h3.2⟩]
      · have hr0 : k - 1 - j.1 / 3 = 0 := (by omega); rw [hr0]; simp only [mem_union, mem_Ico]
        refine ⟨?_, fun ⟨_, _, h1, h2⟩ => Or.inr ⟨h1, h2⟩⟩; rintro (h1 | h2) <;>
          [omega; exact ⟨trivial, by omega, h2.1, h2.2⟩]
    · simp only [hj3, ↓reduceIte, mem_singleton, false_and, iff_false]
      have hjlt := j.2; unfold lr07CascadeNumJobs at hjlt; omega
/-- Closed-form stage-job work done under `lr07CascadeSrpt k` at time `t`. -/
private abbrev lr07SrptWork (k j t : ℕ) : ℕ :=
  let i := j / 3; let ti := lr07StageStart k i; let pi := lr07StageSize k i
  let base := lr07StageStart k k + lr07TailLen k; let r := k - 1 - i
  if j % 3 < 2 then if t ≤ ti then 0 else min (t - ti) pi
  else if i + 1 < k then
    (if t ≤ ti + pi then 0 else min (t - (ti + pi)) (lr07StageStart k (i + 1) - (ti + pi))) +
    (if t ≤ lr07StageStart k (i + 1) + lr07StageSize k (i + 1) then 0
     else min (t - (lr07StageStart k (i + 1) + lr07StageSize k (i + 1)))
       (lr07StageStart k (i + 2) - (lr07StageStart k (i + 1) + lr07StageSize k (i + 1)))) +
    (if t ≤ base + lr07DrainStart r then 0 else min (t - (base + lr07DrainStart r)) (lr07DrainStep r))
  else (if t ≤ ti + pi then 0 else min (t - (ti + pi)) (lr07StageStart k k - (ti + pi))) +
    (if t ≤ base + lr07DrainStart 0 then 0 else min (t - (base + lr07DrainStart 0)) (lr07DrainStep 0))
/-- Closed-form remaining time of a leftover stage-`i` job during stage `s ≥ i`. -/
private abbrev lr07SrptRemStage (k i s t : ℕ) : ℕ :=
  if i = s then
    if t ≤ lr07StageStart k s + lr07StageSize k s then lr07StageSize k s
    else lr07StageSize k s - (t - (lr07StageStart k s + lr07StageSize k s))
  else if i + 1 = s then
    if t ≤ lr07StageStart k s + lr07StageSize k s then 2 * 3 ^ (k - s)
    else 2 * 3 ^ (k - s) - (t - (lr07StageStart k s + lr07StageSize k s))
  else 4 * 3 ^ (k - 2 - i)
private theorem lr07DrainStep_pos (r : ℕ) : 0 < lr07DrainStep r := by
  unfold lr07DrainStep; split_ifs <;> [exact Nat.zero_lt_succ 1; exact Nat.mul_pos (by decide) (pow3_pos _)]
private theorem lr07StageSize_pos (k i : ℕ) : 0 < lr07StageSize k i := Nat.mul_pos (by decide) (pow3_pos _)
private theorem lr07CascadeSrptSlots_sub {k : ℕ} (hk : 1 ≤ k) (j : Fin (lr07CascadeNumJobs k)) :
    lr07CascadeSrptSlots k j ⊆ range (lr07CascadeHorizon k) := fun u hu => by
  have hk0 : k ≠ 0 := by omega
  rw [mem_range]; unfold lr07CascadeSrptSlots at hu; unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]
  by_cases hj3 : j.1 < 3 * k
  · simp only [hj3, ↓reduceIte] at hu; have hnext := lr07StageStart_succ (show j.1 / 3 < k by omega)
    have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl
    have hdle := lr07DrainEnd_strictMono.monotone (show k - 1 - j.1 / 3 ≤ k - 1 by omega)
    have hd0le := lr07DrainEnd_strictMono.monotone (Nat.zero_le (k - 1)); split_ifs at hu with hm2 hi1
    · rw [mem_Ico] at hu; unfold lr07StageSize at hu; omega
    · have hle_k2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
      rcases mem_union.mp hu with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2 <;> (rw [mem_Ico] at *; omega)
      · rw [mem_Ico] at h3; omega
    · rcases mem_union.mp hu with h1 | h2 <;> (rw [mem_Ico] at *; omega)
  · simp only [hj3, ↓reduceIte, mem_singleton] at hu; have hjlt := j.2; unfold lr07CascadeNumJobs at hjlt; omega
private theorem lr07CascadeSrpt_workDone_stage {k : ℕ} (_hk : 1 ≤ k) (j : Fin (lr07CascadeNumJobs k)) (t : ℕ)
    (hj3 : j.1 < 3 * k) : workDone (lr07CascadeSrpt k) j t = lr07SrptWork k j.1 t := by
  dsimp only [lr07SrptWork]; rw [workDone_schedOfSlots]
  have hnext := lr07StageStart_succ (show j.1 / 3 < k by omega)
  unfold lr07CascadeSrptSlots; simp only [hj3, ↓reduceIte]; by_cases hm2 : j.1 % 3 < 2
  · simp only [hm2, ↓reduceIte]; rw [Ico_filter_lt_card_sub, Nat.add_sub_cancel_left]
  · simp only [hm2, ↓reduceIte]; by_cases hi1 : j.1 / 3 + 1 < k
    · simp only [hi1, ↓reduceIte]
      have hnext2 : lr07StageStart k (j.1 / 3 + 2) =
          lr07StageStart k (j.1 / 3 + 1) + 6 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := lr07StageStart_succ hi1
      have hle_k := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
      have hd := lr07DrainStart_add_step (k - 1 - j.1 / 3)
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.mpr fun x hx1 hx2 => by
        rw [mem_Ico] at hx2; rcases mem_union.mp hx1 with h1 | h2 <;> (rw [mem_Ico] at *; omega))),
        filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.mpr fun x hx1 hx2 => by
          rw [mem_Ico] at hx1 hx2; unfold lr07StageSize at *; omega)),
        Ico_filter_lt_card_sub, Ico_filter_lt_card_sub, Ico_filter_lt_card_sub,
        show lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j.1 / 3) -
          (lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3)) =
          lr07DrainStep (k - 1 - j.1 / 3) by omega]
    · simp only [hi1, ↓reduceIte]; have hkeq : j.1 / 3 + 1 = k := by omega
      have hnextk : lr07StageStart k k = lr07StageStart k (j.1 / 3) + 6 * 3 ^ (k - 1 - j.1 / 3) := by
        rw [← congrArg (lr07StageStart k) hkeq]; exact hnext
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.mpr fun x hx1 hx2 => by
        rw [mem_Ico] at hx1 hx2; omega)), Ico_filter_lt_card_sub, Ico_filter_lt_card_sub,
        show lr07StageStart k k + lr07TailLen k + lr07DrainEnd 0 -
          (lr07StageStart k k + lr07TailLen k + lr07DrainStart 0) = lr07DrainStep 0 by
          simp [lr07DrainStart, lr07DrainEnd, lr07DrainStep]]
private theorem lr07CascadeSrpt_remTime_stage {k : ℕ} (hk : 1 ≤ k) (j : Fin (lr07CascadeNumJobs k)) (t : ℕ)
    (hj3 : j.1 < 3 * k) (hjm2 : j.1 % 3 = 2) (s : ℕ) (hs : s < k)
    (hge : lr07StageStart k s ≤ t) (hlt : t < lr07StageStart k (s + 1)) (his : j.1 / 3 ≤ s) :
    remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) j t = lr07SrptRemStage k (j.1 / 3) s t := by
  dsimp only [lr07SrptRemStage]; have hi : j.1 / 3 < k := by omega
  have hnext := lr07StageStart_succ hi; have hm2f : ¬ j.1 % 3 < 2 := by omega
  unfold remTime; rw [lr07CascadeSrpt_workDone_stage hk j t hj3]
  simp only [lr07CascadeJobs, lr07SrptWork, hj3, hm2f, ↓reduceIte]
  by_cases his_eq : j.1 / 3 = s
  · simp only [his_eq, ↓reduceIte]; have hle_k := lr07StageStart_mono k (show s + 1 ≤ k by omega) le_rfl
    have hnx_s := lr07StageStart_succ hs; unfold lr07StageSize at *
    by_cases hs1 : s + 1 < k
    · simp only [hs1, ↓reduceIte]
      rw [ico_win_zero (a := lr07StageStart k (s + 1) + 4 * 3 ^ (k - 1 - (s + 1))) (by omega),
        ico_win_zero (a := lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - s)) (by omega)]
      by_cases ht_mid : t ≤ lr07StageStart k s + 4 * 3 ^ (k - 1 - s)
      · simp only [ht_mid, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
      · simp only [ht_mid, ↓reduceIte]; rw [min_eq_left (by rw [hnx_s]; omega)]; omega
    · simp only [hs1, ↓reduceIte]; have hkeq : s + 1 = k := by omega
      have hnextk : lr07StageStart k k = lr07StageStart k s + 6 * 3 ^ (k - 1 - s) := hkeq ▸ hnx_s
      rw [ico_win_zero (a := lr07StageStart k k + lr07TailLen k + lr07DrainStart 0) (by omega)]
      by_cases ht_mid : t ≤ lr07StageStart k s + 4 * 3 ^ (k - 1 - s)
      · simp only [ht_mid, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
      · simp only [ht_mid, ↓reduceIte]; rw [min_eq_left (by rw [hnextk]; omega)]; omega
  · simp only [his_eq, ↓reduceIte]; have hi1 : j.1 / 3 + 1 < k := by omega
    have hnx2 : lr07StageStart k (j.1 / 3 + 2) =
        lr07StageStart k (j.1 / 3 + 1) + 6 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := lr07StageStart_succ hi1
    have hleb : t ≤ lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3) := by
      have := lr07StageStart_mono k (show s + 1 ≤ k by omega) le_rfl; omega
    simp only [hi1, ↓reduceIte]
    rw [ico_win_zero (a := lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3)) hleb]
    have hpow_i : 3 ^ (k - 1 - j.1 / 3) = 3 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := by
      rw [show k - 1 - j.1 / 3 = (k - 1 - (j.1 / 3 + 1)) + 1 by omega, pow3_succ_mul]
    by_cases his1 : j.1 / 3 + 1 = s
    · simp only [his1, ↓reduceIte]; subst his1; unfold lr07StageSize at *
      have hlt' : t < lr07StageStart k (j.1 / 3 + 2) := hlt
      have hpow_eq : 3 ^ (k - (j.1 / 3 + 1)) = 3 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := by
        rw [show k - (j.1 / 3 + 1) = (k - 1 - (j.1 / 3 + 1)) + 1 by omega, pow3_succ_mul]
      rw [ico_win_full (by omega)]
      by_cases ht_mid : t ≤ lr07StageStart k (j.1 / 3 + 1) + 4 * 3 ^ (k - 1 - (j.1 / 3 + 1))
      · simp only [ht_mid, ↓reduceIte]; rw [hpow_i] at hnext ⊢; rw [hpow_eq]; omega
      · simp only [ht_mid, ↓reduceIte]; rw [min_eq_left (by rw [hnx2]; omega)]
        rw [hpow_i] at hnext ⊢; rw [hpow_eq]; omega
    · simp only [his1, ↓reduceIte]; have hge2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ s by omega) (by omega)
      unfold lr07StageSize at *
      rw [ico_win_full (by omega), ico_win_full (by omega)]
      have hpow2 : 3 ^ (k - 1 - (j.1 / 3 + 1)) = 3 ^ (k - 2 - j.1 / 3) := by congr 1; omega
      rw [hpow2] at hpow_i hnx2 ⊢; rw [hpow_i] at hnext ⊢; omega
private theorem lr07CascadeSrpt_remTime_drain {k : ℕ} (hk : 1 ≤ k) (j : Fin (lr07CascadeNumJobs k)) (t : ℕ)
    (hj3 : j.1 < 3 * k) (hjm2 : j.1 % 3 = 2) (hge : lr07StageStart k k + lr07TailLen k ≤ t) :
    remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) j t =
      if t ≤ lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3)
      then lr07DrainStep (k - 1 - j.1 / 3)
      else lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j.1 / 3) - t := by
  have hi : j.1 / 3 < k := by omega
  have hnext := lr07StageStart_succ hi; have hm2f : ¬ j.1 % 3 < 2 := by omega
  have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl
  unfold remTime; rw [lr07CascadeSrpt_workDone_stage hk j t hj3]
  simp only [lr07CascadeJobs, lr07SrptWork, hj3, hm2f, ↓reduceIte]
  by_cases hi1 : j.1 / 3 + 1 < k
  · simp only [hi1, ↓reduceIte]
    have hnx2 : lr07StageStart k (j.1 / 3 + 2) =
        lr07StageStart k (j.1 / 3 + 1) + 6 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := lr07StageStart_succ hi1
    have hle_k2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
    have hdstep := lr07DrainStart_add_step (k - 1 - j.1 / 3)
    have hpow1 : 3 ^ (k - 1 - j.1 / 3) = 3 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := by
      rw [show k - 1 - j.1 / 3 = (k - 1 - (j.1 / 3 + 1)) + 1 by omega, pow3_succ_mul]
    have hds_eq : lr07DrainStep (k - 1 - j.1 / 3) = 4 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := by
      unfold lr07DrainStep; simp only [show k - 1 - j.1 / 3 ≠ 0 by omega, ↓reduceIte]
      rw [show k - 1 - j.1 / 3 - 1 = k - 1 - (j.1 / 3 + 1) by omega]
    unfold lr07StageSize at *
    have hfa : lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3) +
        (lr07StageStart k (j.1 / 3 + 1) - (lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3))) ≤ t := by
      omega
    have hfb : lr07StageStart k (j.1 / 3 + 1) + 4 * 3 ^ (k - 1 - (j.1 / 3 + 1)) +
        (lr07StageStart k (j.1 / 3 + 2) - (lr07StageStart k (j.1 / 3 + 1) + 4 * 3 ^ (k - 1 - (j.1 / 3 + 1)))) ≤ t := by
      omega
    rw [ico_win_full hfa, ico_win_full hfb]; have hsum_pre : 4 * 3 ^ (k - 1 - j.1 / 3) -
        ((lr07StageStart k (j.1 / 3 + 1) - (lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3))) +
          (lr07StageStart k (j.1 / 3 + 2) -
            (lr07StageStart k (j.1 / 3 + 1) + 4 * 3 ^ (k - 1 - (j.1 / 3 + 1))))) =
        lr07DrainStep (k - 1 - j.1 / 3) := by omega
    rw [← Nat.sub_sub, hsum_pre]
    by_cases hle : t ≤ lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3)
    · simp only [hle, ↓reduceIte, Nat.sub_zero]
    · simp only [hle, ↓reduceIte]; omega
  · simp only [hi1, ↓reduceIte]; have hr0 : k - 1 - j.1 / 3 = 0 := by omega
    have hpow0 : 3 ^ (k - 1 - j.1 / 3) = 1 := hr0 ▸ pow_zero 3; have hkeq : j.1 / 3 + 1 = k := by omega
    have hnextk : lr07StageStart k k = lr07StageStart k (j.1 / 3) + 6 := by
      rw [← congrArg (lr07StageStart k) hkeq, hnext, hpow0]
    unfold lr07StageSize at *; rw [hr0, pow_zero]
    rw [ico_win_full (by omega)]; have hds0 : lr07DrainStep 0 = 2 := rfl; have hde0 : lr07DrainEnd 0 = 2 := rfl
    have hst0 : lr07DrainStart 0 = 0 := rfl
    have hpre0 : 4 * 1 - (lr07StageStart k k - (lr07StageStart k (j.1 / 3) + 4 * 1)) = 2 := by omega
    rw [← Nat.sub_sub, hpre0]; simp only [hds0, hde0, hst0]
    by_cases hle : t ≤ lr07StageStart k k + lr07TailLen k + 0
    · simp only [hle, ↓reduceIte, Nat.sub_zero]
    · simp only [hle, ↓reduceIte]; omega
private theorem lr07CascadeSrpt_drain_unf {k : ℕ} (hk : 1 ≤ k) (t : ℕ)
    (hge : lr07StageStart k k + lr07TailLen k ≤ t) (j : Fin (lr07CascadeNumJobs k))
    (hrem : 0 < remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) j t) :
    j.1 < 3 * k ∧ j.1 % 3 = 2 ∧
    t < lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j.1 / 3) := by
  have hj3 : j.1 < 3 * k := by
    by_contra hlt3; unfold remTime at hrem; rw [workDone_schedOfSlots] at hrem
    simp only [lr07CascadeSrptSlots, hlt3, ↓reduceIte, lr07CascadeJobs] at hrem
    have hjlt := j.2; unfold lr07CascadeNumJobs at hjlt
    have hlt_t : lr07StageStart k k + (j.1 - 3 * k) / 2 < t := by omega
    simp only [filter_singleton, hlt_t, ↓reduceIte, card_singleton] at hrem; omega
  have hm2 : j.1 % 3 = 2 := by
    by_contra hne; have hlt2 : j.1 % 3 < 2 := by omega
    unfold remTime at hrem; rw [lr07CascadeSrpt_workDone_stage hk j t hj3] at hrem
    have hnext := lr07StageStart_succ (show j.1 / 3 < k by omega)
    have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl
    simp only [lr07CascadeJobs, lr07SrptWork, hj3, hlt2, ↓reduceIte] at hrem; unfold lr07StageSize at hrem
    rw [ico_win_full (by omega)] at hrem; omega
  refine ⟨hj3, hm2, ?_⟩
  rw [lr07CascadeSrpt_remTime_drain hk j t hj3 hm2 hge] at hrem
  have hstep := lr07DrainStart_add_step (k - 1 - j.1 / 3); have hsp := lr07DrainStep_pos (k - 1 - j.1 / 3)
  split_ifs at hrem <;> omega
private theorem lr07CascadeSrpt_valid {k : ℕ} (hk : 1 ≤ k) :
    ValidPMSched 2 (lr07CascadeJobs k) (lr07CascadeSrpt k) (lr07CascadeHorizon k) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hph1, hph2, hph3⟩ := lr07CascadeSrpt_phase_spec hk
  have hsubH := lr07CascadeSrptSlots_sub hk
  refine ⟨?_, ?_, fun t ht => eq_empty_iff_forall_notMem.mpr fun j hj => by
    have := mem_range.mp (hsubH j ((mem_schedOfSlots _ _ _).mp hj)); omega, fun j => ?_⟩
  · intro t; by_cases ht1 : t < lr07StageStart k k
    · obtain ⟨i, hi, hge, hlt⟩ := exists_unique_lr07_stage ht1; rw [hph1 i hi t hge hlt]
      split_ifs <;> [exact card_le_two; simp; exact card_le_two]
    · by_cases ht2 : t < lr07StageStart k k + lr07TailLen k
      · rw [hph2 t (by omega) ht2]; exact card_le_two
      · have hinj : Set.InjOn (fun j : Fin (lr07CascadeNumJobs k) =>
            (⟨(k - 1 - j.1 / 3) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
            (lr07CascadeSrpt k t : Set (Fin (lr07CascadeNumJobs k))) := fun j₁ hj₁ j₂ hj₂ heq => by
          have h1 := (hph3 t (by omega) j₁).mp hj₁; have h2 := (hph3 t (by omega) j₂).mp hj₂
          have hpar : (k - 1 - j₁.1 / 3) % 2 = (k - 1 - j₂.1 / 3) % 2 := congrArg Fin.val heq
          have hreq : k - 1 - j₁.1 / 3 = k - 1 - j₂.1 / 3 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with ha | hb
            · have hde : lr07DrainEnd (k - 1 - j₁.1 / 3) ≤ lr07DrainStart (k - 1 - j₂.1 / 3) := by
                unfold lr07DrainStart; simp only [show ¬ k - 1 - j₂.1 / 3 < 2 by omega, ↓reduceIte]
                exact lr07DrainEnd_strictMono.monotone (by omega)
              omega
            · have hde : lr07DrainEnd (k - 1 - j₂.1 / 3) ≤ lr07DrainStart (k - 1 - j₁.1 / 3) := by
                unfold lr07DrainStart; simp only [show ¬ k - 1 - j₁.1 / 3 < 2 by omega, ↓reduceIte]
                exact lr07DrainEnd_strictMono.monotone (by omega)
              omega
          ext; omega
        rw [← Finset.card_image_of_injOn hinj]; exact le_trans (Finset.card_le_univ _) (by simp)
  · intro t j hj; have hm := (mem_schedOfSlots _ _ _).mp hj
    unfold lr07CascadeSrptSlots at hm; unfold lr07CascadeJobs; by_cases hj3 : j.1 < 3 * k
    · simp only [hj3, ↓reduceIte] at hm ⊢; have hle_k := lr07StageStart_mono k (show j.1 / 3 ≤ k by omega) le_rfl
      split_ifs at hm with hm2 hi1
      · rw [mem_Ico] at hm; omega
      · have hle1 := lr07StageStart_mono k (show j.1 / 3 ≤ j.1 / 3 + 1 by omega) (by omega)
        rcases mem_union.mp hm with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2 <;> (rw [mem_Ico] at *; omega)
        · rw [mem_Ico] at h3; omega
      · rcases mem_union.mp hm with h1 | h2 <;> (rw [mem_Ico] at *; omega)
    · simp only [hj3, ↓reduceIte, mem_singleton] at hm ⊢; omega
  · rw [schedOfSlots_filter_range _ _ _ (hsubH j)]; by_cases hj3 : j.1 < 3 * k
    · have hEq_wd : (lr07CascadeSrptSlots k j).card = workDone (lr07CascadeSrpt k) j (lr07CascadeHorizon k) := by
        rw [workDone_schedOfSlots]; congr 1; ext x; simp only [mem_filter]
        exact ⟨fun hx => ⟨hx, mem_range.mp (hsubH j hx)⟩, fun h => h.1⟩
      rw [hEq_wd]; by_cases hm2 : j.1 % 3 < 2
      · rw [lr07CascadeSrpt_workDone_stage hk j _ hj3]
        have hnext := lr07StageStart_succ (show j.1 / 3 < k by omega)
        have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl
        unfold lr07CascadeJobs lr07CascadeHorizon lr07SrptWork; simp only [hj3, hm2, hk0, ↓reduceIte]
        unfold lr07StageSize; rw [ico_win_full (by omega)]
      · have hge : lr07StageStart k k + lr07TailLen k ≤ lr07CascadeHorizon k := by
          unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]; omega
        have hrl := lr07CascadeSrpt_remTime_drain hk j (lr07CascadeHorizon k) hj3 (by omega) hge
        have hdle := lr07DrainEnd_strictMono.monotone (show k - 1 - j.1 / 3 ≤ k - 1 by omega)
        have hrem0 : remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) j (lr07CascadeHorizon k) = 0 := by
          rw [hrl]; unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]
          have hnot_le : ¬ lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1) ≤
              lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3) := by
            have := lr07DrainStart_add_step (k - 1 - j.1 / 3); have := lr07DrainStep_pos (k - 1 - j.1 / 3); omega
          simp only [hnot_le, ↓reduceIte]; omega
        have hle_proc : workDone (lr07CascadeSrpt k) j (lr07CascadeHorizon k) ≤ (lr07CascadeJobs k j).proc := by
          rw [lr07CascadeSrpt_workDone_stage hk j _ hj3]; unfold lr07CascadeJobs lr07SrptWork
          simp only [hj3, hm2, ↓reduceIte]; have hnext := lr07StageStart_succ (show j.1 / 3 < k by omega)
          have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl
          by_cases hi1 : j.1 / 3 + 1 < k
          · simp only [hi1, ↓reduceIte]
            have hnx2 : lr07StageStart k (j.1 / 3 + 2) =
                lr07StageStart k (j.1 / 3 + 1) + 6 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := lr07StageStart_succ hi1
            have hle_k2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
            have hpow1 : 3 ^ (k - 1 - j.1 / 3) = 3 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := by
              rw [show k - 1 - j.1 / 3 = (k - 1 - (j.1 / 3 + 1)) + 1 by omega, pow3_succ_mul]
            have hds_eq : lr07DrainStep (k - 1 - j.1 / 3) = 4 * 3 ^ (k - 1 - (j.1 / 3 + 1)) := by
              unfold lr07DrainStep; simp only [show k - 1 - j.1 / 3 ≠ 0 by omega, ↓reduceIte]
              rw [show k - 1 - j.1 / 3 - 1 = k - 1 - (j.1 / 3 + 1) by omega]
            unfold lr07StageSize at *; have hdstep := lr07DrainStart_add_step (k - 1 - j.1 / 3)
            have hfa : lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3) +
                (lr07StageStart k (j.1 / 3 + 1) - (lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3))) ≤
                lr07CascadeHorizon k := by unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]; omega
            have hfb : lr07StageStart k (j.1 / 3 + 1) + 4 * 3 ^ (k - 1 - (j.1 / 3 + 1)) +
                (lr07StageStart k (j.1 / 3 + 2) - (lr07StageStart k (j.1 / 3 + 1) +
                  4 * 3 ^ (k - 1 - (j.1 / 3 + 1)))) ≤ lr07CascadeHorizon k := by
              unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]; omega
            have hfc : lr07StageStart k k + lr07TailLen k + lr07DrainStart (k - 1 - j.1 / 3) +
                lr07DrainStep (k - 1 - j.1 / 3) ≤ lr07CascadeHorizon k := by
              unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]; omega
            rw [ico_win_full hfa, ico_win_full hfb, ico_win_full hfc]; omega
          · simp only [hi1, ↓reduceIte]; have hr0 : k - 1 - j.1 / 3 = 0 := by omega
            have hpow0 : 3 ^ (k - 1 - j.1 / 3) = 1 := by rw [hr0, pow_zero]
            have hkeq : j.1 / 3 + 1 = k := by omega
            have hnextk : lr07StageStart k k = lr07StageStart k (j.1 / 3) + 6 := by
              rw [← congrArg (lr07StageStart k) hkeq, hnext, hpow0, Nat.mul_one]
            unfold lr07StageSize at *
            have hfa : lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3) +
                (lr07StageStart k k - (lr07StageStart k (j.1 / 3) + 4 * 3 ^ (k - 1 - j.1 / 3))) ≤
                lr07CascadeHorizon k := by unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]; omega
            have hfc : lr07StageStart k k + lr07TailLen k + lr07DrainStart 0 + lr07DrainStep 0 ≤
                lr07CascadeHorizon k := by
              rw [hr0] at hdle; unfold lr07CascadeHorizon; simp only [hk0, ↓reduceIte]
              have hds0 : lr07DrainStep 0 = 2 := rfl; have hde0 : lr07DrainEnd 0 = 2 := rfl
              have hst0 : lr07DrainStart 0 = 0 := rfl; omega
            rw [ico_win_full hfa, ico_win_full hfc, hpow0]; have hds0 : lr07DrainStep 0 = 2 := rfl; omega
        unfold remTime at hrem0; omega
    · simp [lr07CascadeSrptSlots, lr07CascadeJobs, hj3]
private theorem lr07CascadeSrpt_wc {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (_ht : t < lr07CascadeHorizon k) :
    (lr07CascadeSrpt k t).card = min 2 (unfinishedAt (lr07CascadeJobs k) (lr07CascadeSrpt k) t).card := by
  obtain ⟨hph1, hph2, hph3⟩ := lr07CascadeSrpt_phase_spec hk
  have hvalid := lr07CascadeSrpt_valid hk
  have hsub_u : lr07CascadeSrpt k t ⊆ unfinishedAt (lr07CascadeJobs k) (lr07CascadeSrpt k) t :=
    fun j hj => mem_unfinishedAt_of_mem_sched hvalid hj
  have hcard_le_u := card_le_card hsub_u; have hcard_le_2 := hvalid.card_le t
  by_cases hfull : (lr07CascadeSrpt k t).card = 2
  · omega
  · suffices heq : unfinishedAt (lr07CascadeJobs k) (lr07CascadeSrpt k) t ⊆ lr07CascadeSrpt k t by
      have := eq_of_subset_of_card_le hsub_u (card_le_card heq); rw [← this]; omega
    intro j hj; obtain ⟨hrel, hrem⟩ := (mem_unfinishedAt_iff _ _ _ _).mp hj; by_contra hnot
    by_cases ht1 : t < lr07StageStart k k
    · obtain ⟨i, hi, hge, hlt⟩ := exists_unique_lr07_stage ht1; rw [hph1 i hi t hge hlt] at hfull hnot
      split_ifs at hfull hnot with h1 hi0
      · rw [card_pair (by simp [Fin.ext_iff])] at hfull; exact hfull rfl
      · subst hi0; rw [zero_add] at hlt; by_cases hj3 : j.1 < 3 * k
        · have hdiv0 : j.1 / 3 = 0 := by
            by_contra hne; have := lr07StageStart_mono k (show 1 ≤ j.1 / 3 by omega) (by omega)
            simp only [lr07CascadeJobs, hj3, ↓reduceIte] at hrel; omega
          by_cases hm2 : j.1 % 3 < 2
          · unfold remTime at hrem; rw [lr07CascadeSrpt_workDone_stage hk j t hj3] at hrem
            simp only [lr07CascadeJobs, lr07SrptWork, hj3, hm2, hdiv0, ↓reduceIte] at hrem
            rw [ico_win_full (by omega)] at hrem; omega
          · exact hnot (by simp only [mem_singleton, Fin.ext_iff]; omega)
        · simp only [lr07CascadeJobs, hj3, ↓reduceIte] at hrel; omega
      · rw [card_pair (by simp [Fin.ext_iff]; omega)] at hfull; exact hfull rfl
    · by_cases ht2 : t < lr07StageStart k k + lr07TailLen k
      · rw [hph2 t (by omega) ht2, card_pair (by simp [Fin.ext_iff])] at hfull; exact hfull rfl
      · let base := lr07StageStart k k + lr07TailLen k
        obtain ⟨hj3, hm2, hδ_lt_r⟩ := lr07CascadeSrpt_drain_unf hk t (by omega) j hrem
        let r := k - 1 - j.1 / 3
        have hδ_lt_start : t < base + lr07DrainStart r := by
          by_contra hge
          exact hnot ((hph3 t (by omega) j).mpr ⟨hj3, hm2, by dsimp only [base, r] at hge ⊢; omega, hδ_lt_r⟩)
        have hr_ge2 : 2 ≤ r := by
          by_contra hlt2; have : lr07DrainStart r = 0 := by unfold lr07DrainStart; simp [show r < 2 by omega]
          omega
        have hex_par : ∀ b : ℕ, b < 2 →
            ∃ s < r, s % 2 = b ∧ base + lr07DrainStart s ≤ t ∧ t < base + lr07DrainEnd s := fun b hb => by
          have hex_s : ∃ s, s < r ∧ s % 2 = b ∧ t < base + lr07DrainEnd s := by
            have hst : lr07DrainStart r = lr07DrainEnd (r - 2) := by
              unfold lr07DrainStart; simp [show ¬ r < 2 by omega]
            rw [hst] at hδ_lt_start; by_cases hpar : (r - 2) % 2 = b
            · exact ⟨r - 2, by omega, hpar, hδ_lt_start⟩
            · have := lr07DrainEnd_strictMono (show r - 2 < r - 1 by omega); exact ⟨r - 1, by omega, by omega, by omega⟩
          let s := Nat.find hex_s; have hs := Nat.find_spec hex_s; refine ⟨s, hs.1, hs.2.1, ?_, hs.2.2⟩
          unfold lr07DrainStart; split_ifs with hs2
          · omega
          · by_contra hlt_prev; exact Nat.find_min hex_s (show s - 2 < s by omega) ⟨by omega, by omega, by omega⟩
        obtain ⟨s0, hs0r, hs0p, hs0ge, hs0lt⟩ := hex_par 0 (by decide)
        obtain ⟨s1, hs1r, hs1p, hs1ge, hs1lt⟩ := hex_par 1 (by decide)
        have hmem_s : ∀ s, s < r → base + lr07DrainStart s ≤ t → t < base + lr07DrainEnd s →
            (⟨3 * (k - 1 - s) + 2, by unfold lr07CascadeNumJobs; omega⟩ : Fin _) ∈
            lr07CascadeSrpt k t := fun s hsr hsg hsl => by
          have hd : (3 * (k - 1 - s) + 2) / 3 = k - 1 - s := by omega
          exact (hph3 t (by omega) _).mpr ⟨by dsimp only; omega, by dsimp only; omega,
            by simpa [hd, show k - 1 - (k - 1 - s) = s by omega] using hsg,
            by simpa [hd, show k - 1 - (k - 1 - s) = s by omega] using hsl⟩
        have hpair : ({⟨3 * (k - 1 - s0) + 2, by unfold lr07CascadeNumJobs; omega⟩,
            ⟨3 * (k - 1 - s1) + 2, by unfold lr07CascadeNumJobs; omega⟩} : Finset _) ⊆ lr07CascadeSrpt k t :=
          fun x hx => by rcases mem_insert.mp hx with rfl | h'
                         · exact hmem_s s0 hs0r hs0ge hs0lt
                         · rw [mem_singleton.mp h']; exact hmem_s s1 hs1r hs1ge hs1lt
        have hc := card_le_card hpair; rw [card_pair (by simp [Fin.ext_iff]; omega)] at hc; omega
private theorem lr07CascadeSrpt_prio {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (_ht : t < lr07CascadeHorizon k)
    (j : Fin (lr07CascadeNumJobs k)) (hj : j ∈ lr07CascadeSrpt k t)
    (l : Fin (lr07CascadeNumJobs k)) (hl : l ∈ unfinishedAt (lr07CascadeJobs k) (lr07CascadeSrpt k) t)
    (hlnot : l ∉ lr07CascadeSrpt k t) :
    remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) j t ≤ remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) l t := by
  obtain ⟨hph1, hph2, hph3⟩ := lr07CascadeSrpt_phase_spec hk
  obtain ⟨hl_rel, hl_rem⟩ := (mem_unfinishedAt_iff _ _ _ _).mp hl
  by_cases ht1 : t < lr07StageStart k k
  · obtain ⟨i, hi, hge, hlt⟩ := exists_unique_lr07_stage ht1; rw [hph1 i hi t hge hlt] at hj hlnot
    have hl3 : l.1 < 3 * k := by by_contra hge3; simp only [lr07CascadeJobs, hge3, ↓reduceIte] at hl_rel; omega
    have hl_le_i : l.1 / 3 ≤ i := by
      by_contra hgt; have := lr07StageStart_mono k (show i + 1 ≤ l.1 / 3 by omega) (by omega)
      simp only [lr07CascadeJobs, hl3, ↓reduceIte] at hl_rel; omega
    have hlm2 : l.1 % 3 = 2 := by
      by_contra hne; have hlt2 : l.1 % 3 < 2 := by omega
      unfold remTime at hl_rem; rw [lr07CascadeSrpt_workDone_stage hk l t hl3] at hl_rem
      simp only [lr07CascadeJobs, lr07SrptWork, hl3, hlt2, ↓reduceIte] at hl_rem; by_cases hli : l.1 / 3 = i
      · rw [hli] at hl_rem
        have hlt_p : t < lr07StageStart k i + lr07StageSize k i := by split_ifs at hl_rem <;> omega
        simp only [hlt_p, ↓reduceIte, mem_insert, mem_singleton, Fin.ext_iff] at hlnot; omega
      · have hle_i := lr07StageStart_mono k (show l.1 / 3 + 1 ≤ i by omega) (by omega)
        have hnl := lr07StageStart_succ (show l.1 / 3 < k by omega)
        unfold lr07StageSize at hl_rem; rw [ico_win_full (by omega)] at hl_rem; omega
    rw [lr07CascadeSrpt_remTime_stage hk l t hl3 hlm2 i hi hge hlt hl_le_i]
    by_cases h1 : t < lr07StageStart k i + lr07StageSize k i
    · simp only [h1, ↓reduceIte, mem_insert, mem_singleton, Fin.ext_iff] at hj
      have hrem_j_le : remTime (lr07CascadeJobs k) (lr07CascadeSrpt k) j t ≤ lr07StageSize k i := by
        unfold remTime lr07CascadeJobs
        simp only [show j.1 < 3 * k by omega, show j.1 / 3 = i by omega, ↓reduceIte]; omega
      have hpow1 : i ≥ 1 → lr07StageSize k i ≤ 2 * 3 ^ (k - i) := fun hi1 => by
        unfold lr07StageSize; rw [show k - i = (k - 1 - i) + 1 by omega, pow3_succ_mul]; omega
      have hpowg : l.1 / 3 + 1 < i → lr07StageSize k i ≤ 4 * 3 ^ (k - 2 - l.1 / 3) := fun _ => by
        unfold lr07StageSize; exact Nat.mul_le_mul_left 4 (pow3_le (by omega))
      by_cases hli : l.1 / 3 = i
      · simp only [lr07SrptRemStage, hli, ↓reduceIte, le_of_lt h1]; omega
      · by_cases hli1 : l.1 / 3 + 1 = i
        · simp only [lr07SrptRemStage, hli, hli1, ↓reduceIte, le_of_lt h1]; have := hpow1 (by omega); omega
        · simp only [lr07SrptRemStage, hli, hli1, ↓reduceIte]; have := hpowg (by omega); omega
    · simp only [h1, ↓reduceIte] at hj hlnot; have hl_old : l.1 / 3 + 1 < i := by
        split_ifs at hlnot with hi0
        · simp only [mem_singleton, Fin.ext_iff] at hlnot; omega
        · simp only [mem_insert, mem_singleton, Fin.ext_iff] at hlnot; omega
      simp only [lr07SrptRemStage, show l.1 / 3 ≠ i by omega, show l.1 / 3 + 1 ≠ i by omega, ↓reduceIte]
      have hjm : j.1 < 3 * k ∧ j.1 % 3 = 2 ∧ (j.1 / 3 = i ∨ j.1 / 3 + 1 = i) := by
        split_ifs at hj with hi0
        · simp only [mem_singleton, Fin.ext_iff] at hj; omega
        · simp only [mem_insert, mem_singleton, Fin.ext_iff] at hj; omega
      rw [lr07CascadeSrpt_remTime_stage hk j t hjm.1 hjm.2.1 i hi hge hlt (by omega)]
      have hpow_cmp : 2 * 3 ^ (k - i) ≤ 4 * 3 ^ (k - 2 - l.1 / 3) := by
        have := pow3_le (show k - i ≤ k - 2 - l.1 / 3 by omega); omega
      have hpow_cmp2 : lr07StageSize k i ≤ 4 * 3 ^ (k - 2 - l.1 / 3) := by
        unfold lr07StageSize; exact Nat.mul_le_mul_left 4 (pow3_le (by omega))
      rcases hjm.2.2 with hji | hji1
      · simp only [lr07SrptRemStage, hji, ↓reduceIte]; split_ifs <;> omega
      · simp only [lr07SrptRemStage, show j.1 / 3 ≠ i by omega, hji1, ↓reduceIte]; split_ifs <;> omega
  · by_cases ht2 : t < lr07StageStart k k + lr07TailLen k
    · rw [hph2 t (by omega) ht2] at hj; have hj_unit : (lr07CascadeJobs k j).proc = 1 := by
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hj
        simp [lr07CascadeJobs, show ¬ j.1 < 3 * k by omega]
      unfold remTime at hl_rem ⊢; omega
    · let base := lr07StageStart k k + lr07TailLen k; have hj_info := (hph3 t (by omega) j).mp hj
      obtain ⟨hl3, hlm2, hl_lt_end⟩ := lr07CascadeSrpt_drain_unf hk t (by omega) l hl_rem
      rw [lr07CascadeSrpt_remTime_drain hk j t hj_info.1 hj_info.2.1 (by omega),
        lr07CascadeSrpt_remTime_drain hk l t hl3 hlm2 (by omega)]
      let rj := k - 1 - j.1 / 3; let rl := k - 1 - l.1 / 3; have hl_lt_start : t < base + lr07DrainStart rl := by
        by_contra hge
        exact hlnot ((hph3 t (by omega) l).mpr ⟨hl3, hlm2, by dsimp only [base, rl] at hge ⊢; omega, hl_lt_end⟩)
      have hrl_ge2 : 2 ≤ rl := by
        by_contra hlt2; have : lr07DrainStart rl = 0 := by unfold lr07DrainStart; simp [show rl < 2 by omega]
        omega
      have hrj_lt_rl : rj < rl := by
        by_contra hge; have hle_s : lr07DrainStart rl ≤ lr07DrainStart rj := by
          unfold lr07DrainStart; simp only [show ¬ rl < 2 by omega, show ¬ rj < 2 by omega, ↓reduceIte]
          exact lr07DrainEnd_strictMono.monotone (by omega)
        have hgej : base + lr07DrainStart rj ≤ t := hj_info.2.2.1; omega
      have hrem_j_le : (if t ≤ base + lr07DrainStart rj then lr07DrainStep rj
          else base + lr07DrainEnd rj - t) ≤ lr07DrainStep rj := by
        have := lr07DrainStart_add_step rj; split_ifs <;> omega
      have hstep_mono : lr07DrainStep rj ≤ lr07DrainStep rl := by
        unfold lr07DrainStep; by_cases hrj0 : rj = 0
        · simp only [hrj0, show rl ≠ 0 by omega, ↓reduceIte]
          have : 1 ≤ 3 ^ (rl - 1) := Nat.one_le_pow _ 3 (by decide); omega
        · simp only [hrj0, show rl ≠ 0 by omega, ↓reduceIte]
          exact Nat.mul_le_mul_left 4 (pow3_le (by omega))
      have htle_rl : t ≤ base + lr07DrainStart rl := le_of_lt hl_lt_start
      change (if t ≤ base + lr07DrainStart rj then lr07DrainStep rj else base + lr07DrainEnd rj - t) ≤
        (if t ≤ base + lr07DrainStart rl then lr07DrainStep rl else base + lr07DrainEnd rl - t)
      simp only [htle_rl, ↓reduceIte]; exact le_trans hrem_j_le hstep_mono
/-- Exact `SRPT` validity and closed-form total flow time `lr07CascadeSrptFlow k` for all `k ≥ 1`. -/
theorem lr07CascadeSrpt_isSRPT_and_flow {k : ℕ} (hk : 1 ≤ k) :
    IsSRPTSched 2 (lr07CascadeJobs k) (lr07CascadeSrpt k) (lr07CascadeHorizon k) ∧
    totalFlowTime (lr07CascadeJobs k) (lr07CascadeSrpt k) (lr07CascadeHorizon k) = lr07CascadeSrptFlow k := by
  have hsubH := lr07CascadeSrptSlots_sub hk
  refine ⟨⟨lr07CascadeSrpt_valid hk, lr07CascadeSrpt_wc hk, lr07CascadeSrpt_prio hk⟩, ?_⟩
  unfold totalFlowTime flowTime; have hflow_j : ∀ j : Fin (lr07CascadeNumJobs k),
      completionTime (lr07CascadeSrpt k) (lr07CascadeHorizon k) j - (lr07CascadeJobs k j).release =
      if j.1 < 3 * k then if j.1 % 3 < 2 then lr07StageSize k (j.1 / 3)
        else lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j.1 / 3) - lr07StageStart k (j.1 / 3)
      else 1 := fun j => by
    by_cases hj3 : j.1 < 3 * k
    · simp only [hj3, ↓reduceIte]; have hnext := lr07StageStart_succ (show j.1 / 3 < k by omega)
      have hle_k := lr07StageStart_mono k (show j.1 / 3 + 1 ≤ k by omega) le_rfl; by_cases hm2 : j.1 % 3 < 2
      · simp only [hm2, ↓reduceIte]; have hp_pos := lr07StageSize_pos k (j.1 / 3)
        rw [completionTime_schedOfSlots_eq (lr07CascadeSrptSlots k) (lr07CascadeHorizon k) j
          (lr07StageStart k (j.1 / 3) + lr07StageSize k (j.1 / 3)) (by omega) (hsubH j)
          (fun u hu => by simp only [lr07CascadeSrptSlots, hj3, hm2, ↓reduceIte, mem_Ico] at hu; omega)
          (by simp only [lr07CascadeSrptSlots, hj3, hm2, ↓reduceIte, mem_Ico]; omega)]; simp [lr07CascadeJobs, hj3]
      · simp only [hm2, ↓reduceIte]; let base := lr07StageStart k k + lr07TailLen k; let r := k - 1 - j.1 / 3
        have hdstep := lr07DrainStart_add_step r; have hstep_pos := lr07DrainStep_pos r
        rw [completionTime_schedOfSlots_eq (lr07CascadeSrptSlots k) (lr07CascadeHorizon k) j
          (base + lr07DrainEnd r) (by omega) (hsubH j) (fun u hu => by
            simp only [lr07CascadeSrptSlots, hj3, hm2, ↓reduceIte] at hu; split_ifs at hu with hi1
            · have hle_k2 := lr07StageStart_mono k (show j.1 / 3 + 2 ≤ k by omega) le_rfl
              rcases mem_union.mp hu with h12 | h3
              · rcases mem_union.mp h12 with h1 | h2 <;> (rw [mem_Ico] at *; omega)
              · rw [mem_Ico] at h3; dsimp only [base, r]; omega
            · have hr0 : r = 0 := by omega
              rw [hr0]; rcases mem_union.mp hu with h1 | h2 <;> (rw [mem_Ico] at *; omega))
          (by simp only [lr07CascadeSrptSlots, hj3, hm2, ↓reduceIte]; split_ifs with hi1
              · exact mem_union_right _ (mem_Ico.mpr
                  ⟨by dsimp only [base, r] at *; omega, by dsimp only [base, r] at *; omega⟩)
              · have hr0 : r = 0 := by omega
                rw [hr0] at hdstep hstep_pos ⊢; exact mem_union_right _ (mem_Ico.mpr
                  ⟨by dsimp only [base, r] at *; omega, by dsimp only [base, r] at *; omega⟩))]
        simp [lr07CascadeJobs, hj3, base, r]
    · simp only [hj3, ↓reduceIte]; rw [completionTime_schedOfSlots_eq (lr07CascadeSrptSlots k) (lr07CascadeHorizon k) j
        (lr07StageStart k k + (j.1 - 3 * k) / 2 + 1) (by omega) (hsubH j)
        (fun u hu => by simp only [lr07CascadeSrptSlots, hj3, ↓reduceIte, mem_singleton] at hu; omega)
        (by simp [lr07CascadeSrptSlots, hj3])]; simp [lr07CascadeJobs, hj3]
  rw [sum_congr rfl fun j _ => hflow_j j,
    Fin.sum_univ_eq_sum_range (fun x => if x < 3 * k then if x % 3 < 2 then lr07StageSize k (x / 3)
      else lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - x / 3) - lr07StageStart k (x / 3)
      else 1) (lr07CascadeNumJobs k)]
  unfold lr07CascadeNumJobs; rw [sum_range_add]
  have hL : ∑ x ∈ range (3 * k), (if x < 3 * k then if x % 3 < 2 then lr07StageSize k (x / 3)
      else lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - x / 3) - lr07StageStart k (x / 3) else 1) =
      ∑ x ∈ range (3 * k), (if x % 3 < 2 then lr07StageSize k (x / 3)
      else lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - x / 3) - lr07StageStart k (x / 3)) :=
    sum_congr rfl fun x hx => ite_eq_left_iff.mpr fun h => absurd (mem_range.mp hx) h
  have hR : ∑ x ∈ range (2 * lr07TailLen k), (if 3 * k + x < 3 * k then if (3 * k + x) % 3 < 2 then
      lr07StageSize k ((3 * k + x) / 3) else lr07StageStart k k + lr07TailLen k +
      lr07DrainEnd (k - 1 - (3 * k + x) / 3) - lr07StageStart k ((3 * k + x) / 3) else 1) =
      2 * lr07TailLen k := by
    rw [sum_congr rfl fun x _ => ite_eq_right_iff.mpr fun h => by omega]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
  rw [hL, hR, sum_range_three_mul]
  have hstep : ∑ i ∈ range k, ((if (3 * i) % 3 < 2 then lr07StageSize k (3 * i / 3) else
        lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - 3 * i / 3) - lr07StageStart k (3 * i / 3)) +
      (if (3 * i + 1) % 3 < 2 then lr07StageSize k ((3 * i + 1) / 3) else lr07StageStart k k + lr07TailLen k +
        lr07DrainEnd (k - 1 - (3 * i + 1) / 3) - lr07StageStart k ((3 * i + 1) / 3)) +
      (if (3 * i + 2) % 3 < 2 then lr07StageSize k ((3 * i + 2) / 3) else lr07StageStart k k + lr07TailLen k +
        lr07DrainEnd (k - 1 - (3 * i + 2) / 3) - lr07StageStart k ((3 * i + 2) / 3))) =
      ∑ i ∈ range k, (4 * (2 * 3 ^ (k - 1 - i)) + (lr07StageStart k k + lr07TailLen k +
        lr07DrainEnd (k - 1 - i) - lr07StageStart k i)) := sum_congr rfl fun i _ => by
    have h0 : (3 * i) % 3 < 2 ∧ (3 * i) / 3 = i := ⟨by omega, by omega⟩
    have h1 : (3 * i + 1) % 3 < 2 ∧ (3 * i + 1) / 3 = i := ⟨by omega, by omega⟩
    have h2 : ¬ (3 * i + 2) % 3 < 2 ∧ (3 * i + 2) / 3 = i := ⟨by omega, by omega⟩
    simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, ↓reduceIte, lr07StageSize]; omega
  rw [hstep, sum_add_distrib, ← mul_sum, sum_two_mul_three_pow_rev k]; unfold lr07CascadeSrptFlow lr07TailLen; omega
/-- **Leonardi–Raz '07 Exact Cascade Checkpoints (`lr07_cascade_exact_checkpoints`):** Exact rational `SRPT / OPT`
progression on `m = 2` machines: `53/34 ≈ 1.559` (`k = 2`), `193/106 ≈ 1.821` (`k = 3`), `334/161 ≈ 2.075` (`k =
4`), and `845129/236194 ≈ 3.578 > 7/2` (`k = 10`). -/
theorem lr07_cascade_exact_checkpoints :
    (totalFlowTime (lr07CascadeJobs 2) (lr07CascadeSrpt 2) (lr07CascadeHorizon 2) = 212 ∧
     totalFlowTime (lr07CascadeJobs 2) (lr07CascadeOpt 2) (lr07CascadeHorizon 2) = 136 ∧
     (212 : ℚ) / 136 = 53 / 34 ∧ (1558 : ℚ) / 1000 < 53 / 34 ∧ (53 : ℚ) / 34 < 1559 / 1000) ∧
    (totalFlowTime (lr07CascadeJobs 3) (lr07CascadeSrpt 3) (lr07CascadeHorizon 3) = 772 ∧
     totalFlowTime (lr07CascadeJobs 3) (lr07CascadeOpt 3) (lr07CascadeHorizon 3) = 424 ∧
     (772 : ℚ) / 424 = 193 / 106 ∧ (1820 : ℚ) / 1000 < 193 / 106 ∧ (193 : ℚ) / 106 < 1821 / 1000) ∧
    (totalFlowTime (lr07CascadeJobs 4) (lr07CascadeSrpt 4) (lr07CascadeHorizon 4) = 2672 ∧
     totalFlowTime (lr07CascadeJobs 4) (lr07CascadeOpt 4) (lr07CascadeHorizon 4) = 1288 ∧
     (2672 : ℚ) / 1288 = 334 / 161 ∧ (2074 : ℚ) / 1000 < 334 / 161 ∧ (334 : ℚ) / 161 < 2075 / 1000) ∧
    (totalFlowTime (lr07CascadeJobs 10) (lr07CascadeSrpt 10) (lr07CascadeHorizon 10) = 3380516 ∧
     totalFlowTime (lr07CascadeJobs 10) (lr07CascadeOpt 10) (lr07CascadeHorizon 10) = 944776 ∧
     (3380516 : ℚ) / 944776 = 845129 / 236194 ∧ (7 : ℚ) / 2 < 845129 / 236194) := by
  have h2s := (lr07CascadeSrpt_isSRPT_and_flow (k := 2) (by decide)).2
  have h2o := (lr07CascadeOpt_valid_and_flow (k := 2) (by decide)).2
  have h3s := (lr07CascadeSrpt_isSRPT_and_flow (k := 3) (by decide)).2
  have h3o := (lr07CascadeOpt_valid_and_flow (k := 3) (by decide)).2
  have h4s := (lr07CascadeSrpt_isSRPT_and_flow (k := 4) (by decide)).2
  have h4o := (lr07CascadeOpt_valid_and_flow (k := 4) (by decide)).2
  have h10s := (lr07CascadeSrpt_isSRPT_and_flow (k := 10) (by decide)).2
  have h10o := (lr07CascadeOpt_valid_and_flow (k := 10) (by decide)).2
  have qeq : ∀ a b c d : ℕ, 0 < b → 0 < d → a * d = c * b → (a : ℚ) / b = c / d := fun a b c d hb hd h =>
    (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hb))
      (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hd))).mpr (by exact_mod_cast h)
  have qlt : ∀ a b c d : ℕ, 0 < b → 0 < d → a * d < c * b → (a : ℚ) / b < c / d := fun a b c d hb hd h =>
    (div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast h)
  exact ⟨⟨h2s.trans (by decide), by omega, qeq 212 136 53 34 (by decide) (by decide) (by decide),
      qlt 1558 1000 53 34 (by decide) (by decide) (by decide),
      qlt 53 34 1559 1000 (by decide) (by decide) (by decide)⟩,
    ⟨h3s.trans (by decide), by omega, qeq 772 424 193 106 (by decide) (by decide) (by decide),
      qlt 1820 1000 193 106 (by decide) (by decide) (by decide),
      qlt 193 106 1821 1000 (by decide) (by decide) (by decide)⟩,
    ⟨h4s.trans (by decide), by omega, qeq 2672 1288 334 161 (by decide) (by decide) (by decide),
      qlt 2074 1000 334 161 (by decide) (by decide) (by decide),
      qlt 334 161 2075 1000 (by decide) (by decide) (by decide)⟩,
    ⟨h10s.trans (by decide), by omega, qeq 3380516 944776 845129 236194 (by decide) (by decide) (by decide),
      qlt 7 2 845129 236194 (by decide) (by decide) (by decide)⟩⟩
/-- **Leonardi–Raz '07 General `Ω(log(min(n/m, P)))` Lower Bound (`lr07_cascade_general_lower_bound`):**
For every `k ≥ 1`, `P = 4 · 3^(k - 1) ≤ n / 2` (`k ≤ Nat.log 2 P`), `F_OPT = 16 · 3^k - 8`, and
`F_SRPT ≥ (4k + 16) · 3^k - 8`, yielding `(k + 4) * F_OPT ≤ 4 * F_SRPT`. -/
theorem lr07_cascade_general_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    let P := 4 * 3 ^ (k - 1); (∀ j, (lr07CascadeJobs k j).proc ≤ P) ∧ P ≤ lr07CascadeNumJobs k / 2 ∧
    k ≤ Nat.log 2 P ∧
    (4 * k + 16) * 3 ^ k - 8 ≤ totalFlowTime (lr07CascadeJobs k) (lr07CascadeSrpt k) (lr07CascadeHorizon k) ∧
    totalFlowTime (lr07CascadeJobs k) (lr07CascadeOpt k) (lr07CascadeHorizon k) = 16 * 3 ^ k - 8 ∧
    (k + 4) * totalFlowTime (lr07CascadeJobs k) (lr07CascadeOpt k) (lr07CascadeHorizon k) ≤
    4 * totalFlowTime (lr07CascadeJobs k) (lr07CascadeSrpt k) (lr07CascadeHorizon k) := by
  intro P; have hs := (lr07CascadeSrpt_isSRPT_and_flow hk).2; have ho := (lr07CascadeOpt_valid_and_flow hk).2
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide); have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow3_succ_mul]
  have hP_le : ∀ j, (lr07CascadeJobs k j).proc ≤ P := fun j => by
    unfold lr07CascadeJobs lr07StageSize; split_ifs <;> dsimp only [P]
    · exact Nat.mul_le_mul_left 4 (pow3_le (by omega))
    · have : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ 3 (by decide); omega
  have hP_n2 : P ≤ lr07CascadeNumJobs k / 2 := by unfold lr07CascadeNumJobs lr07TailLen P; omega
  have hk_log : k ≤ Nat.log 2 P := by
    rw [Nat.le_log_iff_pow_le (by decide) (by
      dsimp only [P]; exact Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 4) (pow3_pos (k - 1))))]
    have h23 : 2 ^ (k - 1) ≤ 3 ^ (k - 1) := Nat.pow_le_pow_left (by decide) (k - 1)
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow2_succ_mul]
    dsimp only [P]; omega
  have hlb : (4 * k + 16) * 3 ^ k - 8 ≤ lr07CascadeSrptFlow k := by
    unfold lr07CascadeSrptFlow; have hsum_ge : k * lr07TailLen k + 4 * 3 ^ k - 4 ≤ ∑ j ∈ range k,
          (lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j) - lr07StageStart k j) := by
      have hterm : ∀ j ∈ range k, lr07TailLen k + 3 * (3 ^ (k - j) - 1) + lr07DrainStep (k - 1 - j) ≤
          lr07StageStart k k + lr07TailLen k + lr07DrainEnd (k - 1 - j) - lr07StageStart k j := by
        intro j hj; have hjk := mem_range.mp hj; have hstep := lr07DrainStart_add_step (k - 1 - j)
        unfold lr07StageStart; rw [Nat.sub_self, pow_zero]; have hle1 : 3 ^ (k - j) ≤ 3 ^ k := pow3_le (by omega)
        have hge1 : 1 ≤ 3 ^ (k - j) := Nat.one_le_pow _ 3 (by decide); omega
      have hsum1 := sum_le_sum hterm; have hsplit : ∑ j ∈ range k,
          (lr07TailLen k + 3 * (3 ^ (k - j) - 1) + lr07DrainStep (k - 1 - j)) = k * lr07TailLen k +
          (∑ j ∈ range k, 3 * (3 ^ (k - j) - 1)) + (∑ j ∈ range k, lr07DrainStep (k - 1 - j)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul]
      have hsum_mid : 2 * ∑ j ∈ range k, 3 * (3 ^ (k - j) - 1) = 9 * (3 ^ k - 1) - 6 * k := by
        have heq : ∑ j ∈ range k, (3 * (3 ^ (k - j) - 1) + 3) = 3 * ∑ j ∈ range k, 3 ^ (k - j) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
          have h1j : 1 ≤ 3 ^ (k - j) := Nat.one_le_pow _ 3 (by decide); omega
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at heq
        have h2s : 2 * ∑ j ∈ range k, 3 ^ (k - j) = 3 * (3 ^ k - 1) := by
          rw [← sum_two_mul_three_pow_rev k, mul_sum, mul_sum]; refine sum_congr rfl fun j hj => ?_
          have hjk := mem_range.mp hj; rw [show k - j = (k - 1 - j) + 1 by omega, pow3_succ_mul, Nat.mul_left_comm]
        omega
      have hsum_drain : ∑ j ∈ range k, lr07DrainStep (k - 1 - j) = 2 * 3 ^ (k - 1) := by
        have hsplit_k : ∑ j ∈ range k, lr07DrainStep (k - 1 - j) = (∑ j ∈ range (k - 1), lr07DrainStep (k - 1 - j)) +
            lr07DrainStep (k - 1 - (k - 1)) := by rw [show range k = insert (k - 1) (range (k - 1)) by
            ext x; simp only [mem_range, mem_insert]; omega, sum_insert (by simp), add_comm]
        have hlast : lr07DrainStep (k - 1 - (k - 1)) = 2 := by simp [lr07DrainStep]
        have hprev : ∑ j ∈ range (k - 1), lr07DrainStep (k - 1 - j) = 2 * (3 ^ (k - 1) - 1) := by
          rw [← sum_two_mul_three_pow_rev (k - 1), mul_sum]; refine sum_congr rfl fun j hj => ?_
          have hlt := mem_range.mp hj; unfold lr07DrainStep
          simp only [show k - 1 - j ≠ 0 by omega, ↓reduceIte, show k - 1 - j - 1 = k - 1 - 1 - j by omega,
            ← Nat.mul_assoc]
        have h1' : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ 3 (by decide); rw [hsplit_k, hlast, hprev]; omega
      have hle_k3 : ∀ m : ℕ, 1 ≤ m → 6 * m + 1 ≤ 7 * 3 ^ (m - 1) := fun m => by
        induction m with | zero => omega | succ m ihm =>
          intro _; by_cases hm : m = 0 <;> [ (subst hm; decide);
            (have hprev := ihm (by omega); rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]; omega) ]
      have hk7 := hle_k3 k hk; omega
    have hmul_eq : (4 * k + 16) * 3 ^ k = k * lr07TailLen k + 16 * 3 ^ k := by
      unfold lr07TailLen; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 4 k (3 ^ k)]
    omega
  refine ⟨hP_le, hP_n2, hk_log, hs ▸ hlb, ho, ?_⟩; rw [hs, ho]
  have hstep : (k + 4) * (16 * 3 ^ k - 8) ≤ 4 * ((4 * k + 16) * 3 ^ k - 8) := by
    have hmul_id : (k + 4) * (16 * 3 ^ k) = 4 * ((4 * k + 16) * 3 ^ k) := by
      have h16 : (k + 4) * 16 = 4 * (4 * k + 16) := by omega
      rw [← Nat.mul_assoc, h16, Nat.mul_assoc]
    have h8_le1 : (k + 4) * 8 ≤ (k + 4) * (16 * 3 ^ k) := Nat.mul_le_mul_left (k + 4) (by omega)
    have h8_le2 : 4 * 8 ≤ 4 * ((4 * k + 16) * 3 ^ k) :=
      Nat.mul_le_mul_left 4 (by have : 16 * 3 ^ k ≤ (4 * k + 16) * 3 ^ k := Nat.mul_le_mul_right _ (by omega); omega)
    have h32 : 4 * 8 ≤ (k + 4) * 8 := Nat.mul_le_mul_right 8 (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hmul_id]; omega
  exact le_trans hstep (Nat.mul_le_mul_left 4 hlb)

/-! ### Section 2C: Leonardi–Raz '07 Volume Lemma & General `O(log(min(n/m, P)))` Upper Bound -/
/-- Remaining work in `S` among released jobs whose current remaining processing time is in `(0, x]`. -/
def srptSmallVol {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (x t : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j => (jobs j).release ≤ t ∧ 0 < remTime jobs S j t ∧
    remTime jobs S j t ≤ x), remTime jobs S j t
/-- Remaining work in `S` among released jobs whose ORIGINAL processing time is `≤ x`. -/
def optSmallOrigVol {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (x t : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j => (jobs j).release ≤ t ∧ (jobs j).proc ≤ x), remTime jobs S j t
/-- One-step dichotomic evolution of `srptSmallVol` under any `m`-machine `SRPT` schedule:
at each slot `u < H`, either `srptSmallVol` resets to at most `m * x + arrivals(u+1)` or it drops
by at least `m` relative to `srptSmallVol u + arrivals(u+1)`. -/
private theorem srpt_smallVol_step {n m : ℕ} (jobs : Fin n → FlowJob) {S : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S H) (x u : ℕ) (hu : u < H) :
    let N := univ.filter (fun j : Fin n => (jobs j).release = u + 1 ∧ (jobs j).proc ≤ x)
    srptSmallVol jobs S x (u + 1) ≤ m * x + ∑ j ∈ N, (jobs j).proc ∨
    srptSmallVol jobs S x (u + 1) + m ≤ srptSmallVol jobs S x u + ∑ j ∈ N, (jobs j).proc := by
  intro N; let B := univ.filter (fun j : Fin n => (jobs j).release ≤ u ∧ 0 < remTime jobs S j (u + 1) ∧
    remTime jobs S j (u + 1) ≤ x)
  let A := univ.filter (fun j : Fin n => (jobs j).release ≤ u ∧ 0 < remTime jobs S j u ∧ remTime jobs S j u ≤ x)
  have hdisj : Disjoint B N := disjoint_left.mpr fun j h1 h2 => by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hsplit : srptSmallVol jobs S x (u + 1) ≤ (∑ j ∈ B, remTime jobs S j (u + 1)) + ∑ j ∈ N, (jobs j).proc := by
    unfold srptSmallVol
    have hsub : univ.filter (fun j : Fin n => (jobs j).release ≤ u + 1 ∧ 0 < remTime jobs S j (u + 1) ∧
        remTime jobs S j (u + 1) ≤ x) ⊆ B ∪ N := fun j hj => by
      have h := (mem_filter.mp hj).2; by_cases hrt : (jobs j).release ≤ u
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ j, hrt, h.2⟩)
      · have heq : (jobs j).release = u + 1 := by omega
        have hre : remTime jobs S j (u + 1) = (jobs j).proc := by
          unfold remTime; rw [workDone_eq_zero_of_le_release hsrpt.toValid j (le_of_eq heq.symm), Nat.sub_zero]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, heq, hre ▸ h.2.2⟩)
    have h2 : ∑ j ∈ B ∪ N, remTime jobs S j (u + 1) =
        (∑ j ∈ B, remTime jobs S j (u + 1)) + ∑ j ∈ N, (jobs j).proc := by
      rw [sum_union hdisj]; congr 1; exact sum_congr rfl fun j hj => by
        have heq := (mem_filter.mp hj).2.1; unfold remTime
        rw [workDone_eq_zero_of_le_release hsrpt.toValid j (le_of_eq heq.symm), Nat.sub_zero]
    exact h2 ▸ sum_le_sum_of_subset hsub
  by_cases hcross : (B \ A).Nonempty
  · left; rcases hcross with ⟨j₀, hj₀⟩
    have hj₀B := (mem_sdiff.mp hj₀).1; have hj₀notA := (mem_sdiff.mp hj₀).2; have hj₀i := (mem_filter.mp hj₀B).2
    have hj₀_run : j₀ ∈ S u := by
      by_contra hnot; have hr : remTime jobs S j₀ (u + 1) = remTime jobs S j₀ u := by rw [remTime_succ]; simp [hnot]
      exact hj₀notA (mem_filter.mpr ⟨mem_univ j₀, hj₀i.1, hr ▸ hj₀i.2.1, hr ▸ hj₀i.2.2⟩)
    have hj₀_gt : x < remTime jobs S j₀ u := by
      by_contra hle; have := hj₀i.2.1; have := remTime_antitone jobs S j₀ (Nat.le_add_right u 1)
      exact hj₀notA (mem_filter.mpr ⟨mem_univ j₀, hj₀i.1, by omega, by omega⟩)
    have hB_sub : B ⊆ S u := fun j hj => by
      by_contra hnot; have hji := (mem_filter.mp hj).2
      have hr : remTime jobs S j (u + 1) = remTime jobs S j u := by rw [remTime_succ]; simp [hnot]
      have hpr := hsrpt.priority u hu j₀ hj₀_run j ((mem_unfinishedAt_iff jobs S u j).mpr ⟨hji.1, hr ▸ hji.2.1⟩) hnot
      omega
    have hBle : ∑ j ∈ B, remTime jobs S j (u + 1) ≤ m * x := le_trans
      (sum_le_sum fun j hj => (mem_filter.mp hj).2.2.2) (by
        simp only [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right x (le_trans (card_le_card hB_sub) (hsrpt.card_le u)))
    omega
  · have hBA : B ⊆ A := fun j hj => by by_contra hnot; exact hcross ⟨j, mem_sdiff.mpr ⟨hj, hnot⟩⟩
    by_cases hAm : A.card < m
    · left; have hBle : ∑ j ∈ B, remTime jobs S j (u + 1) ≤ m * x := le_trans
        (sum_le_sum fun j hj => (mem_filter.mp hj).2.2.2) (by
          simp only [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right x (le_trans (card_le_card hBA) (le_of_lt hAm)))
      omega
    · right; have hAu : A ⊆ unfinishedAt jobs S u := fun j hj =>
        (mem_unfinishedAt_iff _ _ _ _).mpr ⟨(mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2.1⟩
      have hSc : (S u).card = m := by rw [hsrpt.work_conserving u hu]; have := card_le_card hAu; omega
      have hSA : S u ⊆ A := fun j hj => by
        by_contra hnotA; have hex : ∃ k ∈ A, k ∉ S u := by
          by_contra hall; have hsub : A ⊆ S u := fun k hk => by by_contra hkn; exact hall ⟨k, hk, hkn⟩
          have hle := card_le_card hsub; have hne : S u ≠ A := fun heq => hnotA (heq ▸ hj)
          have hlt : A.card < (S u).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
          omega
        rcases hex with ⟨k, hkA, hkNot⟩; have hpr := hsrpt.priority u hu j hj k (hAu hkA) hkNot
        have hji := (mem_unfinishedAt_iff _ _ _ _).mp (mem_unfinishedAt_of_mem_sched hsrpt.toValid hj)
        exact hnotA (mem_filter.mpr ⟨mem_univ j, hji.1, hji.2, le_trans hpr (mem_filter.mp hkA).2.2.2⟩)
      have h1 := sum_le_sum_of_subset (f := fun j => remTime jobs S j (u + 1)) hBA
      have h2 : ∑ j ∈ A, (remTime jobs S j (u + 1) + if j ∈ S u then 1 else 0) = ∑ j ∈ A, remTime jobs S j u :=
        sum_congr rfl fun j hj => by have := (mem_filter.mp hj).2.2.1; rw [remTime_succ]; split_ifs <;> omega
      rw [sum_add_distrib, sum_boole, Nat.cast_id] at h2; have hflt : A.filter (fun j => j ∈ S u) = S u := by
        ext j; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSA h, h⟩⟩
      rw [hflt, hSc] at h2; change srptSmallVol jobs S x (u + 1) + m ≤ (∑ j ∈ A, remTime jobs S j u) + _; omega
/-- **Leonardi–Raz '07 Volume Lemma (`srpt_volume_le_opt_add_mx`):** For ANY `m`-machine `SRPT` schedule `S_srpt`
and ANY valid `m`-machine schedule `S_opt`, at every threshold `x` and every time `t ≤ H`, `srptSmallVol jobs S_srpt
x t ≤ optSmallOrigVol jobs S_opt x t + m * x`. -/
theorem srpt_volume_le_opt_add_mx {n m : ℕ} (jobs : Fin n → FlowJob) {S_srpt S_opt : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S_srpt H) (hv : ValidPMSched m jobs S_opt H) (x : ℕ) :
    ∀ t ≤ H, srptSmallVol jobs S_srpt x t ≤ optSmallOrigVol jobs S_opt x t + m * x := by
  intro t ht; induction t with
  | zero =>
    unfold srptSmallVol optSmallOrigVol
    have hsub : univ.filter (fun j : Fin n => (jobs j).release ≤ 0 ∧ 0 < remTime jobs S_srpt j 0 ∧
        remTime jobs S_srpt j 0 ≤ x) ⊆ univ.filter (fun j : Fin n => (jobs j).release ≤ 0 ∧ (jobs j).proc ≤ x) := by
      intro j hj; simp only [mem_filter, mem_univ, true_and, remTime, workDone,
        Finset.range_zero, filter_empty, card_empty, Nat.sub_zero] at hj ⊢; exact ⟨hj.1, hj.2.2⟩
    calc _ = ∑ j ∈ univ.filter (fun j : Fin n => (jobs j).release ≤ 0 ∧ 0 < remTime jobs S_srpt j 0 ∧
              remTime jobs S_srpt j 0 ≤ x), remTime jobs S_opt j 0 :=
            sum_congr rfl fun _ _ => by simp [remTime, workDone]
      _ ≤ optSmallOrigVol jobs S_opt x 0 := sum_le_sum_of_subset hsub
      _ ≤ _ := Nat.le_add_right _ _
  | succ t ih =>
    have hIH := ih (by omega); let N := univ.filter (fun j : Fin n => (jobs j).release = t + 1 ∧ (jobs j).proc ≤ x)
    let O_old := univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧ (jobs j).proc ≤ x)
    have hdisj : Disjoint O_old N := disjoint_left.mpr fun j h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    have hopt_split : optSmallOrigVol jobs S_opt x (t + 1) =
        (∑ j ∈ O_old, remTime jobs S_opt j (t + 1)) + ∑ j ∈ N, (jobs j).proc := by
      unfold optSmallOrigVol
      have hu : univ.filter (fun j : Fin n => (jobs j).release ≤ t + 1 ∧ (jobs j).proc ≤ x) = O_old ∪ N := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_union, O_old, N]; omega
      rw [hu, sum_union hdisj]; congr 1; exact sum_congr rfl fun j hj => by
        have heq := (mem_filter.mp hj).2.1; unfold remTime
        rw [workDone_eq_zero_of_le_release hv j (le_of_eq heq.symm), Nat.sub_zero]
    dsimp only [N] at hopt_split; rcases srpt_smallVol_step jobs hsrpt x t (by omega) with hreset | hdrop
    · omega
    · have hO_drop : optSmallOrigVol jobs S_opt x t ≤ (∑ j ∈ O_old, remTime jobs S_opt j (t + 1)) + m :=
        calc optSmallOrigVol jobs S_opt x t
            ≤ ∑ j ∈ O_old, (remTime jobs S_opt j (t + 1) + if j ∈ S_opt t then 1 else 0) :=
              sum_le_sum fun j _ => by rw [remTime_succ]; split_ifs <;> omega
          _ = (∑ j ∈ O_old, remTime jobs S_opt j (t + 1)) + (O_old.filter (fun j => j ∈ S_opt t)).card := by
              rw [sum_add_distrib, sum_boole, Nat.cast_id]
          _ ≤ (∑ j ∈ O_old, remTime jobs S_opt j (t + 1)) + m :=
              Nat.add_le_add_left (le_trans (card_le_card fun j hj => (mem_filter.mp hj).2) (hv.card_le t)) _
      omega
/-- Geometric class `ℓ` (`2^ℓ ≤ rem < 2^(ℓ + 1)`) of unfinished jobs at time `t` under `S`. -/
def srptClass {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (ℓ t : ℕ) : Finset (Fin n) :=
  (unfinishedAt jobs S t).filter (fun j => 2 ^ ℓ ≤ remTime jobs S j t ∧ remTime jobs S j t < 2 ^ (ℓ + 1))
/-- Geometric original-size class `k` (`2^k ≤ p_j < 2^(k + 1)`) of unfinished jobs in `S`. -/
def optOrigClass {n : ℕ} (jobs : Fin n → FlowJob) (S : PMSched n) (k t : ℕ) : Finset (Fin n) :=
  (unfinishedAt jobs S t).filter (fun j => 2 ^ k ≤ (jobs j).proc ∧ (jobs j).proc < 2 ^ (k + 1))
/-- Finite geometric decay sum over `ℚ`: `∑ ℓ ∈ I.filter (k ≤ ·), 2^(k + 1) / 2^ℓ ≤ 4`. -/
theorem sum_geom_two_le_four (I : Finset ℕ) (k : ℕ) :
    ∑ ℓ ∈ I.filter (fun ℓ => k ≤ ℓ), ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) ≤ 4 := by
  by_cases hne : (I.filter (fun ℓ => k ≤ ℓ)).Nonempty
  · let M := (I.filter (fun ℓ => k ≤ ℓ)).max' hne
    have hsub : I.filter (fun ℓ => k ≤ ℓ) ⊆ Finset.Icc k M := fun ℓ hℓ =>
      Finset.mem_Icc.mpr ⟨(mem_filter.mp hℓ).2, Finset.le_max' _ ℓ hℓ⟩
    have hle1 : ∑ ℓ ∈ I.filter (fun ℓ => k ≤ ℓ), ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) ≤
        ∑ ℓ ∈ Finset.Icc k M, ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ =>
        div_nonneg (le_of_lt (rat_two_pow_pos _)) (le_of_lt (rat_two_pow_pos ℓ))
    have hMk : k ≤ M := (mem_filter.mp (Finset.max'_mem _ hne)).2
    have hhalf : ∀ d : ℕ, (2 : ℚ) / (2 : ℚ) ^ (d + 1) = 1 / (2 : ℚ) ^ d := fun d => by
      have h : (2 * 1 : ℚ) / (2 * (2 : ℚ) ^ d) = 1 / (2 : ℚ) ^ d := mul_div_mul_left 1 _ (by decide)
      rw [pow_succ, mul_comm ((2 : ℚ) ^ d) 2]; rwa [mul_one] at h
    have hclosed : ∀ d : ℕ, ∑ ℓ ∈ Finset.Icc k (k + d), ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) = 4 - 2 / (2 : ℚ) ^ d := by
      intro d; induction d with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero, div_one]
        rw [pow_succ, mul_div_cancel_left₀ _ (rat_two_pow_ne k)]
        exact eq_sub_of_add_eq (by exact_mod_cast (by decide : 2 + 2 = 4))
      | succ d ih =>
        have hstep : Finset.Icc k (k + (d + 1)) = insert (k + (d + 1)) (Finset.Icc k (k + d)) := by
          ext x; simp only [Finset.mem_Icc, mem_insert]; omega
        rw [hstep, sum_insert (by simp), ih, hhalf d]
        have hterm : (2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ (k + (d + 1)) = 1 / (2 : ℚ) ^ d := by
          rw [pow_add (2 : ℚ) k 1, pow_add (2 : ℚ) k (d + 1), pow_one,
            mul_div_mul_left _ _ (rat_two_pow_ne k), hhalf d]
        have h2d : (2 : ℚ) / (2 : ℚ) ^ d = 1 / (2 : ℚ) ^ d + 1 / (2 : ℚ) ^ d := by rw [← add_div, one_add_one_eq_two]
        rw [hterm, h2d, sub_add_eq_sub_sub, add_comm (1 / (2 : ℚ) ^ d), sub_add_cancel]
    rw [show M = k + (M - k) by omega, hclosed (M - k)] at hle1
    exact le_trans hle1 (sub_le_self 4 (div_nonneg (by decide) (le_of_lt (rat_two_pow_pos _))))
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.sum_empty]; exact by decide
/-- **Scaled Class-Sum Aggregation Lemma (`class_sum_le_of_scaled_volume`):** Reusable across both `LR '07` (`s = 1,
c = m, F = univ`) and `AALR '02` (`s = m, c = 5`, per-machine subset `F_i`): any scaled volume invariant implies `s
* ∑ ℓ ∈ I, |srptClass ℓ t ∩ F| ≤ 4 * |unfinishedAt S_opt t| + 2 * s * c * |I|`. -/
theorem class_sum_le_of_scaled_volume {n : ℕ} (jobs : Fin n → FlowJob) (hpos : ∀ j, 0 < (jobs j).proc)
    (S_alg S_opt : PMSched n) (F : Finset (Fin n)) (s c t : ℕ)
    (hvol : ∀ ℓ : ℕ, s * ((srptClass jobs S_alg ℓ t ∩ F).card * 2 ^ ℓ) ≤
    optSmallOrigVol jobs S_opt (2 ^ (ℓ + 1) - 1) t + s * c * 2 ^ (ℓ + 1)) (I : Finset ℕ) :
    s * (∑ ℓ ∈ I, (srptClass jobs S_alg ℓ t ∩ F).card) ≤
    4 * (unfinishedAt jobs S_opt t).card + 2 * s * c * I.card := by
  have hopt_ub : ∀ ℓ : ℕ, optSmallOrigVol jobs S_opt (2 ^ (ℓ + 1) - 1) t ≤
        ∑ k ∈ range (ℓ + 1), (optOrigClass jobs S_opt k t).card * 2 ^ (k + 1) := by
    intro ℓ; unfold optSmallOrigVol; have hfilt_sub : univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧
        (jobs j).proc ≤ 2 ^ (ℓ + 1) - 1 ∧ 0 < remTime jobs S_opt j t) ⊆
        (range (ℓ + 1)).biUnion (fun k => optOrigClass jobs S_opt k t) := by
      intro j hj; have h := (mem_filter.mp hj).2; rw [mem_biUnion]
      refine ⟨Nat.log 2 (jobs j).proc, mem_range.mpr ?_, ?_⟩
      · have : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ 2 (by decide)
        exact Nat.log_lt_of_lt_pow (by have := hpos j; omega) (by omega)
      · exact mem_filter.mpr ⟨(mem_unfinishedAt_iff _ _ _ _).mpr ⟨h.1, h.2.2⟩,
          Nat.pow_log_le_self 2 (by have := hpos j; omega),
          Nat.lt_pow_succ_log_self (by decide) (jobs j).proc⟩
    calc ∑ j ∈ univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧
            (jobs j).proc ≤ 2 ^ (ℓ + 1) - 1), remTime jobs S_opt j t
        = ∑ j ∈ univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧
            (jobs j).proc ≤ 2 ^ (ℓ + 1) - 1 ∧ 0 < remTime jobs S_opt j t),
            remTime jobs S_opt j t := by
          rw [sum_filter, sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> omega
      _ ≤ ∑ j ∈ (range (ℓ + 1)).biUnion (fun k => optOrigClass jobs S_opt k t),
            remTime jobs S_opt j t := sum_le_sum_of_subset hfilt_sub
      _ ≤ ∑ k ∈ range (ℓ + 1), ∑ j ∈ optOrigClass jobs S_opt k t, remTime jobs S_opt j t :=
          le_of_eq (sum_biUnion fun k₁ _ k₂ _ hne => by
            simp only [Function.onFun]; rw [disjoint_left]; intro j h1 h2
            have b1 := (mem_filter.mp h1).2; have b2 := (mem_filter.mp h2).2; rcases lt_or_gt_of_ne hne with _ | _
            · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) (by omega); omega
            · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) (by omega); omega)
      _ ≤ ∑ k ∈ range (ℓ + 1), (optOrigClass jobs S_opt k t).card * 2 ^ (k + 1) := sum_le_sum fun k _ => by
          simpa using sum_le_sum (f := fun j => remTime jobs S_opt j t) (g := fun _ => 2 ^ (k + 1))
            (s := optOrigClass jobs S_opt k t) fun j hj => by have := (mem_filter.mp hj).2.2; unfold remTime; omega
  suffices hq : ((s * ∑ ℓ ∈ I, (srptClass jobs S_alg ℓ t ∩ F).card : ℕ) : ℚ) ≤
      ((4 * (unfinishedAt jobs S_opt t).card + 2 * s * c * I.card : ℕ) : ℚ) by exact_mod_cast hq
  let M : ℕ := I.sup id + 1
  have hterm_q : ∀ ℓ ∈ I, (s : ℚ) * ((srptClass jobs S_alg ℓ t ∩ F).card : ℚ) ≤
        (∑ k ∈ range M, if k ≤ ℓ then ((optOrigClass jobs S_opt k t).card : ℚ) *
          ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) else 0) + 2 * (s : ℚ) * (c : ℚ) := fun ℓ hℓ => by
    have hnat := le_trans (hvol ℓ) (Nat.add_le_add_right (hopt_ub ℓ) _)
    have hq_raw : ((s : ℚ) * ((srptClass jobs S_alg ℓ t ∩ F).card : ℚ)) * (2 : ℚ) ^ ℓ ≤
        (∑ k ∈ range (ℓ + 1), ((optOrigClass jobs S_opt k t).card : ℚ) * (2 : ℚ) ^ (k + 1)) +
        (s : ℚ) * (c : ℚ) * (2 : ℚ) ^ (ℓ + 1) := by
      have hcast : ((s * ((srptClass jobs S_alg ℓ t ∩ F).card * 2 ^ ℓ) : ℕ) : ℚ) ≤
          ((∑ k ∈ range (ℓ + 1), (optOrigClass jobs S_opt k t).card * 2 ^ (k + 1) +
            s * c * 2 ^ (ℓ + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast; rwa [mul_assoc (s : ℚ)]
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ ℓ := rat_two_pow_pos ℓ; have hdiv := (le_div_iff₀ h2pos).mpr hq_raw
    have hrange_eq : (∑ k ∈ range (ℓ + 1), ((optOrigClass jobs S_opt k t).card : ℚ) * (2 : ℚ) ^ (k + 1)) /
        (2 : ℚ) ^ ℓ = ∑ k ∈ range M, if k ≤ ℓ then ((optOrigClass jobs S_opt k t).card : ℚ) *
          ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) else 0 := by
      rw [div_eq_mul_inv, Finset.sum_mul]; symm; rw [← sum_filter]
      have hℓM : ℓ + 1 ≤ M := Nat.succ_le_succ (le_sup (f := id) hℓ)
      rw [show (range M).filter (fun k => k ≤ ℓ) = range (ℓ + 1) by ext k; simp only [mem_filter, mem_range]; omega]
      exact sum_congr rfl fun _ _ => by simp only [div_eq_mul_inv, mul_assoc]
    have h2c : (s : ℚ) * (c : ℚ) * (2 : ℚ) ^ (ℓ + 1) / (2 : ℚ) ^ ℓ = 2 * (s : ℚ) * (c : ℚ) := by
      rw [pow_succ, mul_comm ((2 : ℚ) ^ ℓ) 2, ← mul_assoc ((s : ℚ) * (c : ℚ)),
        mul_div_cancel_right₀ _ (rat_two_pow_ne ℓ), mul_comm ((s : ℚ) * (c : ℚ)) 2, ← mul_assoc]
    rwa [add_div, hrange_eq, h2c] at hdiv
  have hsum_opt_le : ∑ k ∈ range M, (optOrigClass jobs S_opt k t).card ≤ (unfinishedAt jobs S_opt t).card := by
    have hdisj : Set.PairwiseDisjoint (↑(range M) : Set ℕ) (fun k => optOrigClass jobs S_opt k t) := by
      intro k₁ _ k₂ _ hne; simp only [Function.onFun]; rw [disjoint_left]; intro j h1 h2
      have b1 := (mem_filter.mp h1).2; have b2 := (mem_filter.mp h2).2; rcases lt_or_gt_of_ne hne with ha | hb
      · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := pow2_le (by omega); omega
      · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := pow2_le (by omega); omega
    rw [← card_biUnion hdisj]; exact card_le_card fun j hj => by
      rcases mem_biUnion.mp hj with ⟨k, _, hjk⟩; exact (mem_filter.mp hjk).1
  have hsum_opt_q : ∑ k ∈ range M, ((optOrigClass jobs S_opt k t).card : ℚ) ≤
      ((unfinishedAt jobs S_opt t).card : ℚ) := by exact_mod_cast hsum_opt_le
  push_cast
  calc (s : ℚ) * ∑ ℓ ∈ I, ((srptClass jobs S_alg ℓ t ∩ F).card : ℚ)
      = ∑ ℓ ∈ I, (s : ℚ) * ((srptClass jobs S_alg ℓ t ∩ F).card : ℚ) := mul_sum _ _ _
    _ ≤ ∑ ℓ ∈ I, ((∑ k ∈ range M, if k ≤ ℓ then
            ((optOrigClass jobs S_opt k t).card : ℚ) * ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ) else 0) +
          2 * (s : ℚ) * (c : ℚ)) := sum_le_sum hterm_q
    _ = (∑ k ∈ range M, ((optOrigClass jobs S_opt k t).card : ℚ) *
          ∑ ℓ ∈ I.filter (fun ℓ => k ≤ ℓ), ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ ℓ)) +
          2 * (s : ℚ) * (c : ℚ) * (I.card : ℚ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]; congr 1
        · exact sum_congr rfl fun k _ => by rw [mul_sum, sum_filter]
        · exact mul_comm _ _
    _ ≤ (∑ k ∈ range M, ((optOrigClass jobs S_opt k t).card : ℚ) * 4) +
          2 * (s : ℚ) * (c : ℚ) * (I.card : ℚ) := by gcongr with k _; exact sum_geom_two_le_four I k
    _ ≤ 4 * ((unfinishedAt jobs S_opt t).card : ℚ) + 2 * (s : ℚ) * (c : ℚ) * (I.card : ℚ) := by
        rw [← Finset.sum_mul, mul_comm _ (4 : ℚ)]; gcongr
/-- Shared light/heavy tick decomposition and per-class scaled-volume bridge for `IsSRPTSched`. -/
private theorem srpt_light_heavy_and_class_vol {n m : ℕ} (jobs : Fin n → FlowJob) {S_srpt S_opt : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S_srpt H) (hv : ValidPMSched m jobs S_opt H) :
    let T_light := (range H).filter (fun t => (unfinishedAt jobs S_srpt t).card < m)
    let T_heavy := (range H).filter (fun t => m ≤ (unfinishedAt jobs S_srpt t).card)
    (∑ t ∈ range H, (unfinishedAt jobs S_srpt t).card = (∑ t ∈ T_light, (unfinishedAt jobs S_srpt t).card) +
    (∑ t ∈ T_heavy, (unfinishedAt jobs S_srpt t).card)) ∧
    (∑ t ∈ T_light, (unfinishedAt jobs S_srpt t).card ≤ ∑ j : Fin n, (jobs j).proc) ∧
    (m * T_heavy.card ≤ ∑ j : Fin n, (jobs j).proc) ∧
    (∀ t ≤ H, ∀ ℓ, 1 * ((srptClass jobs S_srpt ℓ t ∩ univ).card * 2 ^ ℓ) ≤
    optSmallOrigVol jobs S_opt (2 ^ (ℓ + 1) - 1) t + 1 * m * 2 ^ (ℓ + 1)) := by
  intro T_light T_heavy; refine ⟨?_, ?_, ?_, ?_⟩
  · have hunion : T_light ∪ T_heavy = range H := by
      ext t; simp only [mem_union, T_light, T_heavy, mem_filter]; exact ⟨by rintro (h | h) <;> exact h.1, fun h => by
        by_cases c : (unfinishedAt jobs S_srpt t).card < m
        · exact Or.inl ⟨h, c⟩
        · exact Or.inr ⟨h, by omega⟩⟩
    have hdisj : Disjoint T_light T_heavy := disjoint_left.mpr fun t h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← sum_union hdisj, hunion]
  · have heq : ∑ t ∈ T_light, (unfinishedAt jobs S_srpt t).card = ∑ t ∈ T_light, (S_srpt t).card :=
      sum_congr rfl fun t ht => by
        have h := mem_filter.mp ht; rw [hsrpt.work_conserving t (mem_range.mp h.1), min_eq_right (le_of_lt h.2)]
    rw [← sum_sched_card_eq_sum_proc hsrpt.toValid, heq]; exact sum_le_sum_of_subset (Finset.filter_subset _ _)
  · have heq : m * T_heavy.card = ∑ t ∈ T_heavy, (S_srpt t).card := by
      rw [Nat.mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_congr rfl fun t ht => by
        have h := mem_filter.mp ht; rw [hsrpt.work_conserving t (mem_range.mp h.1), min_eq_left h.2]
    rw [← sum_sched_card_eq_sum_proc hsrpt.toValid, heq]; exact sum_le_sum_of_subset (Finset.filter_subset _ _)
  · intro t ht ℓ; simp only [one_mul, Finset.inter_univ]
    have h1 : (srptClass jobs S_srpt ℓ t).card * 2 ^ ℓ ≤ srptSmallVol jobs S_srpt (2 ^ (ℓ + 1) - 1) t := by
      have hsub : srptClass jobs S_srpt ℓ t ⊆ univ.filter (fun j => (jobs j).release ≤ t ∧
          0 < remTime jobs S_srpt j t ∧ remTime jobs S_srpt j t ≤ 2 ^ (ℓ + 1) - 1) := fun j hj => by
        have hf := mem_filter.mp hj; have hu := (mem_unfinishedAt_iff _ _ _ _).mp hf.1
        exact mem_filter.mpr ⟨mem_univ j, hu.1, hu.2, by omega⟩
      rw [← smul_eq_mul, ← sum_const (2 ^ ℓ)]
      exact le_trans (sum_le_sum fun j hj => (mem_filter.mp hj).2.1) (sum_le_sum_of_subset hsub)
    have h2 := srpt_volume_le_opt_add_mx jobs hsrpt hv (2 ^ (ℓ + 1) - 1) t ht
    have h3 : m * (2 ^ (ℓ + 1) - 1) ≤ m * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left m (Nat.sub_le _ _); omega
/-- **Leonardi–Raz '07 `O(log P)` Upper Bound (`lr07_srpt_logP_upper`):**
If every job has `0 < p_j ≤ P`, then every `m`-machine `SRPT` schedule satisfies
`totalFlowTime jobs S_srpt H ≤ (2 * Nat.log 2 P + 7) * totalFlowTime jobs S_opt H`. -/
theorem lr07_srpt_logP_upper {n m P : ℕ} (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (hP : ∀ j, (jobs j).proc ≤ P) {S_srpt S_opt : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S_srpt H) (hv : ValidPMSched m jobs S_opt H) :
    totalFlowTime jobs S_srpt H ≤ (2 * Nat.log 2 P + 7) * totalFlowTime jobs S_opt H := by
  let L := Nat.log 2 P; let I := range (L + 1)
  let T_light := (range H).filter (fun t => (unfinishedAt jobs S_srpt t).card < m)
  let T_heavy := (range H).filter (fun t => m ≤ (unfinishedAt jobs S_srpt t).card)
  obtain ⟨hsplit, hlight_sum, hheavy_ticks, hvol_cls⟩ := srpt_light_heavy_and_class_vol jobs hsrpt hv
  have hcover : ∀ t < H, (unfinishedAt jobs S_srpt t).card = ∑ ℓ ∈ I, (srptClass jobs S_srpt ℓ t ∩ univ).card := by
    intro t _; have hdisj : Set.PairwiseDisjoint (↑I : Set ℕ) (fun ℓ => srptClass jobs S_srpt ℓ t ∩ univ) := by
      intro l₁ _ l₂ _ hne; simp only [Function.onFun]; rw [disjoint_left]; intro j h1 h2
      have b1 := (mem_filter.mp (mem_inter.mp h1).1).2
      have b2 := (mem_filter.mp (mem_inter.mp h2).1).2; rcases lt_or_gt_of_ne hne with ha | hb
      · have : 2 ^ (l₁ + 1) ≤ 2 ^ l₂ := Nat.pow_le_pow_right (by decide) (by omega); omega
      · have : 2 ^ (l₂ + 1) ≤ 2 ^ l₁ := Nat.pow_le_pow_right (by decide) (by omega); omega
    rw [← card_biUnion hdisj]; congr 1; ext j
    simp only [mem_biUnion, I, mem_range, Finset.inter_univ, srptClass, mem_filter]
    refine ⟨fun hj => ?_, fun ⟨_, _, hj, _, _⟩ => hj⟩; have hrem_pos := ((mem_unfinishedAt_iff _ _ _ _).mp hj).2
    have hrem_le : remTime jobs S_srpt j t ≤ P := le_trans (Nat.sub_le _ _) (hP j)
    exact ⟨Nat.log 2 (remTime jobs S_srpt j t), Nat.lt_succ_of_le (Nat.log_mono_right hrem_le),
      hj, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (b := 2) (by decide) _⟩
  have hheavy_sum : ∑ t ∈ T_heavy, (unfinishedAt jobs S_srpt t).card ≤
      4 * (∑ t ∈ range H, (unfinishedAt jobs S_opt t).card) + 2 * (L + 1) * (m * T_heavy.card) := by
    have hcov_sum : ∑ t ∈ T_heavy, (unfinishedAt jobs S_srpt t).card =
        ∑ t ∈ T_heavy, ∑ ℓ ∈ I, (srptClass jobs S_srpt ℓ t ∩ univ).card :=
      sum_congr rfl fun t ht => hcover t (mem_range.mp (mem_filter.mp ht).1)
    have h1 := sum_le_sum fun t (ht : t ∈ T_heavy) => by
      simpa only [one_mul, mul_one] using class_sum_le_of_scaled_volume jobs hpos S_srpt S_opt
        univ 1 m t (hvol_cls t (le_of_lt (mem_range.mp (mem_filter.mp ht).1))) I
    rw [← hcov_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_range (L + 1),
      Nat.mul_comm T_heavy.card (2 * m * (L + 1)), Nat.mul_assoc 2 m (L + 1),
      Nat.mul_comm m (L + 1), ← Nat.mul_assoc 2 (L + 1) m, Nat.mul_assoc] at h1
    exact le_trans h1 (by gcongr; exact Finset.filter_subset _ _)
  rw [totalFlowTime_eq_sum_unfinished hsrpt.toValid hpos, totalFlowTime_eq_sum_unfinished hv hpos, hsplit]
  have hproc_le := sum_proc_le_totalFlowTime hv hpos; rw [totalFlowTime_eq_sum_unfinished hv hpos] at hproc_le
  have h1 := Nat.mul_le_mul_left (2 * (L + 1)) (le_trans hheavy_ticks hproc_le)
  have h2 := le_trans hlight_sum hproc_le
  have htot := Nat.add_le_add h2 (le_trans hheavy_sum (Nat.add_le_add_left h1 _)); dsimp only [L] at htot ⊢
  have hcoeff : 1 + (4 + 2 * (Nat.log 2 P + 1)) = 2 * Nat.log 2 P + 7 := by omega
  rw [← hcoeff, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
/-- Per-job far-tail charging bound shared by `LR '07` (`O(log(n/m))`) and `AALR '02` (`O(log n)`):
if a job `j` has `2^(log_2(max_{x ∈ runJ t} rem(x, t)) + K) ≤ p_j` at every tick `t ∈ Sj ⊆ range H`
while `|runJ t| = m_run` and `n ≤ m_run * 2^(K - 1)`, then `Sj.card ≤ (jobs j).proc`. -/
private theorem srpt_far_job_ticks_le {n : ℕ} (jobs : Fin n → FlowJob) {S : PMSched n} {H m_run K : ℕ}
    (hcomp : ∀ k, ((range H).filter (fun t => k ∈ S t)).card = (jobs k).proc)
    (hD : n ≤ m_run * 2 ^ (K - 1)) (hm : 1 ≤ m_run) (hK : 1 ≤ K)
    (j : Fin n) (Sj : Finset ℕ) (hSj : Sj ⊆ range H) (runJ : ℕ → Finset (Fin n))
    (hrun_sub : ∀ t ∈ Sj, runJ t ⊆ S t) (hrun_card : ∀ t ∈ Sj, (runJ t).card = m_run)
    (hgap : ∀ t ∈ Sj, 2 ^ (Nat.log 2 ((runJ t).sup (fun x => remTime jobs S x t)) + K) ≤ (jobs j).proc) :
    Sj.card ≤ (jobs j).proc := by
  have hleft : m_run * Sj.card = ∑ k : Fin n, (Sj.filter (fun t => k ∈ runJ t)).card := by
    rw [← sum_card_eq_sum_filter Sj univ runJ (fun _ _ _ _ => mem_univ _),
      sum_congr rfl fun t ht => hrun_card t ht, sum_const, smul_eq_mul, Nat.mul_comm]
  have hper_k : ∀ k : Fin n, 2 ^ (K - 1) * (Sj.filter (fun t => k ∈ runJ t)).card ≤ (jobs j).proc := fun k => by
    let Tk := Sj.filter (fun t => k ∈ runJ t); by_cases hne : Tk.Nonempty
    · let t0 := Tk.min' hne; have ht0 := Finset.min'_mem Tk hne
      have ht0_Sj := (mem_filter.mp ht0).1; have hk_run := (mem_filter.mp ht0).2
      have hrm_lt : remTime jobs S k t0 < 2 ^ (Nat.log 2 ((runJ t0).sup (fun x => remTime jobs S x t0)) + 1) :=
        lt_of_le_of_lt (le_sup (f := fun x => remTime jobs S x t0) hk_run)
          (Nat.lt_pow_succ_log_self (b := 2) (by decide) _)
      have hTk_le : Tk.card ≤ remTime jobs S k t0 := by
        have hdisj : Disjoint ((range t0).filter (fun u => k ∈ S u)) Tk := disjoint_left.mpr fun u h1 h2 => by
          have := mem_range.mp (mem_filter.mp h1).1; have := Finset.min'_le Tk u h2; omega
        have hsub : ((range t0).filter (fun u => k ∈ S u)) ∪ Tk ⊆ (range H).filter (fun u => k ∈ S u) := fun u hu => by
          rcases mem_union.mp hu with h1 | h2
          · have hf := mem_filter.mp h1; have := mem_range.mp (hSj ht0_Sj)
            exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hf.1; omega), hf.2⟩
          · have hf := mem_filter.mp h2; exact mem_filter.mpr ⟨hSj hf.1, hrun_sub u hf.1 hf.2⟩
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hcomp k] at hle; unfold remTime workDone; omega
      have hpow : 2 ^ (Nat.log 2 ((runJ t0).sup (fun x => remTime jobs S x t0)) + K) =
          2 ^ (K - 1) * 2 ^ (Nat.log 2 ((runJ t0).sup (fun x => remTime jobs S x t0)) + 1) := by
        rw [← pow_add]; congr 1; omega
      calc 2 ^ (K - 1) * Tk.card ≤ 2 ^ (K - 1) * 2 ^ (Nat.log 2 ((runJ t0).sup (fun x => remTime jobs S x t0)) + 1) :=
            Nat.mul_le_mul_left _ (le_trans hTk_le (le_of_lt hrm_lt))
        _ ≤ (jobs j).proc := hpow ▸ hgap t0 ht0_Sj
    · rw [not_nonempty_iff_eq_empty] at hne; change 2 ^ (K - 1) * Tk.card ≤ _; simp [hne]
  have hmul : (m_run * 2 ^ (K - 1)) * Sj.card ≤ n * (jobs j).proc := by
    rw [Nat.mul_comm m_run, Nat.mul_assoc, hleft, mul_sum]
    exact le_trans (sum_le_sum fun k _ => hper_k k) (by simp)
  exact Nat.le_of_mul_le_mul_left (le_trans hmul (Nat.mul_le_mul_right _ hD)) (Nat.mul_pos hm (pow2_pos _))
/-- **Leonardi–Raz '07 `O(log(n/m))` Upper Bound (`lr07_srpt_log_n_div_m_upper`):**
For any `m ≥ 1`, every `m`-machine `SRPT` schedule satisfies
`totalFlowTime jobs S_srpt H ≤ (2 * Nat.log 2 (n / m + 1) + 11) * totalFlowTime jobs S_opt H`. -/
theorem lr07_srpt_log_n_div_m_upper {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {S_srpt S_opt : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S_srpt H) (hv : ValidPMSched m jobs S_opt H) :
    totalFlowTime jobs S_srpt H ≤ (2 * Nat.log 2 (n / m + 1) + 11) * totalFlowTime jobs S_opt H := by
  let K := Nat.log 2 (n / m + 1) + 2; have hD : n ≤ m * 2 ^ (K - 1) := by
    have hle : n / m + 1 ≤ 2 ^ (Nat.log 2 (n / m + 1) + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by decide) (n / m + 1))
    rw [show K - 1 = Nat.log 2 (n / m + 1) + 1 by omega]; have hmul := Nat.mul_le_mul_left m hle
    have hdiv := Nat.div_add_mod n m; have hmod := Nat.mod_lt n (show 0 < m by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  let T_light := (range H).filter (fun t => (unfinishedAt jobs S_srpt t).card < m)
  let T_heavy := (range H).filter (fun t => m ≤ (unfinishedAt jobs S_srpt t).card)
  obtain ⟨hsplit, hlight_sum, hheavy_ticks, hvol_cls⟩ := srpt_light_heavy_and_class_vol jobs hsrpt hv
  let rm : ℕ → ℕ := fun t => (S_srpt t).sup (fun j => remTime jobs S_srpt j t)
  let ℓ0 : ℕ → ℕ := fun t => Nat.log 2 (rm t); let piece3 : ℕ → Finset (Fin n) := fun t =>
    (unfinishedAt jobs S_srpt t).filter (fun j => 2 ^ (ℓ0 t + K) ≤ remTime jobs S_srpt j t)
  have hpiece3_sum : ∑ t ∈ T_heavy, (piece3 t).card ≤ ∑ j : Fin n, (jobs j).proc := by
    rw [sum_card_eq_sum_filter T_heavy univ piece3 (fun _ _ _ _ => mem_univ _)]
    exact sum_le_sum fun j _ =>
      srpt_far_job_ticks_le jobs hsrpt.complete hD hm (by omega) j _
        (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).1) (fun t => S_srpt t) (fun _ _ => Finset.Subset.refl _)
        (fun t ht => by
          have h := mem_filter.mp (mem_filter.mp ht).1
          rw [hsrpt.work_conserving t (mem_range.mp h.1), min_eq_left h.2])
        (fun t ht => le_trans (mem_filter.mp (mem_filter.mp ht).2).2 (Nat.sub_le _ _))
  have hheavy_per_tick : ∀ t ∈ T_heavy, (unfinishedAt jobs S_srpt t).card ≤
        m + (4 * (unfinishedAt jobs S_opt t).card + 2 * m * K) + (piece3 t).card := by
    intro t ht; have htf := mem_filter.mp ht; have htH : t < H := mem_range.mp htf.1
    let p1 := (unfinishedAt jobs S_srpt t).filter (fun j => remTime jobs S_srpt j t < 2 ^ (ℓ0 t))
    let I_t := Ico (ℓ0 t) (ℓ0 t + K); let p2 := I_t.biUnion (fun ℓ => srptClass jobs S_srpt ℓ t ∩ univ)
    have hsub_all : unfinishedAt jobs S_srpt t ⊆ p1 ∪ p2 ∪ piece3 t := fun j hj => by
      have hrem_pos := ((mem_unfinishedAt_iff _ _ _ _).mp hj).2; by_cases h1 : remTime jobs S_srpt j t < 2 ^ (ℓ0 t)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj, h1⟩))
      · by_cases h3 : 2 ^ (ℓ0 t + K) ≤ remTime jobs S_srpt j t
        · exact mem_union_right _ (mem_filter.mpr ⟨hj, h3⟩)
        · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ?_))
          exact ⟨Nat.log 2 (remTime jobs S_srpt j t), mem_Ico.mpr
            ⟨(Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega),
             Nat.log_lt_of_lt_pow (by omega) (by omega)⟩,
            mem_inter.mpr ⟨mem_filter.mpr ⟨hj, Nat.pow_log_le_self 2 (by omega),
              Nat.lt_pow_succ_log_self (b := 2) (by decide) _⟩, mem_univ j⟩⟩
    have hp1_le : p1.card ≤ m := by
      have hp1_sub : p1 ⊆ S_srpt t := fun j hj => by
        by_contra hnot; have hcard_S : (S_srpt t).card = m := by rw [hsrpt.work_conserving t htH, min_eq_left htf.2]
        obtain ⟨j_max, hj_max, hmax_eq⟩ := Finset.exists_max_image (S_srpt t)
          (fun x => remTime jobs S_srpt x t) (card_pos.mp (by omega))
        have hrm_eq : rm t = remTime jobs S_srpt j_max t := le_antisymm (sup_le fun x hx => hmax_eq x hx)
            (le_sup (f := fun x => remTime jobs S_srpt x t) hj_max)
        have hrm_pos : 0 < rm t := by
          rw [hrm_eq]; exact ((mem_unfinishedAt_iff _ _ _ _).mp
            (mem_unfinishedAt_of_mem_sched hsrpt.toValid hj_max)).2
        have hpow_le : 2 ^ (ℓ0 t) ≤ rm t := Nat.pow_log_le_self 2 (by omega)
        have hpr := hsrpt.priority t htH j_max hj_max j (mem_filter.mp hj).1 hnot
        have hj_lt := (mem_filter.mp hj).2; omega
      exact le_trans (card_le_card hp1_sub) (hsrpt.card_le t)
    have hp2_le : p2.card ≤ 4 * (unfinishedAt jobs S_opt t).card + 2 * m * K := by
      have hcls := class_sum_le_of_scaled_volume jobs hpos S_srpt S_opt univ 1 m t (hvol_cls t (le_of_lt htH)) I_t
      simp only [one_mul, mul_one, show I_t.card = K by simp [I_t]] at hcls; exact le_trans card_biUnion_le hcls
    have hcu := le_trans (card_le_card hsub_all)
      (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have hheavy_sum : ∑ t ∈ T_heavy, (unfinishedAt jobs S_srpt t).card ≤ (2 * K + 1) * (m * T_heavy.card) +
      4 * (∑ t ∈ range H, (unfinishedAt jobs S_opt t).card) +
      ∑ t ∈ T_heavy, (piece3 t).card := by
    calc ∑ t ∈ T_heavy, (unfinishedAt jobs S_srpt t).card
        ≤ ∑ t ∈ T_heavy, (m + (4 * (unfinishedAt jobs S_opt t).card + 2 * m * K) + (piece3 t).card) :=
          sum_le_sum hheavy_per_tick
      _ = (2 * K + 1) * (m * T_heavy.card) + 4 * (∑ t ∈ T_heavy, (unfinishedAt jobs S_opt t).card) +
          ∑ t ∈ T_heavy, (piece3 t).card := by
          simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
          have hmk : T_heavy.card * m + T_heavy.card * (2 * m * K) = (2 * K + 1) * (m * T_heavy.card) := by
            rw [Nat.mul_comm T_heavy.card m, Nat.mul_comm T_heavy.card (2 * m * K),
              Nat.mul_assoc 2 m K, Nat.mul_comm m K, ← Nat.mul_assoc 2 K m,
              Nat.mul_assoc (2 * K) m T_heavy.card, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [Nat.add_comm (4 * _) (T_heavy.card * (2 * m * K)), ← Nat.add_assoc (T_heavy.card * m), hmk]
      _ ≤ _ := by gcongr; exact Finset.filter_subset _ _
  rw [totalFlowTime_eq_sum_unfinished hsrpt.toValid hpos, totalFlowTime_eq_sum_unfinished hv hpos, hsplit]
  have hproc_le := sum_proc_le_totalFlowTime hv hpos; rw [totalFlowTime_eq_sum_unfinished hv hpos] at hproc_le
  have hmul_heavy : (2 * K + 1) * (m * T_heavy.card) ≤
      (2 * K + 1) * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card :=
    Nat.mul_le_mul_left _ (le_trans hheavy_ticks hproc_le)
  have h1 := le_trans hlight_sum hproc_le; have h3 := le_trans hpiece3_sum hproc_le
  have htot := Nat.add_le_add h1 (le_trans hheavy_sum (Nat.add_le_add_right (Nat.add_le_add_right hmul_heavy _) _))
  have htot' := le_trans htot (Nat.add_le_add_left (Nat.add_le_add_left h3 _) _); dsimp only [K] at htot' ⊢
  have hcoeff : 1 + ((2 * (Nat.log 2 (n / m + 1) + 2) + 1) + 4 + 1) = 2 * Nat.log 2 (n / m + 1) + 11 := by omega
  rw [← hcoeff, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul] at *; omega
/-- **Leonardi–Raz '07 Unified `O(log(min(n/m, P)))` Upper Bound (`lr07_srpt_log_min_upper`):**
Every `m`-machine `SRPT` schedule (`m ≥ 1`) achieves total flow time within factor
`2 * min (Nat.log 2 (n / m + 1)) (Nat.log 2 P) + 11` of ANY valid `m`-machine schedule. -/
theorem lr07_srpt_log_min_upper {n m P : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (hP : ∀ j, (jobs j).proc ≤ P) {S_srpt S_opt : PMSched n} {H : ℕ}
    (hsrpt : IsSRPTSched m jobs S_srpt H) (hv : ValidPMSched m jobs S_opt H) : totalFlowTime jobs S_srpt H ≤
    (2 * min (Nat.log 2 (n / m + 1)) (Nat.log 2 P) + 11) * totalFlowTime jobs S_opt H := by
  have h1 := lr07_srpt_logP_upper jobs hpos hP hsrpt hv; have h2 := lr07_srpt_log_n_div_m_upper hm jobs hpos hsrpt hv
  by_cases hle : Nat.log 2 (n / m + 1) ≤ Nat.log 2 P
  · rw [min_eq_left hle]; exact h2
  · rw [min_eq_right (le_of_not_ge hle)]; exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))

/-! ## Section 3: Awerbuch–Azar–Leonardi–Regev '02 (`doi:10.1137/s009753970037446x`) —
    Non-Migratory Immediate-Dispatch `O(log(min(n, P)))` Upper Bound -/
/-- Release-time linear order on `Fin n` breaking ties by job index. -/
def relRel {n : ℕ} (jobs : Fin n → FlowJob) (a b : Fin n) : Prop :=
  (jobs a).release < (jobs b).release ∨ ((jobs a).release = (jobs b).release ∧ a.1 ≤ b.1)
instance {n : ℕ} (jobs : Fin n → FlowJob) : DecidableRel (relRel jobs) := fun a b => by unfold relRel; infer_instance
instance {n : ℕ} (jobs : Fin n → FlowJob) : IsTrans (Fin n) (relRel jobs) where
  trans _ _ _ h1 h2 := by rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩ <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
instance {n : ℕ} (jobs : Fin n → FlowJob) : Std.Antisymm (relRel jobs) where
  antisymm _ _ h1 h2 := by rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩ <;> omega
instance {n : ℕ} (jobs : Fin n → FlowJob) : Std.Total (relRel jobs) where
  total a b := by
    rcases lt_trichotomy (jobs a).release (jobs b).release with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.1 b.1 with hab | hba <;> [exact Or.inl (Or.inr ⟨h, hab⟩); exact Or.inr (Or.inr ⟨h.symm, hba⟩)]
    · exact Or.inr (Or.inl h)
/-- Select a machine in `Fin m` (`m ≥ 1`) minimizing `load : Fin m → ℕ`. -/
def argminLoad (m : ℕ) (hm : 1 ≤ m) (load : Fin m → ℕ) : Fin m :=
  (List.finRange m).foldl (fun best i => if load i < load best then i else best) ⟨0, by omega⟩
/-- `argminLoad` attains the minimum load over all machines in `Fin m`. -/
theorem argminLoad_le (m : ℕ) (hm : 1 ≤ m) (load : Fin m → ℕ) (i : Fin m) :
    load (argminLoad m hm load) ≤ load i := by
  have hfold : ∀ (L : List (Fin m)) (init : Fin m),
      load (L.foldl (fun best x => if load x < load best then x else best) init) ≤ load init ∧
      ∀ x ∈ L, load (L.foldl (fun best y => if load y < load best then y else best) init) ≤ load x := by
    intro L; induction L with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a as ih =>
      intro init; simp only [List.foldl_cons]; let nxt := if load a < load init then a else init
      obtain ⟨h1, h2⟩ := ih nxt; have hna : load nxt ≤ load a := by dsimp only [nxt]; split_ifs <;> omega
      have hni : load nxt ≤ load init := by dsimp only [nxt]; split_ifs <;> omega
      refine ⟨le_trans h1 hni, fun x hx => ?_⟩; rcases List.mem_cons.mp hx with rfl | hxs
      · exact le_trans h1 hna
      · exact h2 x hxs
  exact (hfold (List.finRange m) ⟨0, by omega⟩).2 i (List.mem_finRange i)
/-- Single greedy immediate-dispatch step of `AALR '02`: assign job `j` to the machine with
minimum current work in geometric class `ℓ = Nat.log 2 (jobs j).proc`. -/
def aalr02Step {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (st : (Fin n → Fin m) × (Fin m → ℕ → ℕ)) (j : Fin n) : (Fin n → Fin m) × (Fin m → ℕ → ℕ) :=
  let ℓ := Nat.log 2 (jobs j).proc; let i := argminLoad m hm (fun q => st.2 q ℓ)
  (fun k => if k = j then i else st.1 k, fun q c => if q = i ∧ c = ℓ then st.2 q c + (jobs j).proc else st.2 q c)
/-- Run `AALR '02` greedy immediate dispatch across an ordered list `L` of jobs. -/
def aalr02RunPrefix {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob) (L : List (Fin n)) :
    (Fin n → Fin m) × (Fin m → ℕ → ℕ) :=
  L.foldl (aalr02Step hm jobs) (fun _ => ⟨0, by omega⟩, fun _ _ => 0)
/-- The permanent non-migratory `AALR '02` machine assignment obtained by running greedy
minimum-class-work dispatch in release-time order. -/
def aalr02Assign {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob) : Fin n → Fin m :=
  (aalr02RunPrefix hm jobs ((univ : Finset (Fin n)).sort (relRel jobs))).1
/-- Machine-`i` filtered job instance (jobs assigned to other machines are masked to `proc = 0`). -/
def aalr02LocalJobs {n m : ℕ} (assign : Fin n → Fin m) (jobs : Fin n → FlowJob) (i : Fin m) (j : Fin n) : FlowJob :=
  if assign j = i then jobs j else ⟨0, 0⟩
/-- The `AALR '02` non-migratory schedule: immediately dispatch via `aalr02Assign`, then execute
independent local single-machine `SRPT` (`srptRun 1`) on each machine `i : Fin m`. -/
def aalr02Sched {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob) (H : ℕ) : PMSched n :=
  fun t => univ.biUnion fun i : Fin m => srptRun 1 (aalr02LocalJobs (aalr02Assign hm jobs) jobs i) H t
/-- Total work of jobs with `p_j ≤ x` released by `t` that `assign` routes to machine `i`. -/
def arrivedLe {n m : ℕ} (assign : Fin n → Fin m) (jobs : Fin n → FlowJob) (i : Fin m) (x t : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j => assign j = i ∧ (jobs j).release ≤ t ∧ (jobs j).proc ≤ x), (jobs j).proc
/-- Total work of all jobs with `p_j ≤ x` released by `t`. -/
def totArrivedLe {n : ℕ} (jobs : Fin n → FlowJob) (x t : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j => (jobs j).release ≤ t ∧ (jobs j).proc ≤ x), (jobs j).proc
/-- Per-class load balance and exact prefix accounting for `aalr02RunPrefix` on any `Nodup` list. -/
private theorem aalr02_prefix_inv {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (L : List (Fin n)) (hnd : L.Nodup) :
    let st := aalr02RunPrefix hm jobs L; (∀ ℓ i₁ i₂, st.2 i₁ ℓ ≤ st.2 i₂ ℓ + 2 ^ (ℓ + 1)) ∧
    (∀ i ℓ, st.2 i ℓ = ∑ j ∈ L.toFinset.filter (fun j => st.1 j = i ∧ Nat.log 2 (jobs j).proc = ℓ), (jobs j).proc) ∧
    (∀ R : List (Fin n), (L ++ R).Nodup → ∀ j ∈ L, (aalr02RunPrefix hm jobs (L ++ R)).1 j = st.1 j) := by
  have hstep_pres : ∀ (R : List (Fin n)) (st : (Fin n → Fin m) × (Fin m → ℕ → ℕ)) (j : Fin n),
      j ∉ R → (R.foldl (aalr02Step hm jobs) st).1 j = st.1 j := by
    intro R; induction R with
    | nil => intro _ _ _; rfl
    | cons a as ih =>
      intro st j hj; simp only [List.mem_cons, not_or] at hj
      rw [List.foldl_cons, ih _ j hj.2]; simp [aalr02Step, hj.1]
  have h3 : ∀ R : List (Fin n), (L ++ R).Nodup → ∀ j ∈ L,
      (aalr02RunPrefix hm jobs (L ++ R)).1 j = (aalr02RunPrefix hm jobs L).1 j := by
    intro R hLR j hjL; have hjR : j ∉ R := fun hjR => (List.nodup_append.mp hLR).2.2 j hjL j hjR rfl
    unfold aalr02RunPrefix; rw [List.foldl_append]; exact hstep_pres R _ j hjR
  refine ⟨?_, ?_, h3⟩
  · clear h3; induction L using List.reverseRecOn with
    | nil => intro ℓ i₁ i₂; simp [aalr02RunPrefix]
    | append_singleton as a ih =>
      have hih := ih (List.nodup_append.mp hnd).1; intro ℓ i₁ i₂
      have hrun : aalr02RunPrefix hm jobs (as ++ [a]) = aalr02Step hm jobs (aalr02RunPrefix hm jobs as) a := by
        simp [aalr02RunPrefix]
      rw [hrun]; unfold aalr02Step; dsimp only
      have hmin := argminLoad_le m hm (fun q => (aalr02RunPrefix hm jobs as).2 q (Nat.log 2 (jobs a).proc)) i₂
      have hp_lt : (jobs a).proc < 2 ^ (Nat.log 2 (jobs a).proc + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (jobs a).proc
      have h12 := hih ℓ i₁ i₂; split_ifs with c1 c2 <;> [omega; (rcases c1 with ⟨rfl, rfl⟩; omega); omega; omega]
  · clear h3; induction L using List.reverseRecOn with
    | nil => intro i ℓ; simp only [aalr02RunPrefix, List.foldl_nil, List.toFinset_nil]; rfl
    | append_singleton as a ih =>
      have ha_not : a ∉ as := fun h => (List.nodup_append.mp hnd).2.2 a h a (by simp) rfl
      have hih := ih (List.nodup_append.mp hnd).1; intro i ℓ; let st := aalr02RunPrefix hm jobs as
      have hrun : aalr02RunPrefix hm jobs (as ++ [a]) = aalr02Step hm jobs st a := by simp [aalr02RunPrefix, st]
      rw [hrun]; have htoF : (as ++ [a]).toFinset = insert a as.toFinset := by ext x; simp
      rw [htoF]; have haF : a ∉ as.toFinset := by simpa using ha_not
      let p_new : Fin n → Prop := fun j => (aalr02Step hm jobs st a).1 j = i ∧ Nat.log 2 (jobs j).proc = ℓ
      have hflt_ins : (insert a as.toFinset).filter p_new =
          if p_new a then insert a (as.toFinset.filter p_new) else as.toFinset.filter p_new := by
        ext x; by_cases hpa : p_new a <;> simp only [hpa, ↓reduceIte, mem_filter, mem_insert]
        · exact ⟨by rintro ⟨rfl | hx, hpx⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hpx⟩,
            by rintro (rfl | ⟨hx, hpx⟩); exact ⟨Or.inl rfl, hpa⟩; exact ⟨Or.inr hx, hpx⟩⟩
        · exact ⟨by rintro ⟨rfl | hx, hpx⟩; exact absurd hpx hpa; exact ⟨hx, hpx⟩, fun ⟨hx, hpx⟩ => ⟨Or.inr hx, hpx⟩⟩
      have hflt_eq : as.toFinset.filter p_new =
          as.toFinset.filter (fun j => st.1 j = i ∧ Nat.log 2 (jobs j).proc = ℓ) := by
        ext x; rw [mem_filter, mem_filter]; dsimp only [p_new, aalr02Step]
        refine ⟨fun ⟨hx, h1, h2⟩ => ?_, fun ⟨hx, h1, h2⟩ => ?_⟩
        · have hne : x ≠ a := fun h => haF (h ▸ hx); simp only [hne, ↓reduceIte] at h1; exact ⟨hx, h1, h2⟩
        · have hne : x ≠ a := fun h => haF (h ▸ hx); simp only [hne, ↓reduceIte]; exact ⟨hx, h1, h2⟩
      change (aalr02Step hm jobs st a).2 i ℓ = ∑ j ∈ (insert a as.toFinset).filter p_new, (jobs j).proc; rw [hflt_ins]
      have hcond : p_new a ↔ i = argminLoad m hm (fun q => st.2 q (Nat.log 2 (jobs a).proc)) ∧
          ℓ = Nat.log 2 (jobs a).proc := by
        simp only [p_new, aalr02Step, ↓reduceIte]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      by_cases hpa : p_new a
      · have hc := hcond.mp hpa; simp only [hpa, ↓reduceIte, sum_insert (fun h => haF (mem_filter.mp h).1), hflt_eq]
        rw [← hih i ℓ]; unfold aalr02Step; simp only [hc.1, hc.2, and_self, ↓reduceIte]
        dsimp only [st]; rw [Nat.add_comm]
      · have hnc : ¬ (i = argminLoad m hm (fun q => st.2 q (Nat.log 2 (jobs a).proc)) ∧
            ℓ = Nat.log 2 (jobs a).proc) := fun h => hpa (hcond.mpr h)
        simp only [hpa, ↓reduceIte, hflt_eq]; unfold aalr02Step; simp only [hnc, ↓reduceIte]; exact hih i ℓ
/-- **AALR '02 Prefix & Interval Work-Balance Lemma (`aalr02_work_balance`):**
For every `i : Fin m`, threshold `x = 2^(k + 1) - 1`, and times `t₁ ≤ t₂`:
1. `m * arrivedLe assign jobs i x t₂ ≤ totArrivedLe jobs x t₂ + 2 * m * 2^(k + 1)`, and
2. `m * (arrivedLe assign jobs i x t₂ - arrivedLe assign jobs i x t₁) ≤
    (totArrivedLe jobs x t₂ - totArrivedLe jobs x t₁) + 4 * m * 2^(k + 1)`. -/
theorem aalr02_work_balance {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (i : Fin m) (k t₁ t₂ : ℕ) (ht : t₁ ≤ t₂) : let x := 2 ^ (k + 1) - 1
    m * arrivedLe (aalr02Assign hm jobs) jobs i x t₂ ≤ totArrivedLe jobs x t₂ + 2 * m * 2 ^ (k + 1) ∧
    m * (arrivedLe (aalr02Assign hm jobs) jobs i x t₂ - arrivedLe (aalr02Assign hm jobs) jobs i x t₁) ≤
    (totArrivedLe jobs x t₂ - totArrivedLe jobs x t₁) + 4 * m * 2 ^ (k + 1) := by
  intro x; let ord := (univ : Finset (Fin n)).sort (relRel jobs); have hord_nd : ord.Nodup := Finset.sort_nodup _ _
  have hord_pw : ord.Pairwise (relRel jobs) := Finset.pairwise_sort _ _
  have hspread : ∀ t i₁ i₂, arrivedLe (aalr02Assign hm jobs) jobs i₁ x t ≤
      arrivedLe (aalr02Assign hm jobs) jobs i₂ x t + 2 * 2 ^ (k + 1) := by
    intro t i₁ i₂; let L := ord.filter (fun j => decide ((jobs j).release ≤ t))
    let R := ord.filter (fun j => !decide ((jobs j).release ≤ t)); have hsplit : ord = L ++ R := by
      have hgen : ∀ (xs : List (Fin n)), xs.Pairwise (relRel jobs) →
          xs = xs.filter (fun j => decide ((jobs j).release ≤ t)) ++
               xs.filter (fun j => !decide ((jobs j).release ≤ t)) := by
        intro xs hpw; induction xs with
        | nil => simp
        | cons a as ih =>
          rw [List.pairwise_cons] at hpw; by_cases ha : (jobs a).release ≤ t
          · simp only [List.filter_cons, decide_eq_true ha, Bool.not_true, ↓reduceIte,
              Bool.false_eq_true, List.cons_append]; congr 1; exact ih hpw.2
          · have hall : ∀ b ∈ as, ¬ (jobs b).release ≤ t := fun b hb => by
              rcases hpw.1 b hb with hlt | ⟨heq, _⟩ <;> omega
            have hflt1 : as.filter (fun j => decide ((jobs j).release ≤ t)) = [] :=
              List.filter_eq_nil_iff.mpr fun b hb => by simp [hall b hb]
            have hflt2 : as.filter (fun j => !decide ((jobs j).release ≤ t)) = as :=
              List.filter_eq_self.mpr fun b hb => by simp [hall b hb]
            simp [ha, hflt1, hflt2]
      exact hgen ord hord_pw
    have hndL : L.Nodup := by rw [hsplit] at hord_nd; exact (List.nodup_append.mp hord_nd).1
    obtain ⟨hsp, hsum, hagree⟩ := aalr02_prefix_inv hm jobs L hndL
    have hL_eq : L.toFinset = univ.filter (fun j : Fin n => (jobs j).release ≤ t) := by
      ext j; simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_sort (relRel jobs)).mpr (mem_univ j), h⟩⟩
    have harr_eq : ∀ q : Fin m, arrivedLe (aalr02Assign hm jobs) jobs q x t =
        ∑ ℓ ∈ range (k + 1), (aalr02RunPrefix hm jobs L).2 q ℓ := fun q => by
      have hdisj : Set.PairwiseDisjoint (↑(range (k + 1)) : Set ℕ)
          (fun ℓ => L.toFinset.filter (fun j => (aalr02RunPrefix hm jobs L).1 j = q ∧
            Nat.log 2 (jobs j).proc = ℓ)) := fun l₁ _ l₂ _ hne => by
        simp only [Function.onFun]; rw [disjoint_left]; intro j h1 h2
        have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
      have hsum_bi : ∑ ℓ ∈ range (k + 1), (aalr02RunPrefix hm jobs L).2 q ℓ =
          ∑ j ∈ (range (k + 1)).biUnion (fun ℓ => L.toFinset.filter (fun j =>
            (aalr02RunPrefix hm jobs L).1 j = q ∧ Nat.log 2 (jobs j).proc = ℓ)), (jobs j).proc := by
        rw [sum_biUnion hdisj]; exact sum_congr rfl fun ℓ _ => hsum q ℓ
      rw [hsum_bi]; unfold arrivedLe; congr 1; ext j
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, hL_eq]; constructor
      · rintro ⟨hq, hr, hpx⟩; have hjL : j ∈ L := List.mem_toFinset.mp (hL_eq.symm ▸ mem_filter.mpr ⟨mem_univ j, hr⟩)
        have haq : (aalr02RunPrefix hm jobs L).1 j = q := by
          have := hagree R (hsplit ▸ hord_nd) j hjL
          unfold aalr02Assign at hq; rw [← this]; change _ = q; rw [← hsplit]; exact hq
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide); exact ⟨Nat.log 2 (jobs j).proc,
          Nat.log_lt_of_lt_pow (by have := hpos j; omega) (by dsimp only [x] at hpx; omega), hr, haq, rfl⟩
      · rintro ⟨ℓ, hℓ, hr, hq, hlog⟩
        have hjL : j ∈ L := List.mem_toFinset.mp (hL_eq.symm ▸ mem_filter.mpr ⟨mem_univ j, hr⟩)
        have haq : aalr02Assign hm jobs j = q := by
          unfold aalr02Assign; change (aalr02RunPrefix hm jobs ord).1 j = q
          rw [hsplit, hagree R (hsplit ▸ hord_nd) j hjL]; exact hq
        have hlt_pow : (jobs j).proc < 2 ^ (ℓ + 1) := by
          rw [← hlog]
          simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (jobs j).proc
        have hpow_le : 2 ^ (ℓ + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact ⟨haq, hr, by dsimp only [x]; omega⟩
    rw [harr_eq i₁, harr_eq i₂]; have hgeom : ∑ ℓ ∈ range (k + 1), 2 ^ (ℓ + 1) ≤ 2 * 2 ^ (k + 1) := by
      clear hsplit hndL hsp hsum hagree hL_eq harr_eq L R; induction k with
      | zero => decide
      | succ k' ih => rw [sum_range_succ, pow_succ]; omega
    exact le_trans (sum_le_sum fun ℓ _ => hsp ℓ i₁ i₂)
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left hgeom _)
  have hsum_all : ∀ t, ∑ q : Fin m, arrivedLe (aalr02Assign hm jobs) jobs q x t = totArrivedLe jobs x t := by
    intro t; unfold arrivedLe totArrivedLe
    have h := Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun j : Fin n =>
        (jobs j).release ≤ t ∧ (jobs j).proc ≤ x)) (t := (univ : Finset (Fin m)))
      (g := aalr02Assign hm jobs) (fun _ _ => mem_univ _) (fun j => (jobs j).proc)
    rw [← h]; refine sum_congr rfl fun q _ => ?_; congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, and_assoc]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩⟩
  have hhi : m * arrivedLe (aalr02Assign hm jobs) jobs i x t₂ ≤ totArrivedLe jobs x t₂ + 2 * m * 2 ^ (k + 1) := by
    have h1 := le_trans (by simp : m * arrivedLe (aalr02Assign hm jobs) jobs i x t₂ ≤
        ∑ _q : Fin m, arrivedLe (aalr02Assign hm jobs) jobs i x t₂)
      (sum_le_sum fun q _ => hspread t₂ i q)
    rw [sum_add_distrib, hsum_all t₂, sum_const, Finset.card_fin, smul_eq_mul,
      Nat.mul_left_comm m 2, ← Nat.mul_assoc 2 m] at h1; exact h1
  have hlo : totArrivedLe jobs x t₁ ≤ m * arrivedLe (aalr02Assign hm jobs) jobs i x t₁ + 2 * m * 2 ^ (k + 1) := by
    have h1 := le_trans (le_of_eq (hsum_all t₁).symm) (sum_le_sum fun q _ => hspread t₁ q i)
    simp only [sum_const, Finset.card_fin, smul_eq_mul] at h1
    rw [Nat.mul_add, Nat.mul_left_comm m 2, ← Nat.mul_assoc 2 m] at h1; exact h1
  have hmono_i : arrivedLe (aalr02Assign hm jobs) jobs i x t₁ ≤ arrivedLe (aalr02Assign hm jobs) jobs i x t₂ :=
    sum_le_sum_of_subset fun j hj => by
      have hf := (mem_filter.mp hj).2; exact mem_filter.mpr ⟨mem_univ j, hf.1, by omega, hf.2.2⟩
  have hmono_tot : totArrivedLe jobs x t₁ ≤ totArrivedLe jobs x t₂ := sum_le_sum_of_subset fun j hj => by
      have hf := (mem_filter.mp hj).2; exact mem_filter.mpr ⟨mem_univ j, by omega, hf.2⟩
  refine ⟨hhi, ?_⟩
  rw [Nat.mul_sub_left_distrib]; have hma := Nat.mul_le_mul_left m hmono_i
  have h4 : 4 * m * 2 ^ (k + 1) = 2 * m * 2 ^ (k + 1) + 2 * m * 2 ^ (k + 1) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, Nat.add_mul, Nat.add_mul]
  omega
/-- **AALR '02 Non-Migratory Validity & Local-`SRPT` Properties (`aalr02Sched_spec`):**
For any horizon `H` exceeding every release time plus total processing work, `aalr02Sched` is
a valid `NonMigratoryPMSched` whose restriction to each machine `i` satisfies single-machine `SRPT`. -/
theorem aalr02Sched_spec {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    {H : ℕ} (hH : ∀ j : Fin n, (jobs j).release + ∑ k : Fin n, (jobs k).proc ≤ H) :
    let assign := aalr02Assign hm jobs; let S := aalr02Sched hm jobs H; NonMigratoryPMSched m jobs assign S H ∧
    (∀ (i : Fin m) (t : ℕ), (S t).filter (fun j => assign j = i) = srptRun 1 (aalr02LocalJobs assign jobs i) H t) ∧
    (∀ (i : Fin m), IsSRPTSched 1 (aalr02LocalJobs assign jobs i) (srptRun 1 (aalr02LocalJobs assign jobs i) H) H) ∧
    (∀ (j : Fin n) (t : ℕ), remTime jobs S j t = remTime (aalr02LocalJobs assign jobs (assign j))
        (srptRun 1 (aalr02LocalJobs assign jobs (assign j)) H) j t) := by
  intro assign S; have hlocal_H : ∀ (i : Fin m) (j : Fin n),
      (aalr02LocalJobs assign jobs i j).release + ∑ k : Fin n, (aalr02LocalJobs assign jobs i k).proc ≤ H := by
    intro i j; have hsum_le : ∑ k : Fin n, (aalr02LocalJobs assign jobs i k).proc ≤ ∑ k : Fin n, (jobs k).proc :=
      sum_le_sum fun k _ => by unfold aalr02LocalJobs; split_ifs <;> simp
    have hrel_le : (aalr02LocalJobs assign jobs i j).release ≤ (jobs j).release := by
      unfold aalr02LocalJobs; split_ifs <;> simp
    have := hH j; omega
  have hloc_srpt : ∀ i : Fin m, IsSRPTSched 1 (aalr02LocalJobs assign jobs i)
      (srptRun 1 (aalr02LocalJobs assign jobs i) H) H :=
    fun i => srptRun_isSRPTSched 1 le_rfl (aalr02LocalJobs assign jobs i) H (hlocal_H i)
  have honly : ∀ (i : Fin m) (t : ℕ) (j : Fin n),
      j ∈ srptRun 1 (aalr02LocalJobs assign jobs i) H t → assign j = i := by
    intro i t j hj; by_contra hne
    have h0 := (hloc_srpt i).complete j; simp only [aalr02LocalJobs, hne, ↓reduceIte] at h0; have htH : t < H := by
      by_contra hge; have he := (hloc_srpt i).horizon t (by omega); rw [he] at hj; simp at hj
    have hmem : t ∈ (range H).filter (fun u => j ∈ srptRun 1 (aalr02LocalJobs assign jobs i) H u) :=
      mem_filter.mpr ⟨mem_range.mpr htH, hj⟩
    have := card_pos.mpr ⟨t, hmem⟩; omega
  have hflt : ∀ (i : Fin m) (t : ℕ), (S t).filter (fun j => assign j = i) =
      srptRun 1 (aalr02LocalJobs assign jobs i) H t := by
    intro i t; ext j; simp only [mem_filter, S, aalr02Sched, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨⟨q, hq⟩, hqi⟩ => by have := honly q t j hq; subst this; exact hqi ▸ hq,
      fun hj => ⟨⟨i, hj⟩, honly i t j hj⟩⟩
  have hmem_S : ∀ t j, j ∈ S t ↔ j ∈ srptRun 1 (aalr02LocalJobs assign jobs (assign j)) H t := by
    intro t j; simp only [S, aalr02Sched, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨q, hq⟩ => by have := honly q t j hq; subst this; exact hq, fun h => ⟨assign j, h⟩⟩
  have hnm : NonMigratoryPMSched m jobs assign S H := ⟨fun t i => by rw [hflt i t]; exact (hloc_srpt i).card_le t,
     fun t j hj => by simpa [aalr02LocalJobs] using (hloc_srpt (assign j)).released t j ((hmem_S t j).mp hj),
     fun t ht => by
       ext j; simp only [hmem_S, Finset.notMem_empty, iff_false]; rw [(hloc_srpt (assign j)).horizon t ht]; simp,
     fun j => by
       have hc := (hloc_srpt (assign j)).complete j; simp only [aalr02LocalJobs, ↓reduceIte] at hc
       rw [← hc]; congr 2; ext t; simp only [hmem_S]⟩
  refine ⟨hnm, hflt, hloc_srpt, fun j t => ?_⟩; unfold remTime workDone; simp only [aalr02LocalJobs, ↓reduceIte]
  congr 2; ext u; simp only [hmem_S]
/-- **Awerbuch–Azar–Leonardi–Regev '02 Non-Migratory `O(log(min(n, P)))` Theorem
(`aalr02_non_migratory_log_min_upper`):** For every `m ≥ 1`, positive-size instance with `p_j ≤ P`, and valid
`m`-machine schedule `S_opt` over horizon `H` (with `r_j + ∑ p_k ≤ H`), the non-migratory immediate-dispatch
schedule `aalr02Sched hm jobs H` satisfies `NonMigratoryPMSched` (zero migration) and `totalFlowTime jobs
(aalr02Sched hm jobs H) H ≤ (12 * min (Nat.log 2 (n + 1)) (Nat.log 2 P) + 30) * totalFlowTime jobs S_opt H`. -/
private theorem aalr02_opt_arr {n m : ℕ} (jobs : Fin n → FlowJob) {S_opt : PMSched n} {H : ℕ}
    (hv : ValidPMSched m jobs S_opt H) (x t₀ t : ℕ) (ht₀ : t₀ ≤ t) :
    totArrivedLe jobs x t ≤ optSmallOrigVol jobs S_opt x t + m * t ∧
    (totArrivedLe jobs x t - totArrivedLe jobs x t₀) ≤ optSmallOrigVol jobs S_opt x t + m * (t - t₀) := by
  let O_all := univ.filter (fun j : Fin n => (jobs j).release ≤ t ∧ (jobs j).proc ≤ x)
  let O_new := univ.filter (fun j : Fin n => t₀ < (jobs j).release ∧ (jobs j).release ≤ t ∧ (jobs j).proc ≤ x)
  have hproc_split : ∀ (A : Finset (Fin n)) (a : ℕ), A ⊆ O_all → (∀ j ∈ A, a ≤ (jobs j).release) →
      ∑ j ∈ A, (jobs j).proc ≤ optSmallOrigVol jobs S_opt x t + m * (t - a) := fun A a hsub ha => by
    have hwd : ∑ j ∈ A, workDone S_opt j t ≤ m * (t - a) :=
      calc ∑ j ∈ A, workDone S_opt j t
          ≤ ∑ j ∈ A, ((Ico a t).filter (fun u => j ∈ S_opt u)).card :=
            sum_le_sum fun j hj => card_le_card fun u hu => by
              have hf := mem_filter.mp hu; have := hv.released u j hf.2; have := ha j hj
              exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, mem_range.mp hf.1⟩, hf.2⟩
        _ = ∑ u ∈ Ico a t, (A.filter (fun j => j ∈ S_opt u)).card := by
            simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
        _ ≤ ∑ _u ∈ Ico a t, m := sum_le_sum fun u _ =>
            le_trans (card_le_card fun j hj => (mem_filter.mp hj).2) (hv.card_le u)
        _ = m * (t - a) := by simp [Nat.card_Ico, mul_comm]
    have hle1 : ∑ j ∈ A, (jobs j).proc ≤ (∑ j ∈ A, remTime jobs S_opt j t) + ∑ j ∈ A, workDone S_opt j t := by
      rw [← sum_add_distrib]; exact sum_le_sum fun j _ => by unfold remTime; omega
    exact le_trans hle1 (Nat.add_le_add (sum_le_sum_of_subset hsub) hwd)
  refine ⟨by unfold totArrivedLe; simpa using hproc_split O_all 0 (Finset.Subset.refl _) (fun _ _ => Nat.zero_le _), ?_⟩
  have hdisj : Disjoint (univ.filter (fun j : Fin n => (jobs j).release ≤ t₀ ∧ (jobs j).proc ≤ x)) O_new :=
    disjoint_left.mpr fun j h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hunion : O_all = univ.filter (fun j : Fin n => (jobs j).release ≤ t₀ ∧ (jobs j).proc ≤ x) ∪ O_new := by
    ext j; simp only [O_all, O_new, mem_filter, mem_univ, true_and, mem_union]; omega
  have hdiff : totArrivedLe jobs x t - totArrivedLe jobs x t₀ = ∑ j ∈ O_new, (jobs j).proc := by
    unfold totArrivedLe; change (∑ j ∈ O_all, (jobs j).proc) - _ = _; rw [hunion, sum_union hdisj]; omega
  rw [hdiff]; exact hproc_split O_new t₀ (fun j hj => by
    have hf := (mem_filter.mp hj).2; exact mem_filter.mpr ⟨mem_univ j, hf.2.1, hf.2.2⟩)
    (fun j hj => le_of_lt (mem_filter.mp hj).2.1)
private theorem aalr02_vol_mach {n m : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) {S_opt : PMSched n} {H : ℕ} (hv : ValidPMSched m jobs S_opt H)
    (hloc_srpt : ∀ i : Fin m, IsSRPTSched 1 (aalr02LocalJobs (aalr02Assign hm jobs) jobs i)
      (srptRun 1 (aalr02LocalJobs (aalr02Assign hm jobs) jobs i) H) H)
    (hrem_loc : ∀ j t, remTime jobs (aalr02Sched hm jobs H) j t =
      remTime (aalr02LocalJobs (aalr02Assign hm jobs) jobs (aalr02Assign hm jobs j))
        (srptRun 1 (aalr02LocalJobs (aalr02Assign hm jobs) jobs (aalr02Assign hm jobs j)) H) j t)
    (i : Fin m) (t : ℕ) (htH : t ≤ H) (ℓ : ℕ) :
    m * ((srptClass jobs (aalr02Sched hm jobs H) ℓ t ∩
      univ.filter (fun j => aalr02Assign hm jobs j = i)).card * 2 ^ ℓ) ≤
    optSmallOrigVol jobs S_opt (2 ^ (ℓ + 1) - 1) t + m * 6 * 2 ^ (ℓ + 1) := by
  let assign := aalr02Assign hm jobs; let S := aalr02Sched hm jobs H
  let F : Fin m → Finset (Fin n) := fun q => univ.filter (fun j => assign j = q)
  let x := 2 ^ (ℓ + 1) - 1; let Ji := aalr02LocalJobs assign jobs i; let Si := srptRun 1 Ji H
  let Vi : ℕ → ℕ := fun u => srptSmallVol Ji Si x u
  have hrem_i : ∀ j u, assign j = i → remTime Ji Si j u = remTime jobs S j u := fun j u hji => by
    dsimp only [Ji, Si, assign, S] at hji ⊢; rw [hrem_loc j u, hji]
  have hrem_ne : ∀ j u, assign j ≠ i → remTime Ji Si j u = 0 := fun j u hne => by
    unfold remTime; simp [Ji, aalr02LocalJobs, hne]
  have hcls_le_Vi : (srptClass jobs S ℓ t ∩ F i).card * 2 ^ ℓ ≤ Vi t := by
    rw [← smul_eq_mul, ← sum_const (2 ^ ℓ)]
    exact le_trans (sum_le_sum fun j hj => by
      rw [hrem_i j t (mem_filter.mp (mem_inter.mp hj).2).2]; exact (mem_filter.mp (mem_inter.mp hj).1).2.1)
      (sum_le_sum_of_subset fun j hj => by
        have hji : assign j = i := (mem_filter.mp (mem_inter.mp hj).2).2
        have h1 := mem_filter.mp (mem_inter.mp hj).1; have hu := (mem_unfinishedAt_iff _ _ _ _).mp h1.1
        have hr := hrem_i j t hji; dsimp only [Ji] at hr
        simp only [mem_filter, mem_univ, true_and, Ji, aalr02LocalJobs, hji, ↓reduceIte]
        exact ⟨hu.1, hr ▸ hu.2, by have := h1.2.2; dsimp only [x]; omega⟩)
  have hVi_step : ∀ u < H, (Vi (u + 1) ≤ x + (arrivedLe assign jobs i x (u + 1) - arrivedLe assign jobs i x u)) ∨
      (Vi (u + 1) + 1 ≤ Vi u + (arrivedLe assign jobs i x (u + 1) - arrivedLe assign jobs i x u)) := fun u huH => by
    have hst := srpt_smallVol_step Ji (hloc_srpt i) x u huH; simp only [one_mul] at hst
    have hNarr : ∑ j ∈ univ.filter (fun j : Fin n => (Ji j).release = u + 1 ∧ (Ji j).proc ≤ x), (Ji j).proc =
        arrivedLe assign jobs i x (u + 1) - arrivedLe assign jobs i x u := by
      let N := (F i).filter (fun j => (jobs j).release = u + 1 ∧ (jobs j).proc ≤ x)
      have h1 : ∑ j ∈ univ.filter (fun j : Fin n => (Ji j).release = u + 1 ∧ (Ji j).proc ≤ x), (Ji j).proc =
          ∑ j ∈ N, (jobs j).proc := by
        rw [← Finset.sum_filter_ne_zero (s := univ.filter _), ← Finset.sum_filter_ne_zero (s := N)]
        refine sum_congr ?_ fun j hj => by
          have hji : assign j = i := (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).2
          simp [Ji, aalr02LocalJobs, hji]
        ext j; simp only [mem_filter, mem_univ, true_and, N, F, Ji, aalr02LocalJobs]
        by_cases hji : assign j = i <;> simp [hji]
      have hdisj : Disjoint (univ.filter (fun j => assign j = i ∧ (jobs j).release ≤ u ∧ (jobs j).proc ≤ x)) N :=
        disjoint_left.mpr fun j h1 h2 => by have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.1; omega
      have hunion : univ.filter (fun j => assign j = i ∧ (jobs j).release ≤ u + 1 ∧ (jobs j).proc ≤ x) =
          univ.filter (fun j => assign j = i ∧ (jobs j).release ≤ u ∧ (jobs j).proc ≤ x) ∪ N := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_union, N, F]; omega
      rw [h1]; unfold arrivedLe; rw [hunion, sum_union hdisj]; omega
    rw [hNarr] at hst; exact hst
  have hmono_arr : ∀ a b, a ≤ b → arrivedLe assign jobs i x a ≤ arrivedLe assign jobs i x b := fun a b hab =>
    sum_le_sum_of_subset fun j hj => by
      have hf := (mem_filter.mp hj).2; exact mem_filter.mpr ⟨mem_univ j, hf.1, by omega, hf.2.2⟩
  have hVi_tail : ∀ u ≤ H, (Vi u + u ≤ arrivedLe assign jobs i x u) ∨
      (∃ t₀ < u, Vi u + (u - (t₀ + 1)) ≤ x + (arrivedLe assign jobs i x u - arrivedLe assign jobs i x t₀)) := by
    intro u huH; induction u with
    | zero =>
      left; simp only [add_zero]
      have hji0 : ∀ j, 0 < remTime Ji Si j 0 → assign j = i := fun j hp => by
        by_contra hne; rw [hrem_ne j 0 hne] at hp; omega
      calc Vi 0 = ∑ j ∈ univ.filter (fun j : Fin n => (Ji j).release ≤ 0 ∧ 0 < remTime Ji Si j 0 ∧
            remTime Ji Si j 0 ≤ x), (jobs j).proc := sum_congr rfl fun j hj => by
            simp [remTime, workDone, Ji, aalr02LocalJobs, hji0 j (mem_filter.mp hj).2.2.1]
        _ ≤ arrivedLe assign jobs i x 0 := sum_le_sum_of_subset fun j hj => by
            have hf := (mem_filter.mp hj).2; have hji := hji0 j hf.2.1
            simp only [remTime, workDone, Finset.range_zero, filter_empty, card_empty, Nat.sub_zero,
              Ji, aalr02LocalJobs, hji, ↓reduceIte] at hf; exact mem_filter.mpr ⟨mem_univ j, hji, hf.1, hf.2.2⟩
    | succ u ih =>
      have hmono_u := hmono_arr u (u + 1) (Nat.le_succ u); rcases hVi_step u (by omega) with hreset | hdec
      · exact Or.inr ⟨u, Nat.lt_succ_self u, by omega⟩
      · rcases ih (by omega) with hL | ⟨t₀, ht₀u, hR⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨t₀, by omega, by have := hmono_arr t₀ u (by omega); omega⟩
  have hpow_ge1 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ 2 (by decide)
  have hmx : m * x ≤ m * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left m (Nat.sub_le _ _)
  have hm1 : m ≤ m * 2 ^ (ℓ + 1) := Nat.le_mul_of_pos_right m (by omega)
  have hc := Nat.mul_le_mul_left m hcls_le_Vi; rcases hVi_tail t htH with hL | ⟨t₀, ht₀t, hR⟩
  · have hbal := (aalr02_work_balance hm jobs hpos i ℓ 0 t (Nat.zero_le t)).1
    have hopt := (aalr02_opt_arr jobs hv x 0 t (Nat.zero_le t)).1
    have hsub_mul : m * Vi t + m * t ≤ m * arrivedLe assign jobs i x t := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m hL
    have h26 : 2 * m * 2 ^ (ℓ + 1) ≤ m * 6 * 2 ^ (ℓ + 1) := by
      rw [Nat.mul_comm 2 m]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m (by decide))
    dsimp only [assign, S, F, x] at hopt hsub_mul hbal hmx hc ⊢; omega
  · have hbal := (aalr02_work_balance hm jobs hpos i ℓ t₀ t (le_of_lt ht₀t)).2
    have hopt := (aalr02_opt_arr jobs hv x t₀ t (le_of_lt ht₀t)).2; have hsub_mul : m * Vi t + m * (t - (t₀ + 1)) ≤
        m * x + m * (arrivedLe assign jobs i x t - arrivedLe assign jobs i x t₀) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left m hR
    have hdt : m * (t - t₀) = m * (t - (t₀ + 1)) + m := by
      rw [show t - t₀ = (t - (t₀ + 1)) + 1 by omega, mul_add, mul_one]
    have h6m : m * 6 * 2 ^ (ℓ + 1) = m * 2 ^ (ℓ + 1) + 4 * m * 2 ^ (ℓ + 1) + m * 2 ^ (ℓ + 1) := by
      rw [Nat.mul_comm m 6, show (6 : ℕ) = 1 + 4 + 1 by decide,
        Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    dsimp only [assign, S, F, x] at hopt hsub_mul hbal hmx hc ⊢; omega
/-- **Awerbuch–Azar–Leonardi–Regev '02 Non-Migratory `O(log(min(n, P)))` Theorem
(`aalr02_non_migratory_log_min_upper`):** For every `m ≥ 1`, positive-size instance with `p_j ≤ P`, and valid
`m`-machine schedule `S_opt` over horizon `H` (with `r_j + ∑ p_k ≤ H`), the non-migratory immediate-dispatch
schedule `aalr02Sched hm jobs H` satisfies `NonMigratoryPMSched` (zero migration) and `totalFlowTime jobs
(aalr02Sched hm jobs H) H ≤ (12 * min (Nat.log 2 (n + 1)) (Nat.log 2 P) + 30) * totalFlowTime jobs S_opt H`. -/
theorem aalr02_non_migratory_log_min_upper {n m P : ℕ} (hm : 1 ≤ m) (jobs : Fin n → FlowJob)
    (hpos : ∀ j, 0 < (jobs j).proc) (hP : ∀ j, (jobs j).proc ≤ P)
    {S_opt : PMSched n} {H : ℕ} (hv : ValidPMSched m jobs S_opt H)
    (hH : ∀ j : Fin n, (jobs j).release + ∑ k : Fin n, (jobs k).proc ≤ H) :
    NonMigratoryPMSched m jobs (aalr02Assign hm jobs) (aalr02Sched hm jobs H) H ∧
    totalFlowTime jobs (aalr02Sched hm jobs H) H ≤
      (12 * min (Nat.log 2 (n + 1)) (Nat.log 2 P) + 30) * totalFlowTime jobs S_opt H := by
  let assign := aalr02Assign hm jobs; let S := aalr02Sched hm jobs H
  obtain ⟨hnm, hflt, hloc_srpt, hrem_loc⟩ := aalr02Sched_spec hm jobs hH; refine ⟨hnm, ?_⟩
  let F : Fin m → Finset (Fin n) := fun i => univ.filter (fun j => assign j = i)
  have hloc_u : ∀ i t j, assign j = i → (jobs j).release ≤ t → 0 < remTime jobs S j t →
      j ∈ unfinishedAt (aalr02LocalJobs assign jobs i) (srptRun 1 (aalr02LocalJobs assign jobs i) H) t :=
    fun i t j hji hr hp => by
      rw [mem_unfinishedAt_iff, ← hji, ← hrem_loc j t]; simpa [aalr02LocalJobs, hji] using ⟨hr, hp⟩
  have hvol_mach := aalr02_vol_mach hm jobs hpos hv hloc_srpt hrem_loc
  have hproc_le := sum_proc_le_totalFlowTime hv hpos; rw [totalFlowTime_eq_sum_unfinished hv hpos] at hproc_le
  have hS_sum : ∑ t ∈ range H, (S t).card = ∑ j : Fin n, (jobs j).proc := sum_sched_card_eq_sum_proc hnm.toValid
  have hU_part : ∀ t, (unfinishedAt jobs S t).card = ∑ i : Fin m, (unfinishedAt jobs S t ∩ F i).card := fun t => by
    rw [Finset.card_eq_sum_card_fiberwise (f := assign) (s := unfinishedAt jobs S t) (t := univ)
      (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun i _ => by congr 1; ext j; simp only [mem_filter, mem_inter, F, mem_univ, true_and]
  have hS_part : ∀ t, (S t).card = ∑ i : Fin m, ((S t).filter (fun j => assign j = i)).card := fun t =>
    Finset.card_eq_sum_card_fiberwise (f := assign) (s := S t) (t := univ) (fun _ _ => mem_univ _)
  have hbusy_card : ∀ (t : ℕ), t < H → ∀ (i : Fin m), (unfinishedAt jobs S t ∩ F i).Nonempty →
      ((S t).filter (fun j => assign j = i)).card = 1 := fun t htH i ⟨j, hj⟩ => by
    rw [hflt i t, (hloc_srpt i).work_conserving t htH]
    have hju := (mem_unfinishedAt_iff _ _ _ _).mp (mem_inter.mp hj).1
    have hpos_c := card_pos.mpr ⟨j, hloc_u i t j (mem_filter.mp (mem_inter.mp hj).2).2 hju.1 hju.2⟩
    dsimp only [assign] at hpos_c ⊢; exact min_eq_left (by omega)
  have hsum_combine : ∀ (c : ℕ) (g : Fin m → ℕ → ℕ) (t : ℕ), (∀ i : Fin m, m * (unfinishedAt jobs S t ∩ F i).card ≤
        4 * (unfinishedAt jobs S_opt t).card + c * m * ((S t).filter (fun j => assign j = i)).card + m * g i t) →
      (unfinishedAt jobs S t).card ≤ 4 * (unfinishedAt jobs S_opt t).card + c * (S t).card + ∑ i : Fin m, g i t := by
    intro c g t hmach; refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
    calc m * (unfinishedAt jobs S t).card
        = ∑ i : Fin m, m * (unfinishedAt jobs S t ∩ F i).card := by rw [hU_part t, mul_sum]
      _ ≤ ∑ i : Fin m, (4 * (unfinishedAt jobs S_opt t).card +
            c * m * ((S t).filter (fun j => assign j = i)).card + m * g i t) := sum_le_sum fun i _ => hmach i
      _ = m * (4 * (unfinishedAt jobs S_opt t).card + c * (S t).card + ∑ i : Fin m, g i t) := by
          simp only [sum_add_distrib, sum_const, Finset.card_fin, smul_eq_mul, ← mul_sum, ← hS_part t]
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc m c, Nat.mul_comm m c]
  have hbound_P : totalFlowTime jobs S H ≤ (12 * Nat.log 2 P + 16) * totalFlowTime jobs S_opt H := by
    let L := Nat.log 2 P; let I := range (L + 1); have htick : ∀ t < H, (unfinishedAt jobs S t).card ≤
        4 * (unfinishedAt jobs S_opt t).card + 12 * (L + 1) * (S t).card := fun t htH => by
      simpa using hsum_combine (12 * (L + 1)) (fun _ _ => 0) t fun i => by
        by_cases hne : (unfinishedAt jobs S t ∩ F i).Nonempty
        · have hb := hbusy_card t htH i hne
          have hcov : (unfinishedAt jobs S t ∩ F i).card ≤ ∑ ℓ ∈ I, (srptClass jobs S ℓ t ∩ F i).card :=
            le_trans (card_le_card fun j hj => by
              have hju := (mem_inter.mp hj).1; have hrem_pos := ((mem_unfinishedAt_iff _ _ _ _).mp hju).2
              exact mem_biUnion.mpr ⟨Nat.log 2 (remTime jobs S j t),
                mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (le_trans (Nat.sub_le _ _) (hP j)))),
                mem_inter.mpr ⟨mem_filter.mpr ⟨hju, Nat.pow_log_le_self 2 (by omega),
                  Nat.lt_pow_succ_log_self (b := 2) (by decide) _⟩, (mem_inter.mp hj).2⟩⟩) card_biUnion_le
          have hcls := class_sum_le_of_scaled_volume jobs hpos S S_opt (F i) m 6 t (hvol_mach i t (le_of_lt htH)) I
          rw [card_range] at hcls; rw [hb, mul_one]; have hm_cov := Nat.mul_le_mul_left m hcov
          rw [Nat.mul_assoc 2 m 6, Nat.mul_comm m 6, ← Nat.mul_assoc 2 6 m, Nat.mul_assoc (2 * 6) m (L + 1),
            Nat.mul_comm m (L + 1), ← Nat.mul_assoc 12 (L + 1) m] at hcls
          omega
        · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    rw [totalFlowTime_eq_sum_unfinished hnm.toValid hpos, totalFlowTime_eq_sum_unfinished hv hpos]
    calc ∑ t ∈ range H, (unfinishedAt jobs S t).card
        ≤ ∑ t ∈ range H, (4 * (unfinishedAt jobs S_opt t).card + 12 * (L + 1) * (S t).card) :=
          sum_le_sum fun t ht => htick t (mem_range.mp ht)
      _ = 4 * (∑ t ∈ range H, (unfinishedAt jobs S_opt t).card) + 12 * (L + 1) * (∑ t ∈ range H, (S t).card) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ (12 * L + 16) * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card := by
          rw [hS_sum]; have := Nat.mul_le_mul_left (12 * (L + 1)) hproc_le
          have h12 : 4 + 12 * (L + 1) = 12 * L + 16 := by omega
          rw [← h12, Nat.add_mul]; omega
  have hbound_n : totalFlowTime jobs S H ≤ (12 * Nat.log 2 (n + 1) + 30) * totalFlowTime jobs S_opt H := by
    let K := Nat.log 2 (n + 1) + 2; have hD : n ≤ 2 ^ (K - 1) := by
      have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (n + 1)
      rw [show K - 1 = Nat.log 2 (n + 1) + 1 by omega]; omega
    let rm : Fin m → ℕ → ℕ := fun i t => ((S t).filter (fun j => assign j = i)).sup (fun j => remTime jobs S j t)
    let ℓ0 : Fin m → ℕ → ℕ := fun i t => Nat.log 2 (rm i t); let p3 : Fin m → ℕ → Finset (Fin n) := fun i t =>
      (unfinishedAt jobs S t ∩ F i).filter (fun j => 2 ^ (ℓ0 i t + K) ≤ remTime jobs S j t)
    have hp3_sum : ∑ t ∈ range H, ∑ i : Fin m, (p3 i t).card ≤ ∑ j : Fin n, (jobs j).proc := by
      have hswap : ∑ t ∈ range H, ∑ i : Fin m, (p3 i t).card =
          ∑ j : Fin n, ((range H).filter (fun t => j ∈ p3 (assign j) t)).card :=
        calc _ = ∑ t ∈ range H, ∑ i : Fin m, ∑ j : Fin n, if j ∈ p3 i t then 1 else 0 :=
              sum_congr rfl fun t _ => sum_congr rfl fun i _ => by rw [card_eq_sum_ones, sum_ite_mem, Finset.univ_inter]
          _ = ∑ t ∈ range H, ∑ j : Fin n, if j ∈ p3 (assign j) t then 1 else 0 := sum_congr rfl fun t _ => by
                rw [sum_comm]; refine sum_congr rfl fun j _ => Finset.sum_eq_single (assign j)
                  (fun i _ hne => by simp [show j ∉ p3 i t from fun h =>
                    hne ((mem_filter.mp (mem_inter.mp (mem_filter.mp h).1).2).2).symm])
                  (fun h => absurd (mem_univ _) h)
          _ = ∑ j : Fin n, ∑ t ∈ range H, if j ∈ p3 (assign j) t then 1 else 0 := sum_comm
          _ = _ := sum_congr rfl fun j _ => by rw [card_eq_sum_ones, ← sum_filter]
      rw [hswap]; exact sum_le_sum fun j _ =>
        srpt_far_job_ticks_le jobs hnm.complete (by simpa using hD) le_rfl (by omega) j _
          (Finset.filter_subset _ _) (fun t => (S t).filter (fun x => assign x = assign j))
          (fun _ _ => Finset.filter_subset _ _)
          (fun t ht => hbusy_card t (mem_range.mp (mem_filter.mp ht).1) (assign j)
            ⟨j, (mem_filter.mp (mem_filter.mp ht).2).1⟩)
          (fun t ht => le_trans (mem_filter.mp (mem_filter.mp ht).2).2 (Nat.sub_le _ _))
    have htick_n : ∀ t < H, (unfinishedAt jobs S t).card ≤
        4 * (unfinishedAt jobs S_opt t).card + (12 * K + 1) * (S t).card + ∑ i : Fin m, (p3 i t).card := fun t htH =>
      hsum_combine (12 * K + 1) (fun i t => (p3 i t).card) t fun i => by
        by_cases hne : (unfinishedAt jobs S t ∩ F i).Nonempty
        · have hb := hbusy_card t htH i hne
          let p1 := (unfinishedAt jobs S t ∩ F i).filter (fun j => remTime jobs S j t < 2 ^ (ℓ0 i t))
          let I_t := Ico (ℓ0 i t) (ℓ0 i t + K); let p2 := I_t.biUnion (fun ℓ => srptClass jobs S ℓ t ∩ F i)
          have hsub : unfinishedAt jobs S t ∩ F i ⊆ p1 ∪ p2 ∪ p3 i t := fun j hj => by
            have hrem_pos := ((mem_unfinishedAt_iff _ _ _ _).mp (mem_inter.mp hj).1).2
            by_cases h1 : remTime jobs S j t < 2 ^ (ℓ0 i t)
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj, h1⟩))
            · by_cases h3 : 2 ^ (ℓ0 i t + K) ≤ remTime jobs S j t
              · exact mem_union_right _ (mem_filter.mpr ⟨hj, h3⟩)
              · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨Nat.log 2 (remTime jobs S j t),
                  mem_Ico.mpr ⟨(Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega),
                    Nat.log_lt_of_lt_pow (by omega) (by omega)⟩,
                  mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hj).1, Nat.pow_log_le_self 2 (by omega),
                    Nat.lt_pow_succ_log_self (b := 2) (by decide) _⟩, (mem_inter.mp hj).2⟩⟩))
          have hp1_le : p1.card ≤ 1 := le_trans (card_le_card (t := (S t).filter (fun j => assign j = i)) fun j hj => by
              by_contra hnot; obtain ⟨j_max, hj_max⟩ := Finset.card_eq_one.mp hb
              have hjm_mem : j_max ∈ (S t).filter (fun x => assign x = i) := by rw [hj_max]; simp
              have hrm_eq : rm i t = remTime jobs S j_max t := by simp [rm, hj_max]
              have hrm_pos : 0 < rm i t := hrm_eq ▸ ((mem_unfinishedAt_iff _ _ _ _).mp
                (mem_unfinishedAt_of_mem_sched hnm.toValid (mem_filter.mp hjm_mem).1)).2
              have hpow_le : 2 ^ (ℓ0 i t) ≤ rm i t := Nat.pow_log_le_self 2 (by omega)
              have hj_i : assign j = i := (mem_filter.mp (mem_inter.mp (mem_filter.mp hj).1).2).2
              have hju := (mem_unfinishedAt_iff _ _ _ _).mp (mem_inter.mp (mem_filter.mp hj).1).1
              have hjm_i : assign j_max = i := (mem_filter.mp hjm_mem).2
              have hpr : remTime jobs S j_max t ≤ remTime jobs S j t := by
                have hj_loc := hloc_u i t j hj_i hju.1 hju.2
                dsimp only [assign] at hjm_i hj_i; dsimp only [S]; rw [hrem_loc j_max t, hrem_loc j t, hjm_i, hj_i]
                exact (hloc_srpt i).priority t htH j_max (hflt i t ▸ hjm_mem) j hj_loc (hflt i t ▸ hnot)
              have := (mem_filter.mp hj).2; omega) (by omega)
          have hp2_le : m * p2.card ≤ 4 * (unfinishedAt jobs S_opt t).card + 12 * m * K := by
            have hcls := class_sum_le_of_scaled_volume jobs hpos S S_opt (F i) m 6 t (hvol_mach i t (le_of_lt htH)) I_t
            simp only [show I_t.card = K by simp [I_t]] at hcls
            have hm_p2 : m * p2.card ≤ m * ∑ ℓ ∈ I_t, (srptClass jobs S ℓ t ∩ F i).card :=
              Nat.mul_le_mul_left m (card_biUnion_le (s := I_t) (t := fun ℓ => srptClass jobs S ℓ t ∩ F i))
            have h12 : 2 * m * 6 * K = 12 * m * K := by rw [Nat.mul_assoc 2 m 6, Nat.mul_comm m 6, ← Nat.mul_assoc]
            omega
          have hcard_u : (unfinishedAt jobs S t ∩ F i).card ≤ p1.card + p2.card + (p3 i t).card :=
            le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
          have hm_u := Nat.mul_le_mul_left m hcard_u; rw [hb, mul_one]; rw [Nat.mul_add, Nat.mul_add] at hm_u
          have hm1' : m * p1.card ≤ m := by simpa only [mul_one] using Nat.mul_le_mul_left m hp1_le
          rw [Nat.add_mul (12 * K) 1 m, Nat.one_mul,
            Nat.mul_assoc 12 K m, Nat.mul_comm K m, ← Nat.mul_assoc 12 m K]
          omega
        · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    rw [totalFlowTime_eq_sum_unfinished hnm.toValid hpos, totalFlowTime_eq_sum_unfinished hv hpos]
    calc ∑ t ∈ range H, (unfinishedAt jobs S t).card
        ≤ ∑ t ∈ range H, (4 * (unfinishedAt jobs S_opt t).card + (12 * K + 1) * (S t).card +
            ∑ i : Fin m, (p3 i t).card) := sum_le_sum fun t ht => htick_n t (mem_range.mp ht)
      _ = 4 * (∑ t ∈ range H, (unfinishedAt jobs S_opt t).card) + (12 * K + 1) * (∑ t ∈ range H, (S t).card) +
          ∑ t ∈ range H, ∑ i : Fin m, (p3 i t).card := by simp only [sum_add_distrib, ← mul_sum]
      _ ≤ (12 * Nat.log 2 (n + 1) + 30) * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card := by
          have h1 : (12 * K + 1) * ∑ t ∈ range H, (S t).card ≤
              (12 * Nat.log 2 (n + 1) + 25) * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card := by
            rw [hS_sum, show 12 * K + 1 = 12 * Nat.log 2 (n + 1) + 25 by omega]; exact Nat.mul_le_mul_left _ hproc_le
          have h2 := le_trans hp3_sum hproc_le
          have hrhs : (4 + (12 * Nat.log 2 (n + 1) + 25) + 1) * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card =
              4 * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card +
              (12 * Nat.log 2 (n + 1) + 25) * ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card +
              ∑ t ∈ range H, (unfinishedAt jobs S_opt t).card := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          rw [show 12 * Nat.log 2 (n + 1) + 30 = 4 + (12 * Nat.log 2 (n + 1) + 25) + 1 by omega, hrhs]; omega
  by_cases hle : Nat.log 2 (n + 1) ≤ Nat.log 2 P
  · rw [min_eq_left hle]; exact hbound_n
  · rw [min_eq_right (le_of_not_ge hle)]; exact le_trans hbound_P (Nat.mul_le_mul_right _ (by omega))

/-! ## Section 4: Labetoulle–Lawler–Lenstra–Rinnooy Kan '84 (`doi:10.1016/b978-0-12-566780-7.50020-9`) —
    Strong `NP`-Completeness Discharging Two Open `atlas-lean` `WantedExt` Specifications -/
/-- Item weight `a(j)` of `inst : ThreePartInst`. -/
private abbrev tpWeight (inst : ThreePartInst) (j : Fin (3 * inst.m)) : ℕ := inst.weights[j.1]'(inst.hlen.symm ▸ j.2)
/-- Greedy bin-packing prefix offset of item `j` within bin `f j`. -/
private abbrev tpOff (inst : ThreePartInst) (f : Fin (3 * inst.m) → Fin inst.m) (j : Fin (3 * inst.m)) : ℕ :=
  ∑ k ∈ univ.filter (fun k : Fin (3 * inst.m) => f k = f j ∧ k.1 < j.1), tpWeight inst k
/-- Shared well-formedness & greedy bin-packing helper for `ThreePartInst` (`m ≥ 1`). -/
private theorem threePart_wf_and_pack (inst : ThreePartInst) (hwf : ThreePartWellFormed inst) (hm : inst.m ≠ 0) :
    (∀ j, 0 < tpWeight inst j) ∧ 0 < inst.B ∧ (∑ j, tpWeight inst j = inst.m * inst.B) ∧
    ∀ (f : Fin (3 * inst.m) → Fin inst.m), (∀ b, ∑ j ∈ univ.filter (fun j => f j = b), tpWeight inst j = inst.B) →
    (∀ j, tpOff inst f j + tpWeight inst j ≤ inst.B) ∧
    (∀ j₁ j₂, f j₁ = f j₂ → j₁.1 < j₂.1 → tpOff inst f j₁ + tpWeight inst j₁ ≤ tpOff inst f j₂) := by
  have ha_pos : ∀ j, 0 < tpWeight inst j := fun j => by have := hwf.1 (tpWeight inst j) (List.getElem_mem _); omega
  have hB_pos : 0 < inst.B := by have := hwf.1 (tpWeight inst ⟨0, by omega⟩) (List.getElem_mem _); omega
  have hsum_a : ∑ j, tpWeight inst j = inst.m * inst.B := by
    have h1 : ∑ j, tpWeight inst j = inst.weights.sum := by
      rw [← List.sum_ofFn]; congr 1; refine List.ext_getElem (by simp [inst.hlen]) fun i hi _ => by simp [tpWeight]
    rw [h1, hwf.2]
  refine ⟨ha_pos, hB_pos, hsum_a, fun f hf => ⟨fun j => ?_, fun j₁ j₂ hfe hlt => ?_⟩⟩
  · have hsub : insert j (univ.filter (fun k : Fin (3 * inst.m) => f k = f j ∧ k.1 < j.1)) ⊆
        univ.filter (fun k : Fin (3 * inst.m) => f k = f j) := fun k hk => by
      rcases mem_insert.mp hk with rfl | hk' <;>
        [exact mem_filter.mpr ⟨mem_univ _, rfl⟩; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk').2.1⟩]
    have hle := sum_le_sum_of_subset (f := tpWeight inst) hsub
    rw [sum_insert (by simp), hf (f j)] at hle; dsimp only [tpOff]; omega
  · have hsub : insert j₁ (univ.filter (fun k : Fin (3 * inst.m) => f k = f j₁ ∧ k.1 < j₁.1)) ⊆
        univ.filter (fun k : Fin (3 * inst.m) => f k = f j₂ ∧ k.1 < j₂.1) := fun k hk => by
      rcases mem_insert.mp hk with rfl | hk' <;> [exact mem_filter.mpr ⟨mem_univ _, hfe, hlt⟩;
        (have hk2 := (mem_filter.mp hk').2; exact mem_filter.mpr ⟨mem_univ _, hk2.1.trans hfe, by omega⟩)]
    have hle := sum_le_sum_of_subset (f := tpWeight inst) hsub; rw [sum_insert (by simp)] at hle
    dsimp only [tpOff]; omega

/-! ### Section 4A: `1 | r_j, pmtn | ∑ w_j C_j` (`PreemptiveWeightedCompletionTimeWithReleaseTimesWanted`) -/
/-- Preemptive single-processor schedule matching `atlas-lean`'s
`PreemptiveWeightedCompletionTimeWithReleaseTimesWanted.lean`: each task `t` receives `l t`
time slots and distinct tasks occupy pairwise disjoint slot sets. -/
def IsPreemptiveOneProcessorSchedule {n : ℕ} (l : Fin n → ℕ) (S : Fin n → Finset ℕ) : Prop :=
  (∀ t, (S t).card = l t) ∧ Pairwise fun t t' => Disjoint (S t) (S t')
/-- Completion time `(S t).sup id + 1` of task `t` under preemptive slot schedule `S`. -/
def pwcrCompletionTime {n : ℕ} (S : Fin n → Finset ℕ) (t : Fin n) : ℕ := (S t).sup id + 1
/-- Instance of `PreemptiveWeightedCompletionTimeWithReleaseTimes` (`1 | r_j, pmtn | ∑ w_j C_j`). -/
structure PWCRInst where
  -- Number of tasks.
  n : ℕ
  -- Task processing lengths `l(t)`.
  len : Fin n → ℕ
  -- Task weights `w(t)`.
  weight : Fin n → ℕ
  -- Task release times `r(t)`.
  rel : Fin n → ℕ
  -- Weighted completion-time upper bound `K`.
  bound : ℕ
/-- Well-formedness matching `WantedExt`: positive bound, lengths, weights, and release times. -/
def PWCRWellFormed (I : PWCRInst) : Prop := 0 < I.bound ∧ ∀ j, 0 < I.len j ∧ 0 < I.weight j ∧ 0 < I.rel j
/-- Feasibility predicate of `PreemptiveWeightedCompletionTimeWithReleaseTimesWanted`. -/
def PWCRFeasible (I : PWCRInst) : Prop := ∃ S : Fin I.n → Finset ℕ, IsPreemptiveOneProcessorSchedule I.len S ∧
    (∀ j, ∀ u ∈ S j, I.rel j ≤ u) ∧ ∑ j, I.weight j * pwcrCompletionTime S j ≤ I.bound
/-- Decidable `NP` verifier for a candidate preemptive schedule `S` on `PWCRInst`. -/
def checkPWCRSchedule (I : PWCRInst) (S : Fin I.n → Finset ℕ) : Bool :=
  decide ((∀ j, (S j).card = I.len j) ∧ (∀ j j', j ≠ j' → Disjoint (S j) (S j')) ∧
    (∀ j, ∀ u ∈ S j, I.rel j ≤ u) ∧ ∑ j, I.weight j * pwcrCompletionTime S j ≤ I.bound)
/-- `PWCRFeasible` is verified by the decidable checker `checkPWCRSchedule` (`mem_NP`). -/
theorem pwcr_mem_NP_verifier (I : PWCRInst) : PWCRFeasible I ↔ ∃ S, checkPWCRSchedule I S = true := by
  simp only [PWCRFeasible, IsPreemptiveOneProcessorSchedule, Pairwise, checkPWCRSchedule,
    decide_eq_true_eq, and_assoc]
/-- Contiguous-interval sum identity: `2 * ∑ u ∈ Ico (C - a) C, u + a * (a + 1) = 2 * a * C`. -/
private theorem two_mul_sum_Ico_add (a C : ℕ) (h : a ≤ C) :
    2 * (∑ u ∈ Ico (C - a) C, u) + a * (a + 1) = 2 * a * C := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hins : Ico (C - (a + 1)) C = insert (C - (a + 1)) (Ico (C - a) C) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hins, sum_insert (by simp only [mem_Ico]; omega)]; have hih := ih (by omega)
    have h1 : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
    have h2 : 2 * (a + 1) * C = 2 * a * C + 2 * C := by rw [Nat.mul_add 2 a 1, Nat.mul_one, Nat.add_mul]
    have h3 : 2 * (C - (a + 1)) + 2 * (a + 1) = 2 * C := by
      rw [← Nat.mul_add, show C - (a + 1) + (a + 1) = C by omega]
    rw [Nat.mul_add, h1, h2]; omega
/-- **Preemptive Equal-Density Lower Bound (`preemptive_unit_density_lb`):** For any nonempty slot set `A` of
cardinality `a` and completion `C = A.sup id + 1`, `2 * ∑ u ∈ A, u + a * (a + 1) + 2 * (A \ Ico (C - a) C).card ≤ 2
* a * C`, with equality iff `A` is the contiguous interval `Ico (C - a) C`. -/
theorem preemptive_unit_density_lb (A : Finset ℕ) (_hne : A.Nonempty) : let a := A.card; let C := A.sup id + 1
    2 * (∑ u ∈ A, u) + a * (a + 1) + 2 * (A \ Ico (C - a) C).card ≤ 2 * a * C ∧
    (2 * (∑ u ∈ A, u) + a * (a + 1) = 2 * a * C → A = Ico (C - a) C) := by
  intro a C; let I := Ico (C - a) C
  have hsubR : A ⊆ range C := fun u hu => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hu))
  have haC : a ≤ C := by simpa using card_le_card hsubR
  have hIcard : I.card = a := by simp only [I, Nat.card_Ico]; omega
  have hdiff_card : (A \ I).card = (I \ A).card := by
    have h1 := card_sdiff_add_card_inter A I; have h2 := card_sdiff_add_card_inter I A
    rw [Finset.inter_comm] at h2; omega
  have hA_lo : (∑ u ∈ A \ I, u) + (A \ I).card ≤ (A \ I).card * (C - a) := by
    have h1 : (∑ u ∈ A \ I, u) + (A \ I).card = ∑ u ∈ A \ I, (u + 1) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    rw [h1, ← smul_eq_mul, ← sum_const (C - a)]; exact sum_le_sum fun u hu => by
      have := mem_range.mp (hsubR (mem_sdiff.mp hu).1); have := (mem_sdiff.mp hu).2; simp only [I, mem_Ico] at *; omega
  have hI_hi : (I \ A).card * (C - a) ≤ ∑ v ∈ I \ A, v := by
    rw [← smul_eq_mul, ← sum_const (C - a)]; exact sum_le_sum fun v hv => (mem_Ico.mp (mem_sdiff.mp hv).1).1
  have hspA : ∑ u ∈ A, u = (∑ u ∈ A \ I, u) + ∑ u ∈ A ∩ I, u := by
    rw [← sum_union (disjoint_sdiff_inter A I), sdiff_union_inter]
  have hspI : ∑ v ∈ I, v = (∑ v ∈ I \ A, v) + ∑ v ∈ I ∩ A, v := by
    rw [← sum_union (disjoint_sdiff_inter I A), sdiff_union_inter]
  have hsumI := two_mul_sum_Ico_add a C haC; rw [Finset.inter_comm I A] at hspI
  have hgap : (∑ u ∈ A \ I, u) + (I \ A).card ≤ ∑ v ∈ I \ A, v := by
    rw [← hdiff_card]; exact le_trans hA_lo (by rw [hdiff_card]; exact hI_hi)
  dsimp only [I] at hspA hspI hgap hdiff_card ⊢; have hmain :
      2 * (∑ u ∈ A, u) + a * (a + 1) + 2 * (A \ Ico (C - a) C).card ≤ 2 * a * C := by omega
  refine ⟨hmain, fun heq => eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (by omega : (A \ Ico (C - a) C).card = 0))) (by rw [hIcard])⟩
/-- Barrier slot `1 + b * (B + 1) + B` after window `b` in the `LLLRK '84` reduction. -/
def lllrkBar (B b : ℕ) : ℕ := 1 + b * (B + 1) + B
/-- Open window `b` of length `B` strictly preceding barrier `lllrkBar B b`. -/
def lllrkWindow (B b : ℕ) : Finset ℕ := Ico (1 + b * (B + 1)) (1 + b * (B + 1) + B)
/-- Union of the `m` open windows `lllrkWindow B b` for `b < m`. -/
def lllrkWindows (m B : ℕ) : Finset ℕ := (range m).biUnion (lllrkWindow B)
/-- Helper: distinct windows `b₁ ≠ b₂` are disjoint (`1 + b₁*(B+1) + B < 1 + b₂*(B+1)` when `b₁ < b₂`). -/
private theorem lllrk_win_sep {B b₁ b₂ : ℕ} (h : b₁ < b₂) : 1 + b₁ * (B + 1) + B < 1 + b₂ * (B + 1) := by
  have hmul := Nat.mul_le_mul_right (B + 1) (show b₁ + 1 ≤ b₂ by omega); rw [Nat.succ_mul] at hmul; omega
/-- Exact cardinality and minimum-slot-sum property of `lllrkWindows m B` among all barrier-free
subsets of `[1, ∞)` of cardinality `m * B`. -/
private theorem lllrkWindows_spec (m B : ℕ) : (lllrkWindows m B).card = m * B ∧
    (∀ U : Finset ℕ, U.card = m * B → (∀ u ∈ U, 1 ≤ u) → (∀ b < m, lllrkBar B b ∉ U) →
    (∑ u ∈ lllrkWindows m B, u) + (U \ lllrkWindows m B).card ≤ ∑ u ∈ U, u) := by
  have hdisj : Set.PairwiseDisjoint (↑(range m) : Set ℕ) (lllrkWindow B) := fun a _ b _ hne => by
    simp only [Function.onFun, lllrkWindow]; rw [disjoint_left]; intro x hx1 hx2
    rw [mem_Ico] at hx1 hx2; rcases lt_or_gt_of_ne hne with h | h <;>
      · have := lllrk_win_sep (B := B) h; omega
  have hcard : (lllrkWindows m B).card = m * B := by unfold lllrkWindows; rw [card_biUnion hdisj]; simp [lllrkWindow]
  refine ⟨hcard, fun U hUcard hge1 hnoBar => ?_⟩
  let U0 := lllrkWindows m B; let T := 1 + m * (B + 1); have hdc : (U \ U0).card = (U0 \ U).card := by
    have h1 := card_sdiff_add_card_inter U U0; have h2 := card_sdiff_add_card_inter U0 U
    have hU0c : U0.card = m * B := hcard; rw [Finset.inter_comm] at h2; omega
  have hU0_lo : (∑ u ∈ U0 \ U, u) + (U0 \ U).card ≤ (U0 \ U).card * T := by
    have h1 : (∑ u ∈ U0 \ U, u) + (U0 \ U).card = ∑ u ∈ U0 \ U, (u + 1) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    rw [h1, ← smul_eq_mul, ← sum_const T]; exact sum_le_sum fun u hu => by
      rcases mem_biUnion.mp (mem_sdiff.mp hu).1 with ⟨b, hb, hbu⟩
      rw [mem_range] at hb; rw [lllrkWindow, mem_Ico] at hbu
      have hmul := Nat.mul_le_mul_right (B + 1) (show b + 1 ≤ m by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [T]; omega
  have hU_hi : (U \ U0).card * T ≤ ∑ v ∈ U \ U0, v := by
    rw [← smul_eq_mul, ← sum_const T]
    exact sum_le_sum fun v hv => by
      by_contra hlt; have hvU := (mem_sdiff.mp hv).1; have hv1 := hge1 v hvU
      let b := (v - 1) / (B + 1); let r := (v - 1) % (B + 1)
      have hdiv : b * (B + 1) + r + 1 = v := by
        have := Nat.div_add_mod (v - 1) (B + 1); dsimp only [b, r]; rw [mul_comm]; omega
      have hr_lt : r < B + 1 := Nat.mod_lt _ (Nat.succ_pos B)
      have hb_lt : b < m := by
        by_contra hge; dsimp only [T] at hlt; have := Nat.mul_le_mul_right (B + 1) (Nat.le_of_not_lt hge); omega
      by_cases hrB : r = B
      · exact hnoBar b hb_lt (by rw [show lllrkBar B b = v by unfold lllrkBar; omega]; exact hvU)
      · exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨b, mem_range.mpr hb_lt, mem_Ico.mpr ⟨by omega, by omega⟩⟩)
  have hsp1 : ∑ u ∈ U0, u = (∑ u ∈ U0 \ U, u) + ∑ u ∈ U0 ∩ U, u := by
    rw [← sum_union (disjoint_sdiff_inter U0 U), sdiff_union_inter]
  have hsp2 : ∑ v ∈ U, v = (∑ v ∈ U \ U0, v) + ∑ v ∈ U ∩ U0, v := by
    rw [← sum_union (disjoint_sdiff_inter U U0), sdiff_union_inter]
  rw [Finset.inter_comm U U0] at hsp2; rw [← hdc] at hU0_lo; have hgap := le_trans hU0_lo hU_hi
  dsimp only [U0] at hsp1 hsp2 hgap ⊢; omega
/-- Helper: `2 ∣ a * (a + 1)` for every `a : ℕ`. -/
private theorem even_mul_succ (a : ℕ) : 2 ∣ a * (a + 1) := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by rw [← two_mul k, Nat.mul_assoc]⟩
  · exact ⟨(2 * k + 1) * (k + 1), by rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.mul_left_comm]⟩
/-- Constructive polynomial-value reduction from `3-PARTITION` to `PWCRInst`
(`1 | r_j, pmtn | ∑ w_j C_j`, `LLLRK '84` Section 4). -/
def reduce3PartToPWCR (inst : ThreePartInst) : PWCRInst :=
  if inst.m = 0 then ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, 2⟩ else
    let m := inst.m; let B := inst.B; let a : Fin (3 * m) → ℕ := fun j => inst.weights[j.1]'(inst.hlen.symm ▸ j.2)
    let K_part := (∑ u ∈ lllrkWindows m B, u) + (∑ j : Fin (3 * m), a j * (a j + 1)) / 2; let W := K_part + 1
    ⟨3 * m + m, fun j => if h : j.1 < 3 * m then a ⟨j.1, h⟩ else 1,
      fun j => if h : j.1 < 3 * m then a ⟨j.1, h⟩ else W,
      fun j => if j.1 < 3 * m then 1 else lllrkBar B (j.1 - 3 * m), (∑ b : Fin m, W * (lllrkBar B b.1 + 1)) + K_part⟩
/-- Helper: partition-job target contribution `K_part` in `reduce3PartToPWCR`. -/
private abbrev pwcrKPart (inst : ThreePartInst) : ℕ :=
  (∑ u ∈ lllrkWindows inst.m inst.B, u) + (∑ j : Fin (3 * inst.m), tpWeight inst j * (tpWeight inst j + 1)) / 2
/-- `2 * pwcrKPart inst = 2 * ∑ u ∈ lllrkWindows m B, u + ∑ a_j (a_j + 1)`. -/
private theorem two_mul_pwcrKPart (inst : ThreePartInst) : 2 * pwcrKPart inst =
    2 * (∑ u ∈ lllrkWindows inst.m inst.B, u) + ∑ j : Fin (3 * inst.m), tpWeight inst j * (tpWeight inst j + 1) := by
  have heven : 2 ∣ ∑ j : Fin (3 * inst.m), tpWeight inst j * (tpWeight inst j + 1) :=
    Finset.dvd_sum fun j _ => even_mul_succ (tpWeight inst j)
  dsimp only [pwcrKPart]; have := Nat.mul_div_cancel' heven; omega
/-- Forward direction (`ThreePartYes → PWCRFeasible`) for `reduce3PartToPWCR` (`m ≠ 0`). -/
private theorem lllrk84_3part_to_pwcr_mp (inst : ThreePartInst) (hwf : ThreePartWellFormed inst)
    (hm : inst.m ≠ 0) (hyes : ThreePartYes inst) : PWCRFeasible (reduce3PartToPWCR inst) := by
  simp only [reduce3PartToPWCR, hm, ↓reduceIte]
  obtain ⟨ha_pos, _, hsum_a, hpack⟩ := threePart_wf_and_pack inst hwf hm
  let K_part := pwcrKPart inst; let W := K_part + 1; let K_bar := ∑ b : Fin inst.m, W * (lllrkBar inst.B b.1 + 1)
  let I : PWCRInst := ⟨3 * inst.m + inst.m, fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else 1,
    fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else W,
    fun j => if j.1 < 3 * inst.m then 1 else lllrkBar inst.B (j.1 - 3 * inst.m), K_bar + K_part⟩
  change PWCRFeasible I; have h2K := two_mul_pwcrKPart inst
  rcases hyes with ⟨f, hf⟩; obtain ⟨hoff_end, hoff_step⟩ := hpack f hf
  let st : Fin (3 * inst.m) → ℕ := fun j => 1 + (f j).1 * (inst.B + 1) + tpOff inst f j
  have hst_end : ∀ j, st j + tpWeight inst j ≤ 1 + (f j).1 * (inst.B + 1) + inst.B := fun j => by
    have := hoff_end j; dsimp only [st]; omega
  let S : Fin (3 * inst.m + inst.m) → Finset ℕ := fun j =>
    if h : j.1 < 3 * inst.m then Ico (st ⟨j.1, h⟩) (st ⟨j.1, h⟩ + tpWeight inst ⟨j.1, h⟩)
    else {lllrkBar inst.B (j.1 - 3 * inst.m)}
  have hdisj_p : ∀ j₁ j₂ : Fin (3 * inst.m), j₁ ≠ j₂ →
      Disjoint (Ico (st j₁) (st j₁ + tpWeight inst j₁)) (Ico (st j₂) (st j₂ + tpWeight inst j₂)) := by
    intro j₁ j₂ hne; rw [disjoint_left]; intro x hx1 hx2; rw [mem_Ico] at hx1 hx2; by_cases hfe : f j₁ = f j₂
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := hoff_step j₁ j₂ hfe hlt; dsimp only [st] at hx1 hx2; rw [hfe] at hx1; omega
      · have := hoff_step j₂ j₁ hfe.symm hlt; dsimp only [st] at hx1 hx2; rw [hfe] at hx1; omega
    · have h1 := hst_end j₁; have h2 := hst_end j₂; dsimp only [st] at h1 h2 hx1 hx2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hfe) with hlt | hlt
      · have := lllrk_win_sep (B := inst.B) hlt; omega
      · have := lllrk_win_sep (B := inst.B) hlt; omega
  have hU_eq : (univ : Finset (Fin (3 * inst.m))).biUnion
      (fun j => Ico (st j) (st j + tpWeight inst j)) = lllrkWindows inst.m inst.B := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases mem_biUnion.mp hx with ⟨j, _, hjx⟩; rw [mem_Ico] at hjx; have := hst_end j
      exact mem_biUnion.mpr ⟨(f j).1, mem_range.mpr (f j).2, mem_Ico.mpr ⟨by dsimp only [st] at hjx; omega, by omega⟩⟩
    · rw [(lllrkWindows_spec inst.m inst.B).1, card_biUnion (fun i _ j _ hne => hdisj_p i j hne)]
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left]; exact le_of_eq hsum_a.symm
  have hnb : ∀ (j : Fin (3 * inst.m)) (b : ℕ), lllrkBar inst.B b ∉ Ico (st j) (st j + tpWeight inst j) :=
    fun j b h => by
    rw [mem_Ico] at h; have he := hst_end j; dsimp only [st] at h he; unfold lllrkBar at h
    rcases lt_trichotomy (f j).1 b with hc | hc | hc
    · have := lllrk_win_sep (B := inst.B) hc; omega
    · rw [hc] at h he; omega
    · have := lllrk_win_sep (B := inst.B) hc; omega
  refine ⟨S, ⟨fun j => by dsimp only [S, I]; split_ifs with h <;> simp, fun j₁ j₂ hne => ?_⟩, fun j u hu => ?_, ?_⟩
  · dsimp only [S]
    by_cases h1 : j₁.1 < 3 * inst.m <;> by_cases h2 : j₂.1 < 3 * inst.m <;> simp only [h1, h2, ↓reduceDIte]
    · exact hdisj_p ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · exact disjoint_singleton_right.mpr (hnb ⟨j₁.1, h1⟩ (j₂.1 - 3 * inst.m))
    · exact disjoint_singleton_left.mpr (hnb ⟨j₂.1, h2⟩ (j₁.1 - 3 * inst.m))
    · rw [disjoint_singleton]; unfold lllrkBar; intro h
      have hmul : (j₁.1 - 3 * inst.m) * (inst.B + 1) = (j₂.1 - 3 * inst.m) * (inst.B + 1) := by omega
      exact hne (Fin.ext (by have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos inst.B) hmul; omega))
  · dsimp only [S, I] at hu ⊢; by_cases h : j.1 < 3 * inst.m <;> simp only [h, ↓reduceDIte, ↓reduceIte] at hu ⊢
    · rw [mem_Ico] at hu; dsimp only [st] at hu; omega
    · rw [mem_singleton] at hu; omega
  · rw [Fin.sum_univ_add]; have hbar_eq : ∑ b : Fin inst.m, I.weight (Fin.natAdd (3 * inst.m) b) *
        pwcrCompletionTime S (Fin.natAdd (3 * inst.m) b) = K_bar := sum_congr rfl fun b _ => by
      simp only [I, S, Fin.val_natAdd, show ¬ (3 * inst.m + b.1 < 3 * inst.m) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, pwcrCompletionTime, sup_singleton, id_eq]
    have hpart_eq : 2 * ∑ j : Fin (3 * inst.m), I.weight (Fin.castAdd inst.m j) *
        pwcrCompletionTime S (Fin.castAdd inst.m j) = 2 * K_part := by
      have hterm : ∀ j : Fin (3 * inst.m), 2 * (I.weight (Fin.castAdd inst.m j) *
          pwcrCompletionTime S (Fin.castAdd inst.m j)) =
          2 * (∑ u ∈ Ico (st j) (st j + tpWeight inst j), u) + tpWeight inst j * (tpWeight inst j + 1) := fun j => by
        have hp := ha_pos j; have hsup : (Ico (st j) (st j + tpWeight inst j)).sup id = st j + tpWeight inst j - 1 :=
          le_antisymm (sup_le fun u hu => by rw [mem_Ico] at hu; dsimp; omega)
            (le_sup (f := id) (mem_Ico.mpr ⟨by omega, by omega⟩))
        have hC : pwcrCompletionTime S (Fin.castAdd inst.m j) = st j + tpWeight inst j := by
          simp only [pwcrCompletionTime, S, Fin.val_castAdd, j.2, ↓reduceDIte, hsup]; omega
        simp only [I, Fin.val_castAdd, j.2, ↓reduceDIte, hC]
        have h2 := two_mul_sum_Ico_add (tpWeight inst j) (st j + tpWeight inst j) (Nat.le_add_left _ _)
        rw [Nat.add_sub_cancel] at h2; rw [← Nat.mul_assoc, ← h2]
      rw [mul_sum, sum_congr rfl (fun j _ => hterm j), sum_add_distrib, ← mul_sum,
        ← sum_biUnion (fun i _ j _ hne => hdisj_p i j hne), hU_eq, h2K]
    rw [hbar_eq]; change _ ≤ K_bar + K_part; omega
/-- Backward direction (`PWCRFeasible → ThreePartYes`) for `reduce3PartToPWCR` (`m ≠ 0`). -/
private theorem lllrk84_3part_to_pwcr_mpr (inst : ThreePartInst) (hwf : ThreePartWellFormed inst)
    (hm : inst.m ≠ 0) (hfeas : PWCRFeasible (reduce3PartToPWCR inst)) : ThreePartYes inst := by
  simp only [reduce3PartToPWCR, hm, ↓reduceIte] at hfeas
  obtain ⟨ha_pos, _, hsum_a, _⟩ := threePart_wf_and_pack inst hwf hm
  let K_part := pwcrKPart inst; let W := K_part + 1; let K_bar := ∑ b : Fin inst.m, W * (lllrkBar inst.B b.1 + 1)
  let I : PWCRInst := ⟨3 * inst.m + inst.m, fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else 1,
    fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else W,
    fun j => if j.1 < 3 * inst.m then 1 else lllrkBar inst.B (j.1 - 3 * inst.m), K_bar + K_part⟩
  change PWCRFeasible I at hfeas; have h2K := two_mul_pwcrKPart inst
  rcases hfeas with ⟨S, ⟨hcard, hdisj⟩, hrel, hcost⟩; rw [Fin.sum_univ_add] at hcost
  have hbar_card1 : ∀ b : Fin inst.m, (S (Fin.natAdd (3 * inst.m) b)).card = 1 := fun b => by
    have h := hcard (Fin.natAdd (3 * inst.m) b)
    simp only [I, Fin.val_natAdd, show ¬ (3 * inst.m + b.1 < 3 * inst.m) by omega, ↓reduceDIte] at h; exact h
  have hbar_ge : ∀ b : Fin inst.m, lllrkBar inst.B b.1 + 1 ≤
      pwcrCompletionTime S (Fin.natAdd (3 * inst.m) b) := fun b => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hbar_card1 b)
    have hru := hrel (Fin.natAdd (3 * inst.m) b) u (hu ▸ Finset.mem_singleton_self u)
    simp only [I, Fin.val_natAdd, show ¬ (3 * inst.m + b.1 < 3 * inst.m) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at hru; simp only [pwcrCompletionTime, hu, sup_singleton, id_eq]; omega
  have hbar_eq_slot : ∀ b : Fin inst.m, S (Fin.natAdd (3 * inst.m) b) = {lllrkBar inst.B b.1} := fun b => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hbar_card1 b); by_cases hue : u = lllrkBar inst.B b.1
    · rw [hu, hue]
    · have hru := hrel (Fin.natAdd (3 * inst.m) b) u (hu ▸ Finset.mem_singleton_self u)
      simp only [I, Fin.val_natAdd, show ¬ (3 * inst.m + b.1 < 3 * inst.m) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left] at hru
      have hgt : lllrkBar inst.B b.1 + 2 ≤ pwcrCompletionTime S (Fin.natAdd (3 * inst.m) b) := by
        simp only [pwcrCompletionTime, hu, sup_singleton, id_eq]; omega
      have hsum_bar : K_bar + W ≤ ∑ q : Fin inst.m, I.weight (Fin.natAdd (3 * inst.m) q) *
          pwcrCompletionTime S (Fin.natAdd (3 * inst.m) q) := by
        have h1 := add_sum_erase univ (fun q : Fin inst.m => I.weight (Fin.natAdd (3 * inst.m) q) *
            pwcrCompletionTime S (Fin.natAdd (3 * inst.m) q)) (mem_univ b)
        have h2 := add_sum_erase univ (fun q : Fin inst.m => W * (lllrkBar inst.B q.1 + 1)) (mem_univ b)
        have hrest : ∑ q ∈ univ.erase b, W * (lllrkBar inst.B q.1 + 1) ≤
            ∑ q ∈ univ.erase b, I.weight (Fin.natAdd (3 * inst.m) q) *
              pwcrCompletionTime S (Fin.natAdd (3 * inst.m) q) := sum_le_sum fun q _ => by
          simp only [I, Fin.val_natAdd, show ¬ (3 * inst.m + q.1 < 3 * inst.m) by omega, ↓reduceDIte]
          exact Nat.mul_le_mul_left W (hbar_ge q)
        have hb_term : W * (lllrkBar inst.B b.1 + 1) + W ≤
            I.weight (Fin.natAdd (3 * inst.m) b) * pwcrCompletionTime S (Fin.natAdd (3 * inst.m) b) := by
          simp only [I, Fin.val_natAdd, show ¬ (3 * inst.m + b.1 < 3 * inst.m) by omega, ↓reduceDIte]
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left W hgt
        dsimp only [K_bar]; omega
      dsimp only [I, W] at hcost hsum_bar; omega
  have hbar_sum : K_bar ≤ ∑ b : Fin inst.m, I.weight (Fin.natAdd (3 * inst.m) b) *
      pwcrCompletionTime S (Fin.natAdd (3 * inst.m) b) := sum_le_sum fun b _ => by
    simp only [I, Fin.val_natAdd, show ¬ (3 * inst.m + b.1 < 3 * inst.m) by omega, ↓reduceDIte]
    exact Nat.mul_le_mul_left W (hbar_ge b)
  have hpart_le : ∑ j : Fin (3 * inst.m), tpWeight inst j * pwcrCompletionTime S (Fin.castAdd inst.m j) ≤ K_part := by
    rw [sum_congr rfl fun j _ => show I.weight (Fin.castAdd inst.m j) * pwcrCompletionTime S (Fin.castAdd inst.m j) =
      tpWeight inst j * pwcrCompletionTime S (Fin.castAdd inst.m j) by simp only [I, Fin.val_castAdd, j.2, ↓reduceDIte]]
      at hcost
    change _ ≤ K_bar + K_part at hcost; omega
  let Sp : Fin (3 * inst.m) → Finset ℕ := fun j => S (Fin.castAdd inst.m j)
  have hSp_card : ∀ j : Fin (3 * inst.m), (Sp j).card = tpWeight inst j := fun j => by
    have h := hcard (Fin.castAdd inst.m j); simp only [I, Fin.val_castAdd, j.2, ↓reduceDIte] at h; exact h
  have hSp_disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin (3 * inst.m))) : Set (Fin (3 * inst.m))) Sp :=
    fun j₁ _ j₂ _ hne => hdisj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
  let U := (univ : Finset (Fin (3 * inst.m))).biUnion Sp
  have hU_card : U.card = inst.m * inst.B := by rw [card_biUnion hSp_disj]; simpa [hSp_card] using hsum_a
  have hU_ge1 : ∀ u ∈ U, 1 ≤ u := fun u hu => by
    rcases mem_biUnion.mp hu with ⟨j, _, hju⟩
    have h := hrel (Fin.castAdd inst.m j) u hju; simp only [I, Fin.val_castAdd, j.2, ↓reduceIte] at h; exact h
  have hU_noBar : ∀ b < inst.m, lllrkBar inst.B b ∉ U := fun b hb hmem => by
    rcases mem_biUnion.mp hmem with ⟨j, _, hju⟩
    have hdj := hdisj (show Fin.castAdd inst.m j ≠ Fin.natAdd (3 * inst.m) ⟨b, hb⟩ by simp [Fin.ext_iff]; omega)
    exact disjoint_left.mp hdj hju (by rw [hbar_eq_slot ⟨b, hb⟩]; simp)
  have hU_lb := (lllrkWindows_spec inst.m inst.B).2 U hU_card hU_ge1 hU_noBar
  have hsum_lb := sum_le_sum fun j (_ : j ∈ univ) => by
    have h := (preemptive_unit_density_lb (Sp j) (card_pos.mp (by rw [hSp_card j]; exact ha_pos j))).1
    rw [hSp_card j] at h; exact show 2 * (∑ u ∈ Sp j, u) + tpWeight inst j * (tpWeight inst j + 1) +
      2 * (Sp j \ Ico (pwcrCompletionTime S (Fin.castAdd inst.m j) - tpWeight inst j)
        (pwcrCompletionTime S (Fin.castAdd inst.m j))).card ≤
      2 * (tpWeight inst j * pwcrCompletionTime S (Fin.castAdd inst.m j)) by
      simpa [pwcrCompletionTime, Sp, mul_assoc] using h
  simp only [sum_add_distrib, ← mul_sum] at hsum_lb; rw [← sum_biUnion hSp_disj] at hsum_lb
  dsimp only [K_part] at hpart_le; have htight : 2 * (U \ lllrkWindows inst.m inst.B).card +
      2 * (∑ i : Fin (3 * inst.m), (Sp i \ Ico (pwcrCompletionTime S (Fin.castAdd inst.m i) - tpWeight inst i)
        (pwcrCompletionTime S (Fin.castAdd inst.m i))).card) = 0 := by
    have h1 := Nat.mul_le_mul_left 2 hpart_le; have h2 := Nat.mul_le_mul_left 2 hU_lb; rw [Nat.mul_add] at h2
    change 2 * (∑ u ∈ U, u) + (∑ j : Fin (3 * inst.m), tpWeight inst j * (tpWeight inst j + 1)) + 2 * _ ≤ _ at hsum_lb
    omega
  have hU_diff0 : (U \ lllrkWindows inst.m inst.B).card = 0 := by omega
  have hU_eq : U = lllrkWindows inst.m inst.B := eq_of_subset_of_card_le
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hU_diff0))
    (by rw [(lllrkWindows_spec inst.m inst.B).1, hU_card])
  have haC_all : ∀ j : Fin (3 * inst.m), tpWeight inst j ≤ pwcrCompletionTime S (Fin.castAdd inst.m j) := fun j => by
    rw [← hSp_card j]; simpa using card_le_card (s := Sp j) (t := range (pwcrCompletionTime S (Fin.castAdd inst.m j)))
      fun u hu => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hu))
  have hSp_Ico : ∀ j : Fin (3 * inst.m), Sp j = Ico (pwcrCompletionTime S (Fin.castAdd inst.m j) - tpWeight inst j)
      (pwcrCompletionTime S (Fin.castAdd inst.m j)) := fun j => by
    have hzero : ∑ k : Fin (3 * inst.m), (Sp k \ Ico (pwcrCompletionTime S (Fin.castAdd inst.m k) - tpWeight inst k)
        (pwcrCompletionTime S (Fin.castAdd inst.m k))).card = 0 := by omega
    have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hzero) j (mem_univ j)))
    have haC := haC_all j; exact eq_of_subset_of_card_le hsub (by simp only [Nat.card_Ico, hSp_card j]; omega)
  have hbin_ex : ∀ j : Fin (3 * inst.m), ∃ b : Fin inst.m, Sp j ⊆ lllrkWindow inst.B b.1 := fun j => by
    let C := pwcrCompletionTime S (Fin.castAdd inst.m j); have haC : tpWeight inst j ≤ C := haC_all j
    have hp := ha_pos j
    have hlast_mem : C - 1 ∈ U := mem_biUnion.mpr ⟨j, mem_univ j, by rw [hSp_Ico j, mem_Ico]; omega⟩
    rw [hU_eq] at hlast_mem; rcases mem_biUnion.mp hlast_mem with ⟨b, hb, hbw⟩
    rw [mem_range] at hb; refine ⟨⟨b, hb⟩, fun u hu => ?_⟩
    rw [hSp_Ico j, mem_Ico] at hu; change C - tpWeight inst j ≤ u ∧ u < C at hu
    unfold lllrkWindow at hbw ⊢; rw [mem_Ico] at hbw ⊢; dsimp only
    change 1 + b * (inst.B + 1) ≤ C - 1 ∧ C - 1 < 1 + b * (inst.B + 1) + inst.B at hbw; refine ⟨?_, by omega⟩
    by_contra hlt; have hu1 := hU_ge1 u (mem_biUnion.mpr ⟨j, mem_univ j, by rw [hSp_Ico j, mem_Ico]; exact hu⟩)
    have hb1 : 1 ≤ b := by
      by_contra hb0; have hb0' : b = 0 := (by omega); subst hb0'; simp only [zero_mul, add_zero] at hlt; omega
    have hbar_eq : lllrkBar inst.B (b - 1) = b * (inst.B + 1) := by
      unfold lllrkBar
      have h' : b * (inst.B + 1) = (b - 1) * (inst.B + 1) + (inst.B + 1) := by
        rw [← Nat.succ_mul (b - 1), show (b - 1).succ = b by omega]
      omega
    exact hU_noBar (b - 1) (by omega) (mem_biUnion.mpr ⟨j, mem_univ j,
      by rw [hSp_Ico j, mem_Ico, hbar_eq]; change C - tpWeight inst j ≤ _ ∧ _ < C; omega⟩)
  choose f hf_sub using hbin_ex; refine ⟨f, fun b => ?_⟩
  have hbi_eq : (univ.filter (fun j : Fin (3 * inst.m) => f j = b)).biUnion Sp = lllrkWindow inst.B b.1 := by
    ext u; simp only [mem_biUnion, mem_filter, mem_univ, true_and]; constructor
    · rintro ⟨j, rfl, hju⟩; exact hf_sub j hju
    · intro hu; have huU : u ∈ lllrkWindows inst.m inst.B := mem_biUnion.mpr ⟨b.1, mem_range.mpr b.2, hu⟩
      rw [← hU_eq] at huU; rcases mem_biUnion.mp huU with ⟨j, _, hju⟩
      refine ⟨j, Fin.ext ?_, hju⟩; have h1 := hf_sub j hju; unfold lllrkWindow at hu h1; rw [mem_Ico] at hu h1
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have := lllrk_win_sep (B := inst.B) h; omega
      · have := lllrk_win_sep (B := inst.B) h; omega
  have hcard_b := congrArg Finset.card hbi_eq
  rw [card_biUnion (fun i _ j _ hne => hSp_disj (mem_univ i) (mem_univ j) hne)] at hcard_b
  simpa [lllrkWindow, hSp_card] using hcard_b
/-- **LLLRK '84 Exact `3-PARTITION → 1 | r_j, pmtn | ∑ w_j C_j` Equivalence (`lllrk84_3part_to_pwcr_iff`):**
For every well-formed `3-PARTITION` instance `inst`, `reduce3PartToPWCR inst` is well-formed and
`ThreePartYes inst ↔ PWCRFeasible (reduce3PartToPWCR inst)`. -/
theorem lllrk84_3part_to_pwcr_iff (inst : ThreePartInst) (hwf : ThreePartWellFormed inst) :
    PWCRWellFormed (reduce3PartToPWCR inst) ∧ (ThreePartYes inst ↔ PWCRFeasible (reduce3PartToPWCR inst)) := by
  by_cases hm : inst.m = 0
  · simp only [reduce3PartToPWCR, hm, ↓reduceIte]
    refine ⟨⟨Nat.zero_lt_two, fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩⟩, ?_⟩
    constructor
    · intro _; refine ⟨fun _ => {1}, ⟨fun _ => by simp, fun a b h => absurd (Subsingleton.elim a b) h⟩,
        fun _ u hu => by simp only [mem_singleton] at hu; dsimp only; omega, by simp [pwcrCompletionTime]⟩
    · intro _; exact ⟨fun i => absurd i.2 (by omega), fun b => absurd b.2 (by omega)⟩
  · refine ⟨?_, lllrk84_3part_to_pwcr_mp inst hwf hm, lllrk84_3part_to_pwcr_mpr inst hwf hm⟩
    simp only [reduce3PartToPWCR, hm, ↓reduceIte]; obtain ⟨ha_pos, _, _, _⟩ := threePart_wf_and_pack inst hwf hm
    refine ⟨?_, fun j => ?_⟩
    · dsimp only; let W := (∑ u ∈ lllrkWindows inst.m inst.B, u) +
        (∑ j : Fin (3 * inst.m), tpWeight inst j * (tpWeight inst j + 1)) / 2 + 1
      have hW : 0 < W := Nat.succ_pos _
      have hle : W * (lllrkBar inst.B 0 + 1) ≤ ∑ b : Fin inst.m, W * (lllrkBar inst.B b.1 + 1) :=
        Finset.single_le_sum (f := fun b : Fin inst.m => W * (lllrkBar inst.B b.1 + 1))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨0, by omega⟩)
      have hpos : 0 < W * (lllrkBar inst.B 0 + 1) := Nat.mul_pos hW (Nat.succ_pos _)
      exact Nat.lt_of_lt_of_le hpos (le_trans hle (Nat.le_add_right _ _))
    · dsimp only; split_ifs with h
      · exact ⟨ha_pos ⟨j.1, h⟩, ha_pos ⟨j.1, h⟩, Nat.zero_lt_one⟩
      · exact ⟨Nat.zero_lt_one, Nat.succ_pos _, by unfold lllrkBar; omega⟩
/-- **LLLRK '84 Strong `NP`-Completeness for `1 | r_j, pmtn | ∑ w_j C_j`
(`lllrk84_3sat_to_pwcr_strong_np_complete`):**
Discharges `facebookresearch/atlas-lean` `PreemptiveWeightedCompletionTimeWithReleaseTimesWanted.lean`
with exact `3-SAT` equivalence, well-formedness, decidable `NP` verification, and polynomial task count. -/
theorem lllrk84_3sat_to_pwcr_strong_np_complete (φ : Formula3SAT) :
    let I := reduce3PartToPWCR (reduce3SATTo3Part φ); PWCRWellFormed I ∧ (Satisfiable3SAT φ ↔ PWCRFeasible I) ∧
    (PWCRFeasible I ↔ ∃ S, checkPWCRSchedule I S = true) ∧ I.n ≤ 4 * (72 * φ.size ^ 4 + 10) + 1 := by
  have ⟨hiff, hwf, hlen, _⟩ := gj78_3sat_to_3partition_poly_val φ
  have ⟨hwfI, hpwcr⟩ := lllrk84_3part_to_pwcr_iff (reduce3SATTo3Part φ) hwf
  refine ⟨hwfI, hiff.trans hpwcr, pwcr_mem_NP_verifier _, ?_⟩; dsimp only [threePartProblem] at hlen
  unfold reduce3PartToPWCR; split_ifs <;> dsimp only <;> omega

/-! ### Section 4B: `P | r_j | ∑ (C_j - r_j)` (`ParallelProcessorTotalFlowTimeWanted`) -/
/-- Instance of `ParallelProcessorTotalFlowTime` (`P | r_j | ∑ (C_j - r_j)`). -/
structure PPTFInst where
  -- Number of tasks.
  n : ℕ
  -- Number of identical parallel processors.
  m : ℕ
  -- Task processing lengths `l(t)`.
  len : Fin n → ℕ
  -- Task release times `r(t)`.
  rel : Fin n → ℕ
  -- Total flow-time upper bound `K`.
  bound : ℕ
/-- Well-formedness matching `ParallelProcessorTotalFlowTimeWanted.lean`: `m, K, l(t), r(t) > 0`. -/
def PPTFWellFormed (I : PPTFInst) : Prop := 0 < I.m ∧ 0 < I.bound ∧ ∀ j, 0 < I.len j ∧ 0 < I.rel j
/-- Valid non-preemptive parallel-processor schedule `(σ, p)` matching `WantedExt`. -/
def IsPPTFSchedule (I : PPTFInst) (σ : Fin I.n → ℕ) (p : Fin I.n → Fin I.m) : Prop := (∀ j, I.rel j ≤ σ j) ∧
  (∀ j₁ j₂, p j₁ = p j₂ → j₁ ≠ j₂ → σ j₁ + I.len j₁ ≤ σ j₂ ∨ σ j₂ + I.len j₂ ≤ σ j₁)
/-- Feasibility predicate of `ParallelProcessorTotalFlowTimeWanted.lean`. -/
def PPTFFeasible (I : PPTFInst) : Prop :=
  ∃ (σ : Fin I.n → ℕ) (p : Fin I.n → Fin I.m), IsPPTFSchedule I σ p ∧ ∑ j, (σ j + I.len j - I.rel j) ≤ I.bound
/-- Decidable `NP` verifier for a candidate non-preemptive schedule `(σ, p)` on `PPTFInst`. -/
def checkPPTFSchedule (I : PPTFInst) (σ : Fin I.n → ℕ) (p : Fin I.n → Fin I.m) : Bool :=
  decide ((∀ j, I.rel j ≤ σ j) ∧ (∀ j₁ j₂, p j₁ = p j₂ → j₁ ≠ j₂ → σ j₁ + I.len j₁ ≤ σ j₂ ∨ σ j₂ + I.len j₂ ≤ σ j₁) ∧
    ∑ j, (σ j + I.len j - I.rel j) ≤ I.bound)
/-- `PPTFFeasible` is verified by the decidable checker `checkPPTFSchedule` (`mem_NP`). -/
theorem pptf_mem_NP_verifier (I : PPTFInst) : PPTFFeasible I ↔ ∃ σ p, checkPPTFSchedule I σ p = true := by
  simp only [PPTFFeasible, IsPPTFSchedule, checkPPTFSchedule, decide_eq_true_eq, and_assoc]
/-- Constructive polynomial-value reduction from `3-PARTITION` to `PPTFInst` (`P | r_j | ∑ (C_j - r_j)`): `3m`
partition jobs at `r = 1` followed by `M = 3mB + 1` waves of `m` unit jobs starting at `t = 1 + B`. -/
def reduce3PartToPPTF (inst : ThreePartInst) : PPTFInst :=
  if inst.m = 0 then ⟨1, 1, fun _ => 1, fun _ => 1, 1⟩
  else
    let m := inst.m; let B := inst.B; let M := 3 * m * B + 1; ⟨3 * m + m * M, m,
      fun j => if h : j.1 < 3 * m then inst.weights[j.1]'(inst.hlen.symm ▸ h) else 1,
      fun j => if j.1 < 3 * m then 1 else 1 + B + (j.1 - 3 * m) / m,
      m * M + 3 * m * B⟩
/-- Forward direction (`ThreePartYes → PPTFFeasible`) for `reduce3PartToPPTF` (`m ≠ 0`). -/
private theorem lllrk84_3part_to_pptf_mp (inst : ThreePartInst) (hwf : ThreePartWellFormed inst)
    (hm : inst.m ≠ 0) (hyes : ThreePartYes inst) : PPTFFeasible (reduce3PartToPPTF inst) := by
  simp only [reduce3PartToPPTF, hm, ↓reduceIte]; let M := 3 * inst.m * inst.B + 1
  obtain ⟨_, _, _, hpack⟩ := threePart_wf_and_pack inst hwf hm; let I : PPTFInst := ⟨3 * inst.m + inst.m * M, inst.m,
    fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else 1,
    fun j => if j.1 < 3 * inst.m then 1 else 1 + inst.B + (j.1 - 3 * inst.m) / inst.m,
    inst.m * M + 3 * inst.m * inst.B⟩
  change PPTFFeasible I; rcases hyes with ⟨f, hf⟩; obtain ⟨hoff_end, hoff_step⟩ := hpack f hf
  let st : Fin (3 * inst.m) → ℕ := fun j => 1 + tpOff inst f j
  have hst_end : ∀ j, st j + tpWeight inst j ≤ 1 + inst.B := fun j => by have := hoff_end j; dsimp only [st]; omega
  let σ : Fin (3 * inst.m + inst.m * M) → ℕ := fun j =>
    if h : j.1 < 3 * inst.m then st ⟨j.1, h⟩ else 1 + inst.B + (j.1 - 3 * inst.m) / inst.m
  let p : Fin (3 * inst.m + inst.m * M) → Fin inst.m := fun j =>
    if h : j.1 < 3 * inst.m then f ⟨j.1, h⟩ else ⟨(j.1 - 3 * inst.m) % inst.m, Nat.mod_lt _ (by omega)⟩
  refine ⟨σ, p, ⟨fun j => by dsimp only [σ, I]; split_ifs with h; dsimp only [st]; omega; exact le_rfl,
    fun j₁ j₂ hpeq hne => ?_⟩, ?_⟩
  · dsimp only [σ, p, I] at hpeq ⊢
    by_cases h1 : j₁.1 < 3 * inst.m <;> by_cases h2 : j₂.1 < 3 * inst.m <;> simp only [h1, h2, ↓reduceDIte] at hpeq ⊢
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact Or.inl (by have := hoff_step ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ hpeq hlt; dsimp only [st]; omega)
      · exact Or.inr (by have := hoff_step ⟨j₂.1, h2⟩ ⟨j₁.1, h1⟩ hpeq.symm hlt; dsimp only [st]; omega)
    · exact Or.inl (le_trans (hst_end ⟨j₁.1, h1⟩) (Nat.le_add_right _ _))
    · exact Or.inr (le_trans (hst_end ⟨j₂.1, h2⟩) (Nat.le_add_right _ _))
    · have hmod : (j₁.1 - 3 * inst.m) % inst.m = (j₂.1 - 3 * inst.m) % inst.m := congrArg Fin.val hpeq
      have hd1 := Nat.div_add_mod (j₁.1 - 3 * inst.m) inst.m; have hd2 := Nat.div_add_mod (j₂.1 - 3 * inst.m) inst.m
      have hdiv_ne : (j₁.1 - 3 * inst.m) / inst.m ≠ (j₂.1 - 3 * inst.m) / inst.m := fun h => hne (Fin.ext (by
        rw [h, hmod] at hd1; omega))
      rcases lt_or_gt_of_ne hdiv_ne with hlt | hlt <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  · rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin (3 * inst.m), (σ (Fin.castAdd (inst.m * M) j) + I.len (Fin.castAdd (inst.m * M) j) -
        I.rel (Fin.castAdd (inst.m * M) j)) ≤ 3 * inst.m * inst.B :=
      le_trans (sum_le_sum fun j _ => by
        simp only [σ, I, Fin.val_castAdd, j.2, ↓reduceDIte, ↓reduceIte, Fin.eta]; have := hst_end j; omega)
        (le_of_eq (by simp : (∑ _j : Fin (3 * inst.m), inst.B) = 3 * inst.m * inst.B))
    have h2 : ∑ j : Fin (inst.m * M), (σ (Fin.natAdd (3 * inst.m) j) + I.len (Fin.natAdd (3 * inst.m) j) -
        I.rel (Fin.natAdd (3 * inst.m) j)) = inst.m * M := by
      rw [sum_congr rfl fun j _ => show σ (Fin.natAdd (3 * inst.m) j) + I.len (Fin.natAdd (3 * inst.m) j) -
          I.rel (Fin.natAdd (3 * inst.m) j) = 1 by
        simp only [σ, I, Fin.val_natAdd, show ¬ (3 * inst.m + j.1 < 3 * inst.m) by omega, ↓reduceDIte, ↓reduceIte]
        omega]
      simp
    change _ ≤ inst.m * M + 3 * inst.m * inst.B; omega
private theorem lllrk84_pptf_all_le_B (inst : ThreePartInst) (hm : inst.m ≠ 0) (hB_pos : 0 < inst.B)
    (ha_pos : ∀ j, 0 < tpWeight inst j) (hsum_a : ∑ j, tpWeight inst j = inst.m * inst.B)
    (σ : Fin (3 * inst.m + inst.m * (3 * inst.m * inst.B + 1)) → ℕ)
    (p : Fin (3 * inst.m + inst.m * (3 * inst.m * inst.B + 1)) → Fin inst.m)
    (hrel : ∀ j, (if j.1 < 3 * inst.m then 1 else 1 + inst.B + (j.1 - 3 * inst.m) / inst.m) ≤ σ j)
    (hnoov : ∀ j₁ j₂, p j₁ = p j₂ → j₁ ≠ j₂ →
      σ j₁ + (if h : j₁.1 < 3 * inst.m then tpWeight inst ⟨j₁.1, h⟩ else 1) ≤ σ j₂ ∨
      σ j₂ + (if h : j₂.1 < 3 * inst.m then tpWeight inst ⟨j₂.1, h⟩ else 1) ≤ σ j₁)
    (hcost : ∑ j, (σ j + (if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else 1) -
      if j.1 < 3 * inst.m then 1 else 1 + inst.B + (j.1 - 3 * inst.m) / inst.m) ≤
      inst.m * (3 * inst.m * inst.B + 1) + 3 * inst.m * inst.B) :
    ∀ j : Fin (3 * inst.m),
      σ (Fin.castAdd (inst.m * (3 * inst.m * inst.B + 1)) j) + tpWeight inst j ≤ 1 + inst.B := by
  let M := 3 * inst.m * inst.B + 1
  let len : Fin (3 * inst.m + inst.m * M) → ℕ := fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else 1
  let rel : Fin (3 * inst.m + inst.m * M) → ℕ :=
    fun j => if j.1 < 3 * inst.m then 1 else 1 + inst.B + (j.1 - 3 * inst.m) / inst.m
  let H := (univ.sup fun j : Fin (3 * inst.m + inst.m * M) => σ j + len j) + 1 + inst.B + M
  have hH_ge : ∀ j, σ j + len j ≤ H := fun j => le_trans (le_sup (f := fun j => σ j + len j) (mem_univ j))
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  let act : ℕ → Finset (Fin (3 * inst.m + inst.m * M)) := fun t => univ.filter fun j => rel j ≤ t ∧ t < σ j + len j
  let run : ℕ → Finset (Fin (3 * inst.m + inst.m * M)) := fun t => univ.filter fun j => σ j ≤ t ∧ t < σ j + len j
  have hrun_le_m : ∀ t, (run t).card ≤ inst.m := fun t => by
    simpa using Finset.card_le_card_of_injOn p (fun _ _ => mem_univ _) fun j₁ h1 j₂ h2 hpeq => by
      by_contra hne; have hf1 := (mem_filter.mp h1).2; have hf2 := (mem_filter.mp h2).2
      dsimp only [len] at hf1 hf2; rcases hnoov j₁ j₂ hpeq hne with h | h <;> omega
  have hflow_eq : ∑ j, (σ j + len j - rel j) = ∑ t ∈ range H, (act t).card := by
    have h1 : ∑ j : Fin (3 * inst.m + inst.m * M), (σ j + len j - rel j) =
        ∑ j : Fin (3 * inst.m + inst.m * M), ∑ t ∈ range H, if j ∈ act t then 1 else 0 :=
      sum_congr rfl fun j _ => by
        rw [← Nat.card_Ico (rel j) (σ j + len j),
          show Ico (rel j) (σ j + len j) = (range H).filter (fun t => j ∈ act t) by
            ext t; simp only [mem_filter, mem_range, act, mem_univ, true_and, mem_Ico]; have := hH_ge j; omega,
          sum_boole, Nat.cast_id]
    rw [h1, sum_comm]; exact sum_congr rfl fun t _ => by rw [sum_boole, Nat.cast_id, Finset.filter_univ_mem]
  by_contra hnot; rw [not_forall] at hnot; rcases hnot with ⟨j₀, hj₀⟩
  have hrun_before : ∑ t ∈ range (1 + inst.B), (run t).card + 1 ≤ inst.m * inst.B := by
    have hpart_only : ∀ t < 1 + inst.B, ∀ j ∈ run t, j.1 < 3 * inst.m := fun t ht j hj => by
      by_contra hge; have h1 := (mem_filter.mp hj).2.1; have h2 := hrel j
      simp only [hge, ↓reduceIte] at h2; have := Nat.zero_le ((j.1 - 3 * inst.m) / inst.m); omega
    have hswap : ∑ t ∈ range (1 + inst.B), (run t).card =
        ∑ j : Fin (3 * inst.m), ((range (1 + inst.B)).filter (fun t => Fin.castAdd (inst.m * M) j ∈ run t)).card := by
      have h1 : ∑ t ∈ range (1 + inst.B), (run t).card =
          ∑ t ∈ range (1 + inst.B), ∑ j : Fin (3 * inst.m),
            if Fin.castAdd (inst.m * M) j ∈ run t then 1 else 0 :=
        sum_congr rfl fun t ht => by
          rw [sum_boole, Nat.cast_id]
          exact Finset.card_bij (fun j hj => ⟨j.1, hpart_only t (mem_range.mp ht) j hj⟩)
            (fun j hj => mem_filter.mpr ⟨mem_univ _, by simpa using hj⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨Fin.castAdd (inst.m * M) j, (mem_filter.mp hj).2, by simp⟩)
      rw [h1, sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_boole, Nat.cast_id]
    rw [hswap]; have hle_j : ∀ j : Fin (3 * inst.m), ((range (1 + inst.B)).filter
        (fun t => Fin.castAdd (inst.m * M) j ∈ run t)).card ≤ tpWeight inst j := fun j => by
      simpa [Nat.card_Ico] using card_le_card (t := Ico (σ (Fin.castAdd (inst.m * M) j))
        (σ (Fin.castAdd (inst.m * M) j) + tpWeight inst j)) fun t ht => by
        have hf := (mem_filter.mp (mem_filter.mp ht).2).2
        simp only [len, Fin.val_castAdd, j.2, ↓reduceDIte] at hf; exact mem_Ico.mpr hf
    have hlt_j0 : ((range (1 + inst.B)).filter
        (fun t => Fin.castAdd (inst.m * M) j₀ ∈ run t)).card + 1 ≤ tpWeight inst j₀ := by
      let s0 := σ (Fin.castAdd (inst.m * M) j₀); let tl := s0 + tpWeight inst j₀ - 1; have hp0 := ha_pos j₀
      have hle := card_le_card
        (s := insert tl ((range (1 + inst.B)).filter (fun t => Fin.castAdd (inst.m * M) j₀ ∈ run t)))
        (t := Ico s0 (s0 + tpWeight inst j₀)) fun t ht => by
        rcases mem_insert.mp ht with rfl | ht'
        · exact mem_Ico.mpr ⟨by omega, by omega⟩
        · have hf := (mem_filter.mp (mem_filter.mp ht').2).2
          simp only [len, Fin.val_castAdd, j₀.2, ↓reduceDIte] at hf; exact mem_Ico.mpr hf
      rw [card_insert_of_notMem (by simp only [mem_filter, mem_range]; dsimp only [s0, tl, M] at *; omega),
        Nat.card_Ico, Nat.add_sub_cancel_left] at hle; exact hle
    have h1 := add_sum_erase univ (fun j : Fin (3 * inst.m) =>
      ((range (1 + inst.B)).filter (fun t => Fin.castAdd (inst.m * M) j ∈ run t)).card) (mem_univ j₀)
    have h2 := add_sum_erase univ (tpWeight inst) (mem_univ j₀)
    have hrest := sum_le_sum fun j (_ : j ∈ univ.erase j₀) => hle_j j; omega
  have hact_ge : ∀ u < M, inst.m + 1 ≤ (act (1 + inst.B + u)).card := fun u hu => by
    let T := 1 + inst.B + u; have hdone_T : ∑ t ∈ range T, (run t).card + 1 ≤ inst.m * inst.B + inst.m * u := by
      rw [show range T = range (1 + inst.B) ∪ Ico (1 + inst.B) T by
        ext x; simp only [mem_range, mem_union, mem_Ico]; dsimp only [T]; omega,
        sum_union (disjoint_left.mpr fun x h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega)]
      have h2 : ∑ t ∈ Ico (1 + inst.B) T, (run t).card ≤ inst.m * u := by
        simpa [T, Nat.mul_comm] using sum_le_sum fun t (_ : t ∈ Ico (1 + inst.B) T) => hrun_le_m t
      omega
    let WaveT := univ.filter fun j : Fin (3 * inst.m + inst.m * M) => 3 * inst.m ≤ j.1 ∧ (j.1 - 3 * inst.m) / inst.m = u
    have hWave_sub : WaveT ⊆ act T := fun j hj => by
      have hf := (mem_filter.mp hj).2; have h1 : rel j ≤ σ j := hrel j
      have hrj : rel j = T := by simp only [rel, show ¬ j.1 < 3 * inst.m by omega, ↓reduceIte, hf.2, T]
      have hlj : len j = 1 := by simp only [len, show ¬ j.1 < 3 * inst.m by omega, ↓reduceDIte]
      exact mem_filter.mpr ⟨mem_univ j, by omega, by omega⟩
    have hWave_card : WaveT.card = inst.m := by
      have hbd : ∀ q : Fin inst.m, 3 * inst.m + u * inst.m + q.1 < 3 * inst.m + inst.m * M := fun q => by
        have : (u + 1) * inst.m ≤ M * inst.m := Nat.mul_le_mul_right inst.m hu
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm M inst.m] at this; omega
      have heq : WaveT = (univ : Finset (Fin inst.m)).image (fun q => ⟨3 * inst.m + u * inst.m + q.1, hbd q⟩) := by
        ext j; simp only [WaveT, mem_filter, mem_univ, true_and, Finset.mem_image]; constructor
        · intro ⟨hge, hdiv⟩; refine ⟨⟨(j.1 - 3 * inst.m) % inst.m, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
          have hd := Nat.div_add_mod (j.1 - 3 * inst.m) inst.m; rw [hdiv, mul_comm] at hd; dsimp only; omega
        · rintro ⟨q, rfl⟩; refine ⟨by dsimp only; omega, ?_⟩
          rw [show 3 * inst.m + u * inst.m + q.1 - 3 * inst.m = q.1 + inst.m * u by
            rw [add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm u inst.m, add_comm],
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt q.2, zero_add]
      rw [heq, card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    have hex_extra : ∃ j ∈ act T, j ∉ WaveT := by
      by_contra hall; rw [not_exists] at hall; simp only [not_and, not_not] at hall
      let Prev := univ.filter (fun j : Fin (3 * inst.m + inst.m * M) => j.1 < 3 * inst.m + inst.m * u)
      have hprev_done : ∀ j ∈ Prev, ((range T).filter (fun t => j ∈ run t)).card = len j := fun j hj => by
        have hjlt := (mem_filter.mp hj).2; have hrel_lt : rel j < T := by
          simp only [rel, T]; split_ifs with h
          · omega
          · have : (j.1 - 3 * inst.m) / inst.m < u := Nat.div_lt_of_lt_mul (by omega); omega
        have hnotW : j ∉ WaveT := fun hW => by
          have hf := (mem_filter.mp hW).2; have := Nat.div_add_mod (j.1 - 3 * inst.m) inst.m; rw [hf.2] at this; omega
        have hleT : σ j + len j ≤ T := by
          by_contra hgt; exact hnotW (hall j (mem_filter.mpr ⟨mem_univ j, by omega, by omega⟩))
        rw [show (range T).filter (fun t => j ∈ run t) = Ico (σ j) (σ j + len j) by
          ext t; simp only [mem_filter, mem_range, run, mem_univ, true_and, mem_Ico]; omega,
          Nat.card_Ico, Nat.add_sub_cancel_left]
      have hprev_sum : ∑ j ∈ Prev, len j = inst.m * inst.B + inst.m * u := by
        rw [show Prev = univ.filter (fun j : Fin (3 * inst.m + inst.m * M) => j.1 < 3 * inst.m) ∪ univ.filter
            (fun j : Fin (3 * inst.m + inst.m * M) => 3 * inst.m ≤ j.1 ∧ j.1 < 3 * inst.m + inst.m * u) by
            ext j; simp only [Prev, mem_filter, mem_univ, true_and, mem_union]; omega, sum_union (disjoint_left.mpr
            fun j h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega)]
        have hs1 : ∑ j ∈ univ.filter (fun j : Fin (3 * inst.m + inst.m * M) => j.1 < 3 * inst.m), len j =
            inst.m * inst.B := by
          rw [← hsum_a]; symm; exact Finset.sum_bij (fun j _ => Fin.castAdd (inst.m * M) j)
            (fun j _ => mem_filter.mpr ⟨mem_univ _, j.2⟩) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩) (fun j _ => by dsimp only [len]; simp [j.2])
        have hs2 : ∑ j ∈ univ.filter (fun j : Fin (3 * inst.m + inst.m * M) =>
              3 * inst.m ≤ j.1 ∧ j.1 < 3 * inst.m + inst.m * u), len j = inst.m * u := by
          rw [sum_congr rfl (fun j hj => show len j = 1 by
            simp only [len, show ¬ j.1 < 3 * inst.m by have := (mem_filter.mp hj).2.1; omega, ↓reduceDIte]),
            sum_const, smul_eq_mul, mul_one]
          have hbd2 : ∀ k : Fin (inst.m * u), 3 * inst.m + k.1 < 3 * inst.m + inst.m * M := fun k => by
            have : inst.m * u ≤ inst.m * M := Nat.mul_le_mul_left inst.m (le_of_lt hu); omega
          rw [show univ.filter (fun j : Fin (3 * inst.m + inst.m * M) => 3 * inst.m ≤ j.1 ∧
              j.1 < 3 * inst.m + inst.m * u) = (univ : Finset (Fin (inst.m * u))).image
              (fun k => ⟨3 * inst.m + k.1, hbd2 k⟩) by
            ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_image]; constructor
            · intro ⟨h1, h2⟩; exact ⟨⟨j.1 - 3 * inst.m, by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨k, rfl⟩; dsimp only; omega,
            card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          simp
        rw [hs1, hs2]
      have hdone_ge : inst.m * inst.B + inst.m * u ≤ ∑ t ∈ range T, (run t).card := by
        have h1 : ∑ j ∈ Prev, len j = ∑ t ∈ range T, ∑ j ∈ Prev, if j ∈ run t then 1 else 0 := by
          rw [← sum_comm]; exact sum_congr rfl fun j hj => by rw [sum_boole, Nat.cast_id]; exact (hprev_done j hj).symm
        have h2 : ∑ t ∈ range T, ∑ j ∈ Prev, (if j ∈ run t then 1 else 0) ≤ ∑ t ∈ range T, (run t).card :=
          sum_le_sum fun t _ => by rw [sum_boole, Nat.cast_id]; exact card_le_card fun j hj => (mem_filter.mp hj).2
        omega
      omega
    rcases hex_extra with ⟨js, hjs_act, hjs_nW⟩; have hle := card_le_card (Finset.insert_subset hjs_act hWave_sub)
    rw [card_insert_of_notMem hjs_nW, hWave_card] at hle; exact hle
  have hcost_ge : M * (inst.m + 1) ≤ ∑ t ∈ range H, (act t).card := le_trans
    (by simp : M * (inst.m + 1) ≤ ∑ _t ∈ Ico (1 + inst.B) (1 + inst.B + M), (inst.m + 1))
    (le_trans (sum_le_sum fun t ht => by
      rw [mem_Ico] at ht; have hsub : 1 + inst.B + (t - (1 + inst.B)) = t := by omega
      simpa [hsub] using hact_ge (t - (1 + inst.B)) (by omega))
      (sum_le_sum_of_subset fun t ht => by rw [mem_Ico] at ht; rw [mem_range]; omega))
  dsimp only [len, rel, M] at hcost hflow_eq hcost_ge
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 * inst.m * inst.B + 1) inst.m] at hcost_ge; omega
/-- Backward direction (`PPTFFeasible → ThreePartYes`) for `reduce3PartToPPTF` (`m ≠ 0`). -/
private theorem lllrk84_3part_to_pptf_mpr (inst : ThreePartInst) (hwf : ThreePartWellFormed inst)
    (hm : inst.m ≠ 0) (hfeas : PPTFFeasible (reduce3PartToPPTF inst)) : ThreePartYes inst := by
  simp only [reduce3PartToPPTF, hm, ↓reduceIte] at hfeas; let M := 3 * inst.m * inst.B + 1
  obtain ⟨ha_pos, hB_pos, hsum_a, _⟩ := threePart_wf_and_pack inst hwf hm
  let I : PPTFInst := ⟨3 * inst.m + inst.m * M, inst.m,
    fun j => if h : j.1 < 3 * inst.m then tpWeight inst ⟨j.1, h⟩ else 1,
    fun j => if j.1 < 3 * inst.m then 1 else 1 + inst.B + (j.1 - 3 * inst.m) / inst.m,
    inst.m * M + 3 * inst.m * inst.B⟩
  change PPTFFeasible I at hfeas; rcases hfeas with ⟨σ, p, ⟨hrel, hnoov⟩, hcost⟩
  have hall_le_B := lllrk84_pptf_all_le_B inst hm hB_pos ha_pos hsum_a σ p hrel hnoov hcost
  let f : Fin (3 * inst.m) → Fin inst.m := fun j => p (Fin.castAdd (inst.m * M) j); have hbin_le : ∀ b : Fin inst.m,
      ∑ j ∈ univ.filter (fun j : Fin (3 * inst.m) => f j = b), tpWeight inst j ≤ inst.B := fun b => by
    let Ib := fun j : Fin (3 * inst.m) =>
      Ico (σ (Fin.castAdd (inst.m * M) j)) (σ (Fin.castAdd (inst.m * M) j) + tpWeight inst j)
    have hdj : Set.PairwiseDisjoint
        (↑(univ.filter (fun j : Fin (3 * inst.m) => f j = b)) : Set (Fin (3 * inst.m))) Ib := fun j₁ h1 j₂ h2 hne => by
      simp only [Function.onFun, Ib]; rw [disjoint_left]; intro x hx1 hx2; rw [mem_Ico] at hx1 hx2
      have hp1 : p (Fin.castAdd (inst.m * M) j₁) = p (Fin.castAdd (inst.m * M) j₂) :=
        (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
      rcases hnoov (Fin.castAdd (inst.m * M) j₁) (Fin.castAdd (inst.m * M) j₂) hp1
          (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) with h | h <;>
        (dsimp only [I] at h; simp only [Fin.val_castAdd, j₁.2, j₂.2, ↓reduceDIte, Fin.eta] at h; omega)
    have hle := card_le_card (s := (univ.filter (fun j : Fin (3 * inst.m) => f j = b)).biUnion Ib)
      (t := Ico 1 (1 + inst.B)) fun x hx => by
      rcases mem_biUnion.mp hx with ⟨j, _, hjx⟩; rw [mem_Ico] at hjx ⊢
      have hr1 := hrel (Fin.castAdd (inst.m * M) j); simp only [I, Fin.val_castAdd, j.2, ↓reduceIte] at hr1
      have he := hall_le_B j; dsimp only [M] at hr1 hjx ⊢; omega
    rw [card_biUnion hdj] at hle; simpa [Ib, Nat.card_Ico] using hle
  refine ⟨f, fun b => ?_⟩
  have htot : ∑ q : Fin inst.m, ∑ j ∈ univ.filter (fun j : Fin (3 * inst.m) => f j = q), tpWeight inst j =
      inst.m * inst.B := hsum_a ▸ Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (tpWeight inst)
  have h1 := add_sum_erase univ
    (fun q : Fin inst.m => ∑ j ∈ univ.filter (fun j : Fin (3 * inst.m) => f j = q), tpWeight inst j) (mem_univ b)
  have hrest : ∑ q ∈ univ.erase b, ∑ j ∈ univ.filter (fun j : Fin (3 * inst.m) => f j = q), tpWeight inst j ≤
      (inst.m - 1) * inst.B := le_trans (sum_le_sum fun q _ => hbin_le q) (by simp)
  have hle := hbin_le b
  have hmul : (inst.m - 1) * inst.B + inst.B = inst.m * inst.B := by
    rw [← Nat.succ_mul, show (inst.m - 1).succ = inst.m by omega]
  dsimp only [tpWeight] at h1 hle htot hrest ⊢; omega
/-- **LLLRK '84 Exact `3-PARTITION → P | r_j | ∑ (C_j - r_j)` Equivalence (`lllrk84_3part_to_pptf_iff`):**
For every well-formed `3-PARTITION` instance `inst`, `reduce3PartToPPTF inst` is well-formed and
`ThreePartYes inst ↔ PPTFFeasible (reduce3PartToPPTF inst)`. -/
theorem lllrk84_3part_to_pptf_iff (inst : ThreePartInst) (hwf : ThreePartWellFormed inst) :
    PPTFWellFormed (reduce3PartToPPTF inst) ∧ (ThreePartYes inst ↔ PPTFFeasible (reduce3PartToPPTF inst)) := by
  by_cases hm : inst.m = 0
  · simp only [reduce3PartToPPTF, hm, ↓reduceIte]
    refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩⟩, ?_⟩
    constructor
    · intro _; refine ⟨fun _ => 1, fun _ => ⟨0, Nat.zero_lt_one⟩,
        ⟨fun _ => le_rfl, fun a b _ h => absurd (Subsingleton.elim a b) h⟩, by simp⟩
    · intro _; exact ⟨fun i => absurd i.2 (by omega), fun b => absurd b.2 (by omega)⟩
  · refine ⟨?_, lllrk84_3part_to_pptf_mp inst hwf hm, lllrk84_3part_to_pptf_mpr inst hwf hm⟩
    simp only [reduce3PartToPPTF, hm, ↓reduceIte]; obtain ⟨ha_pos, hB_pos, _, _⟩ := threePart_wf_and_pack inst hwf hm
    have hm1 : 0 < inst.m := Nat.pos_of_ne_zero hm
    refine ⟨hm1, by dsimp only; exact Nat.add_pos_left (Nat.mul_pos hm1 (Nat.succ_pos _)) _, fun j => ?_⟩
    dsimp only; split_ifs with h
    · exact ⟨ha_pos ⟨j.1, h⟩, Nat.zero_lt_one⟩
    · exact ⟨Nat.zero_lt_one, by have := Nat.zero_le ((j.1 - 3 * inst.m) / inst.m); omega⟩
/-- **LLLRK '84 Strong `NP`-Completeness for `P | r_j | ∑ (C_j - r_j)`
(`lllrk84_3sat_to_pptf_strong_np_complete`):**
Discharges `facebookresearch/atlas-lean` `ParallelProcessorTotalFlowTimeWanted.lean` with exact
`3-SAT` equivalence, well-formedness, decidable `NP` verification, and polynomial task/processor count. -/
theorem lllrk84_3sat_to_pptf_strong_np_complete (φ : Formula3SAT) :
    let I := reduce3PartToPPTF (reduce3SATTo3Part φ); PPTFWellFormed I ∧ (Satisfiable3SAT φ ↔ PPTFFeasible I) ∧
    (PPTFFeasible I ↔ ∃ σ p, checkPPTFSchedule I σ p = true) ∧ I.m ≤ 72 * φ.size ^ 4 + 10 := by
  have ⟨hiff, hwf, hlen, _⟩ := gj78_3sat_to_3partition_poly_val φ
  have ⟨hwfI, hpptf⟩ := lllrk84_3part_to_pptf_iff (reduce3SATTo3Part φ) hwf
  refine ⟨hwfI, hiff.trans hpptf, pptf_mem_NP_verifier _, ?_⟩; dsimp only [threePartProblem] at hlen
  unfold reduce3PartToPPTF; split_ifs <;> dsimp only <;> omega

end PNP.MultiprocessorSRPTFlowTimeCore
