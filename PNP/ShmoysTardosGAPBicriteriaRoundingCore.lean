/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shmoys–Tardos `(1, 2)` Bicriteria GAP Rounding, Hoffman–Kruskal TU, & `GAP` `NP`-Completeness

This module formalizes the `(1, 2)` bicriteria Generalized Assignment Problem (`GAP`) rounding
theorem of Shmoys and Tardos (*Math. Program.* 62:461–474, 1993, `doi:10.1007/bf01585178`), its
total unimodularity foundation via `PNP.TotalUnimodularityCharacterizationsCore` (Hoffman–Kruskal
integrality of bipartite incidence matrices), a sharp `100×` counterexample demonstrating that
variable pruning (`p_{ij} > T_i ⟹ x_{ij} = 0`) is mandatory, and the strong `NP`-completeness
reduction discharging `GeneralizedAssignmentWanted.lean`:

1. **Pruned GAP Linear Program & Valid Relaxation (`Section 1`):**
   - Defines `GAPInst m n`, integral assignment cost `gapIntegralCost`, per-machine load
     `gapIntegralLoad`, the pruned Shmoys–Tardos LP relaxation `GAPPrunedLPSol`, and the
     unpruned LP relaxation `GAPUnprunedLPSol`.
   - Proves `gap_integral_induces_pruned_lp`: every feasible integral assignment with per-machine
     load at most `T i` induces a valid `GAPPrunedLPSol` of identical cost (`LP ≤ OPT`).
2. **Shmoys–Tardos Unit-Slot Decomposition (`Section 2`):**
   - Proves existence of a non-increasing sorting permutation on `Fin n` for arbitrary rational
     keys (`exists_nonincreasing_perm`).
   - Constructs the exact unit-interval slot decomposition `slotMass` via clamping telescopes
     (`slotMass_sum_slots_eq`, `slotMass_sum_jobs_le_one`, `slotMass_sum_jobs_eq_one_of_next_pos`),
     preserving exact assignment cost and establishing cross-slot processing-time monotonicity
     (`slotMass_prev_ge_next`).
3. **Bipartite Cycle/Path Rounding & Hoffman–Kruskal TU Bridge (`Section 3`):**
   - Bridges directly to live `PNP.TotalUnimodularityCharacterizationsCore`: proves that the
     Shmoys–Tardos job-to-slot bipartite incidence matrix `st93BipartiteMatrix` is totally
     unimodular (`st93_bipartite_isTotallyUnimodular`) via `bipartiteIncidence_isTotallyUnimodular`,
     and that every basic solution of its polyhedron is integral (`st93_slot_lp_basic_solution_integral`)
     and `{0, 1}`-valued (`st93_slot_lp_basic_solution_zero_one`) via
     `hoffman_kruskal_integral_vertices`.
   - Proves constructively by alternating cycle/path elimination (`bipartite_fractional_to_integral_matching`)
     that every fractional bipartite matching rounds inside its support to an integral matching of
     cost at most the fractional cost, yielding the full **Shmoys–Tardos `(1, 2)` Bicriteria
     Rounding Theorem (`shmoys_tardos_bicriteria_rounding`)**: cost `≤ LP` and every machine load
     `≤ T i + p_max(i) ≤ 2 * T i`.
4. **Mandatory Pruning Separation: `100×` Unpruned Blowup (`Section 4`):**
   - Constructs `unprunedBlowupGAPInst K` (`unpruned_gap_parametric_K_blowup`) and its concrete
     `K = 100` specialization (`unpruned_gap_100x_blowup_witness`), where the unpruned LP is
     feasible at capacity `1` with cost `0`, the pruned LP immediately certifies infeasibility,
     and every integral assignment suffers load `100` (`100×` blowup), paired with the cost-vs-load
     tradeoff family (`unpruned_gap_cost_load_tradeoff`).
5. **Strong `NP`-Completeness Discharging `GeneralizedAssignmentWanted.lean` (`Section 5`):**
   - Formalizes `DiscreteGAPInst`, `DiscreteGAPWellFormed`, and `DiscreteGAPFeasible` matching
     `facebookresearch/atlas-lean`'s `GeneralizedAssignmentDefs.lean` (`2ad3174227de761d00a1151ad6bd8703c5eaef53`),
     together with a sound-and-complete polynomial-time `NP` verifier (`checkDiscreteGAPAssign_eq_true_iff`).
   - Composes Garey–Johnson '78 (`PNP.GJ78ThreePartitionReductionCore.gj78_3sat_to_3partition_poly_val`)
     with `reduce3PartToDiscreteGAP` to prove `gj79_generalized_assignment_np_complete_reduction`:
     exact `3-SAT ↔ GAP` equivalence with polynomial dimensions and polynomial numerical weights.

## Prior-Art Credit & Deductions

- Deducts and credits `PNP.GraphBalancingAndSchedulingHardnessAtlas` in this repository (which
  formalizes Lenstra–Shmoys–Tardos '90 Theorem 5 makespan-`2` `NP`-completeness and
  Ebenlendr–Krčál–Sgall '14 `7/4` graph balancing).
- Deducts and credits `https://github.com/google-deepmind/formal-papers`
  (`91adefe6461210c45db016e24d90cbff62062886`: `UnrelatedMachineRounding/Rounding.lean`,
  `WeightedCompletion.lean`, `MinCostAssignment.lean`, `MinimaxAssignment.lean`,
  `MakespanComplexity.lean`).
- Deducts and credits `https://github.com/facebookresearch/atlas-lean`
  (`2ad3174227de761d00a1151ad6bd8703c5eaef53`: `UnrelatedMachinesRounding.lean`,
  `SmithRule.lean`, `FlowShopScheduling.lean`), while discharging the combinatorial
  `NP`-completeness core specified in
  `WantedExt/Complexity/NPComplete/GeneralizedAssignmentWanted.lean`.

## Peer-Reviewed References

- David B. Shmoys and Éva Tardos (1993), *An approximation algorithm for the generalized
  assignment problem*, *Mathematical Programming* 62(1–3):461–474 (`doi:10.1007/bf01585178`).
- Alan J. Hoffman and Joseph B. Kruskal (1956), *Integral boundary points of convex polyhedra*,
  reprinted in *50 Years of Integer Programming 1958–2008*, Springer, 2010
  (`doi:10.1007/978-3-540-68279-0_3`).
- Michael R. Garey and David S. Johnson (1978), *Strong NP-completeness results: Motivation,
  examples, and implications*, *J. ACM* 25(3):499–508 (`doi:10.1145/322077.322090`).
-/

set_option autoImplicit false

namespace PNP.ShmoysTardosGAPBicriteriaRoundingCore

open scoped BigOperators
open Finset
open PNP.TotalUnimodularityCharacterizationsCore
open PNP.GJ78StrongNP

/-! ## Section 1: Generalized Assignment Problem & Pruned vs. Unpruned LP Relaxations -/

/-- A Generalized Assignment Problem (`GAP`) instance on `m` machines and `n` jobs with
nonnegative rational assignment costs `cost i j` and processing times `proc i j`. -/
structure GAPInst (m n : ℕ) where
  -- Cost `c_{ij}` of assigning job `j` to machine `i`.
  cost : Fin m → Fin n → ℚ
  -- Processing time (resource consumption) `p_{ij}` of job `j` on machine `i`.
  proc : Fin m → Fin n → ℚ
  -- Nonnegativity of assignment costs.
  cost_nonneg : ∀ i j, 0 ≤ cost i j
  -- Nonnegativity of processing times.
  proc_nonneg : ∀ i j, 0 ≤ proc i j

/-- Total linear assignment cost `∑_i ∑_j c_{ij} x_{ij}` of a fractional assignment `x`. -/
def gapLPCost {m n : ℕ} (inst : GAPInst m n) (x : Fin m → Fin n → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin n, inst.cost i j * x i j

/-- Total assignment cost `∑_j c_{a(j), j}` of an integral assignment `a : Fin n → Fin m`. -/
def gapIntegralCost {m n : ℕ} (inst : GAPInst m n) (a : Fin n → Fin m) : ℚ :=
  ∑ j : Fin n, inst.cost (a j) j

/-- Total processing load `∑_{j : a(j) = i} p_{ij}` placed on machine `i` by assignment `a`. -/
def gapIntegralLoad {m n : ℕ} (inst : GAPInst m n) (a : Fin n → Fin m) (i : Fin m) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j = i), inst.proc i j

/-- An **unpruned** fractional LP solution for `GAP` under capacity vector `T : Fin m → ℚ`,
omitting the Shmoys–Tardos variable-pruning constraint `p_{ij} > T_i ⟹ x_{ij} = 0`. -/
structure GAPUnprunedLPSol {m n : ℕ} (inst : GAPInst m n) (T : Fin m → ℚ) where
  -- Fractional assignment variable `x_{ij} ≥ 0`.
  x : Fin m → Fin n → ℚ
  -- Nonnegativity `x_{ij} ≥ 0`.
  nonneg : ∀ i j, 0 ≤ x i j
  -- Every job `j` is completely assigned: `∑_i x_{ij} = 1`.
  assign : ∀ j, ∑ i : Fin m, x i j = 1
  -- Machine capacity bound: `∑_j p_{ij} x_{ij} ≤ T_i`.
  load_le : ∀ i, ∑ j : Fin n, inst.proc i j * x i j ≤ T i

/-- A **pruned** Shmoys–Tardos LP solution (`LP(T)`) for `GAP`, enforcing both capacity bounds
`∑_j p_{ij} x_{ij} ≤ T_i` and variable pruning `p_{ij} > T_i ⟹ x_{ij} = 0`. -/
structure GAPPrunedLPSol {m n : ℕ} (inst : GAPInst m n) (T : Fin m → ℚ)
    extends GAPUnprunedLPSol inst T where
  -- Shmoys–Tardos variable pruning: jobs exceeding machine `i`'s capacity `T_i` receive `0` mass.
  pruned : ∀ i j, T i < inst.proc i j → x i j = 0

/-- Every entry `x_{ij}` of any unpruned (or pruned) GAP LP solution satisfies `x_{ij} ≤ 1`. -/
theorem gapLP_le_one {m n : ℕ} {inst : GAPInst m n} {T : Fin m → ℚ}
    (lp : GAPUnprunedLPSol inst T) (i : Fin m) (j : Fin n) : lp.x i j ≤ 1 := by
  have hle : lp.x i j ≤ ∑ i' : Fin m, lp.x i' j :=
    Finset.single_le_sum (fun i' _ => lp.nonneg i' j) (Finset.mem_univ i)
  linarith [lp.assign j]

/-- Indicator fractional matrix induced by an integral assignment `a : Fin n → Fin m`. -/
def gapIndicator {m n : ℕ} (a : Fin n → Fin m) : Fin m → Fin n → ℚ :=
  fun i j => if a j = i then 1 else 0

/-- **LP Validity (`gap_integral_induces_pruned_lp`):**
Every feasible integral assignment `a` obeying `∀ i, gapIntegralLoad inst a i ≤ T i` induces a
valid pruned Shmoys–Tardos LP solution of exact equal cost (`LP(T) ≤ OPT`). -/
def gap_integral_induces_pruned_lp {m n : ℕ} (inst : GAPInst m n) (T : Fin m → ℚ)
    (a : Fin n → Fin m) (hcap : ∀ i, gapIntegralLoad inst a i ≤ T i) :
    { lp : GAPPrunedLPSol inst T // gapLPCost inst lp.x = gapIntegralCost inst a } := by
  refine ⟨⟨⟨gapIndicator a, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    unfold gapIndicator
    split_ifs <;> norm_num
  · intro j
    simp [gapIndicator]
  · intro i
    have hsum : ∑ j : Fin n, inst.proc i j * gapIndicator a i j = gapIntegralLoad inst a i := by
      unfold gapIntegralLoad gapIndicator
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum]
    exact hcap i
  · intro i j hgt
    dsimp only
    unfold gapIndicator
    split_ifs with h
    · exfalso
      have hmem : j ∈ Finset.univ.filter (fun j' : Fin n => a j' = i) := by simp [h]
      have hle : inst.proc i j ≤ gapIntegralLoad inst a i :=
        Finset.single_le_sum (fun j' _ => inst.proc_nonneg i j') hmem
      linarith [hcap i]
    · rfl
  · unfold gapLPCost gapIntegralCost gapIndicator
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp

/-! ## Section 2: Non-Increasing Permutation & Unit-Interval Slot Decomposition (`ST '93`) -/

/-- Auxiliary insertion step building a permutation sorting `f : Fin (k + 1) → ℚ` non-increasingly
from a sorted permutation on the remaining `k` indices. -/
private theorem exists_nonincreasing_perm_aux :
    ∀ (n : ℕ) (f : Fin n → ℚ),
      ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin n, a ≤ b → f (π b) ≤ f (π a)
  | 0, _ => ⟨Equiv.refl _, fun a => a.elim0⟩
  | n + 1, f => by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let eSwap : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 m
    let g : Fin n → ℚ := fun k => f (eSwap k.succ)
    obtain ⟨π', hπ'⟩ := exists_nonincreasing_perm_aux n g
    let eLift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun k => (π' k).succ)
        invFun := Fin.cases 0 (fun k => (π'.symm k).succ)
        left_inv := by
          intro x
          refine Fin.cases ?_ (fun k => ?_) x
          · simp
          · simp
        right_inv := by
          intro x
          refine Fin.cases ?_ (fun k => ?_) x
          · simp
          · simp }
    refine ⟨eLift.trans eSwap, fun a b => ?_⟩
    refine Fin.cases (fun _ => ?_) (fun a' => ?_) a
    · simp only [Equiv.trans_apply, eLift, Equiv.coe_fn_mk, Fin.cases_zero, eSwap,
        Equiv.swap_apply_left]
      exact hm (eSwap (eLift b)) (Finset.mem_univ _)
    · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
      · exfalso
        exact absurd hab (not_le.mpr (Fin.succ_pos a'))
      · have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        simpa [eLift, g] using hπ' a' b' hab'

/-- Every function `f : Fin n → ℚ` admits a permutation `π : Equiv.Perm (Fin n)` sorting its
values in non-increasing order (`a ≤ b ⟹ f (π b) ≤ f (π a)`). -/
theorem exists_nonincreasing_perm {n : ℕ} (f : Fin n → ℚ) :
    ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin n, a ≤ b → f (π b) ≤ f (π a) :=
  exists_nonincreasing_perm_aux n f

/-- Cumulative fractional job mass `prefMass w π r = ∑_{k < r} w (π k)` of the first `r` jobs
in sorted order `π`. -/
def prefMass {n : ℕ} (w : Fin n → ℚ) (π : Equiv.Perm (Fin n)) (r : ℕ) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r), w (π k)

/-- `prefMass w π 0 = 0`. -/
theorem prefMass_zero {n : ℕ} (w : Fin n → ℚ) (π : Equiv.Perm (Fin n)) :
    prefMass w π 0 = 0 := by
  simp [prefMass]

/-- Step identity `prefMass w π (k.1 + 1) = prefMass w π k.1 + w (π k)`. -/
theorem prefMass_succ {n : ℕ} (w : Fin n → ℚ) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    prefMass w π (k.1 + 1) = prefMass w π k.1 + w (π k) := by
  unfold prefMass
  have hfilt : Finset.univ.filter (fun j : Fin n => j.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun j : Fin n => j.1 < k.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : k ∉ Finset.univ.filter (fun j : Fin n => j.1 < k.1) := by simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

/-- Monotonicity of `prefMass` when all weights are nonnegative. -/
theorem prefMass_mono {n : ℕ} {w : Fin n → ℚ} (hw : ∀ j, 0 ≤ w j)
    (π : Equiv.Perm (Fin n)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    prefMass w π r₁ ≤ prefMass w π r₂ := by
  unfold prefMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw (π k))
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  omega

/-- Total mass identity `prefMass w π n = ∑ j, w j`. -/
theorem prefMass_full {n : ℕ} (w : Fin n → ℚ) (π : Equiv.Perm (Fin n)) :
    prefMass w π n = ∑ j : Fin n, w j := by
  unfold prefMass
  have hfilt : Finset.univ.filter (fun k : Fin n => k.1 < n) = Finset.univ := by
    ext k
    simp
  rw [hfilt]
  exact Equiv.sum_comp π w

/-- Total mass bound `prefMass w π r ≤ n` when `∀ j, w j ≤ 1`. -/
theorem prefMass_le_card {n : ℕ} {w : Fin n → ℚ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (π : Equiv.Perm (Fin n)) (r : ℕ) : prefMass w π r ≤ (n : ℚ) := by
  have h1 : prefMass w π r ≤ prefMass w π n := by
    unfold prefMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw0 (π k))
    intro k _
    simp
  rw [prefMass_full] at h1
  have h2 : ∑ j : Fin n, w j ≤ ∑ _j : Fin n, (1 : ℚ) := Finset.sum_le_sum fun j _ => hw1 j
  simpa using le_trans h1 h2

/-- Shmoys–Tardos unit-slot overlap `slotMass w π s k`: the length of `[s, s + 1] ∩ [pref k, pref (k+1)]`. -/
def slotMass {n : ℕ} (w : Fin n → ℚ) (π : Equiv.Perm (Fin n)) (s k : Fin n) : ℚ :=
  max 0 (min ((s.1 : ℚ) + 1) (prefMass w π (k.1 + 1)) - max (s.1 : ℚ) (prefMass w π k.1))

/-- Nonnegativity of `slotMass`. -/
theorem slotMass_nonneg {n : ℕ} (w : Fin n → ℚ) (π : Equiv.Perm (Fin n)) (s k : Fin n) :
    0 ≤ slotMass w π s k :=
  le_max_left _ _

/-- Clamping helper: `clampI a b t = min b (max a t)`. -/
def clampI (a b t : ℚ) : ℚ :=
  min b (max a t)

/-- Exact interval-overlap telescoping identity in the slot endpoint variable `s`:
for `a ≤ b`, `max 0 (min (s + 1) b - max s a) = clampI a b (s + 1) - clampI a b s`. -/
theorem slot_overlap_eq_clamp_sub {a b s : ℚ} (hab : a ≤ b) :
    max 0 (min (s + 1) b - max s a) = clampI a b (s + 1) - clampI a b s := by
  simp only [clampI, min_def, max_def]
  split_ifs <;> linarith

/-- Exact interval-overlap telescoping identity in the prefix endpoint variable `a ≤ b`:
`max 0 (min (s + 1) b - max s a) = clampI s (s + 1) b - clampI s (s + 1) a`. -/
theorem job_overlap_eq_clamp_sub {a b s : ℚ} (hab : a ≤ b) :
    max 0 (min (s + 1) b - max s a) = clampI s (s + 1) b - clampI s (s + 1) a := by
  simp only [clampI, min_def, max_def]
  split_ifs <;> linarith

/-- Standard finite telescoping sum `∑_{i : Fin n} (f (i.1 + 1) - f i.1) = f n - f 0`. -/
theorem fin_sum_sub_telescope :
    ∀ (n : ℕ) (f : ℕ → ℚ), ∑ i : Fin n, (f (i.1 + 1) - f i.1) = f n - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [fin_sum_sub_telescope n f]
    ring

/-- **Mass Preservation Across Slots (`slotMass_sum_slots_eq`):**
For every sorted job index `k`, summing `slotMass w π s k` over all slots `s : Fin n` recovers
the exact job mass `w (π k)`. -/
theorem slotMass_sum_slots_eq {n : ℕ} {w : Fin n → ℚ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    ∑ s : Fin n, slotMass w π s k = w (π k) := by
  have hab : prefMass w π k.1 ≤ prefMass w π (k.1 + 1) := by
    rw [prefMass_succ]
    linarith [hw0 (π k)]
  have hstep : ∀ s : Fin n,
      slotMass w π s k =
        clampI (prefMass w π k.1) (prefMass w π (k.1 + 1)) ((s.1 : ℚ) + 1) -
          clampI (prefMass w π k.1) (prefMass w π (k.1 + 1)) (s.1 : ℚ) := fun s =>
    slot_overlap_eq_clamp_sub hab
  simp_rw [hstep]
  have htel := fin_sum_sub_telescope n
    (fun r : ℕ => clampI (prefMass w π k.1) (prefMass w π (k.1 + 1)) (r : ℚ))
  have hcast : ∀ s : Fin n,
      clampI (prefMass w π k.1) (prefMass w π (k.1 + 1)) ((s.1 : ℚ) + 1) =
        clampI (prefMass w π k.1) (prefMass w π (k.1 + 1)) (((s.1 + 1 : ℕ) : ℚ)) := by
    intro s; push_cast; rfl
  simp_rw [hcast]
  rw [htel]
  have ha0 : 0 ≤ prefMass w π k.1 := by
    rw [← prefMass_zero w π]
    exact prefMass_mono hw0 π (Nat.zero_le _)
  have hbn : prefMass w π (k.1 + 1) ≤ (n : ℚ) := prefMass_le_card hw0 hw1 π (k.1 + 1)
  have hsucc := prefMass_succ w π k
  simp only [clampI, Nat.cast_zero, min_def, max_def]
  split_ifs <;> linarith

/-- **Slot Capacity Bound (`slotMass_sum_jobs_le_one`):**
Every slot `s` receives total fractional job mass at most `1`. -/
theorem slotMass_sum_jobs_le_one {n : ℕ} {w : Fin n → ℚ} (hw0 : ∀ j, 0 ≤ w j)
    (π : Equiv.Perm (Fin n)) (s : Fin n) :
    ∑ k : Fin n, slotMass w π s k ≤ 1 := by
  have hstep : ∀ k : Fin n,
      slotMass w π s k =
        clampI (s.1 : ℚ) ((s.1 : ℚ) + 1) (prefMass w π (k.1 + 1)) -
          clampI (s.1 : ℚ) ((s.1 : ℚ) + 1) (prefMass w π k.1) := by
    intro k
    have hab : prefMass w π k.1 ≤ prefMass w π (k.1 + 1) := by
      rw [prefMass_succ]; linarith [hw0 (π k)]
    exact job_overlap_eq_clamp_sub hab
  simp_rw [hstep]
  rw [fin_sum_sub_telescope n (fun r => clampI (s.1 : ℚ) ((s.1 : ℚ) + 1) (prefMass w π r))]
  rw [prefMass_zero]
  unfold clampI
  have hs0 : (0 : ℚ) ≤ (s.1 : ℚ) := Nat.cast_nonneg s.1
  have hss1 : (s.1 : ℚ) ≤ (s.1 : ℚ) + 1 := by linarith
  rw [max_eq_left hs0, min_eq_right hss1]
  have htop : min ((s.1 : ℚ) + 1) (max (s.1 : ℚ) (prefMass w π n)) ≤ (s.1 : ℚ) + 1 :=
    min_le_left _ _
  linarith

/-- **Full Earlier Slot Lemma (`slotMass_sum_jobs_eq_one_of_next_pos`):**
Whenever slot `s + 1` receives positive mass from some job `k`, slot `s` is completely full:
`∑ k', slotMass w π s k' = 1`. -/
theorem slotMass_sum_jobs_eq_one_of_next_pos {n : ℕ} {w : Fin n → ℚ} (hw0 : ∀ j, 0 ≤ w j)
    (π : Equiv.Perm (Fin n)) {s s1 k : Fin n} (hs : s1.1 = s.1 + 1)
    (hpos : 0 < slotMass w π s1 k) :
    ∑ k' : Fin n, slotMass w π s k' = 1 := by
  have hlt : (s.1 : ℚ) + 1 < prefMass w π (k.1 + 1) := by
    unfold slotMass at hpos
    rw [lt_max_iff] at hpos
    rcases hpos with h0 | hdiff
    · linarith
    · have h1 : max (s1.1 : ℚ) (prefMass w π k.1) < min ((s1.1 : ℚ) + 1) (prefMass w π (k.1 + 1)) :=
        sub_pos.mp hdiff
      have h2 : (s1.1 : ℚ) ≤ max (s1.1 : ℚ) (prefMass w π k.1) := le_max_left _ _
      have h3 : min ((s1.1 : ℚ) + 1) (prefMass w π (k.1 + 1)) ≤ prefMass w π (k.1 + 1) :=
        min_le_right _ _
      have hcast : (s1.1 : ℚ) = (s.1 : ℚ) + 1 := by exact_mod_cast hs
      linarith
  have hfull : (s.1 : ℚ) + 1 ≤ prefMass w π n :=
    le_trans (le_of_lt hlt) (prefMass_mono hw0 π (Nat.succ_le_of_lt k.isLt))
  have hstep : ∀ k' : Fin n,
      slotMass w π s k' =
        clampI (s.1 : ℚ) ((s.1 : ℚ) + 1) (prefMass w π (k'.1 + 1)) -
          clampI (s.1 : ℚ) ((s.1 : ℚ) + 1) (prefMass w π k'.1) := by
    intro k'
    have hab : prefMass w π k'.1 ≤ prefMass w π (k'.1 + 1) := by
      rw [prefMass_succ]; linarith [hw0 (π k')]
    exact job_overlap_eq_clamp_sub hab
  simp_rw [hstep]
  rw [fin_sum_sub_telescope n (fun r => clampI (s.1 : ℚ) ((s.1 : ℚ) + 1) (prefMass w π r))]
  rw [prefMass_zero]
  unfold clampI
  have hs0 : (0 : ℚ) ≤ (s.1 : ℚ) := Nat.cast_nonneg s.1
  have hss1 : (s.1 : ℚ) ≤ (s.1 : ℚ) + 1 := by linarith
  have hsfull : (s.1 : ℚ) ≤ prefMass w π n := by linarith
  rw [max_eq_left hs0, min_eq_right hss1, max_eq_right hsfull, min_eq_left hfull]
  ring

/-- **Shmoys–Tardos Cross-Slot Monotonicity (`slotMass_prev_ge_next`):**
If job `π k` has positive mass in slot `s + 1` and job `π k'` has positive mass in slot `s`,
then `k' ≤ k`, hence `p (π k) ≤ p (π k')` for any non-increasingly sorted processing-time vector `p`. -/
theorem slotMass_prev_ge_next {n : ℕ} {w p : Fin n → ℚ} (hw0 : ∀ j, 0 ≤ w j)
    {π : Equiv.Perm (Fin n)} (hsort : ∀ a b : Fin n, a ≤ b → p (π b) ≤ p (π a))
    {s s1 k k' : Fin n} (hs : s1.1 = s.1 + 1)
    (hk : 0 < slotMass w π s1 k) (hk' : 0 < slotMass w π s k') :
    p (π k) ≤ p (π k') := by
  have h1 : (s.1 : ℚ) + 1 < prefMass w π (k.1 + 1) := by
    unfold slotMass at hk
    rw [lt_max_iff] at hk
    rcases hk with h0 | hdiff
    · linarith
    · have ha : (s1.1 : ℚ) ≤ max (s1.1 : ℚ) (prefMass w π k.1) := le_max_left _ _
      have hb : min ((s1.1 : ℚ) + 1) (prefMass w π (k.1 + 1)) ≤ prefMass w π (k.1 + 1) :=
        min_le_right _ _
      have hc : (s1.1 : ℚ) = (s.1 : ℚ) + 1 := by exact_mod_cast hs
      linarith
  have h2 : prefMass w π k'.1 < (s.1 : ℚ) + 1 := by
    unfold slotMass at hk'
    rw [lt_max_iff] at hk'
    rcases hk' with h0 | hdiff
    · linarith
    · have ha : prefMass w π k'.1 ≤ max (s.1 : ℚ) (prefMass w π k'.1) := le_max_right _ _
      have hb : min ((s.1 : ℚ) + 1) (prefMass w π (k'.1 + 1)) ≤ (s.1 : ℚ) + 1 := min_le_left _ _
      linarith
  have hlt : prefMass w π k'.1 < prefMass w π (k.1 + 1) := lt_trans h2 h1
  have hk_le : k' ≤ k := by
    by_contra hnot
    have hgt : k.1 + 1 ≤ k'.1 := by
      have : k < k' := not_le.mp hnot
      exact Nat.succ_le_of_lt this
    have hmono := prefMass_mono hw0 π hgt
    linarith
  exact hsort k' k hk_le

/-! ## Section 3: Hoffman–Kruskal TU Bridge & Alternating Cycle/Path Bipartite Rounding -/

/-- The unsigned bipartite incidence matrix of the Shmoys–Tardos job-to-slot assignment graph,
with left side `Fin n` (jobs), right side `Fin m × Fin n` (machine-slot pairs), and edge set
`Fin n × (Fin m × Fin n)`, built directly via
`PNP.TotalUnimodularityCharacterizationsCore.bipartiteIncidence`. -/
def st93BipartiteMatrix (m n : ℕ) :
    Matrix (Fin n ⊕ (Fin m × Fin n)) (Fin n × (Fin m × Fin n)) ℤ :=
  bipartiteIncidence (fun e : Fin n × (Fin m × Fin n) => e)

/-- **Total Unimodularity of the Shmoys–Tardos Bipartite Slot Matrix
(`st93_bipartite_isTotallyUnimodular`):**
Directly applies Kőnig–Egerváry from `PNP.TotalUnimodularityCharacterizationsCore`. -/
theorem st93_bipartite_isTotallyUnimodular (m n : ℕ) :
    (st93BipartiteMatrix m n).IsTotallyUnimodular :=
  bipartiteIncidence_isTotallyUnimodular _

/-- **Hoffman–Kruskal Vertex Integrality for the Shmoys–Tardos Slot Polytope
(`st93_slot_lp_basic_solution_integral`):**
Directly applies `PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices`
to prove that every basic solution of `{y ≥ 0 | A_{ST93} y ≤ b}` with integral `b` is integral. -/
theorem st93_slot_lp_basic_solution_integral (m n : ℕ)
    (b : Fin n ⊕ (Fin m × Fin n) → ℤ)
    {y : Fin n × (Fin m × Fin n) → ℚ}
    (hy : IsBasicSolution (hkSystem (st93BipartiteMatrix m n)) (Sum.elim b 0) y) :
    ∀ e, ∃ z : ℤ, y e = z :=
  hoffman_kruskal_integral_vertices (st93_bipartite_isTotallyUnimodular m n) b hy

/-- **`{0, 1}`-Integrality of Basic Solutions (`st93_slot_lp_basic_solution_zero_one`):**
When every job and slot right-hand side is `1` (`b ≡ 1`), every basic solution of the
Shmoys–Tardos slot polytope is strictly `{0, 1}`-valued. -/
theorem st93_slot_lp_basic_solution_zero_one (m n : ℕ)
    {y : Fin n × (Fin m × Fin n) → ℚ}
    (hy : IsBasicSolution (hkSystem (st93BipartiteMatrix m n)) (Sum.elim (fun _ => 1) 0) y) :
    ∀ e, y e = 0 ∨ y e = 1 := by
  intro e
  obtain ⟨z, hz⟩ := st93_slot_lp_basic_solution_integral m n (fun _ => 1) hy e
  have hfeas := hy.1
  have hnn_all : ∀ e' : Fin n × (Fin m × Fin n), 0 ≤ y e' := by
    intro e'
    have h0 := hfeas (Sum.inr e')
    have heq : ∑ e'' : Fin n × (Fin m × Fin n),
        (hkSystem (st93BipartiteMatrix m n) (Sum.inr e') e'' : ℚ) * y e'' = - y e' := by
      unfold hkSystem
      rw [Finset.sum_eq_single e']
      · simp [Matrix.fromRows_apply_inr]
      · intro e'' _ hne
        simp [Matrix.fromRows_apply_inr, hne.symm]
      · simp
    rw [heq] at h0
    simp only [Sum.elim_inr, Pi.zero_apply, Int.cast_zero] at h0
    linarith
  have hnn : 0 ≤ y e := hnn_all e
  have hle_raw := hfeas (Sum.inl (Sum.inl e.1))
  have hrow_nn : ∀ e' : Fin n × (Fin m × Fin n),
      0 ≤ (hkSystem (st93BipartiteMatrix m n) (Sum.inl (Sum.inl e.1)) e' : ℚ) * y e' := by
    intro e'
    have hy' : 0 ≤ y e' := hnn_all e'
    unfold hkSystem st93BipartiteMatrix bipartiteIncidence
    simp only [Matrix.fromRows_apply_inl, Matrix.of_apply]
    split_ifs
    · simp only [Int.cast_one, one_mul]; exact hy'
    · simp only [Int.cast_zero, zero_mul]; exact le_rfl
  have hsingle : (hkSystem (st93BipartiteMatrix m n) (Sum.inl (Sum.inl e.1)) e : ℚ) * y e ≤
      ∑ e' : Fin n × (Fin m × Fin n),
        (hkSystem (st93BipartiteMatrix m n) (Sum.inl (Sum.inl e.1)) e' : ℚ) * y e' :=
    Finset.single_le_sum (fun e' _ => hrow_nn e') (Finset.mem_univ e)
  have hent : (hkSystem (st93BipartiteMatrix m n) (Sum.inl (Sum.inl e.1)) e : ℚ) = 1 := by
    unfold hkSystem st93BipartiteMatrix bipartiteIncidence
    simp
  rw [hent, one_mul] at hsingle
  simp only [Sum.elim_inl, Int.cast_one] at hle_raw
  have hle1 : y e ≤ 1 := le_trans hsingle hle_raw
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hnn)
  have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast (hz ▸ hle1)
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hz
  · right; simpa using hz

/-- A fractional bipartite matching from jobs `J` to slots `V`: `y ≥ 0`, every job sums to `1`,
and every slot sums to at most `1`. -/
structure FracBipMatching (n N : ℕ) where
  -- Fractional matching weight `y j v`.
  y : Fin n → Fin N → ℚ
  -- Nonnegativity `0 ≤ y j v`.
  nonneg : ∀ j v, 0 ≤ y j v
  -- Exact job assignment `∑_v y j v = 1`.
  job_sum : ∀ j, ∑ v : Fin N, y j v = 1
  -- Slot capacity `∑_j y j v ≤ 1`.
  slot_sum : ∀ v, ∑ j : Fin n, y j v ≤ 1

/-- Every entry of a `FracBipMatching` satisfies `y j v ≤ 1`. -/
theorem FracBipMatching.le_one {n N : ℕ} (M : FracBipMatching n N) (j : Fin n) (v : Fin N) :
    M.y j v ≤ 1 := by
  have h := Finset.single_le_sum (fun v' _ => M.nonneg j v') (Finset.mem_univ v)
  linarith [M.job_sum j]

/-- Predicate indicating that `(j, v)` is a strictly fractional edge (`0 < y j v < 1`). -/
def isFracEdge {n N : ℕ} (M : FracBipMatching n N) (j : Fin n) (v : Fin N) : Prop :=
  0 < M.y j v ∧ M.y j v < 1

/-- Decidability of `isFracEdge`. -/
instance instDecidableIsFracEdge {n N : ℕ} (M : FracBipMatching n N) (j : Fin n) (v : Fin N) :
    Decidable (isFracEdge M j v) := by
  unfold isFracEdge
  infer_instance

/-- Number of strictly fractional edges `(j, v)` in a `FracBipMatching`. -/
def fracEdgeCount {n N : ℕ} (M : FracBipMatching n N) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin N => isFracEdge M p.1 p.2).card

/-- Every job incident to a strictly fractional edge `(j, v)` has a distinct second strictly
fractional neighbor `v' ≠ v` (because `∑_v y j v = 1`). -/
theorem exists_other_frac_slot {n N : ℕ} (M : FracBipMatching n N) {j : Fin n} {v : Fin N}
    (hv : isFracEdge M j v) : ∃ v' : Fin N, v' ≠ v ∧ isFracEdge M j v' := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ v' : Fin N, v' ≠ v → M.y j v' = 0 := by
    intro v' hne
    have hnf := hnone v' hne
    have h0 := M.nonneg j v'
    have h1 := M.le_one j v'
    by_contra hpos
    have hlt0 : 0 < M.y j v' := lt_of_le_of_ne h0 (Ne.symm hpos)
    have hge1 : 1 ≤ M.y j v' := by
      unfold isFracEdge at hnf
      by_contra hlt1
      exact hnf ⟨hlt0, not_le.mp hlt1⟩
    have hpair : M.y j v + M.y j v' ≤ ∑ u : Fin N, M.y j u := by
      have hsub : ({v, v'} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => M.nonneg j u)
      rwa [Finset.sum_pair hne.symm] at hs
    linarith [M.job_sum j, hv.1]
  have hsum : ∑ u : Fin N, M.y j u = M.y j v :=
    Finset.sum_eq_single v (fun u _ hne => hzero u hne) (by simp)
  linarith [M.job_sum j, hv.2]

/-- If a slot `v` has a strictly fractional neighbor `j`, then no other job `j' ≠ j` can have
`y j' v = 1`, and if `v` has no other strictly fractional neighbor `j' ≠ j`, then `y j' v = 0`
for every `j' ≠ j`. -/
theorem slot_unique_frac_others_zero {n N : ℕ} (M : FracBipMatching n N) {j : Fin n} {v : Fin N}
    (hj : isFracEdge M j v) (huniq : ∀ j' : Fin n, j' ≠ j → ¬ isFracEdge M j' v) :
    ∀ j' : Fin n, j' ≠ j → M.y j' v = 0 := by
  intro j' hne
  have h0 := M.nonneg j' v
  have hnf := huniq j' hne
  by_contra hpos
  have hlt0 : 0 < M.y j' v := lt_of_le_of_ne h0 (Ne.symm hpos)
  have hge1 : 1 ≤ M.y j' v := by
    unfold isFracEdge at hnf
    by_contra hlt1
    exact hnf ⟨hlt0, not_le.mp hlt1⟩
  have hpair : M.y j v + M.y j' v ≤ ∑ u : Fin n, M.y u v := by
    have hsub : ({j, j'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => M.nonneg u v)
    rwa [Finset.sum_pair hne.symm] at hs
  linarith [M.slot_sum v, hj.1]

/-- A valid `{-1, 0, +1}` alternating perturbation `δ` of a fractional bipartite matching `M`:
nonzero on at least one fractional edge, supported strictly on fractional edges, balanced (`sum 0`)
at every job, and at every slot either balanced (`sum 0`) or acting on a degree-`1` fractional slot. -/
structure ValidPerturbation {n N : ℕ} (M : FracBipMatching n N) where
  -- Signed perturbation entry `δ j v ∈ {-1, 0, 1}`.
  δ : Fin n → Fin N → ℚ
  -- Every entry is `-1`, `0`, or `1`.
  entry_sign : ∀ j v, δ j v = -1 ∨ δ j v = 0 ∨ δ j v = 1
  -- Support lies strictly inside the fractional edges of `M`.
  support_frac : ∀ j v, δ j v ≠ 0 → isFracEdge M j v
  -- At least one entry is nonzero.
  nonempty : ∃ j v, δ j v ≠ 0
  -- Job sums are preserved: `∑_v δ j v = 0`.
  job_bal : ∀ j, ∑ v : Fin N, δ j v = 0
  -- Every slot either has `∑_j δ j v = 0` or is a degree-`1` fractional slot with unique nonzero `j`.
  slot_bal : ∀ v, (∑ j : Fin n, δ j v = 0) ∨
    (∃ j₀ : Fin n, (∀ j' : Fin n, j' ≠ j₀ → M.y j' v = 0 ∧ δ j' v = 0))

/-- Negating a `ValidPerturbation` produces another `ValidPerturbation`. -/
def ValidPerturbation.neg {n N : ℕ} {M : FracBipMatching n N} (P : ValidPerturbation M) :
    ValidPerturbation M where
  δ j v := - P.δ j v
  entry_sign j v := by
    rcases P.entry_sign j v with h | h | h
    · right; right; simp [h]
    · right; left; simp [h]
    · left; simp [h]
  support_frac j v h := P.support_frac j v (neg_ne_zero.mp h)
  nonempty := by
    obtain ⟨j, v, h⟩ := P.nonempty
    exact ⟨j, v, neg_ne_zero.mpr h⟩
  job_bal j := by
    rw [Finset.sum_neg_distrib, P.job_bal j, neg_zero]
  slot_bal v := by
    rcases P.slot_bal v with h | ⟨j₀, hj₀⟩
    · left; rw [Finset.sum_neg_distrib, h, neg_zero]
    · right; exact ⟨j₀, fun j' hne => ⟨(hj₀ j' hne).1, by simp [(hj₀ j' hne).2]⟩⟩

/-- Indicator perturbation built from an injective sequence of jobs `js : Fin k → Fin n`
and slots `vs : Fin (k + 1) → Fin N` with `k ≥ 1`, where `js` is injective and `vs` is injective
except possibly `vs 0 = vs (Fin.last k)`. -/
private def altWalkDelta {n N k : ℕ} (js : Fin k → Fin n) (vs : Fin (k + 1) → Fin N)
    (j : Fin n) (v : Fin N) : ℚ :=
  ∑ r : Fin k,
    ((if js r = j ∧ vs r.castSucc = v then (1 : ℚ) else 0) -
     (if js r = j ∧ vs r.succ = v then (1 : ℚ) else 0))

/-- Helper: when `js` is injective and `∀ r, vs r.castSucc ≠ vs r.succ`, `altWalkDelta js vs`
takes values in `{-1, 0, 1}`, is nonzero at `(js 0, vs 0)`, has zero job sums, and has slot sums
equal to `1_{v = vs 0} - 1_{v = vs (last k)}`. -/
private theorem altWalkDelta_props {n N k : ℕ} (hk : 0 < k)
    (js : Fin k → Fin n) (vs : Fin (k + 1) → Fin N)
    (hjs : Function.Injective js)
    (hstep_ne : ∀ r : Fin k, vs r.castSucc ≠ vs r.succ) :
    (∀ j v, altWalkDelta js vs j v = -1 ∨ altWalkDelta js vs j v = 0 ∨ altWalkDelta js vs j v = 1) ∧
    (∀ j v, altWalkDelta js vs j v ≠ 0 →
      ∃ r : Fin k, js r = j ∧ (vs r.castSucc = v ∨ vs r.succ = v)) ∧
    altWalkDelta js vs (js ⟨0, hk⟩) (vs ⟨0, Nat.lt_succ_of_lt hk⟩) = 1 ∧
    (∀ j, ∑ v : Fin N, altWalkDelta js vs j v = 0) ∧
    (∀ v, ∑ j : Fin n, altWalkDelta js vs j v =
      (if vs 0 = v then (1 : ℚ) else 0) - (if vs (Fin.last k) = v then (1 : ℚ) else 0)) := by
  have hsingle : ∀ j v, (∃ r : Fin k, js r = j) →
      ∀ r₀ : Fin k, js r₀ = j →
        altWalkDelta js vs j v =
          (if vs r₀.castSucc = v then (1 : ℚ) else 0) - (if vs r₀.succ = v then (1 : ℚ) else 0) := by
    intro j v _ r₀ hr₀
    unfold altWalkDelta
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀]
    · intro r _ hne
      have hjne : js r ≠ j := fun h => hne (hjs (h.trans hr₀.symm))
      simp [hjne]
    · simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j v
    by_cases hex : ∃ r : Fin k, js r = j
    · obtain ⟨r₀, hr₀⟩ := hex
      rw [hsingle j v ⟨r₀, hr₀⟩ r₀ hr₀]
      by_cases h1 : vs r₀.castSucc = v <;> by_cases h2 : vs r₀.succ = v
      · exfalso; exact hstep_ne r₀ (h1.trans h2.symm)
      · right; right; simp [h1, h2]
      · left; simp [h1, h2]
      · right; left; simp [h1, h2]
    · right; left
      unfold altWalkDelta
      refine Finset.sum_eq_zero fun r _ => ?_
      have hjne : js r ≠ j := fun h => hex ⟨r, h⟩
      simp [hjne]
  · intro j v hne
    by_contra hnot
    push Not at hnot
    apply hne
    unfold altWalkDelta
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hj : js r = j
    · have h2 := hnot r hj
      simp [hj, h2.1, h2.2]
    · simp [hj]
  · have h0 := hsingle (js ⟨0, hk⟩) (vs ⟨0, Nat.lt_succ_of_lt hk⟩) ⟨⟨0, hk⟩, rfl⟩ ⟨0, hk⟩ rfl
    rw [h0]
    have hne : vs (⟨0, hk⟩ : Fin k).succ ≠ vs (⟨0, hk⟩ : Fin k).castSucc := (hstep_ne ⟨0, hk⟩).symm
    have hcast0 : (⟨0, hk⟩ : Fin k).castSucc = ⟨0, Nat.lt_succ_of_lt hk⟩ := rfl
    rw [hcast0] at hne ⊢
    simp only [↓reduceIte, hne, sub_zero]
  · intro j
    unfold altWalkDelta
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_sub_distrib]
    by_cases hj : js r = j
    · simp [hj]
    · simp [hj]
  · intro v
    unfold altWalkDelta
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin k,
        ∑ j : Fin n,
          ((if js r = j ∧ vs r.castSucc = v then (1 : ℚ) else 0) -
           (if js r = j ∧ vs r.succ = v then (1 : ℚ) else 0)) =
          (if vs r.castSucc = v then (1 : ℚ) else 0) - (if vs r.succ = v then (1 : ℚ) else 0) := by
      intro r
      rw [Finset.sum_sub_distrib]
      have hA : ∑ j : Fin n, (if js r = j ∧ vs r.castSucc = v then (1 : ℚ) else 0) =
          if vs r.castSucc = v then 1 else 0 := by
        rw [Finset.sum_eq_single (js r)]
        · simp
        · intro j _ hne; simp [hne.symm]
        · simp
      have hB : ∑ j : Fin n, (if js r = j ∧ vs r.succ = v then (1 : ℚ) else 0) =
          if vs r.succ = v then 1 else 0 := by
        rw [Finset.sum_eq_single (js r)]
        · simp
        · intro j _ hne; simp [hne.symm]
        · simp
      rw [hA, hB]
    simp_rw [hinner]
    have htel := fin_sum_sub_telescope k (fun idx : ℕ =>
      if h : idx < k + 1 then (if vs ⟨idx, h⟩ = v then (1 : ℚ) else 0) else 0)
    have hrew : ∀ r : Fin k,
        (if vs r.castSucc = v then (1 : ℚ) else 0) - (if vs r.succ = v then (1 : ℚ) else 0) =
          -((if h : r.1 + 1 < k + 1 then (if vs ⟨r.1 + 1, h⟩ = v then (1 : ℚ) else 0) else 0) -
            (if h : r.1 < k + 1 then (if vs ⟨r.1, h⟩ = v then (1 : ℚ) else 0) else 0)) := by
      intro r
      have h1 : r.1 < k + 1 := Nat.lt_succ_of_lt r.isLt
      have h2 : r.1 + 1 < k + 1 := Nat.succ_lt_succ r.isLt
      have hc : r.castSucc = ⟨r.1, h1⟩ := Fin.ext rfl
      have hs : r.succ = ⟨r.1 + 1, h2⟩ := Fin.ext rfl
      simp only [h1, h2, ↓reduceDIte, hc, hs]
      ring
    simp_rw [hrew, Finset.sum_neg_distrib, htel]
    have hk0 : 0 < k + 1 := Nat.succ_pos k
    have hkl : k < k + 1 := Nat.lt_succ_self k
    have hzero : (⟨0, hk0⟩ : Fin (k + 1)) = 0 := rfl
    have hlast : (⟨k, hkl⟩ : Fin (k + 1)) = Fin.last k := rfl
    simp only [hk0, hkl, ↓reduceDIte, hzero, hlast]
    ring

/-- Alternating walk builder: given a strictly fractional starting slot `vStart` and edge
`(jStart, vStart)` (where either `vStart` is a degree-`1` fractional slot, OR every fractional
slot has degree `≥ 2`), constructs a `ValidPerturbation M`. -/
private theorem exists_valid_perturbation_of_pos {n N : ℕ} (M : FracBipMatching n N)
    (hpos : 0 < fracEdgeCount M) : Nonempty (ValidPerturbation M) := by
  classical
  -- Step 1: pick a starting slot `v0` (preferring a degree-1 fractional slot if one exists).
  let deg1Slot (v : Fin N) : Prop :=
    ∃ j : Fin n, isFracEdge M j v ∧ ∀ j' : Fin n, j' ≠ j → ¬ isFracEdge M j' v
  -- Helper: grow an alternating simple trail `(vs, js)` starting from `v0` until hitting a cycle
  -- or a second degree-1 slot.
  -- State of length `k`: `js : Fin k → Fin n`, `vs : Fin (k + 1) → Fin N` all distinct.
  have hwalk : ∀ (v0 : Fin N) (j0 : Fin n),
      isFracEdge M j0 v0 →
      (deg1Slot v0 ∨ ∀ v : Fin N, ¬ deg1Slot v) →
      Nonempty (ValidPerturbation M) := by
    intro v0 j0 hj0v0 hstart
    -- Prove by descending induction on `N + 1 - k` from any valid simple prefix `(k, js, vs)`.
    suffices hrec : ∀ (rem k : ℕ) (hkpos : 0 < k), k + rem = N + 1 →
        ∀ (js : Fin k → Fin n) (vs : Fin (k + 1) → Fin N),
          vs 0 = v0 →
          Function.Injective js →
          Function.Injective vs →
          (∀ r : Fin k, isFracEdge M (js r) (vs r.castSucc) ∧ isFracEdge M (js r) (vs r.succ)) →
          (∃ j_next : Fin n,
            isFracEdge M j_next (vs (Fin.last k)) ∧
            (j_next ≠ js ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩)) ∨
          deg1Slot (vs (Fin.last k)) →
          Nonempty (ValidPerturbation M) by
      obtain ⟨v1, hv1ne, hj0v1⟩ := exists_other_frac_slot M hj0v0
      let js1 : Fin 1 → Fin n := fun _ => j0
      let vs1 : Fin 2 → Fin N := Fin.cases v0 (fun _ => v1)
      have hvs1_last : vs1 (Fin.last 1) = v1 := rfl
      have hjs1 : Function.Injective js1 := fun a b _ => Subsingleton.elim a b
      have hvs1 : Function.Injective vs1 := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hv1ne.symm
        · exact absurd hab hv1ne
        · rfl
      have hedges1 : ∀ r : Fin 1,
          isFracEdge M (js1 r) (vs1 r.castSucc) ∧ isFracEdge M (js1 r) (vs1 r.succ) := by
        intro r; fin_cases r; exact ⟨hj0v0, hj0v1⟩
      have hbranch1 : (∃ j_next : Fin n,
          isFracEdge M j_next (vs1 (Fin.last 1)) ∧ j_next ≠ js1 ⟨0, by omega⟩) ∨
          deg1Slot (vs1 (Fin.last 1)) := by
        rw [hvs1_last]
        by_cases hd1 : deg1Slot v1
        · right; exact hd1
        · left
          have hex : ∃ j' : Fin n, j' ≠ j0 ∧ isFracEdge M j' v1 := by
            by_contra hno
            push Not at hno
            exact hd1 ⟨j0, hj0v1, hno⟩
          obtain ⟨j', hj'ne, hj'f⟩ := hex
          exact ⟨j', hj'f, hj'ne⟩
      exact hrec N 1 (by omega) (by omega) js1 vs1 rfl hjs1 hvs1 hedges1 hbranch1
    intro rem
    induction rem with
    | zero =>
      intro k _ hk js vs _ _ hvs_inj _ _
      exfalso
      have hcard := Fintype.card_le_of_injective vs hvs_inj
      simp only [Fintype.card_fin] at hcard
      omega
    | succ rem ih =>
      intro k hkpos hk js vs hv0_eq hjs_inj hvs_inj hedges hbranch
      rcases hbranch with ⟨j_next, hj_next_f, hj_next_ne_prev⟩ | hdeg1_last
      · -- Case A: `j_next` already appeared as `js r0`!
        by_cases hj_seen : ∃ r0 : Fin k, js r0 = j_next
        · obtain ⟨r0, hr0⟩ := hj_seen
          -- Cycle uses jobs `js (r0 + 1), ..., js (k - 1), j_next` and slots
          -- `vs (r0 + 1), ..., vs k, vs (r0 + 1)`? Wait: check adjacency!
          -- `js r0` is incident to `vs r0.succ` AND `vs (Fin.last k)`!
          -- Wait: `r0 + 1 ≤ k - 1` because `j_next ≠ js (k - 1)`!
          have hr0_lt : r0.1 + 1 < k := by
            have hlt : r0.1 < k := r0.isLt
            have hne : r0.1 ≠ k - 1 := by
              intro heq
              apply hj_next_ne_prev
              rw [← hr0]
              congr 1; ext; exact heq
            omega
          -- Build closed even cycle of length `len = k - r0.1` (`len ≥ 2`)!
          -- Jobs `c_js t := js (r0 + 1 + t)` for `t < len - 1`, and `c_js (len - 1) := js r0`!
          -- Slots `c_vs t := vs (r0 + 1 + t)` for `t < len`, and `c_vs len := vs (r0 + 1)`!
          -- Check edges:
          -- * For `t < len - 1`: `c_js t = js (r0 + 1 + t)` connects `vs (r0 + 1 + t)` to `vs (r0 + 2 + t)`!
          -- * For `t = len - 1`: `c_js (len - 1) = js r0 = j_next` connects
          --   `vs k = vs (Fin.last k)` to `vs (r0 + 1) = vs r0.succ`.
          let len := k - r0.1
          have hlen_ge : 2 ≤ len := by omega
          have hlen_pos : 0 < len := by omega
          let c_js : Fin len → Fin n := fun t =>
            if ht : t.1 + 1 < len then js ⟨r0.1 + 1 + t.1, by omega⟩ else js r0
          let c_vs : Fin (len + 1) → Fin N := fun t =>
            if ht : t.1 < len then vs ⟨r0.1 + 1 + t.1, by omega⟩ else vs r0.succ
          have hc_js_inj : Function.Injective c_js := by
            intro a b hab
            dsimp only [c_js] at hab
            split_ifs at hab with ha hb hb
            · have := hjs_inj hab
              have hval := congrArg Fin.val this
              ext; dsimp only at hval; omega
            · have := hjs_inj hab
              have hval := congrArg Fin.val this
              dsimp only at hval; omega
            · have := hjs_inj hab
              have hval := congrArg Fin.val this
              dsimp only at hval; omega
            · ext; omega
          have hc_step_ne : ∀ t : Fin len, c_vs t.castSucc ≠ c_vs t.succ := by
            intro t h
            dsimp only [c_vs] at h
            have ht1 : t.castSucc.1 < len := t.isLt
            simp only [ht1, ↓reduceDIte] at h
            by_cases ht2 : t.succ.1 < len
            · simp only [ht2, ↓reduceDIte] at h
              have hval := congrArg Fin.val (hvs_inj h)
              simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega
            · simp only [ht2, ↓reduceDIte] at h
              have hval := congrArg Fin.val (hvs_inj h)
              simp only [Fin.val_castSucc, Fin.val_succ] at hval
              have : t.1 + 1 = len := by simp only [Fin.val_succ] at ht2; omega
              omega
          have hc_edges : ∀ t : Fin len,
              isFracEdge M (c_js t) (c_vs t.castSucc) ∧ isFracEdge M (c_js t) (c_vs t.succ) := by
            intro t
            dsimp only [c_js, c_vs]
            have ht1 : t.castSucc.1 < len := t.isLt
            simp only [ht1, ↓reduceDIte]
            by_cases ht : t.1 + 1 < len
            · have ht2 : t.succ.1 < len := by simpa [Fin.val_succ] using ht
              simp only [ht, ht2, ↓reduceDIte]
              have h1 := hedges ⟨r0.1 + 1 + t.1, by omega⟩
              exact ⟨by convert h1.1 using 2; ext; simp [Fin.val_castSucc],
                by convert h1.2 using 2; ext; simp [Fin.val_succ]; omega⟩
            · have ht2 : ¬ (t.succ.1 < len) := by simpa [Fin.val_succ] using ht
              simp only [ht, ht2, ↓reduceDIte]
              have hlast : (⟨r0.1 + 1 + t.castSucc.1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
                ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
              rw [hlast, hr0]
              exact ⟨hj_next_f, hr0 ▸ (hedges r0).2⟩
          obtain ⟨hsign, hsupp, hnz, hjbal, hsbal⟩ :=
            altWalkDelta_props hlen_pos c_js c_vs hc_js_inj hc_step_ne
          have hclosed : c_vs 0 = c_vs (Fin.last len) := by
            dsimp only [c_vs]
            have h0lt : (0 : Fin (len + 1)).1 < len := hlen_pos
            have hLlt : ¬ (Fin.last len).1 < len := by simp
            simp only [h0lt, hLlt, ↓reduceDIte]
            congr 1
          refine ⟨⟨altWalkDelta c_js c_vs, hsign, ?_, ?_, hjbal, ?_⟩⟩
          · intro j v hne
            obtain ⟨t, rfl, h1 | h2⟩ := hsupp j v hne
            · exact h1 ▸ (hc_edges t).1
            · exact h2 ▸ (hc_edges t).2
          · exact ⟨c_js ⟨0, hlen_pos⟩, c_vs ⟨0, Nat.lt_succ_of_lt hlen_pos⟩, by rw [hnz]; norm_num⟩
          · intro v
            left
            rw [hsbal v, hclosed, sub_self]
        · -- `j_next` is fresh! Find another fractional slot `v_next ≠ vs (Fin.last k)` for `j_next`.
          obtain ⟨v_next, hv_next_ne, hj_next_v_next⟩ := exists_other_frac_slot M hj_next_f
          -- Case B: `v_next` already appeared as `vs r0` (`r0 < k`)!
          by_cases hv_seen : ∃ r0 : Fin (k + 1), vs r0 = v_next
          · obtain ⟨r0, hr0⟩ := hv_seen
            have hr0_lt : r0.1 < k := by
              have hle := r0.isLt
              have hne : r0 ≠ Fin.last k := fun h => hv_next_ne (hr0.symm.trans (congrArg vs h))
              have hne' : r0.1 ≠ k := fun h => hne (Fin.ext h)
              omega
            -- Even simple cycle of length `len = k - r0.1 + 1` (`len ≥ 2`):
            -- Jobs `c_js t := js (r0 + t)` for `t < k - r0`, and `c_js (k - r0) := j_next`!
            -- Slots `c_vs t := vs (r0 + t)` for `t ≤ k - r0`, and `c_vs (len) := vs r0 = v_next`!
            let len := k - r0.1 + 1
            have hlen_ge : 2 ≤ len := by omega
            have hlen_pos : 0 < len := by omega
            let c_js : Fin len → Fin n := fun t =>
              if ht : t.1 < k - r0.1 then js ⟨r0.1 + t.1, by omega⟩ else j_next
            let c_vs : Fin (len + 1) → Fin N := fun t =>
              if ht : t.1 < len then vs ⟨r0.1 + t.1, by omega⟩ else vs r0
            have hc_js_inj : Function.Injective c_js := by
              intro a b hab
              dsimp only [c_js] at hab
              split_ifs at hab with ha hb hb
              · have := congrArg Fin.val (hjs_inj hab)
                ext; dsimp only at this; omega
              · exfalso; exact hj_seen ⟨⟨r0.1 + a.1, by omega⟩, hab⟩
              · exfalso; exact hj_seen ⟨⟨r0.1 + b.1, by omega⟩, hab.symm⟩
              · ext; omega
            have hc_step_ne : ∀ t : Fin len, c_vs t.castSucc ≠ c_vs t.succ := by
              intro t h
              dsimp only [c_vs] at h
              have ht1 : t.castSucc.1 < len := t.isLt
              simp only [ht1, ↓reduceDIte] at h
              by_cases ht2 : t.succ.1 < len
              · simp only [ht2, ↓reduceDIte] at h
                have hval := congrArg Fin.val (hvs_inj h)
                simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega
              · simp only [ht2, ↓reduceDIte] at h
                have hval := congrArg Fin.val (hvs_inj h)
                simp only [Fin.val_castSucc] at hval
                have : t.1 + 1 = len := by simp only [Fin.val_succ] at ht2; omega
                omega
            have hc_edges : ∀ t : Fin len,
                isFracEdge M (c_js t) (c_vs t.castSucc) ∧ isFracEdge M (c_js t) (c_vs t.succ) := by
              intro t
              dsimp only [c_js, c_vs]
              have ht1 : t.castSucc.1 < len := t.isLt
              simp only [ht1, ↓reduceDIte]
              by_cases ht : t.1 < k - r0.1
              · have ht2 : t.succ.1 < len := by simp only [Fin.val_succ]; omega
                simp only [ht, ht2, ↓reduceDIte]
                have h1 := hedges ⟨r0.1 + t.1, by omega⟩
                exact ⟨by convert h1.1 using 2; ext; simp [Fin.val_castSucc],
                  by convert h1.2 using 2; ext; simp [Fin.val_succ]; omega⟩
              · have ht2 : ¬ (t.succ.1 < len) := by simp only [Fin.val_succ]; omega
                simp only [ht, ht2, ↓reduceDIte]
                have hlast : (⟨r0.1 + t.castSucc.1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
                  ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
                rw [hlast, hr0]
                exact ⟨hj_next_f, hj_next_v_next⟩
            obtain ⟨hsign, hsupp, hnz, hjbal, hsbal⟩ :=
              altWalkDelta_props hlen_pos c_js c_vs hc_js_inj hc_step_ne
            have hclosed : c_vs 0 = c_vs (Fin.last len) := by
              dsimp only [c_vs]
              have h0lt : (0 : Fin (len + 1)).1 < len := hlen_pos
              have hLlt : ¬ (Fin.last len).1 < len := by simp
              simp only [h0lt, hLlt, ↓reduceDIte]
              congr 1
            refine ⟨⟨altWalkDelta c_js c_vs, hsign, ?_, ?_, hjbal, ?_⟩⟩
            · intro j v hne
              obtain ⟨t, rfl, h1 | h2⟩ := hsupp j v hne
              · exact h1 ▸ (hc_edges t).1
              · exact h2 ▸ (hc_edges t).2
            · exact ⟨c_js ⟨0, hlen_pos⟩, c_vs ⟨0, Nat.lt_succ_of_lt hlen_pos⟩, by rw [hnz]; norm_num⟩
            · intro v
              left
              rw [hsbal v, hclosed, sub_self]
          · -- Both `j_next` and `v_next` are completely fresh! Extend trail by 1 and recurse!
            let js' : Fin (k + 1) → Fin n := Fin.snoc js j_next
            let vs' : Fin (k + 2) → Fin N := Fin.snoc vs v_next
            have hjs'_inj : Function.Injective js' := by
              intro a b
              revert b
              refine Fin.lastCases (fun b => ?_) (fun a' b => ?_) a
              · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
                dsimp only [js'] at hab
                rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
                exact absurd ⟨b', hab.symm⟩ hj_seen
              · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
                · dsimp only [js'] at hab
                  rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
                  exact absurd ⟨a', hab⟩ hj_seen
                · dsimp only [js'] at hab
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
                  exact congrArg Fin.castSucc (hjs_inj hab)
            have hvs'_inj : Function.Injective vs' := by
              intro a b
              revert b
              refine Fin.lastCases (fun b => ?_) (fun a' b => ?_) a
              · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
                dsimp only [vs'] at hab
                rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
                exact absurd ⟨b', hab.symm⟩ hv_seen
              · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
                · dsimp only [vs'] at hab
                  rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
                  exact absurd ⟨a', hab⟩ hv_seen
                · dsimp only [vs'] at hab
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
                  exact congrArg Fin.castSucc (hvs_inj hab)
            have hedges' : ∀ r : Fin (k + 1),
                isFracEdge M (js' r) (vs' r.castSucc) ∧ isFracEdge M (js' r) (vs' r.succ) := by
              intro r
              refine Fin.lastCases ?_ (fun r' => ?_) r
              · dsimp only [js', vs']
                rw [Fin.snoc_last]
                have hcs : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
                have hsc : (Fin.last k).succ = Fin.last (k + 1) := rfl
                rw [hcs, hsc, Fin.snoc_castSucc, Fin.snoc_last]
                exact ⟨hj_next_f, hj_next_v_next⟩
              · dsimp only [js', vs']
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                have h2 : r'.castSucc.succ = r'.succ.castSucc := rfl
                rw [h2, Fin.snoc_castSucc]
                exact hedges r'
            have hbranch' : (∃ j2 : Fin n,
                isFracEdge M j2 (vs' (Fin.last (k + 1))) ∧
                j2 ≠ js' ⟨k, Nat.lt_succ_self k⟩) ∨
                deg1Slot (vs' (Fin.last (k + 1))) := by
              have hvl : vs' (Fin.last (k + 1)) = v_next := by dsimp [vs']; rw [Fin.snoc_last]
              have hjl : js' ⟨k, Nat.lt_succ_self k⟩ = j_next := by
                have hlastk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
                rw [hlastk]; dsimp [js']; rw [Fin.snoc_last]
              rw [hvl, hjl]
              by_cases hd1 : deg1Slot v_next
              · right; exact hd1
              · left
                have hex : ∃ j2 : Fin n, j2 ≠ j_next ∧ isFracEdge M j2 v_next := by
                  by_contra hno
                  push Not at hno
                  exact hd1 ⟨j_next, hj_next_v_next, hno⟩
                obtain ⟨j2, hj2ne, hj2f⟩ := hex
                exact ⟨j2, hj2f, hj2ne⟩
            have hv0' : vs' 0 = v0 := by
              have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
              dsimp only [vs']
              rw [h0, Fin.snoc_castSucc]
              exact hv0_eq
            exact ih (k + 1) (Nat.succ_pos k) (by omega) js' vs' hv0' hjs'_inj hvs'_inj hedges' hbranch'
      · have hdeg1_0 : deg1Slot v0 := by
          rcases hstart with h | hno
          · exact h
          · exact absurd hdeg1_last (hno (vs (Fin.last k)))
        have hstep_ne : ∀ r : Fin k, vs r.castSucc ≠ vs r.succ := by
          intro r h
          have := congrArg Fin.val (hvs_inj h)
          simp at this
        obtain ⟨hsign, hsupp, hnz, hjbal, hsbal⟩ :=
          altWalkDelta_props hkpos js vs hjs_inj hstep_ne
        refine ⟨⟨altWalkDelta js vs, hsign, ?_, ?_, hjbal, ?_⟩⟩
        · intro j v hne
          obtain ⟨r, rfl, h1 | h2⟩ := hsupp j v hne
          · exact h1 ▸ (hedges r).1
          · exact h2 ▸ (hedges r).2
        · exact ⟨js ⟨0, hkpos⟩, vs ⟨0, Nat.lt_succ_of_lt hkpos⟩, by rw [hnz]; norm_num⟩
        · intro v
          by_cases h0 : vs 0 = v
          · right
            rw [hv0_eq] at h0
            subst h0
            obtain ⟨j_u, hj_uf, hj_uuniq⟩ := hdeg1_0
            refine ⟨j_u, fun j' hne => ⟨slot_unique_frac_others_zero M hj_uf hj_uuniq j' hne, ?_⟩⟩
            by_contra hdne
            obtain ⟨r, rfl, h1 | h2⟩ := hsupp j' v0 hdne
            · exact hj_uuniq (js r) hne (h1 ▸ (hedges r).1)
            · exact hj_uuniq (js r) hne (h2 ▸ (hedges r).2)
          · by_cases hL : vs (Fin.last k) = v
            · right
              subst hL
              obtain ⟨j_u, hj_uf, hj_uuniq⟩ := hdeg1_last
              refine ⟨j_u, fun j' hne => ⟨slot_unique_frac_others_zero M hj_uf hj_uuniq j' hne, ?_⟩⟩
              by_contra hdne
              obtain ⟨r, rfl, h1 | h2⟩ := hsupp j' (vs (Fin.last k)) hdne
              · exact hj_uuniq (js r) hne (h1 ▸ (hedges r).1)
              · exact hj_uuniq (js r) hne (h2 ▸ (hedges r).2)
            · left
              rw [hsbal v]
              simp [h0, hL]
  -- Launch `hwalk`: check if any degree-1 slot exists; else pick any fractional edge.
  by_cases hex1 : ∃ v0 : Fin N, deg1Slot v0
  · obtain ⟨v0, j0, hj0v0, huniq⟩ := hex1
    exact hwalk v0 j0 hj0v0 (Or.inl ⟨j0, hj0v0, huniq⟩)
  · push Not at hex1
    have hne : (Finset.univ.filter fun p : Fin n × Fin N => isFracEdge M p.1 p.2).Nonempty :=
      Finset.card_pos.mp hpos
    obtain ⟨⟨j0, v0⟩, hmem⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hwalk v0 j0 hmem (Or.inr hex1)

/-- One cycle/path-elimination step: given any `M : FracBipMatching n N` with `fracEdgeCount M > 0`
and linear cost `c`, produces a new `FracBipMatching` `M'` inside `M`'s support with cost
`≤` `M`'s cost and strictly fewer fractional edges (`fracEdgeCount M' < fracEdgeCount M`). -/
private theorem fracBipMatching_reduce_step {n N : ℕ} (c : Fin n → Fin N → ℚ)
    (M : FracBipMatching n N) (hpos : 0 < fracEdgeCount M) :
    ∃ M' : FracBipMatching n N,
      (∀ j v, 0 < M'.y j v → 0 < M.y j v) ∧
      (∑ j : Fin n, ∑ v : Fin N, c j v * M'.y j v ≤ ∑ j : Fin n, ∑ v : Fin N, c j v * M.y j v) ∧
      fracEdgeCount M' < fracEdgeCount M := by
  classical
  obtain ⟨P0⟩ := exists_valid_perturbation_of_pos M hpos
  let P : ValidPerturbation M :=
    if ∑ j : Fin n, ∑ v : Fin N, c j v * P0.δ j v ≤ 0 then P0 else P0.neg
  have hP_cost : ∑ j : Fin n, ∑ v : Fin N, c j v * P.δ j v ≤ 0 := by
    dsimp only [P]
    split_ifs with h
    · exact h
    · have hrew : ∑ j : Fin n, ∑ v : Fin N, c j v * P0.neg.δ j v =
          -(∑ j : Fin n, ∑ v : Fin N, c j v * P0.δ j v) := by
        simp [ValidPerturbation.neg, Finset.sum_neg_distrib]
      rw [hrew]
      linarith
  let supp : Finset (Fin n × Fin N) :=
    Finset.univ.filter fun p : Fin n × Fin N => P.δ p.1 p.2 ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨j, v, h⟩ := P.nonempty
    exact ⟨(j, v), by simp [supp, h]⟩
  let stepCap (p : Fin n × Fin N) : ℚ :=
    if P.δ p.1 p.2 = 1 then 1 - M.y p.1 p.2 else M.y p.1 p.2
  obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := Finset.exists_min_image supp stepCap hsupp_ne
  let ε : ℚ := stepCap pMin
  have hcap_pos : ∀ p ∈ supp, 0 < stepCap p := by
    intro p hp
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hf := P.support_frac p.1 p.2 hp
    dsimp only [stepCap]
    split_ifs <;> linarith [hf.1, hf.2]
  have hε_pos : 0 < ε := hcap_pos pMin hpMin_mem
  have hε_le : ∀ p ∈ supp, ε ≤ stepCap p := hpMin_le
  let y' : Fin n → Fin N → ℚ := fun j v => M.y j v + ε * P.δ j v
  have hy'_bounds : ∀ j v, 0 ≤ y' j v ∧ y' j v ≤ 1 := by
    intro j v
    dsimp only [y']
    rcases P.entry_sign j v with hneg | hzero | hpos1
    · have hmem : (j, v) ∈ supp := by simp [supp, hneg]
      have hle := hε_le (j, v) hmem
      dsimp only [stepCap] at hle
      have hne1 : P.δ j v ≠ 1 := by rw [hneg]; norm_num
      simp only [hne1, ↓reduceIte] at hle
      rw [hneg]
      exact ⟨by linarith, by linarith [M.le_one j v]⟩
    · rw [hzero, mul_zero, add_zero]
      exact ⟨M.nonneg j v, M.le_one j v⟩
    · have hmem : (j, v) ∈ supp := by simp [supp, hpos1]
      have hle := hε_le (j, v) hmem
      dsimp only [stepCap] at hle
      simp only [hpos1, ↓reduceIte] at hle
      rw [hpos1]
      exact ⟨by linarith [M.nonneg j v], by linarith⟩
  let M' : FracBipMatching n N :=
    { y := y'
      nonneg := fun j v => (hy'_bounds j v).1
      job_sum := fun j => by
        dsimp only [y']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.job_bal j, mul_zero, add_zero, M.job_sum j]
      slot_sum := fun v => by
        dsimp only [y']
        rcases P.slot_bal v with hbal | ⟨j₀, hj₀⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbal, mul_zero, add_zero]
          exact M.slot_sum v
        · rw [Finset.sum_eq_single j₀]
          · exact (hy'_bounds j₀ v).2
          · intro j' _ hne
            rw [(hj₀ j' hne).1, (hj₀ j' hne).2]
            ring
          · simp }
  refine ⟨M', ?_, ?_, ?_⟩
  · intro j v hgt
    by_cases h0 : P.δ j v = 0
    · simpa [M', y', h0] using hgt
    · exact (P.support_frac j v h0).1
  · have hrew : ∑ j : Fin n, ∑ v : Fin N, c j v * M'.y j v =
        (∑ j : Fin n, ∑ v : Fin N, c j v * M.y j v) +
        ε * (∑ j : Fin n, ∑ v : Fin N, c j v * P.δ j v) := by
      simp only [M', y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hrew]
    nlinarith
  · -- Strict decrease of `fracEdgeCount`: every fractional edge of `M'` was fractional in `M`,
    -- and `pMin` becomes `0` or `1` in `M'`!
    have hsub : (Finset.univ.filter fun p : Fin n × Fin N => isFracEdge M' p.1 p.2) ⊂
        (Finset.univ.filter fun p : Fin n × Fin N => isFracEdge M p.1 p.2) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨pMin, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hpMin_mem
          exact P.support_frac pMin.1 pMin.2 hpMin_mem
        · intro hmem'
          have hf' : isFracEdge M' pMin.1 pMin.2 := (Finset.mem_filter.mp hmem').2
          simp only [isFracEdge, M', y', ε, stepCap] at hf'
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hpMin_mem
          rcases P.entry_sign pMin.1 pMin.2 with hneg | hzero | hpos1
          · rw [hneg] at hf'
            norm_num at hf'
          · exact absurd hzero hpMin_mem
          · simp only [hpos1, ↓reduceIte] at hf'
            linarith [hf'.2]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        by_cases h0 : P.δ p.1 p.2 = 0
        · simpa [isFracEdge, M', y', h0] using hp
        · exact P.support_frac p.1 p.2 h0
    exact Finset.card_lt_card hsub

/-- **Constructive Bipartite Fractional-to-Integral Matching Rounding
(`bipartite_fractional_to_integral_matching`):**
Every fractional bipartite matching `M : FracBipMatching n N` rounds strictly inside its support
to an injective integral matching `f : Fin n → Fin N` of cost at most the fractional cost. -/
theorem bipartite_fractional_to_integral_matching {n N : ℕ} (c : Fin n → Fin N → ℚ)
    (M : FracBipMatching n N) :
    ∃ f : Fin n → Fin N,
      Function.Injective f ∧
      (∀ j, 0 < M.y j (f j)) ∧
      ∑ j : Fin n, c j (f j) ≤ ∑ j : Fin n, ∑ v : Fin N, c j v * M.y j v := by
  suffices h : ∀ (k : ℕ) (M : FracBipMatching n N), fracEdgeCount M ≤ k →
      ∃ f : Fin n → Fin N,
        Function.Injective f ∧
        (∀ j, 0 < M.y j (f j)) ∧
        ∑ j : Fin n, c j (f j) ≤ ∑ j : Fin n, ∑ v : Fin N, c j v * M.y j v by
    exact h (fracEdgeCount M) M le_rfl
  intro k
  induction k with
  | zero =>
    intro M hk
    have h01 : ∀ j v, M.y j v = 0 ∨ M.y j v = 1 := by
      intro j v
      have hnot : ¬ isFracEdge M j v := by
        intro hf
        have hmem : (j, v) ∈ Finset.univ.filter (fun p : Fin n × Fin N => isFracEdge M p.1 p.2) := by
          simp [hf]
        have hpos := Finset.card_pos.mpr ⟨(j, v), hmem⟩
        unfold fracEdgeCount at hk
        omega
      unfold isFracEdge at hnot
      have h0 := M.nonneg j v
      have h1 := M.le_one j v
      by_cases hgt : 0 < M.y j v
      · right
        have hge : 1 ≤ M.y j v := by
          by_contra hlt; exact hnot ⟨hgt, not_le.mp hlt⟩
        linarith
      · left; linarith
    have hex : ∀ j : Fin n, ∃ v : Fin N, M.y j v = 1 := by
      intro j
      by_contra hno
      push Not at hno
      have hall0 : ∀ v : Fin N, M.y j v = 0 := fun v =>
        (h01 j v).resolve_right (hno v)
      have hsum : ∑ v : Fin N, M.y j v = 0 := Finset.sum_eq_zero fun v _ => hall0 v
      linarith [M.job_sum j]
    choose f hf using hex
    have huniq_v : ∀ j v, v ≠ f j → M.y j v = 0 := by
      intro j v hne
      rcases h01 j v with hz | h1
      · exact hz
      · exfalso
        have hpair : M.y j (f j) + M.y j v ≤ ∑ u : Fin N, M.y j u := by
          have hsub : ({f j, v} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => M.nonneg j u)
          rwa [Finset.sum_pair hne.symm] at hs
        linarith [hf j, M.job_sum j]
    refine ⟨f, ?_, fun j => by rw [hf j]; norm_num, ?_⟩
    · intro j₁ j₂ heq
      by_contra hne
      have hpair : M.y j₁ (f j₁) + M.y j₂ (f j₁) ≤ ∑ j : Fin n, M.y j (f j₁) := by
        have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => M.nonneg j (f j₁))
        rwa [Finset.sum_pair hne] at hs
      have h2 : M.y j₂ (f j₁) = 1 := by rw [heq]; exact hf j₂
      linarith [hf j₁, M.slot_sum (f j₁)]
    · have hcost : ∑ j : Fin n, ∑ v : Fin N, c j v * M.y j v = ∑ j : Fin n, c j (f j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (f j)]
        · rw [hf j, mul_one]
        · intro v _ hne; rw [huniq_v j v hne, mul_zero]
        · simp
      linarith
  | succ k ih =>
    intro M hk
    by_cases hle : fracEdgeCount M ≤ k
    · exact ih M hle
    · have hpos : 0 < fracEdgeCount M := by omega
      obtain ⟨M', hsupp, hcost, hlt⟩ := fracBipMatching_reduce_step c M hpos
      obtain ⟨f, hinj, hpos', hcf⟩ := ih M' (by omega)
      exact ⟨f, hinj, fun j => hsupp j (f j) (hpos' j), le_trans hcf hcost⟩

/-- **Shmoys–Tardos '93 `(1, 2)` Bicriteria GAP Rounding Theorem
(`shmoys_tardos_bicriteria_rounding`, *Math. Program.* 62:461–474, `doi:10.1007/bf01585178`):**
Given any GAP instance `inst : GAPInst m n`, capacity vector `T : Fin m → ℚ`, and pruned LP
solution `lp : GAPPrunedLPSol inst T`, there exists an integral assignment `a : Fin n → Fin m`
achieving:
1. **Factor-`1` Cost:** `gapIntegralCost inst a ≤ gapLPCost inst lp.x`;
2. **Factor-`2` Makespan / Capacity:** `∀ i, gapIntegralLoad inst a i ≤ 2 * T i` (strengthened to
   `T i + max_{j : lp.x i j > 0} p_{ij}`, bounded by `2 * T i` via variable pruning);
3. **Support Preservation:** `∀ j, 0 < lp.x (a j) j` (no pruned `(i, j)` pair is ever selected). -/
theorem shmoys_tardos_bicriteria_rounding {m n : ℕ} (inst : GAPInst m n) (T : Fin m → ℚ)
    (lp : GAPPrunedLPSol inst T) :
    ∃ a : Fin n → Fin m,
      gapIntegralCost inst a ≤ gapLPCost inst lp.x ∧
      (∀ i : Fin m, gapIntegralLoad inst a i ≤ 2 * T i) ∧
      (∀ j : Fin n, 0 < lp.x (a j) j) := by
  classical
  -- Step 1: On each machine `i`, choose a non-increasing sorting permutation `π i` of `inst.proc i`.
  have hsort_ex : ∀ i : Fin m, ∃ π : Equiv.Perm (Fin n),
      ∀ a b : Fin n, a ≤ b → inst.proc i (π b) ≤ inst.proc i (π a) := fun i =>
    exists_nonincreasing_perm (inst.proc i)
  choose π hπ using hsort_ex
  -- Step 2: Build the fractional job-to-slot bipartite matching over `N = m * n` slots.
  let slotEquiv : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let ySlot : Fin n → Fin (m * n) → ℚ := fun j idx =>
    let p := slotEquiv.symm idx
    slotMass (lp.x p.1) (π p.1) p.2 ((π p.1).symm j)
  have hM_nonneg : ∀ j idx, 0 ≤ ySlot j idx := fun j idx => slotMass_nonneg _ _ _ _
  have hM_job : ∀ j : Fin n, ∑ idx : Fin (m * n), ySlot j idx = 1 := by
    intro j
    rw [← Equiv.sum_comp slotEquiv (ySlot j)]
    simp only [ySlot, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        ∑ s : Fin n, slotMass (lp.x i) (π i) s ((π i).symm j) = lp.x i j := by
      intro i
      have h := slotMass_sum_slots_eq (lp.nonneg i) (gapLP_le_one lp.toGAPUnprunedLPSol i)
        (π i) ((π i).symm j)
      simpa using h
    simp_rw [hinner]
    exact lp.assign j
  have hM_slot : ∀ idx : Fin (m * n), ∑ j : Fin n, ySlot j idx ≤ 1 := by
    intro idx
    set p := slotEquiv.symm idx
    have hrew : ∑ j : Fin n, ySlot j idx =
        ∑ k : Fin n, slotMass (lp.x p.1) (π p.1) p.2 k := by
      simpa [ySlot, p] using
        (Equiv.sum_comp (π p.1) (fun j => slotMass (lp.x p.1) (π p.1) p.2 ((π p.1).symm j))).symm
    rw [hrew]
    exact slotMass_sum_jobs_le_one (lp.nonneg p.1) (π p.1) p.2
  let M : FracBipMatching n (m * n) := ⟨ySlot, hM_nonneg, hM_job, hM_slot⟩
  let cSlot : Fin n → Fin (m * n) → ℚ := fun j idx => inst.cost (slotEquiv.symm idx).1 j
  -- Step 3: Round `M` to an injective integral matching `f : Fin n → Fin (m * n)`.
  obtain ⟨f, hfinj, hfpos, hfcost⟩ := bipartite_fractional_to_integral_matching cSlot M
  let a : Fin n → Fin m := fun j => (slotEquiv.symm (f j)).1
  let sOf : Fin n → Fin n := fun j => (slotEquiv.symm (f j)).2
  have hsupp_x : ∀ j : Fin n, 0 < lp.x (a j) j := by
    intro j
    have hp : 0 < slotMass (lp.x (a j)) (π (a j)) (sOf j) ((π (a j)).symm j) := hfpos j
    have hsum := slotMass_sum_slots_eq (lp.nonneg (a j))
      (gapLP_le_one lp.toGAPUnprunedLPSol (a j)) (π (a j)) ((π (a j)).symm j)
    have hle : slotMass (lp.x (a j)) (π (a j)) (sOf j) ((π (a j)).symm j) ≤
        ∑ s : Fin n, slotMass (lp.x (a j)) (π (a j)) s ((π (a j)).symm j) :=
      Finset.single_le_sum (fun s _ => slotMass_nonneg _ _ _ _) (Finset.mem_univ (sOf j))
    rw [hsum, Equiv.apply_symm_apply] at hle
    exact lt_of_lt_of_le hp hle
  refine ⟨a, ?_, ?_, hsupp_x⟩
  · -- Cost bound: `gapIntegralCost inst a ≤ gapLPCost inst lp.x`.
    have hslot_cost : ∑ j : Fin n, ∑ idx : Fin (m * n), cSlot j idx * M.y j idx =
        gapLPCost inst lp.x := by
      unfold gapLPCost
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j => inst.cost i j * lp.x i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp slotEquiv (fun idx => cSlot j idx * M.y j idx)]
      simp only [cSlot, M, ySlot, Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      have h := slotMass_sum_slots_eq (lp.nonneg i) (gapLP_le_one lp.toGAPUnprunedLPSol i)
        (π i) ((π i).symm j)
      simpa using congrArg (inst.cost i j * ·) h
    simpa [gapIntegralCost, cSlot, a] using hslot_cost ▸ hfcost
  · -- Per-machine load bound: `gapIntegralLoad inst a i ≤ 2 * T i`.
    intro i
    by_cases hn0 : n = 0
    · subst hn0
      have hTi : 0 ≤ T i := by simpa using lp.load_le i
      unfold gapIntegralLoad
      have hem : (Finset.univ.filter fun j : Fin 0 => a j = i) = ∅ := by
        ext j; exact j.elim0
      rw [hem, Finset.sum_empty]
      linarith
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    -- Every job `j` assigned to machine `i` maps injectively to a distinct slot `sOf j : Fin n`.
    let jobsI : Finset (Fin n) := Finset.univ.filter fun j : Fin n => a j = i
    have hs_inj : Set.InjOn sOf (jobsI : Set (Fin n)) := by
      intro j₁ hj₁ j₂ hj₂ hseq
      simp only [Finset.mem_coe, jobsI, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      apply hfinj
      apply slotEquiv.symm.injective
      exact Prod.ext (hj₁.trans hj₂.symm) hseq
    -- Partition `jobsI` into slot `0` and slots `s ≥ 1`.
    let jobsI0 : Finset (Fin n) := jobsI.filter fun j => (sOf j).1 = 0
    let jobsIpos : Finset (Fin n) := jobsI.filter fun j => 0 < (sOf j).1
    have hpart : gapIntegralLoad inst a i =
        (∑ j ∈ jobsI0, inst.proc i j) + ∑ j ∈ jobsIpos, inst.proc i j := by
      unfold gapIntegralLoad
      have hdisj : Disjoint jobsI0 jobsIpos := by
        rw [Finset.disjoint_filter]
        intro j _ h0 hp; omega
      have hunion : jobsI0 ∪ jobsIpos = jobsI := by
        ext j
        simp only [jobsI0, jobsIpos, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hz : (sOf j).1 = 0
          · exact Or.inl ⟨h, hz⟩
          · exact Or.inr ⟨h, Nat.pos_of_ne_zero hz⟩
      rw [← Finset.sum_union hdisj, hunion]
    -- Part 1: Slot `0` has at most one job `j`, which satisfies `inst.proc i j ≤ T i` by pruning.
    have h0_le : ∑ j ∈ jobsI0, inst.proc i j ≤ T i := by
      by_cases hem : jobsI0.Nonempty
      · obtain ⟨j0, hj0⟩ := hem
        have huniq : jobsI0 = {j0} := by
          ext j
          simp only [Finset.mem_singleton]
          constructor
          · intro hj
            have h1 : j ∈ jobsI := (Finset.mem_filter.mp hj).1
            have h2 : j0 ∈ jobsI := (Finset.mem_filter.mp hj0).1
            have hs1 : (sOf j).1 = 0 := (Finset.mem_filter.mp hj).2
            have hs2 : (sOf j0).1 = 0 := (Finset.mem_filter.mp hj0).2
            exact hs_inj h1 h2 (Fin.ext (hs1.trans hs2.symm))
          · rintro rfl; exact hj0
        rw [huniq, Finset.sum_singleton]
        have haj0 : a j0 = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hj0).1).2
        have hpos_x : 0 < lp.x i j0 := haj0 ▸ hsupp_x j0
        by_contra hgt
        have hzero := lp.pruned i j0 (not_le.mp hgt)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty]
        have hsum_nn : 0 ≤ ∑ j : Fin n, inst.proc i j * lp.x i j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (inst.proc_nonneg i j) (lp.nonneg i j)
        exact le_trans hsum_nn (lp.load_le i)
    -- Part 2: Every job `j ∈ jobsIpos` in slot `s ≥ 1` has `inst.proc i j ≤ slotLoad (s - 1)`.
    let slotLoad (s : Fin n) : ℚ :=
      ∑ k : Fin n, inst.proc i (π i k) * slotMass (lp.x i) (π i) s k
    have hjob_le_prev : ∀ j ∈ jobsIpos,
        inst.proc i j ≤ slotLoad ⟨(sOf j).1 - 1, by omega⟩ := by
      intro j hj
      have hjI : j ∈ jobsI := (Finset.mem_filter.mp hj).1
      have hspos : 0 < (sOf j).1 := (Finset.mem_filter.mp hj).2
      have haj : a j = i := (Finset.mem_filter.mp hjI).2
      let sprev : Fin n := ⟨(sOf j).1 - 1, by omega⟩
      have hseq : (sOf j).1 = sprev.1 + 1 := by dsimp [sprev]; omega
      have hmass_pos : 0 < slotMass (lp.x i) (π i) (sOf j) ((π i).symm j) := by
        have hp := hfpos j
        simpa [M, ySlot, a, sOf, haj] using hp
      have hfull : ∑ k' : Fin n, slotMass (lp.x i) (π i) sprev k' = 1 :=
        slotMass_sum_jobs_eq_one_of_next_pos (lp.nonneg i) (π i) hseq hmass_pos
      have hpoint : ∀ k' : Fin n,
          inst.proc i j * slotMass (lp.x i) (π i) sprev k' ≤
            inst.proc i (π i k') * slotMass (lp.x i) (π i) sprev k' := by
        intro k'
        by_cases hkp : 0 < slotMass (lp.x i) (π i) sprev k'
        · have hge := slotMass_prev_ge_next (lp.nonneg i) (hπ i) hseq hmass_pos hkp
          have heq_j : π i ((π i).symm j) = j := (π i).apply_symm_apply j
          rw [heq_j] at hge
          exact mul_le_mul_of_nonneg_right hge (le_of_lt hkp)
        · have hzero : slotMass (lp.x i) (π i) sprev k' = 0 :=
            le_antisymm (not_lt.mp hkp) (slotMass_nonneg _ _ _ _)
          rw [hzero, mul_zero, mul_zero]
      calc inst.proc i j = inst.proc i j * ∑ k' : Fin n, slotMass (lp.x i) (π i) sprev k' := by
            rw [hfull, mul_one]
        _ = ∑ k' : Fin n, inst.proc i j * slotMass (lp.x i) (π i) sprev k' := Finset.mul_sum ..
        _ ≤ ∑ k' : Fin n, inst.proc i (π i k') * slotMass (lp.x i) (π i) sprev k' :=
            Finset.sum_le_sum fun k' _ => hpoint k'
    -- Sum `slotLoad (s - 1)` over the injective image of `jobsIpos`:
    -- bounded by `∑_s slotLoad s = ∑_j p_{ij} x_{ij} ≤ T i`.
    have hpos_le : ∑ j ∈ jobsIpos, inst.proc i j ≤ T i := by
      let prevMap : Fin n → Fin n := fun j => ⟨(sOf j).1 - 1, by omega⟩
      have hprev_inj : Set.InjOn prevMap (jobsIpos : Set (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ ∈ jobsI := (Finset.mem_filter.mp hj₁).1
        have h2 : j₂ ∈ jobsI := (Finset.mem_filter.mp hj₂).1
        have hp1 : 0 < (sOf j₁).1 := (Finset.mem_filter.mp hj₁).2
        have hp2 : 0 < (sOf j₂).1 := (Finset.mem_filter.mp hj₂).2
        have hval := congrArg Fin.val heq
        dsimp only [prevMap] at hval
        exact hs_inj h1 h2 (Fin.ext (by omega))
      have hstep1 : ∑ j ∈ jobsIpos, inst.proc i j ≤ ∑ j ∈ jobsIpos, slotLoad (prevMap j) :=
        Finset.sum_le_sum hjob_le_prev
      have hstep2 : ∑ j ∈ jobsIpos, slotLoad (prevMap j) =
          ∑ s ∈ jobsIpos.image prevMap, slotLoad s :=
        (Finset.sum_image hprev_inj).symm
      have hstep3 : ∑ s ∈ jobsIpos.image prevMap, slotLoad s ≤ ∑ s : Fin n, slotLoad s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
          Finset.sum_nonneg fun k _ =>
            mul_nonneg (inst.proc_nonneg i (π i k)) (slotMass_nonneg _ _ _ _)
      have hstep4 : ∑ s : Fin n, slotLoad s = ∑ j : Fin n, inst.proc i j * lp.x i j := by
        dsimp only [slotLoad]
        rw [Finset.sum_comm]
        have hinner : ∀ k : Fin n,
            ∑ s : Fin n, inst.proc i (π i k) * slotMass (lp.x i) (π i) s k =
              inst.proc i (π i k) * lp.x i (π i k) := by
          intro k
          rw [← Finset.mul_sum,
            slotMass_sum_slots_eq (lp.nonneg i) (gapLP_le_one lp.toGAPUnprunedLPSol i) (π i) k]
        simp_rw [hinner]
        exact Equiv.sum_comp (π i) (fun j => inst.proc i j * lp.x i j)
      calc ∑ j ∈ jobsIpos, inst.proc i j
          ≤ ∑ s : Fin n, slotLoad s := le_trans hstep1 (hstep2 ▸ hstep3)
        _ = ∑ j : Fin n, inst.proc i j * lp.x i j := hstep4
        _ ≤ T i := lp.load_le i
    linarith

/-! ## Section 4: `100×` Unpruned GAP Blowup Counterexample & Cost-Load Tradeoff -/

/-- Parametric unpruned-blowup GAP instance on `K` machines and `1` job: every machine has
processing time `K` and cost `0` under target capacity `T ≡ 1`. -/
def unprunedBlowupGAPInst (K : ℕ) : GAPInst K 1 where
  cost _ _ := 0
  proc _ _ := (K : ℚ)
  cost_nonneg _ _ := le_rfl
  proc_nonneg _ _ := Nat.cast_nonneg K

/-- **Parametric `K×` Unpruned Blowup Theorem (`unpruned_gap_parametric_K_blowup`):**
For every `K ≥ 2`:
1. The unpruned LP at capacity `T ≡ 1` is feasible with cost `0` (`x_{i, 0} = 1 / K`);
2. The pruned Shmoys–Tardos LP at `T ≡ 1` is **infeasible** (`IsEmpty`);
3. Every integral assignment suffers load `K = K * T_{a 0}` on its chosen machine. -/
theorem unpruned_gap_parametric_K_blowup {K : ℕ} (hK : 2 ≤ K) :
    (∃ lp : GAPUnprunedLPSol (unprunedBlowupGAPInst K) (fun _ => 1),
      gapLPCost (unprunedBlowupGAPInst K) lp.x = 0) ∧
    IsEmpty (GAPPrunedLPSol (unprunedBlowupGAPInst K) (fun _ => 1)) ∧
    (∀ a : Fin 1 → Fin K, gapIntegralLoad (unprunedBlowupGAPInst K) a (a 0) = (K : ℚ)) := by
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hKne : (K : ℚ) ≠ 0 := ne_of_gt hKpos
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨fun _ _ => 1 / (K : ℚ), fun _ _ => by positivity, ?_, ?_⟩, ?_⟩
    · intro j
      simp [Finset.sum_const, nsmul_eq_mul, hKne]
    · intro i
      simp [unprunedBlowupGAPInst, hKne]
    · simp [gapLPCost, unprunedBlowupGAPInst]
  · refine ⟨fun lp => ?_⟩
    have hzero : ∀ i : Fin K, lp.x i 0 = 0 := by
      intro i
      apply lp.pruned i 0
      simp only [unprunedBlowupGAPInst]
      exact_mod_cast (by omega : 1 < K)
    have hsum : ∑ i : Fin K, lp.x i 0 = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith [lp.assign 0]
  · intro a
    unfold gapIntegralLoad unprunedBlowupGAPInst
    have hfilt : Finset.univ.filter (fun j : Fin 1 => a j = a 0) = {0} := by
      ext j
      fin_cases j
      simp
    rw [hfilt, Finset.sum_singleton]

/-- **Concrete `100×` Unpruned GAP Blowup Counterexample (`unpruned_gap_100x_blowup_witness`):**
Specializes `unpruned_gap_parametric_K_blowup` to `K = 100`: the unpruned LP achieves capacity `1`
and cost `0`, the pruned LP rejects infeasibility, and every integral assignment incurs load `100`. -/
theorem unpruned_gap_100x_blowup_witness :
    (∃ lp : GAPUnprunedLPSol (unprunedBlowupGAPInst 100) (fun _ => 1),
      gapLPCost (unprunedBlowupGAPInst 100) lp.x = 0) ∧
    IsEmpty (GAPPrunedLPSol (unprunedBlowupGAPInst 100) (fun _ => 1)) ∧
    (∀ a : Fin 1 → Fin 100, gapIntegralLoad (unprunedBlowupGAPInst 100) a (a 0) = 100) := by
  simpa using unpruned_gap_parametric_K_blowup (K := 100) (by omega)

/-- Cost-vs-load `100×` tradeoff GAP instance on `101` machines (`100` zero-cost slow machines
with `p = 100, c = 0` and `1` fast expensive machine `100` with `p = 1, c = M`). -/
def unprunedCostTradeoffInst (M : ℕ) : GAPInst 101 1 where
  cost i _ := if i.1 = 100 then (M : ℚ) else 0
  proc i _ := if i.1 = 100 then 1 else 100
  cost_nonneg i _ := by split_ifs <;> positivity
  proc_nonneg i _ := by split_ifs <;> norm_num

/-- **Unpruned Cost-vs-Load `100×` Separation (`unpruned_gap_cost_load_tradeoff`):**
On `unprunedCostTradeoffInst M` (`T ≡ 1`), the unpruned LP achieves cost `0` and capacity `1`,
while the pruned LP forces cost `M`, and every integral assignment either pays cost `M` or
incurs `100×` load (`100` vs. capacity `1`). -/
theorem unpruned_gap_cost_load_tradeoff (M : ℕ) :
    (∃ lp : GAPUnprunedLPSol (unprunedCostTradeoffInst M) (fun _ => 1),
      gapLPCost (unprunedCostTradeoffInst M) lp.x = 0) ∧
    (∀ lp : GAPPrunedLPSol (unprunedCostTradeoffInst M) (fun _ => 1),
      gapLPCost (unprunedCostTradeoffInst M) lp.x = (M : ℚ)) ∧
    (∀ a : Fin 1 → Fin 101,
      gapIntegralCost (unprunedCostTradeoffInst M) a = (M : ℚ) ∨
      gapIntegralLoad (unprunedCostTradeoffInst M) a (a 0) = 100) := by
  refine ⟨?_, ?_, ?_⟩
  · let x0 : Fin 101 → Fin 1 → ℚ := fun i _ => if i.1 = 100 then 0 else (1 : ℚ) / 100
    refine ⟨⟨x0, fun i _ => by dsimp [x0]; split_ifs <;> norm_num, ?_, ?_⟩, ?_⟩
    · intro j
      have hsum : ∑ i : Fin 101, x0 i j =
          (∑ _i : Fin 100, ((1 : ℚ) / 100)) + (0 : ℚ) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : x0 (Fin.last 100) j = 0 := by simp [x0]
        have hcast : ∀ i : Fin 100, x0 i.castSucc j = (1 : ℚ) / 100 := by
          intro i
          have hne : i.1 ≠ 100 := ne_of_lt i.isLt
          simp [x0, hne]
        simp_rw [hcast]
        rw [hlast]
      rw [hsum]
      norm_num
    · intro i
      dsimp only [unprunedCostTradeoffInst, x0]
      split_ifs <;> norm_num
    · unfold gapLPCost unprunedCostTradeoffInst
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [x0]
      split_ifs <;> simp
  · intro lp
    have hzero : ∀ i : Fin 101, i ≠ Fin.last 100 → lp.x i 0 = 0 := by
      intro i hne
      have hval : i.1 ≠ 100 := fun h => hne (Fin.ext h)
      apply lp.pruned i 0
      simp [unprunedCostTradeoffInst, hval]
    have hlast1 : lp.x (Fin.last 100) 0 = 1 := by
      have h := lp.assign 0
      rw [Finset.sum_eq_single (Fin.last 100) (fun i _ hne => hzero i hne) (by simp)] at h
      exact h
    unfold gapLPCost
    rw [Finset.sum_eq_single (Fin.last 100)]
    · rw [Fin.sum_univ_one, hlast1]
      simp [unprunedCostTradeoffInst]
    · intro i _ hne
      rw [Fin.sum_univ_one, hzero i hne, mul_zero]
    · simp
  · intro a
    by_cases h : (a 0).1 = 100
    · left
      simp [gapIntegralCost, unprunedCostTradeoffInst, h]
    · right
      unfold gapIntegralLoad unprunedCostTradeoffInst
      have hfilt : Finset.univ.filter (fun j : Fin 1 => a j = a 0) = {0} := by
        ext j; fin_cases j; simp
      rw [hfilt, Finset.sum_singleton]
      simp [h]

/-! ## Section 5: Strong `NP`-Completeness Discharging `GeneralizedAssignmentWanted.lean` -/

/-- Exact discrete `GAP` instance tuple `(R, C, c, K)` matching `atlas-lean`'s
`GeneralizedAssignmentDefs.lean`: resource matrix `R`, cost matrix `C`, machine capacities `c`,
and total cost bound `K`. -/
abbrev DiscreteGAPInst := List (List ℕ) × List (List ℕ) × List ℕ × ℕ

/-- Well-formedness of a `DiscreteGAPInst` `(R, C, c, K)`: `R` and `C` have equal row counts
(jobs), and every row of `R` and `C` has length equal to `c.length` (machines). -/
def DiscreteGAPWellFormed (i : DiscreteGAPInst) : Prop :=
  (∀ row ∈ i.1, row.length = i.2.2.1.length) ∧
  (∀ row ∈ i.2.1, row.length = i.2.2.1.length) ∧
  i.1.length = i.2.1.length

/-- Feasibility predicate for `DiscreteGAPInst`, matching `GeneralizedAssignmentFeasible`:
there exists a job-to-machine assignment list respecting every machine capacity and total cost `≤ K`. -/
def DiscreteGAPFeasible (i : DiscreteGAPInst) : Prop :=
  ∃ assign : List ℕ, assign.length = i.1.length ∧
    (∀ j < i.1.length, assign.getD j 0 < i.2.2.1.length) ∧
    (∀ m < i.2.2.1.length,
      (Finset.range i.1.length).sum (fun j =>
        if assign.getD j 0 = m then (i.1.getD j []).getD m 0 else 0) ≤
        i.2.2.1.getD m 0) ∧
    (Finset.range i.1.length).sum
      (fun j => (i.2.1.getD j []).getD (assign.getD j 0) 0) ≤ i.2.2.2

/-- Polynomial-time executable `NP` certificate verifier for `DiscreteGAPFeasible`. -/
def checkDiscreteGAPAssign (i : DiscreteGAPInst) (assign : List ℕ) : Bool :=
  decide (assign.length = i.1.length) &&
  (List.range i.1.length).all (fun j => decide (assign.getD j 0 < i.2.2.1.length)) &&
  (List.range i.2.2.1.length).all (fun m =>
    decide ((Finset.range i.1.length).sum (fun j =>
      if assign.getD j 0 = m then (i.1.getD j []).getD m 0 else 0) ≤ i.2.2.1.getD m 0)) &&
  decide ((Finset.range i.1.length).sum
    (fun j => (i.2.1.getD j []).getD (assign.getD j 0) 0) ≤ i.2.2.2)

/-- Soundness and completeness of the polynomial-time `NP` verifier `checkDiscreteGAPAssign`. -/
theorem checkDiscreteGAPAssign_eq_true_iff (i : DiscreteGAPInst) :
    (∃ assign : List ℕ, checkDiscreteGAPAssign i assign = true) ↔ DiscreteGAPFeasible i := by
  unfold checkDiscreteGAPAssign DiscreteGAPFeasible
  constructor
  · rintro ⟨assign, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    exact ⟨assign, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨assign, hlen, hlt, hcap, hcost⟩
    refine ⟨assign, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    exact ⟨⟨⟨hlen, hlt⟩, hcap⟩, hcost⟩

/-- Canonical polynomial-time reduction `3-PARTITION → DiscreteGAP`:
for `inst : ThreePartInst`, creates `inst.m` machines of capacity `inst.B` and `3 * inst.m` jobs
where job `j` has resource consumption `inst.weights[j]` and unit cost `1` on every machine,
with cost bound `K = 3 * inst.m`. -/
def reduce3PartToDiscreteGAP (inst : ThreePartInst) : DiscreteGAPInst :=
  (inst.weights.map (fun a => List.replicate inst.m a),
   List.replicate (3 * inst.m) (List.replicate inst.m 1),
   List.replicate inst.m inst.B,
   3 * inst.m)

/-- Well-formedness of `reduce3PartToDiscreteGAP inst` for every `ThreePartInst`. -/
theorem reduce3PartToDiscreteGAP_wellFormed (inst : ThreePartInst) :
    DiscreteGAPWellFormed (reduce3PartToDiscreteGAP inst) := by
  unfold DiscreteGAPWellFormed reduce3PartToDiscreteGAP
  refine ⟨?_, ?_, ?_⟩
  · intro row hrow
    simp only [List.mem_map] at hrow
    rcases hrow with ⟨a, _, rfl⟩
    simp
  · intro row hrow
    simp only [List.mem_replicate] at hrow
    rw [hrow.2]
    simp
  · simp [inst.hlen]

/-- Helper: `List.getD` on `List.replicate` inside bounds. -/
private theorem getD_replicate_of_lt {α : Type*} (n : ℕ) (x d : α) {k : ℕ} (hk : k < n) :
    (List.replicate n x).getD k d = x := by
  simp [List.getD, hk]

/-- Helper: `List.getD` on `List.map` inside bounds. -/
private theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (d : β) {k : ℕ}
    (hk : k < l.length) :
    (l.map f).getD k d = f l[k] := by
  simp [List.getD, hk]

/-- Exact equivalence `ThreePartYes inst ↔ DiscreteGAPFeasible (reduce3PartToDiscreteGAP inst)`
for every well-formed `ThreePartInst`. -/
theorem reduce3PartToDiscreteGAP_iff (inst : ThreePartInst) (hwf : ThreePartWellFormed inst) :
    ThreePartYes inst ↔ DiscreteGAPFeasible (reduce3PartToDiscreteGAP inst) := by
  have hlenR : (reduce3PartToDiscreteGAP inst).1.length = 3 * inst.m := by
    simp [reduce3PartToDiscreteGAP, inst.hlen]
  have hlenC : (reduce3PartToDiscreteGAP inst).2.2.1.length = inst.m := by
    simp [reduce3PartToDiscreteGAP]
  constructor
  · rintro ⟨assign, hbin⟩
    refine ⟨List.ofFn (fun j : Fin (3 * inst.m) => (assign j).1), ?_, ?_, ?_, ?_⟩
    · simp [hlenR]
    · intro j hj
      rw [hlenR] at hj
      rw [hlenC]
      have hget : (List.ofFn (fun j' : Fin (3 * inst.m) => (assign j').1)).getD j 0 =
          (assign ⟨j, hj⟩).1 := by
        simp [List.getD, hj]
      rw [hget]
      exact (assign ⟨j, hj⟩).isLt
    · intro b hb
      rw [hlenC] at hb
      rw [hlenR]
      have hcap_b : (reduce3PartToDiscreteGAP inst).2.2.1.getD b 0 = inst.B :=
        getD_replicate_of_lt inst.m inst.B 0 hb
      rw [hcap_b]
      have hsum_eq : (Finset.range (3 * inst.m)).sum (fun j =>
          if (List.ofFn (fun j' : Fin (3 * inst.m) => (assign j').1)).getD j 0 = b then
            ((reduce3PartToDiscreteGAP inst).1.getD j []).getD b 0
          else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = ⟨b, hb⟩),
            inst.weights[i.1]'(inst.hlen.symm ▸ i.2) := by
        rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgetA : (List.ofFn (fun j' : Fin (3 * inst.m) => (assign j').1)).getD j.1 0 =
            (assign j).1 := by
          simp [List.getD, j.isLt]
        have hgetR : ((reduce3PartToDiscreteGAP inst).1.getD j.1 []).getD b 0 =
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) := by
          dsimp only [reduce3PartToDiscreteGAP]
          rw [getD_map_of_lt inst.weights _ [] (inst.hlen.symm ▸ j.2)]
          exact getD_replicate_of_lt inst.m _ 0 hb
        rw [hgetA, hgetR]
        have hiff : (assign j).1 = b ↔ assign j = ⟨b, hb⟩ := by
          constructor
          · intro h; exact Fin.ext h
          · intro h; exact congrArg Fin.val h
        by_cases hc : assign j = ⟨b, hb⟩
        · simp only [hc, ↓reduceIte]
        · have hnc : (assign j).1 ≠ b := fun h => hc (hiff.mp h)
          simp only [hc, hnc, ↓reduceIte]
      rw [hsum_eq, hbin ⟨b, hb⟩]
    · rw [hlenR]
      have hcost_le : (Finset.range (3 * inst.m)).sum (fun j =>
          ((reduce3PartToDiscreteGAP inst).2.1.getD j []).getD
            ((List.ofFn (fun j' : Fin (3 * inst.m) => (assign j').1)).getD j 0) 0) ≤
          (Finset.range (3 * inst.m)).sum (fun _ => 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < 3 * inst.m := Finset.mem_range.mp hj
        dsimp only [reduce3PartToDiscreteGAP]
        rw [getD_replicate_of_lt (3 * inst.m) _ [] hjlt]
        have hgetA : (List.ofFn (fun j' : Fin (3 * inst.m) => (assign j').1)).getD j 0 =
            (assign ⟨j, hjlt⟩).1 := by
          simp [List.getD, hjlt]
        rw [hgetA, getD_replicate_of_lt inst.m 1 0 (assign ⟨j, hjlt⟩).isLt]
      simpa [reduce3PartToDiscreteGAP] using hcost_le
  · rintro ⟨assign, hlenA, hltA, hcapA, _⟩
    rw [hlenR] at hlenA hltA hcapA
    rw [hlenC] at hltA hcapA
    let f : Fin (3 * inst.m) → Fin inst.m := fun j => ⟨assign.getD j.1 0, hltA j.1 j.2⟩
    have hbin_le : ∀ b : Fin inst.m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => f i = b),
          inst.weights[i.1]'(inst.hlen.symm ▸ i.2) ≤ inst.B := by
      intro b
      have hcb := hcapA b.1 b.2
      have hcap_b : (reduce3PartToDiscreteGAP inst).2.2.1.getD b.1 0 = inst.B :=
        getD_replicate_of_lt inst.m inst.B 0 b.2
      rw [hcap_b] at hcb
      have hsum_eq : (Finset.range (3 * inst.m)).sum (fun j =>
          if assign.getD j 0 = b.1 then
            ((reduce3PartToDiscreteGAP inst).1.getD j []).getD b.1 0
          else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => f i = b),
            inst.weights[i.1]'(inst.hlen.symm ▸ i.2) := by
        rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgetR : ((reduce3PartToDiscreteGAP inst).1.getD j.1 []).getD b.1 0 =
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) := by
          dsimp only [reduce3PartToDiscreteGAP]
          rw [getD_map_of_lt inst.weights _ [] (inst.hlen.symm ▸ j.2)]
          exact getD_replicate_of_lt inst.m _ 0 b.2
        rw [hgetR]
        have hiff : assign.getD j.1 0 = b.1 ↔ f j = b := by
          constructor
          · intro h; exact Fin.ext h
          · intro h; exact congrArg Fin.val h
        by_cases hc : f j = b
        · simp only [hc, hiff.mpr hc, ↓reduceIte]
        · have hnc : assign.getD j.1 0 ≠ b.1 := fun h => hc (hiff.mp h)
          simp only [hc, hnc, ↓reduceIte]
      rwa [← hsum_eq]
    -- Total sum of all bins equals `inst.weights.sum = inst.m * inst.B`, forcing equality in every bin!
    have htotal : ∑ b : Fin inst.m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => f i = b),
          inst.weights[i.1]'(inst.hlen.symm ▸ i.2) = inst.m * inst.B := by
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := f) (fun _ _ => Finset.mem_univ _)
        (fun i : Fin (3 * inst.m) => inst.weights[i.1]'(inst.hlen.symm ▸ i.2)))
      rw [hfib]
      have hlist : ∑ i : Fin (3 * inst.m), inst.weights[i.1]'(inst.hlen.symm ▸ i.2) =
          inst.weights.sum := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [inst.hlen]) fun k hk1 hk2 => ?_
        simp
      rw [hlist, hwf.2]
    refine ⟨f, fun b => ?_⟩
    by_contra hne
    have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => f i = b),
        inst.weights[i.1]'(inst.hlen.symm ▸ i.2) < inst.B :=
      lt_of_le_of_ne (hbin_le b) hne
    have hstrict : ∑ b' : Fin inst.m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => f i = b'),
          inst.weights[i.1]'(inst.hlen.symm ▸ i.2) <
        ∑ _b' : Fin inst.m, inst.B :=
      Finset.sum_lt_sum (fun b' _ => hbin_le b') ⟨b, Finset.mem_univ b, hlt⟩
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hstrict
    omega

/-- End-to-end polynomial-time reduction `3-SAT → DiscreteGAP` composing Garey–Johnson '78
`reduce3SATTo3Part` with `reduce3PartToDiscreteGAP`. -/
def reduce3SATToDiscreteGAP (φ : Formula3SAT) : DiscreteGAPInst :=
  reduce3PartToDiscreteGAP (reduce3SATTo3Part φ)

/-- **Strong `NP`-Completeness Reduction for Generalized Assignment
(`gj79_generalized_assignment_np_complete_reduction`):**
Discharges the combinatorial `NP`-completeness reduction core of `GeneralizedAssignmentWanted.lean`:
1. Exact equivalence `Satisfiable3SAT φ ↔ DiscreteGAPFeasible (reduce3SATToDiscreteGAP φ)`;
2. Every output instance satisfies `DiscreteGAPWellFormed`;
3. Polynomial job count (`≤ 72 * φ.size^4 + 10`), machine count (`≤ 24 * φ.size^4 + 4`), and
   polynomial numerical entries (`≤ 161 * (36 * φ.size^4)^4 + 161`);
4. Paired with polynomial-time decidable `NP` verifier `checkDiscreteGAPAssign_eq_true_iff`. -/
theorem gj79_generalized_assignment_np_complete_reduction (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ DiscreteGAPFeasible (reduce3SATToDiscreteGAP φ)) ∧
    DiscreteGAPWellFormed (reduce3SATToDiscreteGAP φ) ∧
    (reduce3SATToDiscreteGAP φ).1.length ≤ 72 * φ.size ^ 4 + 10 ∧
    (reduce3SATToDiscreteGAP φ).2.2.1.length ≤ 24 * φ.size ^ 4 + 4 ∧
    (∀ b ∈ (reduce3SATToDiscreteGAP φ).2.2.1, b ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161) := by
  have hgj := gj78_3sat_to_3partition_poly_val φ
  refine ⟨hgj.1.trans (reduce3PartToDiscreteGAP_iff _ hgj.2.1),
    reduce3PartToDiscreteGAP_wellFormed _, ?_, ?_, ?_⟩
  · have hlen : (reduce3SATToDiscreteGAP φ).1.length = 3 * (reduce3SATTo3Part φ).m := by
      simp [reduce3SATToDiscreteGAP, reduce3PartToDiscreteGAP, (reduce3SATTo3Part φ).hlen]
    have hbl : 3 * (reduce3SATTo3Part φ).m + 1 ≤ 72 * φ.size ^ 4 + 10 := hgj.2.2.1
    omega
  · have hlen : (reduce3SATToDiscreteGAP φ).2.2.1.length = (reduce3SATTo3Part φ).m := by
      simp [reduce3SATToDiscreteGAP, reduce3PartToDiscreteGAP]
    have hbl : 3 * (reduce3SATTo3Part φ).m + 1 ≤ 72 * φ.size ^ 4 + 10 := hgj.2.2.1
    omega
  · intro b hb
    simp only [reduce3SATToDiscreteGAP, reduce3PartToDiscreteGAP, List.mem_replicate] at hb
    rw [hb.2]
    have hB : (reduce3SATTo3Part φ).B ≤ threePartProblem.maxVal (reduce3SATTo3Part φ) :=
      le_max_left _ _
    exact le_trans hB hgj.2.2.2

/-- Concrete `2`-machine, `3`-job `DiscreteGAPInst` witness verifying `checkDiscreteGAPAssign`
by kernel `decide`. -/
def concreteGAPWitness : DiscreteGAPInst :=
  ([[2, 3], [3, 2], [2, 2]], [[1, 4], [4, 1], [2, 2]], [4, 4], 4)

/-- Kernel-checked `decide` verification of `concreteGAPWitness` (`assign = [0, 1, 0]` achieves
loads `[4, 2] ≤ [4, 4]` and cost `1 + 1 + 2 = 4 ≤ 4`). -/
theorem concreteGAPWitness_verified :
    DiscreteGAPWellFormed concreteGAPWitness ∧
    checkDiscreteGAPAssign concreteGAPWitness [0, 1, 0] = true := by
  constructor
  · simp [DiscreteGAPWellFormed, concreteGAPWitness]
  · decide

end PNP.ShmoysTardosGAPBicriteriaRoundingCore
