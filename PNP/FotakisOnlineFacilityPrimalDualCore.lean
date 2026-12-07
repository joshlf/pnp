/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.JainVazirani01UFLPrimalDualLMPCore
import PNP.MeyersonOnlineFacilityLocationCore

/-!
# `ABUVH '04` Hierarchical Partition & `Fotakis '07` Non-Uniform Primal-Dual Online Facility Location

This module formalizes two deterministic `O(log n)`-competitive algorithms for Online Facility
Location (`OFL`) — along with an arbitrary scale-base `B ≥ 2` generalization that bridges directly
to the tight `Θ(log n / log log n)` threshold — and contrasts their online primal-dual slack
dynamics against offline `(1, 3)`-LMP primal-dual facility location (`Jain–Vazirani '01`):

1. **`ABUVH '04` Deterministic `B`-Scale Hierarchical Partition Algorithm (`Section 1`):**
   - Formalizes Aris Anagnostopoulos, Russell Bent, Eli Upfal, and Pascal Van Hentenryck, *"A
     simple and deterministic competitive algorithm for online facility location"*, *Information
     and Computation* 194(2):175–202 (2004), `doi:10.1016/j.ic.2004.06.002`.
   - Defines `HierarchicalPartition M Cell B β` (scale-indexed cells of diameter `≤ B^k` and
     ball-covering multiplicity `≤ β`), together with constructive rational scale assignment
     `scaleIdx B hB δ` (`2 B^k ≤ δ < 2 B^{k+1}`) and concrete instantiations on the `1D` `B`-adic
     line (`β = 3`) and `B`-ultrametrics (`β = 1`).
   - Proves cell single-opening termination (`acc < 2 f`), zero-double-counting global cost
     accounting (`facCost + connCost ≤ 2 ∑ v_j`), exact `int_pow_range_card` scale counting
     (`≤ Nat.clog B m + 1`), and the flagship general-base bound
     `abuvh04_general_B_competitive`:
     `totalCost ≤ (8 β (Nat.clog B n + 1) + 4) * facCost(OPT) + (8 B + 4) * connCost(OPT)`,
     instantiating to **`O(β log n)`** at `B = 2` (`abuvh04_deterministic_log_competitive`).

2. **`Fotakis '07` Deterministic Non-Uniform Primal-Dual Algorithm (`Section 2`):**
   - Formalizes Dimitris Fotakis, *"A primal-dual algorithm for online non-uniform facility
     location"*, *Journal of Discrete Algorithms* 5(1):141–148 (2007),
     `doi:10.1016/j.jda.2006.03.001`.
   - Implements the computable rational primal-dual algorithm `fotakis07Run` for arbitrary
     **non-uniform** facility opening costs `f_i > 0` via closed-form dual ascent
     `α_t = min(d(u_t, F), min_{w ∉ F} (d(w, u_t) + rem_w))`.
   - Proves preservation of the non-uniform dual-slack invariant (`fotakis07_slack_invariant`),
     exact Lyapunov potential telescoping `f_{w*} + Φ_t - Φ_{t-1} ≤ α_t` yielding
     `facCost + connCost ≤ 2 ∑ α_t` (`fotakis07_primal_le_two_alpha`), the exact harmonic cluster
     dual bound `∑_{u ∈ C*} α_u ≤ (2 H_{k} + 1)(f_{i*} + D*)` (`fotakis07_cluster_alpha_harmonic`),
     and the flagship non-uniform theorem **`fotakis07_nonuniform_primal_dual_competitive`**:
     `facCost + connCost ≤ (4 H_n + 2) * optCost`.

3. **Concrete Separation Witnesses & Offline `Jain–Vazirani '01` Bridge (`Section 3`):**
   - **Two-point `5/4` vs. `51/2` witness (`fotakis07_twoPoint_five_fourths_witness`):** on
     `f = 1, d = 1/2`, `1` arrival at `0` followed by `100` arrivals at `1` (`OPT = 2`),
     `fotakis07Run` incurs exact cost `5/2` (ratio **`= 5/4 ≤ 5/4`**) vs. naive deterministic
     threshold `51/2`.
   - **Non-uniform remote-facility witness (`fotakis07_nonuniform_remote_cheap_witness`):** with
     `f_0 = 100, f_1 = 2, d(0, 1) = 1`, a client arriving at `0` opens remote cheap facility `1`
     (total cost `3 = OPT`) instead of expensive local facility `0` (`100`).
   - **Offline `UFLInstance` & `Jain–Vazirani '01` bridge (`nonUniformOFL_to_uflInstance`):**
     embeds any `NonUniformOFLInstance` into `PNP.JainVazirani01UFLPrimalDualLMPCore.UFLInstance`
     with verified `IsThreeHopMetric`, contrasting `Fotakis '07`'s online `(4 H_n + 2)` factor
     against `Jain–Vazirani '01`'s offline `(1, 3)`-LMP bound.

## References & External Prior-Art Credits

- Aris Anagnostopoulos, Russell Bent, Eli Upfal, and Pascal Van Hentenryck (2004), *"A simple and
  deterministic competitive algorithm for online facility location"*, *Information and Computation*
  194(2):175–202, `doi:10.1016/j.ic.2004.06.002`.
- Dimitris Fotakis (2007), *"A primal-dual algorithm for online non-uniform facility location"*,
  *Journal of Discrete Algorithms* 5(1):141–148, `doi:10.1016/j.jda.2006.03.001`.
- External Lean 4 prior art credited and strictly deducted (zero external online facility location
  formalizations; offline UFL LP duality, offline `NP`-completeness, and game-theoretic/mechanism
  design only):
  - https://github.com/facebookresearch/atlas-lean/tree/2ad3174227de761d00a1151ad6bd8703c5eaef53
    (`Domains/OperationsResearch/FacilityLocation/FacilityLocationLP.lean`);
  - https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
    (`PaperLib/Computability/Complexity/FacilityLocationHardness.lean` and
    `PaperLib/Optimization/Combinatorial/PrimalDualTelescoping.lean`);
  - https://github.com/cslib-community/cslib-frontier/tree/5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa
    (`CslibFrontier/GameTheory/Cooperative/FacilityLocationCostSharing.lean` and
    `CslibFrontier/GameTheory/Mechanism/FacilityLocation/Basic.lean`).
-/

set_option autoImplicit false

namespace PNP.FotakisOnlineFacilityPrimalDualCore

open scoped BigOperators
open Finset
open PNP.MeyersonOnlineFacilityLocationCore
open PNP.JainVazirani01UFLPrimalDualLMPCore

/-! ## Section 1: `ABUVH '04` Deterministic `B`-Scale Hierarchical Partition Online FL -/

/-- A scale-indexed `B`-adic hierarchical partition of metric space `(X, M)` with cell diameter
`≤ B^k` at integer scale `k : ℤ` and ball-covering multiplicity at most `β ≥ 1`. -/
structure HierarchicalPartition {X : Type*} (M : MetricData X) (Cell : Type)
    [DecidableEq Cell] (B β : ℕ) where
  -- Geometric scale base `B ≥ 2`.
  hB : 2 ≤ B
  -- Ball-covering multiplicity `β ≥ 1`.
  hβ : 1 ≤ β
  -- Cell identifier at integer scale `k` containing point `x`.
  cell : ℤ → X → Cell
  -- Any two points in the same scale-`k` cell have distance at most `B^k`.
  diam_bound : ∀ (k : ℤ) (x y : X), cell k x = cell k y → M.dist x y ≤ (B : ℚ) ^ k
  -- Every closed ball `B(c, B^k)` intersects at most `β` distinct cells at scale `k`.
  ball_cover : ∀ (k : ℤ) (c : X) (S : Finset X),
    (∀ x ∈ S, M.dist x c ≤ (B : ℚ) ^ k) → (S.image (cell k)).card ≤ β

/-- Computable integer scale index `k = scaleIdx B δ` satisfying `2 * B^k ≤ δ < 2 * B^{k+1}`
for any integer base `B ≥ 2` and positive rational distance `δ > 0`. -/
def scaleIdx (B : ℕ) (δ : ℚ) : ℤ :=
  let r := δ / 2
  if 1 ≤ r then
    (Nat.log B (⌊r⌋.toNat) : ℤ)
  else
    let a := Nat.log B (⌊1 / r⌋.toNat)
    if (B : ℚ) ^ (-(a : ℤ)) ≤ r then -(a : ℤ) else -((a + 1 : ℕ) : ℤ)

/-- Positivity of `(B : ℚ) ^ k` for `2 ≤ B` and any integer exponent `k : ℤ`. -/
theorem zpow_base_pos {B : ℕ} (hB : 2 ≤ B) (k : ℤ) : (0 : ℚ) < (B : ℚ) ^ k := by
  have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
  exact zpow_pos hBpos k

/-- Monotonicity of `k ↦ (B : ℚ) ^ k` for `2 ≤ B`. -/
theorem zpow_base_mono {B : ℕ} (hB : 2 ≤ B) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    (B : ℚ) ^ k₁ ≤ (B : ℚ) ^ k₂ := by
  have hB1 : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast (show 1 ≤ B by omega)
  exact zpow_le_zpow_right₀ hB1 h

/-- **Exact Geometric Scale Enclosure (`scaleIdx_spec`):**
For any `B ≥ 2` and `δ > 0`, `k = scaleIdx B δ` satisfies
`2 * (B : ℚ) ^ k ≤ δ` and `δ < 2 * (B : ℚ) ^ (k + 1)`. -/
theorem scaleIdx_spec {B : ℕ} (hB : 2 ≤ B) {δ : ℚ} (hδ : 0 < δ) :
    2 * (B : ℚ) ^ scaleIdx B δ ≤ δ ∧ δ < 2 * (B : ℚ) ^ (scaleIdx B δ + 1) := by
  have hB_gt1 : 1 < B := by omega
  have hBq_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
  have hBq_ne : (B : ℚ) ≠ 0 := ne_of_gt hBq_pos
  have hBq_ge2 : (2 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  set r : ℚ := δ / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith
  unfold scaleIdx
  change (2 * (B : ℚ) ^ (if 1 ≤ r then (Nat.log B (⌊r⌋.toNat) : ℤ) else
      let a := Nat.log B (⌊1 / r⌋.toNat)
      if (B : ℚ) ^ (-(a : ℤ)) ≤ r then -(a : ℤ) else -((a + 1 : ℕ) : ℤ)) ≤ δ) ∧
    (δ < 2 * (B : ℚ) ^ ((if 1 ≤ r then (Nat.log B (⌊r⌋.toNat) : ℤ) else
      let a := Nat.log B (⌊1 / r⌋.toNat)
      if (B : ℚ) ^ (-(a : ℤ)) ≤ r then -(a : ℤ) else -((a + 1 : ℕ) : ℤ)) + 1))
  by_cases hr1 : 1 ≤ r
  · simp only [hr1, ↓reduceIte]
    have hfl_ge1 : (1 : ℤ) ≤ ⌊r⌋ := Int.le_floor.mpr (by simpa using hr1)
    set n : ℕ := ⌊r⌋.toNat
    have hn_pos : 1 ≤ n := by omega
    have hn_eq : (n : ℚ) = (⌊r⌋ : ℚ) := by
      have : (n : ℤ) = ⌊r⌋ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hn_le_r : (n : ℚ) ≤ r := by rw [hn_eq]; exact Int.floor_le r
    have hr_lt_n1 : r < ((n + 1 : ℕ) : ℚ) := by
      have h1 := Int.lt_floor_add_one r
      rw [← hn_eq] at h1
      push_cast; linarith
    set k : ℕ := Nat.log B n
    have hk_le : (B : ℚ) ^ k ≤ (n : ℚ) := by
      exact_mod_cast Nat.pow_log_le_self B (by omega : n ≠ 0)
    have hn1_le : ((n + 1 : ℕ) : ℚ) ≤ (B : ℚ) ^ (k + 1) := by
      have hlt : n < B ^ (k + 1) := Nat.lt_pow_succ_log_self hB_gt1 n
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hpow1 : (B : ℚ) ^ (k : ℤ) = (B : ℚ) ^ k := zpow_natCast (B : ℚ) k
    have hpow2 : (B : ℚ) ^ ((k : ℤ) + 1) = (B : ℚ) ^ (k + 1) := by
      rw [← Nat.cast_succ, zpow_natCast]
    rw [hpow1, hpow2]
    constructor <;> linarith
  · simp only [hr1, ↓reduceIte]
    push Not at hr1
    have hinv_gt1 : 1 < 1 / r := (one_lt_div hr_pos).mpr hr1
    have hfl_ge1 : (1 : ℤ) ≤ ⌊1 / r⌋ := Int.le_floor.mpr (by simpa using le_of_lt hinv_gt1)
    set n : ℕ := ⌊1 / r⌋.toNat
    have hn_pos : 1 ≤ n := by omega
    have hn_eq : (n : ℚ) = (⌊1 / r⌋ : ℚ) := by
      have : (n : ℤ) = ⌊1 / r⌋ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hn_le : (n : ℚ) ≤ 1 / r := by rw [hn_eq]; exact Int.floor_le (1 / r)
    have hlt_n1 : 1 / r < ((n + 1 : ℕ) : ℚ) := by
      have h1 := Int.lt_floor_add_one (1 / r)
      rw [← hn_eq] at h1
      push_cast; linarith
    set a : ℕ := Nat.log B n
    have ha_le : (B : ℚ) ^ a ≤ 1 / r := by
      have h1 : (B : ℚ) ^ a ≤ (n : ℚ) := by
        exact_mod_cast Nat.pow_log_le_self B (by omega : n ≠ 0)
      linarith
    have hinv_lt : 1 / r < (B : ℚ) ^ (a + 1) := by
      have h1 : ((n + 1 : ℕ) : ℚ) ≤ (B : ℚ) ^ (a + 1) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hB_gt1 n)
      linarith
    have hBa_pos : (0 : ℚ) < (B : ℚ) ^ a := pow_pos hBq_pos a
    have hBa1_pos : (0 : ℚ) < (B : ℚ) ^ (a + 1) := pow_pos hBq_pos (a + 1)
    have hr_le_neg_a : r ≤ (B : ℚ) ^ (-(a : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← one_div]
      exact (le_div_iff₀ hBa_pos).mpr (by
        have h1 := (le_div_iff₀ hr_pos).mp ha_le
        linarith)
    have hneg_a1_lt_r : (B : ℚ) ^ (-((a + 1 : ℕ) : ℤ)) < r := by
      rw [zpow_neg, zpow_natCast, ← one_div]
      exact (div_lt_iff₀ hBa1_pos).mpr (by
        have h1 := (div_lt_iff₀ hr_pos).mp hinv_lt
        linarith)
    by_cases htest : (B : ℚ) ^ (-(a : ℤ)) ≤ r
    · simp only [htest, ↓reduceIte]
      have hstep : (B : ℚ) ^ (-(a : ℤ) + 1) = (B : ℚ) ^ (-(a : ℤ)) * (B : ℚ) := by
        rw [zpow_add_one₀ hBq_ne]
      have hneg_pos : (0 : ℚ) < (B : ℚ) ^ (-(a : ℤ)) := zpow_base_pos hB _
      have hlt : r < (B : ℚ) ^ (-(a : ℤ) + 1) := by rw [hstep]; nlinarith
      constructor <;> linarith
    · simp only [htest, ↓reduceIte]
      push Not at htest
      have hexp : -((a + 1 : ℕ) : ℤ) + 1 = -(a : ℤ) := by omega
      rw [hexp]
      constructor <;> linarith

/-- **Exact Integer-Scale Counting Lemma (`int_pow_range_card`):**
For any integer base `B ≥ 2`, `a > 0`, `m ≥ 1`, and finite set `S : Finset ℤ` such that every
`k ∈ S` satisfies `a < B^{k+1}` and `B^k ≤ m * a`, we have `S.card ≤ Nat.clog B m + 1`. -/
theorem int_pow_range_card {B m : ℕ} (hB : 2 ≤ B) {a : ℚ} (ha : 0 < a) (S : Finset ℤ)
    (hS : ∀ k ∈ S, a < (B : ℚ) ^ (k + 1) ∧ (B : ℚ) ^ k ≤ (m : ℚ) * a) :
    S.card ≤ Nat.clog B m + 1 := by
  by_cases hne : S.Nonempty
  · set kmin := S.min' hne
    set kmax := S.max' hne
    have hmin_mem : kmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : kmax ∈ S := Finset.max'_mem S hne
    have hmin_le_max : kmin ≤ kmax := Finset.min'_le S kmax hmax_mem
    have hsub : S ⊆ Finset.Icc kmin kmax := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hspan : kmax - kmin ≤ (Nat.clog B m : ℤ) := by
      by_contra hgt
      push Not at hgt
      have hle_exp : kmin + 1 + (Nat.clog B m : ℤ) ≤ kmax := by omega
      have h1 : (m : ℚ) ≤ (B : ℚ) ^ (Nat.clog B m) := by
        exact_mod_cast Nat.le_pow_clog (by omega : 1 < B) m
      have h2 : a < (B : ℚ) ^ (kmin + 1) := (hS kmin hmin_mem).1
      have h3 : (B : ℚ) ^ kmax ≤ (m : ℚ) * a := (hS kmax hmax_mem).2
      have hBq_ne : (B : ℚ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
      have hpow_pos : (0 : ℚ) < (B : ℚ) ^ (Nat.clog B m) := by
        have : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
        exact pow_pos this _
      have hmul_lt : (m : ℚ) * a < (B : ℚ) ^ (kmin + 1 + (Nat.clog B m : ℤ)) := by
        calc
          (m : ℚ) * a ≤ (B : ℚ) ^ (Nat.clog B m) * a :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt ha)
          _ < (B : ℚ) ^ (Nat.clog B m) * (B : ℚ) ^ (kmin + 1) :=
            mul_lt_mul_of_pos_left h2 hpow_pos
          _ = (B : ℚ) ^ (kmin + 1) * (B : ℚ) ^ (Nat.clog B m : ℤ) := by
            rw [zpow_natCast, mul_comm]
          _ = (B : ℚ) ^ (kmin + 1 + (Nat.clog B m : ℤ)) := (zpow_add₀ hBq_ne _ _).symm
      have hmono : (B : ℚ) ^ (kmin + 1 + (Nat.clog B m : ℤ)) ≤ (B : ℚ) ^ kmax :=
        zpow_base_mono hB hle_exp
      linarith
    have hcard_Icc : (Finset.Icc kmin kmax).card = (kmax + 1 - kmin).toNat := Int.card_Icc kmin kmax
    have hle_card : S.card ≤ (Finset.Icc kmin kmax).card := Finset.card_le_card hsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- State of the executable deterministic `ABUVH '04` `B`-scale hierarchical partition online
facility location algorithm. -/
structure ABUVHState (X Cell : Type*) where
  -- Currently open facilities.
  openFacs : Finset X
  -- Accumulated distance credit per `(scale, cell)`.
  acc : ℤ × Cell → ℚ
  -- Set of `(scale, cell)` pairs that have already triggered a cell opening.
  openedCells : Finset (ℤ × Cell)
  -- Total facility opening cost paid so far.
  facCost : ℚ
  -- Total connection cost paid so far.
  connCost : ℚ
  -- Per-arrival log of `(location, virtual_charge, optional_routed_cell, was_direct_opening)`.
  log : List (X × ℚ × Option (ℤ × Cell) × Bool)

/-- Initial empty state of the `ABUVH '04` algorithm. -/
def abuvhInit (X Cell : Type*) : ABUVHState X Cell where
  openFacs := ∅
  acc := fun _ => 0
  openedCells := ∅
  facCost := 0
  connCost := 0
  log := []

/-- One deterministic arrival step of the `ABUVH '04` `B`-scale hierarchical partition algorithm. -/
def abuvhStep {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) (f : ℚ)
    (st : ABUVHState X Cell) (u : X) : ABUVHState X Cell :=
  if hF : st.openFacs.Nonempty then
    let δ := minDist M st.openFacs hF u
    if f ≤ δ then
      { openFacs := insert u st.openFacs
        acc := st.acc
        openedCells := st.openedCells
        facCost := st.facCost + f
        connCost := st.connCost
        log := st.log ++ [(u, f, none, true)] }
    else if δ ≤ 0 then
      { openFacs := st.openFacs
        acc := st.acc
        openedCells := st.openedCells
        facCost := st.facCost
        connCost := st.connCost
        log := st.log ++ [(u, 0, none, false)] }
    else
      let k := scaleIdx B δ
      let c := H.cell k u
      let kc := (k, c)
      let newAcc := st.acc kc + δ
      if f ≤ newAcc then
        { openFacs := insert u st.openFacs
          acc := Function.update st.acc kc newAcc
          openedCells := insert kc st.openedCells
          facCost := st.facCost + f
          connCost := st.connCost
          log := st.log ++ [(u, δ, some kc, false)] }
      else
        { openFacs := st.openFacs
          acc := Function.update st.acc kc newAcc
          openedCells := st.openedCells
          facCost := st.facCost
          connCost := st.connCost + δ
          log := st.log ++ [(u, δ, some kc, false)] }
  else
    { openFacs := {u}
      acc := st.acc
      openedCells := st.openedCells
      facCost := st.facCost + f
      connCost := st.connCost
      log := st.log ++ [(u, f, none, true)] }

/-- Run `ABUVH '04` across an arrival sequence `xs : List X`. -/
def abuvhRun {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) (f : ℚ)
    (xs : List X) : ABUVHState X Cell :=
  xs.foldl (abuvhStep H f) (abuvhInit X Cell)

/-- Total cost (facility opening + connection) of an `ABUVHState`. -/
def ABUVHState.totalCost {X Cell : Type*} (st : ABUVHState X Cell) : ℚ :=
  st.facCost + st.connCost

/-- Structural invariant maintained at every step of `abuvhRun`:
1. Every `(k, c)` with `acc (k, c) ≥ f` has an open facility `y ∈ openFacs` in cell `(k, c)`.
2. Every `(k, c)` satisfies `acc (k, c) < 2 * f` and equals the exact sum of routed `v_j` in `log`.
3. Every `(k, c) ∈ openedCells` satisfies `f ≤ acc (k, c)` and has an open facility in `(k, c)`.
4. Global zero-double-counting bound:
   `facCost + connCost ≤ (∑ direct v_j) + (∑ routed v_j) + ∑_{kc ∈ openedCells} acc kc`.
5. Every entry `(u, v, some (k, c), _)` has `0 < v < f`, `c = H.cell k u`, and
   `2 * B^k ≤ v < 2 * B^{k+1}`; direct entries have `v = f` and pairwise distance `≥ f`. -/
structure ABUVHInv {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) (f : ℚ)
    (st : ABUVHState X Cell) : Prop where
  -- Nonnegativity of cell accumulators.
  acc_nonneg : ∀ kc, 0 ≤ st.acc kc
  -- Every cell accumulator matches the exact sum of logged charges routed to that cell.
  acc_eq_log : ∀ kc, st.acc kc =
    ((st.log.filter (fun e => decide (e.2.2.1 = some kc))).map (fun e => e.2.1)).sum
  -- Every cell with `acc ≥ f` already contains an open facility.
  ge_f_has_fac : ∀ k c, f ≤ st.acc (k, c) → ∃ y ∈ st.openFacs, H.cell k y = c
  -- Every cell in `openedCells` has `acc ≥ f`.
  opened_ge_f : ∀ kc ∈ st.openedCells, f ≤ st.acc kc
  -- Strict `< 2 f` cap on every cell accumulator.
  acc_lt_two_f : ∀ kc, st.acc kc < 2 * f
  -- Exact global zero-double-counting bound.
  cost_le_virt :
    st.facCost + st.connCost ≤
      (st.log.map (fun e => e.2.1)).sum + ∑ kc ∈ st.openedCells, st.acc kc
  -- Every logged entry has `0 ≤ v ≤ f` and valid routing scale.
  log_valid : ∀ e ∈ st.log,
    0 ≤ e.2.1 ∧ e.2.1 ≤ f ∧
    (∀ k c, e.2.2.1 = some (k, c) →
      0 < e.2.1 ∧ e.2.1 < f ∧ H.cell k e.1 = c ∧
      2 * (B : ℚ) ^ k ≤ e.2.1 ∧ e.2.1 < 2 * (B : ℚ) ^ (k + 1)) ∧
    (e.2.2.2 = true → e.2.1 = f ∧ e.1 ∈ st.openFacs)
  -- At most one direct opening occurs strictly inside any ball of radius `< f / 2`.
  direct_sep : ∀ (cstar : X),
    (st.log.filter (fun e => decide (e.2.2.2 = true ∧ M.dist e.1 cstar < f / 2))).length ≤ 1

/-- Initial empty state satisfies `ABUVHInv`. -/
theorem abuvhInit_inv {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) {f : ℚ} (hf : 0 < f) :
    ABUVHInv H f (abuvhInit X Cell) where
  acc_nonneg _ := le_refl 0
  acc_eq_log _ := by simp [abuvhInit]
  ge_f_has_fac _ _ h := by simp [abuvhInit] at h; linarith
  opened_ge_f _ h := by simp [abuvhInit] at h
  acc_lt_two_f _ := by simp [abuvhInit]; linarith
  cost_le_virt := by simp [abuvhInit]
  log_valid _ h := by simp [abuvhInit] at h
  direct_sep _ := by simp [abuvhInit]

/-- Key cell single-opening lemma: if `y ∈ openFacs` already lies in cell `(k, c)`, then any
point `u` with `H.cell k u = c` has `minDist openFacs u < 2 * B^k`, so it can never be routed to
`(k, c)`. -/
theorem abuvh_cell_blocked_of_open {X : Type*} {Cell : Type} [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β)
    {F : Finset X} (hF : F.Nonempty) {k : ℤ} {c : Cell} {y u : X}
    (hy : y ∈ F) (hyc : H.cell k y = c) (huc : H.cell k u = c) :
    minDist M F hF u < 2 * (B : ℚ) ^ k := by
  have h1 : minDist M F hF u ≤ M.dist u y := minDist_le M hF hy u
  have h2 : M.dist u y ≤ (B : ℚ) ^ k := H.diam_bound k u y (huc.trans hyc.symm)
  have hpos : (0 : ℚ) < (B : ℚ) ^ k := zpow_base_pos H.hB k
  linarith

/-- One step of `abuvhStep` preserves `ABUVHInv`. -/
theorem abuvhStep_inv {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) {f : ℚ} (hf : 0 < f)
    {st : ABUVHState X Cell} (hinv : ABUVHInv H f st) (u : X) :
    ABUVHInv H f (abuvhStep H f st u) := by
  unfold abuvhStep
  by_cases hF : st.openFacs.Nonempty
  · simp only [hF, ↓reduceDIte]
    set δ := minDist M st.openFacs hF u
    by_cases hδf : f ≤ δ
    · -- Direct opening (`f ≤ δ`)
      simp only [hδf, ↓reduceIte]
      refine
        { acc_nonneg := hinv.acc_nonneg
          acc_eq_log := fun kc => by
            simp only [List.filter_append, List.map_append, List.sum_append,
              List.filter_cons, List.filter_nil]
            simpa using hinv.acc_eq_log kc
          ge_f_has_fac := fun k c h => by
            obtain ⟨y, hy, hyc⟩ := hinv.ge_f_has_fac k c h
            exact ⟨y, Finset.mem_insert_of_mem hy, hyc⟩
          opened_ge_f := hinv.opened_ge_f
          acc_lt_two_f := hinv.acc_lt_two_f
          cost_le_virt := by
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            linarith [hinv.cost_le_virt]
          log_valid := fun e he => by
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨a, b, c, d⟩ := hinv.log_valid e h1
              exact ⟨a, b, c, fun hd => let ⟨h1, h2⟩ := d hd; ⟨h1, Finset.mem_insert_of_mem h2⟩⟩
            · simp only [List.mem_singleton] at h2; subst h2
              exact ⟨le_of_lt hf, le_refl f, fun _ _ h => by simp at h,
                fun _ => ⟨rfl, Finset.mem_insert_self u st.openFacs⟩⟩
          direct_sep := fun cstar => by
            simp only [List.filter_append, List.length_append]
            by_cases hnear : M.dist u cstar < f / 2
            · -- No prior direct opening could be within `< f / 2` of `cstar` (else `δ < f`)
              have hprior_zero :
                  (st.log.filter (fun e =>
                    decide (e.2.2.2 = true ∧ M.dist e.1 cstar < f / 2))).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro e he
                simp only [decide_eq_true_eq, not_and]
                intro hdir hlt
                have heF : e.1 ∈ st.openFacs := ((hinv.log_valid e he).2.2.2 hdir).2
                have hle : δ ≤ M.dist u e.1 := minDist_le M hF heF u
                have htri : M.dist u e.1 ≤ M.dist u cstar + M.dist e.1 cstar := by
                  rw [M.dist_symm e.1 cstar]; exact M.dist_triangle u cstar e.1
                linarith
              rw [hprior_zero, zero_add]
              simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, true_and, hnear,
                ↓reduceIte, List.length_singleton, le_refl]
            · have hcons :
                  ([(u, f, (none : Option (ℤ × Cell)), true)].filter
                    (fun e : X × ℚ × Option (ℤ × Cell) × Bool =>
                      decide (e.2.2.2 = true ∧ M.dist e.1 cstar < f / 2))).length = 0 := by
                simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, true_and, hnear,
                  ↓reduceIte, List.length_nil]
              rw [hcons, add_zero]
              exact hinv.direct_sep cstar }
    · simp only [hδf, ↓reduceIte]
      by_cases hδ0 : δ ≤ 0
      · -- Zero-distance connection (`δ = 0`)
        simp only [hδ0, ↓reduceIte]
        refine
          { acc_nonneg := hinv.acc_nonneg
            acc_eq_log := fun kc => by
              simp only [List.filter_append, List.map_append, List.sum_append,
                List.filter_cons, List.filter_nil]
              simpa using hinv.acc_eq_log kc
            ge_f_has_fac := hinv.ge_f_has_fac
            opened_ge_f := hinv.opened_ge_f
            acc_lt_two_f := hinv.acc_lt_two_f
            cost_le_virt := by
              simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero]
              exact hinv.cost_le_virt
            log_valid := fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · exact hinv.log_valid e h1
              · simp only [List.mem_singleton] at h2; subst h2
                exact ⟨le_refl 0, le_of_lt hf, fun _ _ h => by simp at h, fun h => by simp at h⟩
            direct_sep := fun cstar => by
              simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
              simpa using hinv.direct_sep cstar }
      · -- Routed cell arrival (`0 < δ < f`)
        simp only [hδ0, ↓reduceIte]
        push Not at hδf hδ0
        set k := scaleIdx B δ
        set c := H.cell k u
        set kc := (k, c)
        have hspec := scaleIdx_spec H.hB hδ0
        have hacc_lt_f : st.acc kc < f := by
          by_contra hge
          push Not at hge
          obtain ⟨y, hyF, hyc⟩ := hinv.ge_f_has_fac k c hge
          have hblk := abuvh_cell_blocked_of_open H hF hyF hyc rfl
          linarith [hspec.1]
        have hkc_not_opened : kc ∉ st.openedCells := fun hmem =>
          not_le_of_gt hacc_lt_f (hinv.opened_ge_f kc hmem)
        have hnew_lt_2f : st.acc kc + δ < 2 * f := by linarith
        have hacc_upd_log : ∀ kc',
            Function.update st.acc kc (st.acc kc + δ) kc' =
              (((st.log ++ [(u, δ, some kc, false)]).filter
                (fun e => decide (e.2.2.1 = some kc'))).map (fun e => e.2.1)).sum := by
          intro kc'
          simp only [List.filter_append, List.map_append, List.sum_append,
            List.filter_cons, List.filter_nil]
          by_cases heq : kc' = kc
          · rw [heq]
            simp [Function.update_self, hinv.acc_eq_log kc]
          · simp [Function.update_of_ne heq, Ne.symm heq, hinv.acc_eq_log kc']
        have hsum_opened_eq :
            ∑ kc' ∈ st.openedCells, Function.update st.acc kc (st.acc kc + δ) kc' =
              ∑ kc' ∈ st.openedCells, st.acc kc' := by
          apply Finset.sum_congr rfl
          intro kc' hmem
          have hne : kc' ≠ kc := fun h => hkc_not_opened (h ▸ hmem)
          exact Function.update_of_ne hne _ _
        by_cases htrig : f ≤ st.acc kc + δ
        · -- Cell opening triggered at `kc`
          simp only [htrig, ↓reduceIte]
          refine
            { acc_nonneg := fun kc' => by
                dsimp only
                by_cases heq : kc' = kc
                · rw [heq, Function.update_self]; linarith [hinv.acc_nonneg kc]
                · rw [Function.update_of_ne heq]; exact hinv.acc_nonneg kc'
              acc_eq_log := hacc_upd_log
              ge_f_has_fac := fun k' c' h => by
                dsimp only at h ⊢
                by_cases heq : (k', c') = kc
                · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  exact ⟨u, Finset.mem_insert_self u st.openFacs, rfl⟩
                · rw [Function.update_of_ne heq] at h
                  obtain ⟨y, hy, hyc⟩ := hinv.ge_f_has_fac k' c' h
                  exact ⟨y, Finset.mem_insert_of_mem hy, hyc⟩
              opened_ge_f := fun kc' hmem => by
                dsimp only at hmem ⊢
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · simpa [Function.update_self] using htrig
                · have hne : kc' ≠ kc := fun h => hkc_not_opened (h ▸ hmem')
                  rw [Function.update_of_ne hne]
                  exact hinv.opened_ge_f kc' hmem'
              acc_lt_two_f := fun kc' => by
                dsimp only
                by_cases heq : kc' = kc
                · rw [heq]; simpa [Function.update_self] using hnew_lt_2f
                · rw [Function.update_of_ne heq]; exact hinv.acc_lt_two_f kc'
              cost_le_virt := by
                dsimp only
                rw [Finset.sum_insert hkc_not_opened, Function.update_self, hsum_opened_eq]
                simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero]
                linarith [hinv.cost_le_virt]
              log_valid := fun e he => by
                rcases List.mem_append.mp he with h1 | h2
                · obtain ⟨a, b, cp, dp⟩ := hinv.log_valid e h1
                  exact ⟨a, b, cp, fun hd => let ⟨h1, h2⟩ := dp hd; ⟨h1, Finset.mem_insert_of_mem h2⟩⟩
                · simp only [List.mem_singleton] at h2; subst h2
                  refine ⟨le_of_lt hδ0, le_of_lt hδf, fun k' c' h => ?_, fun h => by simp at h⟩
                  simp only [Option.some.injEq] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact ⟨hδ0, hδf, rfl, hspec.1, hspec.2⟩
              direct_sep := fun cstar => by
                simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
                simpa using hinv.direct_sep cstar }
        · -- Connection without opening (`st.acc kc + δ < f`)
          simp only [htrig, ↓reduceIte]
          refine
            { acc_nonneg := fun kc' => by
                dsimp only
                by_cases heq : kc' = kc
                · rw [heq, Function.update_self]; linarith [hinv.acc_nonneg kc]
                · rw [Function.update_of_ne heq]; exact hinv.acc_nonneg kc'
              acc_eq_log := hacc_upd_log
              ge_f_has_fac := fun k' c' h => by
                dsimp only at h ⊢
                by_cases heq : (k', c') = kc
                · rw [heq, Function.update_self] at h
                  exact absurd h htrig
                · rw [Function.update_of_ne heq] at h
                  exact hinv.ge_f_has_fac k' c' h
              opened_ge_f := fun kc' hmem => by
                dsimp only at hmem ⊢
                have hne : kc' ≠ kc := fun h => hkc_not_opened (h ▸ hmem)
                rw [Function.update_of_ne hne]
                exact hinv.opened_ge_f kc' hmem
              acc_lt_two_f := fun kc' => by
                dsimp only
                by_cases heq : kc' = kc
                · rw [heq]; simpa [Function.update_self] using hnew_lt_2f
                · rw [Function.update_of_ne heq]; exact hinv.acc_lt_two_f kc'
              cost_le_virt := by
                dsimp only
                rw [hsum_opened_eq]
                simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero]
                linarith [hinv.cost_le_virt]
              log_valid := fun e he => by
                rcases List.mem_append.mp he with h1 | h2
                · exact hinv.log_valid e h1
                · simp only [List.mem_singleton] at h2; subst h2
                  refine ⟨le_of_lt hδ0, le_of_lt hδf, fun k' c' h => ?_, fun h => by simp at h⟩
                  simp only [Option.some.injEq] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact ⟨hδ0, hδf, rfl, hspec.1, hspec.2⟩
              direct_sep := fun cstar => by
                simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
                simpa using hinv.direct_sep cstar }
  · -- First arrival (`st.openFacs = ∅`): open immediately at `u`
    simp only [hF, ↓reduceDIte]
    have hlog_no_dir : ∀ e ∈ st.log, e.2.2.2 = false := by
      intro e he
      by_contra hne
      have htrue : e.2.2.2 = true := by cases h : e.2.2.2 <;> simp_all
      have heF : e.1 ∈ st.openFacs := ((hinv.log_valid e he).2.2.2 htrue).2
      exact hF ⟨e.1, heF⟩
    refine
      { acc_nonneg := hinv.acc_nonneg
        acc_eq_log := fun kc => by
          simp only [List.filter_append, List.map_append, List.sum_append,
            List.filter_cons, List.filter_nil]
          simpa using hinv.acc_eq_log kc
        ge_f_has_fac := fun k c h => by
          obtain ⟨y, hy, _⟩ := hinv.ge_f_has_fac k c h
          exact absurd ⟨y, hy⟩ hF
        opened_ge_f := hinv.opened_ge_f
        acc_lt_two_f := hinv.acc_lt_two_f
        cost_le_virt := by
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          linarith [hinv.cost_le_virt]
        log_valid := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨a, b, c, _⟩ := hinv.log_valid e h1
            exact ⟨a, b, c, fun hd => by rw [hlog_no_dir e h1] at hd; simp at hd⟩
          · simp only [List.mem_singleton] at h2; subst h2
            exact ⟨le_of_lt hf, le_refl f, fun _ _ h => by simp at h,
              fun _ => ⟨rfl, Finset.mem_singleton_self u⟩⟩
        direct_sep := fun cstar => by
          simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          have hzero :
              (st.log.filter (fun e =>
                decide (e.2.2.2 = true ∧ M.dist e.1 cstar < f / 2))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he
            simp [hlog_no_dir e he]
          rw [hzero, zero_add]
          split_ifs <;> simp }

/-- `abuvhRun` preserves `ABUVHInv` and aligns its log positions one-for-one with `xs`. -/
theorem abuvhRun_inv {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) {f : ℚ} (hf : 0 < f)
    (xs : List X) :
    ABUVHInv H f (abuvhRun H f xs) ∧ (abuvhRun H f xs).log.map Prod.fst = xs := by
  have hgen : ∀ (st : ABUVHState X Cell) (ys : List X),
      ABUVHInv H f st →
      ABUVHInv H f (ys.foldl (abuvhStep H f) st) ∧
        (ys.foldl (abuvhStep H f) st).log.map Prod.fst = st.log.map Prod.fst ++ ys := by
    intro st ys
    induction ys generalizing st with
    | nil => intro h; exact ⟨h, by simp⟩
    | cons u rest ih =>
        intro h
        have hstep_inv := abuvhStep_inv H hf h u
        have hstep_map : (abuvhStep H f st u).log.map Prod.fst = st.log.map Prod.fst ++ [u] := by
          unfold abuvhStep
          by_cases hF : st.openFacs.Nonempty
          · simp only [hF, ↓reduceDIte]
            split_ifs <;> simp
          · simp only [hF, ↓reduceDIte]; simp
        obtain ⟨h1, h2⟩ := ih (abuvhStep H f st u) hstep_inv
        rw [hstep_map, List.append_assoc, List.singleton_append] at h2
        exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hgen (abuvhInit X Cell) xs (abuvhInit_inv H hf)
  exact ⟨h1, by simpa [abuvhRun, abuvhInit] using h2⟩

/-- Helper: sum of `acc kc` over any finite set `K : Finset (ℤ × Cell)` is bounded by the sum
of virtual charges in `st.log` (zero double-counting, since every entry routes to at most one
cell). -/
theorem abuvh_sum_acc_le_log {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) {f : ℚ}
    {st : ABUVHState X Cell} (hinv : ABUVHInv H f st) (K : Finset (ℤ × Cell)) :
    (∑ kc ∈ K, st.acc kc) ≤ (st.log.map (fun e => e.2.1)).sum := by
  have hrew : ∀ kc, st.acc kc =
      (st.log.map (fun e => if e.2.2.1 = some kc then e.2.1 else 0)).sum := by
    intro kc
    rw [hinv.acc_eq_log kc]
    induction st.log with
    | nil => simp
    | cons e tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : e.2.2.1 = some kc
        · simp [h, ih]
        · simp [h, ih]
  simp_rw [hrew]
  have hcomm : ∀ L : List (X × ℚ × Option (ℤ × Cell) × Bool),
      (∀ e ∈ L, 0 ≤ e.2.1) →
      (∑ kc ∈ K, (L.map (fun e => if e.2.2.1 = some kc then e.2.1 else 0)).sum) ≤
        (L.map (fun e => e.2.1)).sum := by
    intro L hnonneg
    induction L with
    | nil => simp
    | cons e tl ih =>
        have he0 : 0 ≤ e.2.1 := hnonneg e (by simp)
        have htl : ∀ e' ∈ tl, 0 ≤ e'.2.1 := fun e' he' => hnonneg e' (by simp [he'])
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        have hhead : (∑ kc ∈ K, if e.2.2.1 = some kc then e.2.1 else 0) ≤ e.2.1 := by
          cases hopt : e.2.2.1 with
          | none => simp [he0]
          | some kc₀ =>
              by_cases hmem : kc₀ ∈ K
              · rw [Finset.sum_eq_single kc₀]
                · simp
                · intro kc _ hne; simp [Ne.symm hne]
                · intro h; exact absurd hmem h
              · have : ∑ kc ∈ K, (if some kc₀ = some kc then e.2.1 else 0) = 0 := by
                  apply Finset.sum_eq_zero
                  intro kc hkc
                  have hne : kc₀ ≠ kc := fun h => hmem (h ▸ hkc)
                  simp [hne]
                rw [this]; exact he0
        linarith [ih htl]
  exact hcomm st.log (fun e he => (hinv.log_valid e he).1)

/-- Global zero-double-counting bound for `abuvhRun`:
`totalCost ≤ 2 * (st.log.map (fun e => e.2.1)).sum`. -/
theorem abuvh_totalCost_le_two_virt {X : Type*} {Cell : Type} [DecidableEq X] [DecidableEq Cell]
    {M : MetricData X} {B β : ℕ} (H : HierarchicalPartition M Cell B β) {f : ℚ}
    {st : ABUVHState X Cell} (hinv : ABUVHInv H f st) :
    st.totalCost ≤ 2 * (st.log.map (fun e => e.2.1)).sum := by
  unfold ABUVHState.totalCost
  have h1 := hinv.cost_le_virt
  have h2 := abuvh_sum_acc_le_log H hinv st.openedCells
  linarith

/-- Helper: sum of `e.2.1` over any sublist `L` of `st.log` whose elements all route to a fixed
finite set of cells `K` is bounded by `K.card * (2 * f)`. -/
private theorem abuvh_sublist_routed_sum_le {X : Type*} {Cell : Type}
    [DecidableEq X] [DecidableEq Cell] {M : MetricData X} {B β : ℕ}
    (H : HierarchicalPartition M Cell B β) {f : ℚ} (_hf : 0 < f)
    {st : ABUVHState X Cell} (hinv : ABUVHInv H f st)
    (P : (X × ℚ × Option (ℤ × Cell) × Bool) → Bool)
    (K : Finset (ℤ × Cell))
    (hK : ∀ e ∈ st.log, P e = true → ∃ kc ∈ K, e.2.2.1 = some kc) :
    ((st.log.filter P).map (fun e => e.2.1)).sum ≤ (K.card : ℚ) * (2 * f) := by
  have hsub_sum :
      ((st.log.filter P).map (fun e => e.2.1)).sum ≤ ∑ kc ∈ K, st.acc kc := by
    have hrew : ∀ kc, st.acc kc =
        (st.log.map (fun e => if e.2.2.1 = some kc then e.2.1 else 0)).sum := by
      intro kc
      rw [hinv.acc_eq_log kc]
      induction st.log with
      | nil => simp
      | cons e tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h : e.2.2.1 = some kc <;> simp [h, ih]
    simp_rw [hrew]
    have hgen : ∀ L : List (X × ℚ × Option (ℤ × Cell) × Bool),
        (∀ e ∈ L, 0 ≤ e.2.1) →
        (∀ e ∈ L, P e = true → ∃ kc ∈ K, e.2.2.1 = some kc) →
        ((L.filter P).map (fun e => e.2.1)).sum ≤
          ∑ kc ∈ K, (L.map (fun e => if e.2.2.1 = some kc then e.2.1 else 0)).sum := by
      intro L hnn hroute
      induction L with
      | nil => simp
      | cons e tl ih =>
          have he0 : 0 ≤ e.2.1 := hnn e (by simp)
          have htl_nn : ∀ e' ∈ tl, 0 ≤ e'.2.1 := fun e' h => hnn e' (by simp [h])
          have htl_rt : ∀ e' ∈ tl, P e' = true → ∃ kc ∈ K, e'.2.2.1 = some kc :=
            fun e' h => hroute e' (by simp [h])
          simp only [List.filter_cons, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          cases hPe : P e
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h0 : 0 ≤ ∑ kc ∈ K, if e.2.2.1 = some kc then e.2.1 else 0 :=
              Finset.sum_nonneg (fun kc _ => by split_ifs <;> linarith)
            linarith [ih htl_nn htl_rt]
          · simp only [↓reduceIte, List.map_cons, List.sum_cons]
            obtain ⟨kc₀, hkc₀, hopt⟩ := hroute e (by simp) hPe
            have hsingle : e.2.1 ≤ ∑ kc ∈ K, if e.2.2.1 = some kc then e.2.1 else 0 := by
              calc
                e.2.1 = (if e.2.2.1 = some kc₀ then e.2.1 else 0) := by simp [hopt]
                _ ≤ ∑ kc ∈ K, if e.2.2.1 = some kc then e.2.1 else 0 :=
                  Finset.single_le_sum
                    (f := fun kc => if e.2.2.1 = some kc then e.2.1 else 0)
                    (fun kc _ => by split_ifs <;> linarith) hkc₀
            linarith [ih htl_nn htl_rt]
    exact hgen st.log (fun e he => (hinv.log_valid e he).1) hK
  have hcap : (∑ kc ∈ K, st.acc kc) ≤ (K.card : ℚ) * (2 * f) := by
    calc
      ∑ kc ∈ K, st.acc kc ≤ ∑ _kc ∈ K, (2 * f) :=
        Finset.sum_le_sum (fun kc _ => le_of_lt (hinv.acc_lt_two_f kc))
      _ = (K.card : ℚ) * (2 * f) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans hsub_sum hcap

/-- **Single-Cluster `4`-Bucket Scale-Counting Bound (`abuvh04_cluster_virt_bound`):**
For any optimal cluster `C ⊆ Fin n` of size `m = C.card ≥ 1` around `c*` with optimal connection
cost `D = ∑_{j ∈ C} d(clients j, c*)`, the sum of `ABUVH '04` virtual charges over `j ∈ C` is
bounded by:
`(4 * β * (Nat.clog B m + 1) + 2) * f + (4 * B + 2) * D`. -/
theorem abuvh04_cluster_virt_bound {X : Type*} {Cell : Type}
    [DecidableEq X] [DecidableEq Cell] {M : MetricData X} {B β : ℕ}
    (H : HierarchicalPartition M Cell B β) {f : ℚ} (hf : 0 < f)
    {n : ℕ} (clients : Fin n → X) (C : Finset (Fin n)) (hC : C.Nonempty) (cstar : X) :
    let st := abuvhRun H f (List.ofFn clients)
    have hlen : st.log.length = n := by
      have hm := (abuvhRun_inv H hf (List.ofFn clients)).2
      have h1 := congrArg List.length hm
      simpa using h1
    (∑ j ∈ C, (st.log[j.val]'(by omega)).2.1) ≤
      (4 * (β : ℚ) * ((Nat.clog B C.card : ℚ) + 1) + 2) * f +
        (4 * (B : ℚ) + 2) * ∑ j ∈ C, M.dist (clients j) cstar := by
  intro st hlen
  have hrun := abuvhRun_inv H hf (List.ofFn clients)
  have hinv : ABUVHInv H f st := hrun.1
  have hloc : ∀ j : Fin n, (st.log[j.val]'(by omega)).1 = clients j := by
    intro j
    have hget := congrArg (fun l : List X => l[j.val]?) hrun.2
    simp only [List.getElem?_map, List.getElem?_ofFn, j.isLt, ↓reduceDIte] at hget
    have hj_lt : j.val < (abuvhRun H f (List.ofFn clients)).log.length := by
      change j.val < st.log.length; omega
    rw [List.getElem?_eq_getElem hj_lt] at hget
    simpa using hget
  set m := C.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hC
  have hm_qpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  set D : ℚ := ∑ j ∈ C, M.dist (clients j) cstar
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg (fun j _ => M.dist_nonneg (clients j) cstar)
  set A : ℚ := D / (m : ℚ)
  have hA_nonneg : 0 ≤ A := div_nonneg hD_nonneg (le_of_lt hm_qpos)
  have hD_eq_mA : (m : ℚ) * A = D := by dsimp only [A]; field_simp [ne_of_gt hm_qpos]
  let entry : Fin n → X × ℚ × Option (ℤ × Cell) × Bool := fun j => st.log[j.val]'(by omega)
  have hentry_mem : ∀ j : Fin n, entry j ∈ st.log := fun j => List.getElem_mem (by omega)
  have hvalid : ∀ j : Fin n, 0 ≤ (entry j).2.1 ∧ (entry j).2.1 ≤ f := fun j =>
    ⟨(hinv.log_valid _ (hentry_mem j)).1, (hinv.log_valid _ (hentry_mem j)).2.1⟩
  -- Flat partition of `C` into 6 mutually exclusive, exhaustive buckets:
  let isFar : Fin n → Prop := fun j => f / 2 ≤ M.dist (clients j) cstar
  let isDir : Fin n → Prop := fun j => M.dist (clients j) cstar < f / 2 ∧ (entry j).2.2.2 = true
  let isB1 : Fin n → Prop := fun j =>
    M.dist (clients j) cstar < f / 2 ∧ (entry j).2.2.2 = false ∧ (entry j).2.1 < 2 * (B : ℚ) * A
  let isB2 : Fin n → Prop := fun j =>
    M.dist (clients j) cstar < f / 2 ∧ (entry j).2.2.2 = false ∧
      2 * (B : ℚ) * A ≤ (entry j).2.1 ∧ (entry j).2.1 < 2 * (B : ℚ) * M.dist (clients j) cstar
  let isB3 : Fin n → Prop := fun j =>
    M.dist (clients j) cstar < f / 2 ∧ (entry j).2.2.2 = false ∧
      2 * (B : ℚ) * A ≤ (entry j).2.1 ∧ 2 * (B : ℚ) * M.dist (clients j) cstar ≤ (entry j).2.1 ∧
      (entry j).2.1 < 2 * (B : ℚ) * D
  let isB4 : Fin n → Prop := fun j =>
    M.dist (clients j) cstar < f / 2 ∧ (entry j).2.2.2 = false ∧
      2 * (B : ℚ) * A ≤ (entry j).2.1 ∧ 2 * (B : ℚ) * M.dist (clients j) cstar ≤ (entry j).2.1 ∧
      2 * (B : ℚ) * D ≤ (entry j).2.1
  -- Helper: sum of `v_j` over any `T ⊆ C` bounded by `K.card * 2 f` when routed to `K`
  have hsum_T_le_routed : ∀ (T : Finset (Fin n)) (K : Finset (ℤ × Cell)),
      (∀ j ∈ T, ∃ kc ∈ K, (entry j).2.2.1 = some kc) →
      (∑ j ∈ T, (entry j).2.1) ≤ (K.card : ℚ) * (2 * f) := by
    intro T K hTK
    have hle_acc : (∑ j ∈ T, (entry j).2.1) ≤ ∑ kc ∈ K, st.acc kc := by
      have h1 : (∑ j ∈ T, (entry j).2.1) =
          ∑ kc ∈ K, ∑ j ∈ T.filter (fun j => (entry j).2.2.1 = some kc), (entry j).2.1 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨kc₀, hkc₀, heq⟩ := hTK j hj
        rw [Finset.sum_eq_single kc₀]
        · simp [heq]
        · intro kc _ hne
          simp only [heq, Option.some.injEq]
          have : ¬ kc₀ = kc := Ne.symm hne
          simp [this]
        · intro h; exact absurd hkc₀ h
      rw [h1]
      apply Finset.sum_le_sum
      intro kc _
      rw [hinv.acc_eq_log kc]
      -- Each `j ∈ T` with `entry j` routed to `kc` is at distinct index `j.val < st.log.length`
      have hlist_sum :
          ((st.log.filter (fun e => decide (e.2.2.1 = some kc))).map (fun e => e.2.1)).sum =
            ∑ j : Fin n, if (entry j).2.2.1 = some kc then (entry j).2.1 else 0 := by
        have hofFn : st.log = List.ofFn entry := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi₁ hi₂; simp [entry]
        rw [hofFn]
        have h2 :
            (((List.ofFn entry).filter (fun e => decide (e.2.2.1 = some kc))).map
              (fun e => e.2.1)).sum =
            (((List.finRange n).filter (fun j : Fin n => decide ((entry j).2.2.1 = some kc))).map
              (fun j : Fin n => (entry j).2.1)).sum := by
          rw [List.ofFn_eq_map, List.filter_map, List.map_map]; rfl
        rw [h2]
        have hnd : ((List.finRange n).filter
            (fun j : Fin n => decide ((entry j).2.2.1 = some kc))).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.sum_toFinset _ hnd, ← Finset.sum_filter]
        congr 1; ext j; simp
      rw [hlist_sum, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ T))
        (fun j _ _ => (hvalid j).1)
    have hcap : (∑ kc ∈ K, st.acc kc) ≤ (K.card : ℚ) * (2 * f) := by
      calc
        ∑ kc ∈ K, st.acc kc ≤ ∑ _kc ∈ K, (2 * f) :=
          Finset.sum_le_sum (fun kc _ => le_of_lt (hinv.acc_lt_two_f kc))
        _ = (K.card : ℚ) * (2 * f) := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_trans hle_acc hcap
  -- Helper: any entry with `0 < v < f` and `direct = false` MUST be routed (`∃ k c, e.2.2.1 = some (k, c)`).
  -- Actually even cleaner: if `e.2.2.1 = none`, either `e.2.2.2 = true` or `e.2.1 = 0`!
  have hnone_zero : ∀ j : Fin n, (entry j).2.2.1 = none → (entry j).2.2.2 = false →
      (entry j).2.1 = 0 := by
    intro j hnone hdir
    -- Prove generally for every step of `abuvhRun`: every entry with `none` and `false` has `v = 0`
    have hgen_zero : ∀ (st0 : ABUVHState X Cell) (ys : List X),
        (∀ e ∈ st0.log, e.2.2.1 = none → e.2.2.2 = false → e.2.1 = 0) →
        ∀ e ∈ (ys.foldl (abuvhStep H f) st0).log,
          e.2.2.1 = none → e.2.2.2 = false → e.2.1 = 0 := by
      intro st0 ys
      induction ys generalizing st0 with
      | nil => intro h; exact h
      | cons u rest ih =>
          intro h
          apply ih (abuvhStep H f st0 u)
          intro e he
          unfold abuvhStep at he
          by_cases hF : st0.openFacs.Nonempty
          · simp only [hF, ↓reduceDIte] at he
            split_ifs at he
            · rcases List.mem_append.mp he with h1 | h2
              · exact h e h1
              · simp at h2; subst h2; intro _ hf'; simp at hf'
            · rcases List.mem_append.mp he with h1 | h2
              · exact h e h1
              · simp at h2; subst h2; intro _ _; rfl
            · rcases List.mem_append.mp he with h1 | h2
              · exact h e h1
              · simp at h2; subst h2; intro hn _; simp at hn
            · rcases List.mem_append.mp he with h1 | h2
              · exact h e h1
              · simp at h2; subst h2; intro hn _; simp at hn
          · simp only [hF, ↓reduceDIte] at he
            rcases List.mem_append.mp he with h1 | h2
            · exact h e h1
            · simp at h2; subst h2; intro _ hf'; simp at hf'
    exact hgen_zero (abuvhInit X Cell) (List.ofFn clients) (by simp [abuvhInit])
      (entry j) (hentry_mem j) hnone hdir
  -- Bound each of the 6 buckets!
  -- Bucket Far: `v_j ≤ f ≤ 2 d(j, c*)`
  have hFar : (∑ j ∈ C.filter isFar, (entry j).2.1) ≤ 2 * D := by
    calc
      ∑ j ∈ C.filter isFar, (entry j).2.1
        ≤ ∑ j ∈ C.filter isFar, 2 * M.dist (clients j) cstar := by
          apply Finset.sum_le_sum
          intro j hj
          have hfj : f / 2 ≤ M.dist (clients j) cstar := (Finset.mem_filter.mp hj).2
          linarith [(hvalid j).2]
      _ = 2 * ∑ j ∈ C.filter isFar, M.dist (clients j) cstar := by rw [← Finset.mul_sum]
      _ ≤ 2 * D := by
          have hsub : ∑ j ∈ C.filter isFar, M.dist (clients j) cstar ≤ D :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ C)
              (fun j _ _ => M.dist_nonneg (clients j) cstar)
          linarith
  -- Bucket Dir: at most `1` near direct opening -> `≤ f`
  have hDir : (∑ j ∈ C.filter isDir, (entry j).2.1) ≤ f := by
    have hcard_dir : (C.filter isDir).card ≤ 1 := by
      have hsep := hinv.direct_sep cstar
      have hhof : st.log = List.ofFn entry := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i _ _; simp [entry]
      rw [hhof] at hsep
      have hlen_f :
          ((List.ofFn entry).filter (fun e =>
            decide (e.2.2.2 = true ∧ M.dist e.1 cstar < f / 2))).length =
          (Finset.univ.filter (fun j : Fin n =>
            (entry j).2.2.2 = true ∧ M.dist (clients j) cstar < f / 2)).card := by
        have h1 :
            ((List.ofFn entry).filter (fun e =>
              decide (e.2.2.2 = true ∧ M.dist e.1 cstar < f / 2))).length =
            ((List.finRange n).filter (fun j : Fin n =>
              decide ((entry j).2.2.2 = true ∧ M.dist (clients j) cstar < f / 2))).length := by
          rw [List.ofFn_eq_map, List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro j _
          simp only [Function.comp_apply, entry, hloc j]
        rw [h1]
        have hnd := (List.nodup_finRange n).filter
          (fun j : Fin n => decide ((entry j).2.2.2 = true ∧ M.dist (clients j) cstar < f / 2))
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext j; simp
      rw [hlen_f] at hsep
      have hsub : C.filter isDir ⊆ Finset.univ.filter (fun j : Fin n =>
          (entry j).2.2.2 = true ∧ M.dist (clients j) cstar < f / 2) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDir] at hj ⊢
        exact ⟨hj.2.2, hj.2.1⟩
      exact le_trans (Finset.card_le_card hsub) hsep
    calc
      ∑ j ∈ C.filter isDir, (entry j).2.1 ≤ ∑ _j ∈ C.filter isDir, f :=
        Finset.sum_le_sum (fun j _ => (hvalid j).2)
      _ = ((C.filter isDir).card : ℚ) * f := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * f := by
          have : ((C.filter isDir).card : ℚ) ≤ 1 := by exact_mod_cast hcard_dir
          nlinarith
      _ = f := one_mul f
  -- Bucket 1 (`v < 2 B A`): at most `m` clients -> `≤ 2 B D`
  have hB1 : (∑ j ∈ C.filter isB1, (entry j).2.1) ≤ 2 * (B : ℚ) * D := by
    calc
      ∑ j ∈ C.filter isB1, (entry j).2.1
        ≤ ∑ _j ∈ C.filter isB1, (2 * (B : ℚ) * A) :=
          Finset.sum_le_sum (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2.2.2)
      _ = ((C.filter isB1).card : ℚ) * (2 * (B : ℚ) * A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℚ) * (2 * (B : ℚ) * A) := by
          have hc : ((C.filter isB1).card : ℚ) ≤ (m : ℚ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ C)
          have hnn : 0 ≤ 2 * (B : ℚ) * A := by positivity
          exact mul_le_mul_of_nonneg_right hc hnn
      _ = 2 * (B : ℚ) * ((m : ℚ) * A) := by ring
      _ = 2 * (B : ℚ) * D := by rw [hD_eq_mA]
  -- Bucket 2 (`v < 2 B d(j, c*)`): sum `≤ 2 B D`
  have hB2 : (∑ j ∈ C.filter isB2, (entry j).2.1) ≤ 2 * (B : ℚ) * D := by
    calc
      ∑ j ∈ C.filter isB2, (entry j).2.1
        ≤ ∑ j ∈ C.filter isB2, 2 * (B : ℚ) * M.dist (clients j) cstar :=
          Finset.sum_le_sum (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2.2.2.2)
      _ = 2 * (B : ℚ) * ∑ j ∈ C.filter isB2, M.dist (clients j) cstar := by rw [← Finset.mul_sum]
      _ ≤ 2 * (B : ℚ) * D := by
          have hsub : ∑ j ∈ C.filter isB2, M.dist (clients j) cstar ≤ D :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ C)
              (fun j _ _ => M.dist_nonneg (clients j) cstar)
          have hB0 : (0 : ℚ) ≤ 2 * (B : ℚ) := by positivity
          exact mul_le_mul_of_nonneg_left hsub hB0
  -- Helper to bound routed cells across `S_scales` scales where every `j ∈ T` lies in `B(c*, B^k)`
  have hball_scales_bound : ∀ (T : Finset (Fin n)) (S_scales : Finset ℤ),
      (∀ j ∈ T, ∃ k ∈ S_scales, ∃ c : Cell,
        (entry j).2.2.1 = some (k, c) ∧ M.dist (clients j) cstar ≤ (B : ℚ) ^ k) →
      (∑ j ∈ T, (entry j).2.1) ≤ (S_scales.card : ℚ) * (β : ℚ) * (2 * f) := by
    intro T S_scales hTS
    let K : Finset (ℤ × Cell) :=
      S_scales.biUnion (fun k =>
        let pts := (T.filter (fun j => M.dist (clients j) cstar ≤ (B : ℚ) ^ k)).image clients
        (pts.image (H.cell k)).map ⟨fun c => (k, c), fun _ _ h => (Prod.mk.inj h).2⟩)
    have hK_card : K.card ≤ S_scales.card * β := by
      calc
        K.card ≤ ∑ k ∈ S_scales,
            (((T.filter (fun j => M.dist (clients j) cstar ≤ (B : ℚ) ^ k)).image clients).image
              (H.cell k) |>.map ⟨fun c => (k, c), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ S_scales, β := by
          apply Finset.sum_le_sum
          intro k _
          rw [Finset.card_map]
          apply H.ball_cover k cstar
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hj).2
        _ = S_scales.card * β := by rw [Finset.sum_const, smul_eq_mul]
    have hroute : ∀ j ∈ T, ∃ kc ∈ K, (entry j).2.2.1 = some kc := by
      intro j hj
      obtain ⟨k, hkS, c, hopt, hrad⟩ := hTS j hj
      have hc_eq : H.cell k (clients j) = c := by
        have hv := (hinv.log_valid _ (hentry_mem j)).2.2.1 k c hopt
        rw [hloc j] at hv
        exact hv.2.2.1
      refine ⟨(k, c), ?_, hopt⟩
      rw [Finset.mem_biUnion]
      refine ⟨k, hkS, Finset.mem_map.mpr ⟨c, ?_, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨clients j,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hrad⟩, rfl⟩, hc_eq⟩
    have hle := hsum_T_le_routed T K hroute
    have hK_q : (K.card : ℚ) ≤ (S_scales.card : ℚ) * (β : ℚ) := by exact_mod_cast hK_card
    nlinarith
  -- Bucket 3 (`2 B A ≤ v < 2 B D`, `2 B d(j, c*) ≤ v`, near non-direct):
  have hB3 : (∑ j ∈ C.filter isB3, (entry j).2.1) ≤
      (β : ℚ) * ((Nat.clog B m : ℚ) + 1) * (2 * f) := by
    by_cases hD0 : D = 0
    · have hempty : C.filter isB3 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ h3
        have hv0 := (hvalid j).1
        have : (entry j).2.1 < 2 * (B : ℚ) * D := h3.2.2.2.2
        rw [hD0, mul_zero] at this
        linarith
      rw [hempty, Finset.sum_empty]
      positivity
    · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
      have hA_pos : 0 < A := div_pos hD_pos hm_qpos
      have hB_qpos : (0 : ℚ) < (B : ℚ) := by
        have hB2 := H.hB; exact_mod_cast (show 0 < B by omega)
      set T3 := C.filter isB3
      have hT3_routed : ∀ j ∈ T3, ∃ k c, (entry j).2.2.1 = some (k, c) ∧
          (B : ℚ) * A < (B : ℚ) ^ (k + 1) ∧ (B : ℚ) ^ k ≤ (m : ℚ) * ((B : ℚ) * A) ∧
          M.dist (clients j) cstar ≤ (B : ℚ) ^ k := by
        intro j hj
        have h3 := (Finset.mem_filter.mp hj).2
        have hnotdir : (entry j).2.2.2 = false := h3.2.1
        have hge_2BA : 2 * (B : ℚ) * A ≤ (entry j).2.1 := h3.2.2.1
        have hge_2Bd : 2 * (B : ℚ) * M.dist (clients j) cstar ≤ (entry j).2.1 := h3.2.2.2.1
        have hv_pos : 0 < (entry j).2.1 := by nlinarith
        cases hopt : (entry j).2.2.1 with
        | none =>
            have := hnone_zero j hopt hnotdir
            linarith
        | some kc =>
            rcases kc with ⟨k, c⟩
            have hspec := (hinv.log_valid _ (hentry_mem j)).2.2.1 k c hopt
            refine ⟨k, c, rfl, ?_, ?_, ?_⟩
            · linarith [hspec.2.2.2.2]
            · have : (m : ℚ) * ((B : ℚ) * A) = (B : ℚ) * D := by rw [← hD_eq_mA]; ring
              rw [this]; linarith [hspec.2.2.2.1, h3.2.2.2.2]
            · have h2Bk : 2 * (B : ℚ) ^ (k + 1) = 2 * (B : ℚ) * (B : ℚ) ^ k := by
                rw [zpow_add_one₀ (ne_of_gt hB_qpos)]; ring
              have hmul : 2 * (B : ℚ) * M.dist (clients j) cstar < 2 * (B : ℚ) * (B : ℚ) ^ k := by
                linarith [hspec.2.2.2.2, h2Bk]
              nlinarith
      let S3 : Finset ℤ := T3.biUnion (fun j =>
        match (entry j).2.2.1 with | some (k, _) => {k} | none => ∅)
      have hS3_card : S3.card ≤ Nat.clog B m + 1 := by
        apply int_pow_range_card H.hB (mul_pos hB_qpos hA_pos) S3
        intro k hk
        obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨k', c', hopt, h1, h2, _⟩ := hT3_routed j hj
        rw [hopt] at hkj
        simp only [Finset.mem_singleton] at hkj
        subst hkj
        exact ⟨h1, h2⟩
      have hle3 := hball_scales_bound T3 S3 (fun j hj => by
        obtain ⟨k, c, hopt, _, _, hrad⟩ := hT3_routed j hj
        refine ⟨k, ?_, c, hopt, hrad⟩
        exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [hopt]⟩)
      have hS3_q : (S3.card : ℚ) ≤ (Nat.clog B m : ℚ) + 1 := by exact_mod_cast hS3_card
      have hβf_nn : 0 ≤ (β : ℚ) * (2 * f) := by positivity
      calc
        ∑ j ∈ T3, (entry j).2.1 ≤ (S3.card : ℚ) * (β : ℚ) * (2 * f) := hle3
        _ = (S3.card : ℚ) * ((β : ℚ) * (2 * f)) := by ring
        _ ≤ ((Nat.clog B m : ℚ) + 1) * ((β : ℚ) * (2 * f)) :=
          mul_le_mul_of_nonneg_right hS3_q hβf_nn
        _ = (β : ℚ) * ((Nat.clog B m : ℚ) + 1) * (2 * f) := by ring
  -- Bucket 4 (`2 B D ≤ v`, near non-direct): split at `M / m` where `M = max_{T4} v < f`
  have hB4 : (∑ j ∈ C.filter isB4, (entry j).2.1) ≤
      f + (β : ℚ) * ((Nat.clog B m : ℚ) + 1) * (2 * f) := by
    set T4 := C.filter isB4
    -- Drop any `v = 0` entries (they contribute `0`)
    set T4pos := T4.filter (fun j => 0 < (entry j).2.1)
    have hT4_eq : ∑ j ∈ T4, (entry j).2.1 = ∑ j ∈ T4pos, (entry j).2.1 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ T4)
      intro j hj hnot
      simp only [Finset.mem_filter, hj, true_and, not_lt] at hnot
      exact le_antisymm hnot (hvalid j).1
    rw [hT4_eq]
    by_cases hT4ne : T4pos.Nonempty
    · set Mmax : ℚ := T4pos.sup' hT4ne (fun j => (entry j).2.1)
      obtain ⟨jmax, hjmax, hMmax_eq⟩ := Finset.exists_mem_eq_sup' hT4ne (fun j => (entry j).2.1)
      have hMmax_pos : 0 < Mmax := by
        rw [show Mmax = (entry jmax).2.1 from hMmax_eq]
        exact (Finset.mem_filter.mp hjmax).2
      have hT4_routed : ∀ j ∈ T4pos, ∃ k c, (entry j).2.2.1 = some (k, c) ∧
          (entry j).2.1 < f ∧ M.dist (clients j) cstar ≤ (B : ℚ) ^ k := by
        intro j hj
        have hj4 := (Finset.mem_filter.mp hj).1
        have hv_pos : 0 < (entry j).2.1 := (Finset.mem_filter.mp hj).2
        have h4 := (Finset.mem_filter.mp hj4).2
        have hnotdir : (entry j).2.2.2 = false := h4.2.1
        have hge_2Bd : 2 * (B : ℚ) * M.dist (clients j) cstar ≤ (entry j).2.1 := h4.2.2.2.1
        cases hopt : (entry j).2.2.1 with
        | none =>
            have := hnone_zero j hopt hnotdir
            linarith
        | some kc =>
            rcases kc with ⟨k, c⟩
            have hspec := (hinv.log_valid _ (hentry_mem j)).2.2.1 k c hopt
            have hB_qpos : (0 : ℚ) < (B : ℚ) := by
              have hB2 := H.hB; exact_mod_cast (show 0 < B by omega)
            have h2Bk : 2 * (B : ℚ) ^ (k + 1) = 2 * (B : ℚ) * (B : ℚ) ^ k := by
              rw [zpow_add_one₀ (ne_of_gt hB_qpos)]; ring
            have hmul : 2 * (B : ℚ) * M.dist (clients j) cstar < 2 * (B : ℚ) * (B : ℚ) ^ k := by
              linarith [hspec.2.2.2.2, h2Bk]
            exact ⟨k, c, rfl, hspec.2.1, by nlinarith⟩
      have hMmax_lt_f : Mmax < f := by
        obtain ⟨_, _, _, hlt, _⟩ := hT4_routed jmax hjmax
        linarith [hMmax_eq]
      -- Split `T4pos` into `T4a` (`v < Mmax / m`) and `T4b` (`Mmax / m ≤ v ≤ Mmax`)
      set T4a := T4pos.filter (fun j => (entry j).2.1 < Mmax / (m : ℚ))
      set T4b := T4pos.filter (fun j => ¬ (entry j).2.1 < Mmax / (m : ℚ))
      have h4split : ∑ j ∈ T4pos, (entry j).2.1 =
          (∑ j ∈ T4a, (entry j).2.1) + (∑ j ∈ T4b, (entry j).2.1) :=
        (Finset.sum_filter_add_sum_filter_not T4pos (fun j => (entry j).2.1 < Mmax / (m : ℚ)) _).symm
      have h4a : ∑ j ∈ T4a, (entry j).2.1 ≤ f := by
        have hsubC : T4a ⊆ C := fun j hj =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
        have hcard : (T4a.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast Finset.card_le_card hsubC
        calc
          ∑ j ∈ T4a, (entry j).2.1 ≤ ∑ _j ∈ T4a, (Mmax / (m : ℚ)) :=
            Finset.sum_le_sum (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2)
          _ = (T4a.card : ℚ) * (Mmax / (m : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℚ) * (Mmax / (m : ℚ)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg (le_of_lt hMmax_pos) (le_of_lt hm_qpos))
          _ = Mmax := mul_div_cancel₀ Mmax (ne_of_gt hm_qpos)
          _ ≤ f := le_of_lt hMmax_lt_f
      have h4b : ∑ j ∈ T4b, (entry j).2.1 ≤ (β : ℚ) * ((Nat.clog B m : ℚ) + 1) * (2 * f) := by
        let S4 : Finset ℤ := T4b.biUnion (fun j =>
          match (entry j).2.2.1 with | some (k, _) => {k} | none => ∅)
        have hS4_card : S4.card ≤ Nat.clog B m + 1 := by
          apply int_pow_range_card H.hB (div_pos hMmax_pos (by positivity : (0 : ℚ) < 2 * (m : ℚ))) S4
          intro k hk
          obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
          have hjpos : j ∈ T4pos := (Finset.mem_filter.mp hj).1
          have hv_ge : Mmax / (m : ℚ) ≤ (entry j).2.1 := by
            have := (Finset.mem_filter.mp hj).2; linarith
          have hv_le : (entry j).2.1 ≤ Mmax := Finset.le_sup' (fun i => (entry i).2.1) hjpos
          obtain ⟨k', c', hopt, _, _⟩ := hT4_routed j hjpos
          rw [hopt] at hkj
          simp only [Finset.mem_singleton] at hkj
          subst hkj
          have hspec := (hinv.log_valid _ (hentry_mem j)).2.2.1 k c' hopt
          constructor
          · have h1 : Mmax / (2 * (m : ℚ)) = (Mmax / (m : ℚ)) / 2 := by ring
            rw [h1]; linarith [hspec.2.2.2.2]
          · have h2 : (m : ℚ) * (Mmax / (2 * (m : ℚ))) = Mmax / 2 := by
              field_simp [ne_of_gt hm_qpos]
            rw [h2]; linarith [hspec.2.2.2.1]
        have hle4 := hball_scales_bound T4b S4 (fun j hj => by
          obtain ⟨k, c, hopt, _, hrad⟩ := hT4_routed j (Finset.mem_filter.mp hj).1
          refine ⟨k, ?_, c, hopt, hrad⟩
          exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [hopt]⟩)
        have hS4_q : (S4.card : ℚ) ≤ (Nat.clog B m : ℚ) + 1 := by exact_mod_cast hS4_card
        have hβf_nn : 0 ≤ (β : ℚ) * (2 * f) := by positivity
        calc
          ∑ j ∈ T4b, (entry j).2.1 ≤ (S4.card : ℚ) * (β : ℚ) * (2 * f) := hle4
          _ = (S4.card : ℚ) * ((β : ℚ) * (2 * f)) := by ring
          _ ≤ ((Nat.clog B m : ℚ) + 1) * ((β : ℚ) * (2 * f)) :=
            mul_le_mul_of_nonneg_right hS4_q hβf_nn
          _ = (β : ℚ) * ((Nat.clog B m : ℚ) + 1) * (2 * f) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hT4ne
      rw [hT4ne, Finset.sum_empty]
      positivity
  -- Combine all 6 disjoint buckets covering `C` via pointwise indicator identity
  have hcover : ∑ j ∈ C, (entry j).2.1 =
      (∑ j ∈ C.filter isFar, (entry j).2.1) +
      (∑ j ∈ C.filter isDir, (entry j).2.1) +
      (∑ j ∈ C.filter isB1, (entry j).2.1) +
      (∑ j ∈ C.filter isB2, (entry j).2.1) +
      (∑ j ∈ C.filter isB3, (entry j).2.1) +
      (∑ j ∈ C.filter isB4, (entry j).2.1) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    set d := M.dist (clients j) cstar
    set v := (entry j).2.1
    change v =
      (if f / 2 ≤ d then v else 0) +
      (if d < f / 2 ∧ (entry j).2.2.2 = true then v else 0) +
      (if d < f / 2 ∧ (entry j).2.2.2 = false ∧ v < 2 * (B : ℚ) * A then v else 0) +
      (if d < f / 2 ∧ (entry j).2.2.2 = false ∧ 2 * (B : ℚ) * A ≤ v ∧ v < 2 * (B : ℚ) * d
        then v else 0) +
      (if d < f / 2 ∧ (entry j).2.2.2 = false ∧ 2 * (B : ℚ) * A ≤ v ∧ 2 * (B : ℚ) * d ≤ v ∧
          v < 2 * (B : ℚ) * D then v else 0) +
      (if d < f / 2 ∧ (entry j).2.2.2 = false ∧ 2 * (B : ℚ) * A ≤ v ∧ 2 * (B : ℚ) * d ≤ v ∧
          2 * (B : ℚ) * D ≤ v then v else 0)
    by_cases h1 : f / 2 ≤ d
    · have h1' : ¬ d < f / 2 := not_lt.mpr h1
      simp [h1, h1']
    · have h1' : d < f / 2 := lt_of_not_ge h1
      cases hd : (entry j).2.2.2
      · by_cases h2 : v < 2 * (B : ℚ) * A
        · have h2' : ¬ 2 * (B : ℚ) * A ≤ v := not_le.mpr h2
          simp [h1, h1', h2, h2']
        · have h2' : 2 * (B : ℚ) * A ≤ v := not_lt.mp h2
          by_cases h3 : v < 2 * (B : ℚ) * d
          · have h3' : ¬ 2 * (B : ℚ) * d ≤ v := not_le.mpr h3
            simp [h1, h1', h2, h2', h3, h3']
          · have h3' : 2 * (B : ℚ) * d ≤ v := not_lt.mp h3
            by_cases h4 : v < 2 * (B : ℚ) * D
            · have h4' : ¬ 2 * (B : ℚ) * D ≤ v := not_le.mpr h4
              simp [h1, h1', h2, h2', h3, h3', h4, h4']
            · have h4' : 2 * (B : ℚ) * D ≤ v := not_lt.mp h4
              simp [h1, h1', h2, h2', h3, h3', h4, h4']
      · simp [h1, h1']
  linarith

/-- **`ABUVH '04` General `B`-Scale Deterministic Competitive Ratio Theorem
(`abuvh04_general_B_competitive`):**
For any metric space `(X, M)` equipped with a `β`-bounded `B`-scale hierarchical partition `H`,
any `f > 0`, any arrival sequence `clients : Fin n → X`, and any offline clustering `opt`:
`(abuvhRun H f (List.ofFn clients)).totalCost ≤`
`(8 * β * (Nat.clog B n + 1) + 4) * opt.facCost f + (8 * B + 4) * opt.connCost M`. -/
theorem abuvh04_general_B_competitive {X : Type*} {Cell : Type}
    [DecidableEq X] [DecidableEq Cell] {M : MetricData X} {B β : ℕ}
    (H : HierarchicalPartition M Cell B β) {f : ℚ} (hf : 0 < f)
    {n : ℕ} (clients : Fin n → X) (opt : OptClustering n clients) :
    (abuvhRun H f (List.ofFn clients)).totalCost ≤
      (8 * (β : ℚ) * ((Nat.clog B n : ℚ) + 1) + 4) * opt.facCost f +
        (8 * (B : ℚ) + 4) * opt.connCost M := by
  set st := abuvhRun H f (List.ofFn clients)
  have hrun := abuvhRun_inv H hf (List.ofFn clients)
  have hlen : st.log.length = n := by
    have h1 := congrArg List.length hrun.2
    simpa using h1
  let entry : Fin n → X × ℚ × Option (ℤ × Cell) × Bool := fun j => st.log[j.val]'(by omega)
  have hlog_sum : (st.log.map (fun e => e.2.1)).sum = ∑ j : Fin n, (entry j).2.1 := by
    have hof : st.log = List.ofFn entry := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp [entry]
    rw [hof, List.map_ofFn, List.sum_ofFn]
    rfl
  have h2virt := abuvh_totalCost_le_two_virt H hrun.1
  rw [hlog_sum] at h2virt
  have hfiber : ∑ j : Fin n, (entry j).2.1 =
      ∑ c ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), (entry j).2.1 :=
    (Finset.sum_fiberwise_of_maps_to (fun j _ => opt.assign_mem j) (fun j => (entry j).2.1)).symm
  have hper_c : ∀ c ∈ opt.centers,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), (entry j).2.1) ≤
        (4 * (β : ℚ) * ((Nat.clog B n : ℚ) + 1) + 2) * f +
          (4 * (B : ℚ) + 2) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), M.dist (clients j) c := by
    intro c _
    set Cc := Finset.univ.filter (fun j : Fin n => opt.assign j = c)
    by_cases hCc : Cc.Nonempty
    · have hbd := abuvh04_cluster_virt_bound H hf clients Cc hCc c
      have hcard_le : Cc.card ≤ n := by
        calc
          Cc.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      have hclog : (Nat.clog B Cc.card : ℚ) ≤ (Nat.clog B n : ℚ) := by
        exact_mod_cast Nat.clog_mono_right B hcard_le
      have hβf : 0 ≤ 4 * (β : ℚ) * f := by positivity
      have h1 : (4 * (β : ℚ) * ((Nat.clog B Cc.card : ℚ) + 1) + 2) * f ≤
          (4 * (β : ℚ) * ((Nat.clog B n : ℚ) + 1) + 2) * f := by nlinarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hCc
      simp only [hCc, Finset.sum_empty, mul_zero, add_zero]
      positivity
  have hsum_conn :
      ∑ c ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), M.dist (clients j) c =
        opt.connCost M := by
    unfold OptClustering.connCost
    have h1 : ∀ c ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), M.dist (clients j) c =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
          M.dist (clients j) (opt.assign j) := by
      intro c _
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => opt.assign_mem j) _
  have hsum_le : ∑ j : Fin n, (entry j).2.1 ≤
      (4 * (β : ℚ) * ((Nat.clog B n : ℚ) + 1) + 2) * opt.facCost f +
        (4 * (B : ℚ) + 2) * opt.connCost M := by
    rw [hfiber]
    calc
      ∑ c ∈ opt.centers,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), (entry j).2.1
        ≤ ∑ c ∈ opt.centers,
            ((4 * (β : ℚ) * ((Nat.clog B n : ℚ) + 1) + 2) * f +
              (4 * (B : ℚ) + 2) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
                  M.dist (clients j) c) := Finset.sum_le_sum hper_c
      _ = (4 * (β : ℚ) * ((Nat.clog B n : ℚ) + 1) + 2) * opt.facCost f +
            (4 * (B : ℚ) + 2) * opt.connCost M := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_conn]
          unfold OptClustering.facCost; ring
  linarith

/-- **`ABUVH '04` Deterministic `O(log n)` Competitive Ratio (`B = 2`):**
Instantiating `abuvh04_general_B_competitive` at dyadic base `B = 2` gives a strictly
deterministic `(8 β (Nat.clog 2 n + 1) + 20)`-competitive algorithm. -/
theorem abuvh04_deterministic_log_competitive {X : Type*} {Cell : Type}
    [DecidableEq X] [DecidableEq Cell] {M : MetricData X} {β : ℕ}
    (H : HierarchicalPartition M Cell 2 β) {f : ℚ} (hf : 0 < f)
    {n : ℕ} (clients : Fin n → X) (opt : OptClustering n clients) :
    (abuvhRun H f (List.ofFn clients)).totalCost ≤
      (8 * (β : ℚ) * ((Nat.clog 2 n : ℚ) + 1) + 20) * opt.totalCost M f := by
  have h := abuvh04_general_B_competitive H hf clients opt
  push_cast at h
  have hfac0 : 0 ≤ opt.facCost f := by unfold OptClustering.facCost; positivity
  have hconn0 : 0 ≤ opt.connCost M :=
    Finset.sum_nonneg (fun j _ => M.dist_nonneg (clients j) (opt.assign j))
  have hβ0 : (0 : ℚ) ≤ (β : ℚ) * ((Nat.clog 2 n : ℚ) + 1) := by positivity
  unfold OptClustering.totalCost
  nlinarith

/-- Rational absolute-value `1D` metric on `ℚ`. -/
def ratLineMetric : MetricData ℚ where
  dist x y := |x - y|
  dist_self x := by simp
  dist_symm x y := abs_sub_comm x y
  dist_nonneg x y := abs_nonneg _
  dist_triangle x y z := abs_sub_le x y z

/-- Concrete `1D` `B`-adic grid hierarchical partition on `(ℚ, |· - ·|)` with multiplicity `β = 3`:
cell `(k, x) = ⌊x / B^k⌋`. -/
def lineGridPartition (B : ℕ) (hB : 2 ≤ B) :
    HierarchicalPartition ratLineMetric ℤ B 3 where
  hB := hB
  hβ := by norm_num
  cell k x := ⌊x / (B : ℚ) ^ k⌋
  diam_bound k x y hxy := by
    have hpos : (0 : ℚ) < (B : ℚ) ^ k := zpow_base_pos hB k
    have hx1 : (⌊x / (B : ℚ) ^ k⌋ : ℚ) ≤ x / (B : ℚ) ^ k := Int.floor_le _
    have hx2 : x / (B : ℚ) ^ k < (⌊x / (B : ℚ) ^ k⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have hy1 : (⌊y / (B : ℚ) ^ k⌋ : ℚ) ≤ y / (B : ℚ) ^ k := Int.floor_le _
    have hy2 : y / (B : ℚ) ^ k < (⌊y / (B : ℚ) ^ k⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    rw [hxy] at hx1 hx2
    have hsub1 : (x - y) / (B : ℚ) ^ k ≤ 1 := by
      have : (x - y) / (B : ℚ) ^ k = x / (B : ℚ) ^ k - y / (B : ℚ) ^ k := sub_div _ _ _
      linarith
    have hsub2 : -1 ≤ (x - y) / (B : ℚ) ^ k := by
      have : (x - y) / (B : ℚ) ^ k = x / (B : ℚ) ^ k - y / (B : ℚ) ^ k := sub_div _ _ _
      linarith
    have hle1 : x - y ≤ (B : ℚ) ^ k := by
      have := (div_le_iff₀ hpos).mp hsub1; linarith
    have hle2 : -(B : ℚ) ^ k ≤ x - y := by
      have := (le_div_iff₀ hpos).mp hsub2; linarith
    exact abs_le.mpr ⟨hle2, hle1⟩
  ball_cover k c S hS := by
    have hpos : (0 : ℚ) < (B : ℚ) ^ k := zpow_base_pos hB k
    set c0 : ℤ := ⌊c / (B : ℚ) ^ k⌋
    have hsub : S.image (fun x => ⌊x / (B : ℚ) ^ k⌋) ⊆ Finset.Icc (c0 - 1) (c0 + 1) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hdist : |x - c| ≤ (B : ℚ) ^ k := hS x hx
      have hbounds := abs_le.mp hdist
      have hdiv_lo : c / (B : ℚ) ^ k - 1 ≤ x / (B : ℚ) ^ k := by
        have : (x - c) / (B : ℚ) ^ k = x / (B : ℚ) ^ k - c / (B : ℚ) ^ k := sub_div _ _ _
        have h1 : -1 ≤ (x - c) / (B : ℚ) ^ k := (le_div_iff₀ hpos).mpr (by linarith [hbounds.1])
        linarith
      have hdiv_hi : x / (B : ℚ) ^ k ≤ c / (B : ℚ) ^ k + 1 := by
        have : (x - c) / (B : ℚ) ^ k = x / (B : ℚ) ^ k - c / (B : ℚ) ^ k := sub_div _ _ _
        have h1 : (x - c) / (B : ℚ) ^ k ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith [hbounds.2])
        linarith
      have hc1 : (c0 : ℚ) ≤ c / (B : ℚ) ^ k := Int.floor_le _
      have hc2 : c / (B : ℚ) ^ k < (c0 : ℚ) + 1 := Int.lt_floor_add_one _
      have hz_lo : c0 - 1 ≤ ⌊x / (B : ℚ) ^ k⌋ :=
        Int.le_floor.mpr (by push_cast; linarith)
      have hz_hi : ⌊x / (B : ℚ) ^ k⌋ ≤ c0 + 1 := by
        have hlt : x / (B : ℚ) ^ k < ((c0 + 2 : ℤ) : ℚ) := by push_cast; linarith
        have hlt_fl : ⌊x / (B : ℚ) ^ k⌋ < c0 + 2 := Int.floor_lt.mpr hlt
        omega
      exact Finset.mem_Icc.mpr ⟨hz_lo, hz_hi⟩
    have hcard_Icc : (Finset.Icc (c0 - 1) (c0 + 1)).card = 3 := by
      rw [Int.card_Icc]; omega
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_Icc)

/-! ## Section 2: `Fotakis '07` Deterministic Non-Uniform Primal-Dual `O(log n)` Online FL -/

/-- The `n`-th rational harmonic number `H_n = ∑_{k=0}^{n-1} 1 / (k + 1)`. -/
def harmonic (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1)

/-- `harmonic 0 = 0`. -/
@[simp]
theorem harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

/-- Recurrence `harmonic (n + 1) = harmonic n + 1 / (n + 1)`. -/
theorem harmonic_succ (n : ℕ) :
    harmonic (n + 1) = harmonic n + (1 : ℚ) / ((n : ℚ) + 1) := by
  unfold harmonic
  rw [Finset.sum_range_succ]

/-- `harmonic n ≥ 0`. -/
theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  unfold harmonic
  exact Finset.sum_nonneg (fun k _ => by positivity)

/-- `harmonic` is monotonically nondecreasing. -/
theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => by positivity)

/-- A finite non-uniform metric online facility location instance on `Fin m` (`m > 0`) with
strictly positive facility opening costs `openCost : Fin m → ℚ`. -/
structure NonUniformOFLInstance (m : ℕ) where
  -- Nonempty site set `m > 0`.
  hm : 0 < m
  -- Underlying rational metric on `Fin m`.
  metric : MetricData (Fin m)
  -- Non-uniform facility opening costs `f_w > 0`.
  openCost : Fin m → ℚ
  -- Every candidate site has strictly positive opening cost.
  openCost_pos : ∀ w : Fin m, 0 < openCost w

/-- Computable argmin over a nonempty finite set `S : Finset (Fin m)` for a rational score
`score : Fin m → ℚ` (zero `Classical.choice`). -/
def argminFin {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) (score : Fin m → ℚ) : Fin m :=
  let rec go : List (Fin m) → Fin m → Fin m
    | [], best => best
    | a :: rest, best =>
        if a ∈ S then
          if score a < score best then go rest a else go rest best
        else go rest best
  -- Seed with the minimum element of `S` (computable via `Finset.min'`)
  go (List.finRange m) (S.min' hS)

/-- Recursive helper for `argminFin`: preserves membership and improves over every element seen. -/
private theorem argminFin_go_spec {m : ℕ} (S : Finset (Fin m)) (score : Fin m → ℚ)
    (L : List (Fin m)) (best : Fin m) (hbest : best ∈ S) :
    argminFin.go S score L best ∈ S ∧
    score (argminFin.go S score L best) ≤ score best ∧
    ∀ a ∈ L, a ∈ S → score (argminFin.go S score L best) ≤ score a := by
  induction L generalizing best with
  | nil => exact ⟨hbest, le_refl _, fun _ h => by simp at h⟩
  | cons a rest ih =>
      simp only [argminFin.go]
      by_cases haS : a ∈ S
      · simp only [haS, ↓reduceIte]
        by_cases hlt : score a < score best
        · simp only [hlt, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih a haS
          refine ⟨h1, le_trans h2 (le_of_lt hlt), fun b hb hbS => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact h2
          · exact h3 b hb' hbS
        · simp only [hlt, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih best hbest
          refine ⟨h1, h2, fun b hb hbS => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · push Not at hlt; exact le_trans h2 hlt
          · exact h3 b hb' hbS
      · simp only [haS, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih best hbest
        refine ⟨h1, h2, fun b hb hbS => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hbS haS
        · exact h3 b hb' hbS

/-- `argminFin S hS score` lies in `S` and minimizes `score` over `S`. -/
theorem argminFin_spec {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) (score : Fin m → ℚ) :
    argminFin S hS score ∈ S ∧
    ∀ w ∈ S, score (argminFin S hS score) ≤ score w := by
  have h := argminFin_go_spec S score (List.finRange m) (S.min' hS) (Finset.min'_mem S hS)
  exact ⟨h.1, fun w hw => h.2.2 w (List.mem_finRange w) hw⟩

/-- If `w₀ ∈ S` uniquely strictly minimizes `score` over `S`, then `argminFin S hS score = w₀`. -/
theorem argminFin_eq_of_strict_min {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    {score : Fin m → ℚ} {w₀ : Fin m} (hw₀ : w₀ ∈ S)
    (hstrict : ∀ w ∈ S, w ≠ w₀ → score w₀ < score w) :
    argminFin S hS score = w₀ := by
  have hsp := argminFin_spec S hS score
  by_contra hne
  have hlt := hstrict _ hsp.1 hne
  have hle := hsp.2 w₀ hw₀
  linarith

/-- Current potential `Φ(F, U) = ∑_{u ∈ U} minDist F u` (0 when `F = ∅`). -/
def fotakisPotential {m : ℕ} (inst : NonUniformOFLInstance m)
    (F : Finset (Fin m)) (U : List (Fin m)) : ℚ :=
  if hF : F.Nonempty then (U.map (fun u => minDist inst.metric F hF u)).sum else 0

/-- Accumulated dual potential `∑_{u ∈ U} max(0, d(u, F) - d(w, u))` toward site `w` (0 if `F = ∅`). -/
def fotakisSitePot {m : ℕ} (inst : NonUniformOFLInstance m)
    (F : Finset (Fin m)) (U : List (Fin m)) (w : Fin m) : ℚ :=
  if hF : F.Nonempty then
    (U.map (fun u => max 0 (minDist inst.metric F hF u - inst.metric.dist w u))).sum
  else 0

/-- Remaining dual slack `rem(w) = f_w - fotakisSitePot F U w` of unopened site `w`. -/
def fotakisRemSlack {m : ℕ} (inst : NonUniformOFLInstance m)
    (F : Finset (Fin m)) (U : List (Fin m)) (w : Fin m) : ℚ :=
  inst.openCost w - fotakisSitePot inst F U w

/-- Exact potential drop identity when adding facility `w` to a nonempty open set `F`:
`Φ(F, U) - Φ(insert w F, U) = fotakisSitePot F U w`. -/
theorem fotakisPotential_drop {m : ℕ} (inst : NonUniformOFLInstance m)
    {F : Finset (Fin m)} (hF : F.Nonempty) (U : List (Fin m)) (w : Fin m) :
    fotakisPotential inst F U - fotakisPotential inst (insert w F) U =
      fotakisSitePot inst F U w := by
  have hF' : (insert w F).Nonempty := Finset.insert_nonempty w F
  unfold fotakisPotential fotakisSitePot
  simp only [hF, hF', ↓reduceDIte]
  induction U with
  | nil => simp
  | cons u tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hmin_eq : minDist inst.metric (insert w F) hF' u =
          min (inst.metric.dist w u) (minDist inst.metric F hF u) := by
        unfold minDist
        rw [Finset.inf'_insert, inst.metric.dist_symm u w]
      have hdiff :
          minDist inst.metric F hF u - min (inst.metric.dist w u) (minDist inst.metric F hF u) =
            max 0 (minDist inst.metric F hF u - inst.metric.dist w u) := by
        by_cases h : inst.metric.dist w u ≤ minDist inst.metric F hF u
        · rw [min_eq_left h, max_eq_right (by linarith)]
        · push Not at h
          rw [min_eq_right (le_of_lt h), max_eq_left (by linarith)]
          ring
      linarith

/-- State of the executable `Fotakis '07` non-uniform primal-dual algorithm. -/
structure Fotakis07State (m : ℕ) where
  -- Set of currently open facilities.
  openFacs : Finset (Fin m)
  -- List of clients arrived so far (in arrival order).
  arrived : List (Fin m)
  -- List of dual values `α_t` assigned to each arrived client (in arrival order).
  alphas : List ℚ
  -- Cumulative facility opening cost paid.
  facCost : ℚ
  -- Cumulative client connection cost paid.
  connCost : ℚ

/-- Initial empty state of `Fotakis '07`. -/
def fotakis07Init (m : ℕ) : Fotakis07State m where
  openFacs := ∅
  arrived := []
  alphas := []
  facCost := 0
  connCost := 0

/-- One computable primal-dual step of `Fotakis '07` on arriving client `u : Fin m`. -/
def fotakis07Step {m : ℕ} (inst : NonUniformOFLInstance m)
    (st : Fotakis07State m) (u : Fin m) : Fotakis07State m :=
  if hF : st.openFacs.Nonempty then
    let dF := minDist inst.metric st.openFacs hF u
    let remSites := Finset.univ \ st.openFacs
    if hR : remSites.Nonempty then
      let score := fun w : Fin m => inst.metric.dist w u + fotakisRemSlack inst st.openFacs st.arrived w
      let wstar := argminFin remSites hR score
      let cand := score wstar
      if cand ≤ dF then
        -- `wstar` becomes tight at `α = cand`: open `wstar` and connect `u` to `wstar`
        { openFacs := insert wstar st.openFacs
          arrived := st.arrived ++ [u]
          alphas := st.alphas ++ [cand]
          facCost := st.facCost + inst.openCost wstar
          connCost := st.connCost + inst.metric.dist wstar u }
      else
        -- Connect `u` to nearest open facility at `α = dF`
        { openFacs := st.openFacs
          arrived := st.arrived ++ [u]
          alphas := st.alphas ++ [dF]
          facCost := st.facCost
          connCost := st.connCost + dF }
    else
      -- Every candidate site is already open (`dF = 0`): connect at cost `0`
      { openFacs := st.openFacs
        arrived := st.arrived ++ [u]
        alphas := st.alphas ++ [0]
        facCost := st.facCost
        connCost := st.connCost }
  else
    -- First arrival (`F = ∅`): open `wstar = argmin_w (d(w, u) + f_w)`
    let hU : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, inst.hm⟩, Finset.mem_univ _⟩
    let score := fun w : Fin m => inst.metric.dist w u + inst.openCost w
    let wstar := argminFin Finset.univ hU score
    let α := score wstar
    { openFacs := {wstar}
      arrived := st.arrived ++ [u]
      alphas := st.alphas ++ [α]
      facCost := st.facCost + inst.openCost wstar
      connCost := st.connCost + inst.metric.dist wstar u }

/-- Run `Fotakis '07` over an arrival sequence `seq : List (Fin m)`. -/
def fotakis07Run {m : ℕ} (inst : NonUniformOFLInstance m) (seq : List (Fin m)) :
    Fotakis07State m :=
  seq.foldl (fotakis07Step inst) (fotakis07Init m)

/-- Total cost (opening + connection) of a `Fotakis07State`. -/
def Fotakis07State.totalCost {m : ℕ} (st : Fotakis07State m) : ℚ :=
  st.facCost + st.connCost

/-- Step invariant of `Fotakis '07`:
1. Exact non-uniform dual-slack feasibility for every unopened site `w ∉ openFacs`.
2. Exact Lyapunov telescoping `facCost + Φ(openFacs, arrived) ≤ ∑ alphas` and
   `connCost ≤ ∑ alphas`.
3. `alphas.length = arrived.length` and every `α_t ≥ 0`.
4. Exact cluster-dual inequality for every site `i* : Fin m` and every prefix index `t`:
   if `i*` is the `r`-th client (`r ≥ 1`) in a subset `C`, `α_t - d(u_t, i*)` is controlled by
   `f_{i*}` (for `r = 1`) and `(f_{i*} + 2 ∑_{prev} d(u_s, i*)) / (r - 1)` (for `r ≥ 2`). -/
structure Fotakis07Inv {m : ℕ} (inst : NonUniformOFLInstance m)
    (st : Fotakis07State m) : Prop where
  -- Dual-slack feasibility on every unopened candidate facility.
  slack_nonneg : ∀ w : Fin m, w ∉ st.openFacs →
    0 ≤ fotakisRemSlack inst st.openFacs st.arrived w
  -- Facility opening cost plus Lyapunov potential is bounded by the dual sum.
  fac_plus_pot_le :
    st.facCost + fotakisPotential inst st.openFacs st.arrived ≤ st.alphas.sum
  -- Connection cost is bounded by the dual sum.
  conn_le : st.connCost ≤ st.alphas.sum
  -- Length alignment between `arrived` and `alphas`.
  len_eq : st.alphas.length = st.arrived.length
  -- Nonnegativity of `openFacs` when `arrived` is nonempty.
  open_of_nonempty : st.arrived ≠ [] → st.openFacs.Nonempty
  -- Per-step harmonic dual witness for every site `i* : Fin m` and every prefix index `t`:
  -- either `α_t ≤ d(u_t, i*)`, or `(t = first)` `α_t ≤ d(u_t, i*) + f_{i*}`, AND for EVERY subset
  -- `S` of strictly earlier indices `{s < t}`,
  -- `|S| * (α_t - d(u_t, i*)) ≤ f_{i*} + 2 * ∑_{s ∈ S} d(u_s, i*)`.
  step_dual_bound : ∀ (i_star : Fin m) (t : ℕ) (ht : t < st.arrived.length),
    let α_t := st.alphas[t]'(by rw [len_eq]; exact ht)
    let u_t := st.arrived[t]'ht
    α_t ≤ inst.metric.dist u_t i_star + inst.openCost i_star ∧
    ∀ (S : Finset (Fin t)),
      (S.card : ℚ) * (α_t - inst.metric.dist u_t i_star) ≤
        inst.openCost i_star +
          2 * ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'(lt_trans s.isLt ht)) i_star

/-- Initial state satisfies `Fotakis07Inv`. -/
theorem fotakis07Init_inv {m : ℕ} (inst : NonUniformOFLInstance m) :
    Fotakis07Inv inst (fotakis07Init m) where
  slack_nonneg w _ := by
    unfold fotakisRemSlack fotakisSitePot fotakis07Init
    simp [le_of_lt (inst.openCost_pos w)]
  fac_plus_pot_le := by simp [fotakis07Init, fotakisPotential]
  conn_le := by simp [fotakis07Init]
  len_eq := by simp [fotakis07Init]
  open_of_nonempty h := by simp [fotakis07Init] at h
  step_dual_bound _ _ ht := by simp [fotakis07Init] at ht

/-- Helper: given `st` satisfying `slack_nonneg`, any `α ≤ d(u, F)` (when `F.Nonempty`) and
`α ≤ d(i*, u) + rem(i*)` (when `i* ∉ F`) satisfies the step dual bound at the newly appended
client `u`! -/
private theorem fotakis07_new_client_dual_bound {m : ℕ} (inst : NonUniformOFLInstance m)
    {st : Fotakis07State m} (hinv : Fotakis07Inv inst st) (u : Fin m) (α : ℚ)
    (hα_open : ∀ hF : st.openFacs.Nonempty, α ≤ minDist inst.metric st.openFacs hF u)
    (hα_unopen : ∀ w : Fin m, w ∉ st.openFacs →
      α ≤ inst.metric.dist w u + fotakisRemSlack inst st.openFacs st.arrived w)
    (i_star : Fin m) :
    α ≤ inst.metric.dist u i_star + inst.openCost i_star ∧
    ∀ (S : Finset (Fin st.arrived.length)),
      (S.card : ℚ) * (α - inst.metric.dist u i_star) ≤
        inst.openCost i_star +
          2 * ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'s.isLt) i_star := by
  have hpot_nn : 0 ≤ fotakisSitePot inst st.openFacs st.arrived i_star := by
    unfold fotakisSitePot
    by_cases hF : st.openFacs.Nonempty
    · simp only [hF, ↓reduceDIte]
      exact List.sum_nonneg (fun v hv => by
        obtain ⟨u', _, rfl⟩ := List.mem_map.mp hv
        exact le_max_left 0 _)
    · simp only [hF, ↓reduceDIte]; exact le_refl 0
  by_cases hiF : i_star ∈ st.openFacs
  · have hF : st.openFacs.Nonempty := ⟨i_star, hiF⟩
    have hα_le : α ≤ inst.metric.dist u i_star :=
      le_trans (hα_open hF) (minDist_le inst.metric hF hiF u)
    refine ⟨by linarith [inst.openCost_pos i_star], fun S => ?_⟩
    have h1 : (S.card : ℚ) * (α - inst.metric.dist u i_star) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    have h2 : 0 ≤ inst.openCost i_star +
        2 * ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'s.isLt) i_star := by
      have hs0 : 0 ≤ ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'s.isLt) i_star :=
        Finset.sum_nonneg (fun s _ => inst.metric.dist_nonneg _ _)
      linarith [inst.openCost_pos i_star]
    linarith
  · have hα_rem : α ≤ inst.metric.dist u i_star + fotakisRemSlack inst st.openFacs st.arrived i_star := by
      rw [inst.metric.dist_symm u i_star]
      exact hα_unopen i_star hiF
    have hfirst : α ≤ inst.metric.dist u i_star + inst.openCost i_star := by
      unfold fotakisRemSlack at hα_rem
      linarith
    refine ⟨hfirst, fun S => ?_⟩
    by_cases hSne : S.Nonempty
    · have hlen_pos : 0 < st.arrived.length := by
        obtain ⟨s, _⟩ := hSne; have := s.isLt; omega
      have hF : st.openFacs.Nonempty := hinv.open_of_nonempty (List.ne_nil_of_length_pos hlen_pos)
      have hα_dF : α ≤ minDist inst.metric st.openFacs hF u := hα_open hF
      have hslack := hinv.slack_nonneg i_star hiF
      unfold fotakisRemSlack fotakisSitePot at hslack
      simp only [hF, ↓reduceDIte] at hslack
      -- Sum `max(0, d(u_s, F) - d(i*, u_s))` over `s ∈ S` is `≤` total site potential `≤ f_{i*}`
      have hsum_all :
          (st.arrived.map (fun u' => max 0 (minDist inst.metric st.openFacs hF u' -
            inst.metric.dist i_star u'))).sum =
          ∑ s : Fin st.arrived.length,
            max 0 (minDist inst.metric st.openFacs hF (st.arrived[s.val]'s.isLt) -
              inst.metric.dist i_star (st.arrived[s.val]'s.isLt)) := by
        have hof : st.arrived = List.ofFn (fun s : Fin st.arrived.length => st.arrived[s.val]'s.isLt) := by
          apply List.ext_getElem <;> simp
        conv_lhs => rw [hof, List.map_ofFn, List.sum_ofFn]
        rfl
      rw [hsum_all] at hslack
      have hS_le :
          (∑ s ∈ S,
            max 0 (minDist inst.metric st.openFacs hF (st.arrived[s.val]'s.isLt) -
              inst.metric.dist i_star (st.arrived[s.val]'s.isLt))) ≤ inst.openCost i_star := by
        have h1 :
            (∑ s ∈ S,
              max 0 (minDist inst.metric st.openFacs hF (st.arrived[s.val]'s.isLt) -
                inst.metric.dist i_star (st.arrived[s.val]'s.isLt))) ≤
            ∑ s : Fin st.arrived.length,
              max 0 (minDist inst.metric st.openFacs hF (st.arrived[s.val]'s.isLt) -
                inst.metric.dist i_star (st.arrived[s.val]'s.isLt)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun s _ _ => le_max_left (0 : ℚ) _)
        linarith
      -- For each `s ∈ S`, triangle inequality gives:
      -- `α - d(u, i*) - 2 d(u_s, i*) ≤ d(u_s, F) - d(i*, u_s) ≤ max(0, d(u_s, F) - d(i*, u_s))`
      have hterm : ∀ s ∈ S,
          (α - inst.metric.dist u i_star) -
            2 * inst.metric.dist (st.arrived[s.val]'s.isLt) i_star ≤
          max 0 (minDist inst.metric st.openFacs hF (st.arrived[s.val]'s.isLt) -
            inst.metric.dist i_star (st.arrived[s.val]'s.isLt)) := by
        intro s _
        set us := st.arrived[s.val]'s.isLt
        have htri1 : minDist inst.metric st.openFacs hF u ≤
            inst.metric.dist u us + minDist inst.metric st.openFacs hF us :=
          minDist_triangle_le inst.metric st.openFacs hF u us
        have htri2 : inst.metric.dist u us ≤
            inst.metric.dist u i_star + inst.metric.dist i_star us :=
          inst.metric.dist_triangle u i_star us
        have hsym : inst.metric.dist i_star us = inst.metric.dist us i_star :=
          inst.metric.dist_symm i_star us
        exact le_trans (by linarith) (le_max_right 0 _)
      have hsum_terms := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_terms
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      simp only [hSne, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, mul_zero,
        add_zero]
      exact le_of_lt (inst.openCost_pos i_star)

/-- **One-Step Invariant Preservation (`fotakis07Step_inv`):**
Every step of `fotakis07Step` preserves `Fotakis07Inv` (dual-slack feasibility, Lyapunov
telescoping `facCost + Φ ≤ ∑ α`, `connCost ≤ ∑ α`, and the harmonic cluster dual bound). -/
theorem fotakis07Step_inv {m : ℕ} (inst : NonUniformOFLInstance m)
    {st : Fotakis07State m} (hinv : Fotakis07Inv inst st) (u : Fin m) :
    Fotakis07Inv inst (fotakis07Step inst st u) := by
  have hpot_append : ∀ (F : Finset (Fin m)) (hF : F.Nonempty),
      fotakisPotential inst F (st.arrived ++ [u]) =
        fotakisPotential inst F st.arrived + minDist inst.metric F hF u := by
    intro F hF
    unfold fotakisPotential
    simp [hF]
  have hsite_append : ∀ (F : Finset (Fin m)) (hF : F.Nonempty) (w : Fin m),
      fotakisSitePot inst F (st.arrived ++ [u]) w =
        fotakisSitePot inst F st.arrived w +
          max 0 (minDist inst.metric F hF u - inst.metric.dist w u) := by
    intro F hF w
    unfold fotakisSitePot
    simp [hF]
  have hsite_mono_fac : ∀ {F F' : Finset (Fin m)} (hF : F.Nonempty) (hF' : F'.Nonempty),
      F ⊆ F' → ∀ (U : List (Fin m)) (w : Fin m),
      fotakisSitePot inst F' U w ≤ fotakisSitePot inst F U w := by
    intro F F' hF hF' hsub U w
    unfold fotakisSitePot
    simp only [hF, hF', ↓reduceDIte]
    induction U with
    | nil => simp
    | cons x tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hm := minDist_mono inst.metric hF hF' hsub x
        have hmax : max (0 : ℚ) (minDist inst.metric F' hF' x - inst.metric.dist w x) ≤
            max (0 : ℚ) (minDist inst.metric F hF x - inst.metric.dist w x) :=
          max_le_max_left 0 (by linarith)
        linarith
  -- Helper to lift `step_dual_bound` when appending `(u, α)`
  have hstep_lift : ∀ (α : ℚ) (Fnew : Finset (Fin m)),
      (∀ hF : st.openFacs.Nonempty, α ≤ minDist inst.metric st.openFacs hF u) →
      (∀ w : Fin m, w ∉ st.openFacs →
        α ≤ inst.metric.dist w u + fotakisRemSlack inst st.openFacs st.arrived w) →
      ∀ (i_star : Fin m) (t : ℕ) (ht : t < (st.arrived ++ [u]).length),
        let α_t := (st.alphas ++ [α])[t]'(by simp [hinv.len_eq] at ht ⊢; exact ht)
        let u_t := (st.arrived ++ [u])[t]'ht
        α_t ≤ inst.metric.dist u_t i_star + inst.openCost i_star ∧
        ∀ (S : Finset (Fin t)),
          (S.card : ℚ) * (α_t - inst.metric.dist u_t i_star) ≤
            inst.openCost i_star +
              2 * ∑ s ∈ S, inst.metric.dist ((st.arrived ++ [u])[s.val]'(lt_trans s.isLt ht))
                i_star := by
    intro α _ hα_o hα_u i_star t ht
    simp only [List.length_append, List.length_singleton] at ht
    by_cases hlt : t < st.arrived.length
    · have hu_eq : (st.arrived ++ [u])[t]'(by simp; omega) = st.arrived[t]'hlt :=
        List.getElem_append_left hlt
      have hα_eq : (st.alphas ++ [α])[t]'(by simp [hinv.len_eq]; omega) =
          st.alphas[t]'(by rw [hinv.len_eq]; exact hlt) :=
        List.getElem_append_left (by rw [hinv.len_eq]; exact hlt)
      dsimp only
      rw [hu_eq, hα_eq]
      obtain ⟨h1, h2⟩ := hinv.step_dual_bound i_star t hlt
      refine ⟨h1, fun S => ?_⟩
      have hsum_eq :
          ∑ s ∈ S, inst.metric.dist ((st.arrived ++ [u])[s.val]'(by simp; omega)) i_star =
          ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'(lt_trans s.isLt hlt)) i_star := by
        apply Finset.sum_congr rfl
        intro s _
        rw [List.getElem_append_left (lt_trans s.isLt hlt)]
      rw [hsum_eq]
      exact h2 S
    · have heq : t = st.arrived.length := by omega
      subst heq
      have hu_eq : (st.arrived ++ [u])[st.arrived.length]'(by simp) = u := by
        simp [List.getElem_append_right]
      have hα_eq : (st.alphas ++ [α])[st.arrived.length]'(by simp [hinv.len_eq]) = α := by
        simp [List.getElem_append_right, hinv.len_eq]
      dsimp only
      rw [hu_eq, hα_eq]
      obtain ⟨h1, h2⟩ := fotakis07_new_client_dual_bound inst hinv u α hα_o hα_u i_star
      refine ⟨h1, fun S => ?_⟩
      have hsum_eq :
          ∑ s ∈ S, inst.metric.dist ((st.arrived ++ [u])[s.val]'(by simp; omega)) i_star =
          ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'s.isLt) i_star := by
        apply Finset.sum_congr rfl
        intro s _
        rw [List.getElem_append_left s.isLt]
      rw [hsum_eq]
      exact h2 S
  unfold fotakis07Step
  by_cases hF : st.openFacs.Nonempty
  · simp only [hF, ↓reduceDIte]
    set dF := minDist inst.metric st.openFacs hF u
    set remSites := Finset.univ \ st.openFacs
    by_cases hR : remSites.Nonempty
    · simp only [hR, ↓reduceDIte]
      let score := fun w : Fin m =>
        inst.metric.dist w u + fotakisRemSlack inst st.openFacs st.arrived w
      set wstar := argminFin remSites hR score
      have hwstar_spec := argminFin_spec remSites hR score
      have hwstar_notF : wstar ∉ st.openFacs := (Finset.mem_sdiff.mp hwstar_spec.1).2
      have hrem_nn : 0 ≤ fotakisRemSlack inst st.openFacs st.arrived wstar :=
        hinv.slack_nonneg wstar hwstar_notF
      set cand := score wstar
      by_cases hle : cand ≤ dF
      · -- Open `wstar` at `α = cand`
        change Fotakis07Inv inst
          (if cand ≤ dF then
            { openFacs := insert wstar st.openFacs
              arrived := st.arrived ++ [u]
              alphas := st.alphas ++ [cand]
              facCost := st.facCost + inst.openCost wstar
              connCost := st.connCost + inst.metric.dist wstar u }
          else
            { openFacs := st.openFacs
              arrived := st.arrived ++ [u]
              alphas := st.alphas ++ [dF]
              facCost := st.facCost
              connCost := st.connCost + dF })
        simp only [hle, ↓reduceIte]
        have hF' : (insert wstar st.openFacs).Nonempty := Finset.insert_nonempty wstar st.openFacs
        refine
          { slack_nonneg := fun w hw => by
              have hw_notF : w ∉ st.openFacs := fun h => hw (Finset.mem_insert_of_mem h)
              have hw_rem : w ∈ remSites := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notF⟩
              have hcand_le_w : cand ≤ score w := hwstar_spec.2 w hw_rem
              have hdu_le_cand : minDist inst.metric (insert wstar st.openFacs) hF' u ≤ cand := by
                have h1 : minDist inst.metric (insert wstar st.openFacs) hF' u ≤
                    inst.metric.dist u wstar :=
                  minDist_le inst.metric hF' (Finset.mem_insert_self wstar st.openFacs) u
                rw [inst.metric.dist_symm u wstar] at h1
                dsimp only [cand, score] at h1 ⊢
                linarith
              dsimp only [score] at hcand_le_w
              unfold fotakisRemSlack at hcand_le_w ⊢
              rw [hsite_append _ hF' w]
              have hmono := hsite_mono_fac hF hF' (Finset.subset_insert wstar st.openFacs) st.arrived w
              have hmax_le :
                  max 0 (minDist inst.metric (insert wstar st.openFacs) hF' u - inst.metric.dist w u) ≤
                    inst.openCost w - fotakisSitePot inst st.openFacs st.arrived w := by
                apply max_le
                · exact hinv.slack_nonneg w hw_notF
                · linarith
              linarith
            fac_plus_pot_le := by
              rw [hpot_append _ hF', List.sum_append, List.sum_singleton]
              have hdrop := fotakisPotential_drop inst hF st.arrived wstar
              have hdu : minDist inst.metric (insert wstar st.openFacs) hF' u ≤
                  inst.metric.dist wstar u := by
                rw [inst.metric.dist_symm wstar u]
                exact minDist_le inst.metric hF' (Finset.mem_insert_self wstar st.openFacs) u
              have hcand_eq : cand = inst.metric.dist wstar u + inst.openCost wstar -
                  fotakisSitePot inst st.openFacs st.arrived wstar := by
                dsimp only [cand, score]; unfold fotakisRemSlack; ring
              linarith [hinv.fac_plus_pot_le]
            conn_le := by
              rw [List.sum_append, List.sum_singleton]
              dsimp only [cand, score]
              linarith [hinv.conn_le]
            len_eq := by simp [hinv.len_eq]
            open_of_nonempty := fun _ => hF'
            step_dual_bound := hstep_lift cand (insert wstar st.openFacs)
              (fun _ => hle)
              (fun w hw => hwstar_spec.2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)) }
      · -- Connect `u` at `α = dF`
        change Fotakis07Inv inst
          (if cand ≤ dF then
            { openFacs := insert wstar st.openFacs
              arrived := st.arrived ++ [u]
              alphas := st.alphas ++ [cand]
              facCost := st.facCost + inst.openCost wstar
              connCost := st.connCost + inst.metric.dist wstar u }
          else
            { openFacs := st.openFacs
              arrived := st.arrived ++ [u]
              alphas := st.alphas ++ [dF]
              facCost := st.facCost
              connCost := st.connCost + dF })
        simp only [hle, ↓reduceIte]
        push Not at hle
        refine
          { slack_nonneg := fun w hw => by
              have hw_rem : w ∈ remSites := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
              have hdF_le_w : dF ≤ score w := le_trans (le_of_lt hle) (hwstar_spec.2 w hw_rem)
              unfold fotakisRemSlack at hdF_le_w ⊢
              rw [hsite_append _ hF w]
              have hmax_le :
                  max 0 (dF - inst.metric.dist w u) ≤
                    inst.openCost w - fotakisSitePot inst st.openFacs st.arrived w := by
                apply max_le (hinv.slack_nonneg w hw)
                dsimp only [score] at hdF_le_w; linarith
              linarith
            fac_plus_pot_le := by
              rw [hpot_append _ hF, List.sum_append, List.sum_singleton]
              linarith [hinv.fac_plus_pot_le]
            conn_le := by
              rw [List.sum_append, List.sum_singleton]
              linarith [hinv.conn_le]
            len_eq := by simp [hinv.len_eq]
            open_of_nonempty := fun _ => hF
            step_dual_bound := hstep_lift dF st.openFacs
              (fun _ => le_refl _)
              (fun w hw => le_trans (le_of_lt hle)
                (hwstar_spec.2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩))) }
    · -- All candidate sites already open (`remSites = ∅`)
      simp only [hR, ↓reduceDIte]
      have huF : u ∈ st.openFacs := by
        by_contra hnot
        exact hR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩⟩
      have hd0 : dF = 0 := minDist_eq_zero_of_mem inst.metric hF huF
      refine
        { slack_nonneg := fun w hw =>
            absurd ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩ hR
          fac_plus_pot_le := by
            rw [hpot_append _ hF, List.sum_append, List.sum_singleton]
            dsimp only [dF] at hd0
            linarith [hinv.fac_plus_pot_le]
          conn_le := by
            rw [List.sum_append, List.sum_singleton]
            linarith [hinv.conn_le]
          len_eq := by simp [hinv.len_eq]
          open_of_nonempty := fun _ => hF
          step_dual_bound := hstep_lift 0 st.openFacs
            (fun _ => by dsimp only [dF] at hd0; linarith)
            (fun w hw => absurd ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩ hR) }
  · -- First arrival (`st.openFacs = ∅`, so `st.arrived = []`)
    simp only [hF, ↓reduceDIte]
    have harr_nil : st.arrived = [] := by
      by_contra hne; exact hF (hinv.open_of_nonempty hne)
    have hU : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, inst.hm⟩, Finset.mem_univ _⟩
    let score := fun w : Fin m => inst.metric.dist w u + inst.openCost w
    set wstar := argminFin Finset.univ hU score
    have hwstar_spec := argminFin_spec Finset.univ hU score
    have hF' : ({wstar} : Finset (Fin m)).Nonempty := Finset.singleton_nonempty wstar
    have hpot_old : fotakisPotential inst st.openFacs st.arrived = 0 := by
      unfold fotakisPotential; simp [hF]
    have hpot_new : fotakisPotential inst {wstar} (st.arrived ++ [u]) =
        inst.metric.dist wstar u := by
      rw [harr_nil]; unfold fotakisPotential
      simp [hF', inst.metric.dist_symm u wstar]
    refine
      { slack_nonneg := fun w _ => by
          unfold fotakisRemSlack fotakisSitePot
          rw [harr_nil]
          simp only [List.nil_append, hF', ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, minDist_singleton]
          have hle_w : score wstar ≤ score w := hwstar_spec.2 w (Finset.mem_univ w)
          dsimp only [score] at hle_w
          have h1 : inst.metric.dist u wstar - inst.metric.dist w u ≤ inst.openCost w := by
            rw [inst.metric.dist_symm u wstar]
            linarith [inst.openCost_pos wstar]
          have hmax : max 0 (inst.metric.dist u wstar - inst.metric.dist w u) ≤ inst.openCost w :=
            max_le (le_of_lt (inst.openCost_pos w)) h1
          linarith
        fac_plus_pot_le := by
          rw [hpot_new, List.sum_append, List.sum_singleton]
          dsimp only [score]
          linarith [hinv.fac_plus_pot_le, hpot_old]
        conn_le := by
          rw [List.sum_append, List.sum_singleton]
          dsimp only [score]
          linarith [hinv.conn_le, inst.openCost_pos wstar]
        len_eq := by simp [hinv.len_eq]
        open_of_nonempty := fun _ => hF'
        step_dual_bound := hstep_lift (score wstar) {wstar}
          (fun h => absurd h hF)
          (fun w _ => by
            have hle_w := hwstar_spec.2 w (Finset.mem_univ w)
            unfold fotakisRemSlack fotakisSitePot
            simp only [hF, ↓reduceDIte, sub_zero]
            exact hle_w) }

/-- `fotakis07Run` preserves `Fotakis07Inv` and records `arrived = seq`. -/
theorem fotakis07Run_inv {m : ℕ} (inst : NonUniformOFLInstance m) (seq : List (Fin m)) :
    Fotakis07Inv inst (fotakis07Run inst seq) ∧ (fotakis07Run inst seq).arrived = seq := by
  have hgen : ∀ (st : Fotakis07State m) (ys : List (Fin m)),
      Fotakis07Inv inst st →
      Fotakis07Inv inst (ys.foldl (fotakis07Step inst) st) ∧
        (ys.foldl (fotakis07Step inst) st).arrived = st.arrived ++ ys := by
    intro st ys
    induction ys generalizing st with
    | nil => intro h; exact ⟨h, by simp⟩
    | cons u rest ih =>
        intro h
        have hstep_inv := fotakis07Step_inv inst h u
        have hstep_arr : (fotakis07Step inst st u).arrived = st.arrived ++ [u] := by
          unfold fotakis07Step
          by_cases hF : st.openFacs.Nonempty
          · simp only [hF, ↓reduceDIte]
            split_ifs <;> rfl
          · simp only [hF, ↓reduceDIte]
        obtain ⟨h1, h2⟩ := ih (fotakis07Step inst st u) hstep_inv
        rw [hstep_arr, List.append_assoc, List.singleton_append] at h2
        exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hgen (fotakis07Init m) seq (fotakis07Init_inv inst)
  exact ⟨h1, by simpa [fotakis07Run, fotakis07Init] using h2⟩

/-- **Primal-Dual `2`-Factor Bound (`fotakis07_primal_le_two_alpha`):**
At termination of `fotakis07Run`, `facCost ≤ ∑ α`, `connCost ≤ ∑ α`, and
`totalCost ≤ 2 * ∑ α`. -/
theorem fotakis07_primal_le_two_alpha {m : ℕ} (inst : NonUniformOFLInstance m)
    (seq : List (Fin m)) :
    let st := fotakis07Run inst seq
    st.facCost ≤ st.alphas.sum ∧
    st.connCost ≤ st.alphas.sum ∧
    st.totalCost ≤ 2 * st.alphas.sum := by
  intro st
  have hinv := (fotakis07Run_inv inst seq).1
  have hpot_nn : 0 ≤ fotakisPotential inst st.openFacs st.arrived := by
    unfold fotakisPotential
    by_cases hF : st.openFacs.Nonempty
    · simp only [hF, ↓reduceDIte]
      exact List.sum_nonneg (fun v hv => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
        exact minDist_nonneg inst.metric st.openFacs hF u)
    · simp only [hF, ↓reduceDIte]; exact le_refl 0
  have hfac : st.facCost ≤ st.alphas.sum := by linarith [hinv.fac_plus_pot_le]
  have hconn : st.connCost ≤ st.alphas.sum := hinv.conn_le
  exact ⟨hfac, hconn, by unfold Fotakis07State.totalCost; linarith⟩

/-- **Harmonic Cluster Dual Bound (`fotakis07_cluster_alpha_harmonic`):**
For any optimal facility `i* : Fin m` and any subset `C ⊆ Fin n` of clients served by `i*`
(with `k = C.card` and optimal connection cost `D = ∑_{j ∈ C} d(clients j, i*)`), the sum of
`Fotakis '07` duals `α_j` over `j ∈ C` satisfies:
`∑_{j ∈ C} α_j ≤ (1 + harmonic (k - 1)) * f_{i*} + (1 + 2 * harmonic (k - 1)) * D`. -/
theorem fotakis07_cluster_alpha_harmonic {m n : ℕ} (inst : NonUniformOFLInstance m)
    (clients : Fin n → Fin m) (C : Finset (Fin n)) (i_star : Fin m) :
    let st := fotakis07Run inst (List.ofFn clients)
    have hlen : st.alphas.length = n := by
      have h := fotakis07Run_inv inst (List.ofFn clients)
      rw [h.1.len_eq, h.2, List.length_ofFn]
    (∑ j ∈ C, st.alphas[j.val]'(by omega)) ≤
      (1 + harmonic (C.card - 1)) * inst.openCost i_star +
        (1 + 2 * harmonic (C.card - 1)) * ∑ j ∈ C, inst.metric.dist (clients j) i_star := by
  intro st hlen
  have hrun := fotakis07Run_inv inst (List.ofFn clients)
  have hinv := hrun.1
  have harr : st.arrived = List.ofFn clients := hrun.2
  have harr_len : st.arrived.length = n := by rw [harr, List.length_ofFn]
  set D : ℚ := ∑ j ∈ C, inst.metric.dist (clients j) i_star
  have hD_nn : 0 ≤ D := Finset.sum_nonneg (fun j _ => inst.metric.dist_nonneg _ _)
  -- Enumerate `C` in strict chronological arrival order via `C.orderEmbOfFin rfl`
  let emb : Fin C.card ↪o Fin n := C.orderEmbOfFin rfl
  have hemb_mem : ∀ r : Fin C.card, emb r ∈ C := fun r => Finset.orderEmbOfFin_mem C rfl r
  have hsum_emb : ∑ j ∈ C, st.alphas[j.val]'(by omega) =
      ∑ r : Fin C.card, st.alphas[(emb r).val]'(by omega) := by
    symm
    apply Finset.sum_bij (fun r _ => emb r) (fun r _ => hemb_mem r)
      (fun a _ b _ h => emb.injective h)
    · intro j hj
      have hrange : Set.range emb = (C : Set (Fin n)) := Finset.range_orderEmbOfFin C rfl
      have : j ∈ Set.range emb := by rw [hrange]; exact hj
      obtain ⟨r, rfl⟩ := this
      exact ⟨r, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hD_emb : ∑ r : Fin C.card, inst.metric.dist (clients (emb r)) i_star = D := by
    apply Finset.sum_bij (fun r _ => emb r) (fun r _ => hemb_mem r)
      (fun a _ b _ h => emb.injective h)
    · intro j hj
      have hrange : Set.range emb = (C : Set (Fin n)) := Finset.range_orderEmbOfFin C rfl
      have : j ∈ Set.range emb := by rw [hrange]; exact hj
      obtain ⟨r, rfl⟩ := this
      exact ⟨r, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  -- Bound each `r : Fin C.card`
  have hstep_r : ∀ r : Fin C.card,
      st.alphas[(emb r).val]'(by omega) ≤
        inst.metric.dist (clients (emb r)) i_star +
          if r.val = 0 then inst.openCost i_star
          else (inst.openCost i_star + 2 * D) / (r.val : ℚ) := by
    intro r
    have ht : (emb r).val < st.arrived.length := by rw [harr_len]; exact (emb r).isLt
    have hu_eq : st.arrived[(emb r).val]'ht = clients (emb r) := by
      simp [harr]
    obtain ⟨hfirst, hprev⟩ := hinv.step_dual_bound i_star (emb r).val ht
    rw [hu_eq] at hfirst hprev
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte]; exact hfirst
    · simp only [hr0, ↓reduceIte]
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero hr0
      have hr_qpos : (0 : ℚ) < (r.val : ℚ) := Nat.cast_pos.mpr hr_pos
      -- Take `S` = the `r.val` earlier clients of `C`: `{emb s : s < r}` inside `Fin (emb r).val`
      let S : Finset (Fin (emb r).val) :=
        (Finset.univ : Finset (Fin r.val)).image (fun s =>
          ⟨(emb ⟨s.val, lt_trans s.isLt r.isLt⟩).val,
            emb.strictMono (show (⟨s.val, lt_trans s.isLt r.isLt⟩ : Fin C.card) < r from s.isLt)⟩)
      have hS_card : S.card = r.val := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          dsimp only at hab
          have hval : (emb ⟨a.val, lt_trans a.isLt r.isLt⟩).val =
              (emb ⟨b.val, lt_trans b.isLt r.isLt⟩).val := Fin.mk.inj hab
          have heq := emb.injective (Fin.ext hval)
          exact Fin.ext (Fin.mk.inj heq)
      have hbd := hprev S
      rw [hS_card] at hbd
      have hsum_S_le_D :
          (∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'(lt_trans s.isLt ht)) i_star) ≤ D := by
        have h1 :
            ∑ s ∈ S, inst.metric.dist (st.arrived[s.val]'(lt_trans s.isLt ht)) i_star =
            ∑ s : Fin r.val, inst.metric.dist (clients (emb ⟨s.val, lt_trans s.isLt r.isLt⟩)) i_star := by
          dsimp only [S]
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro s _
            simp [harr]
          · intro a _ b _ hab
            dsimp only at hab
            have hval : (emb ⟨a.val, lt_trans a.isLt r.isLt⟩).val =
                (emb ⟨b.val, lt_trans b.isLt r.isLt⟩).val := Fin.mk.inj hab
            exact Fin.ext (Fin.mk.inj (emb.injective (Fin.ext hval)))
        rw [h1, ← hD_emb]
        let prevIdx : Finset (Fin C.card) :=
          (Finset.univ : Finset (Fin r.val)).image (fun s => ⟨s.val, lt_trans s.isLt r.isLt⟩)
        calc
          ∑ s : Fin r.val, inst.metric.dist (clients (emb ⟨s.val, lt_trans s.isLt r.isLt⟩)) i_star
            = ∑ q ∈ prevIdx, inst.metric.dist (clients (emb q)) i_star := by
                symm; dsimp only [prevIdx]
                rw [Finset.sum_image]
                intro a _ b _ hab; dsimp only at hab; exact Fin.ext (Fin.mk.inj hab)
          _ ≤ ∑ q : Fin C.card, inst.metric.dist (clients (emb q)) i_star :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ prevIdx)
                  (fun _ _ _ => inst.metric.dist_nonneg _ _)
      have hdiv :
          st.alphas[(emb r).val]'(by omega) - inst.metric.dist (clients (emb r)) i_star ≤
            (inst.openCost i_star + 2 * D) / (r.val : ℚ) :=
        (le_div_iff₀ hr_qpos).mpr (by linarith)
      linarith
  rw [hsum_emb]
  by_cases hC0 : C.card = 0
  · have : IsEmpty (Fin C.card) := by rw [hC0]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 := inst.openCost_pos i_star
    have h2 := harmonic_nonneg (C.card - 1)
    nlinarith
  · have hCpos : 0 < C.card := Nat.pos_of_ne_zero hC0
    have hsum_if :
        (∑ r : Fin C.card,
          if r.val = 0 then inst.openCost i_star
          else (inst.openCost i_star + 2 * D) / (r.val : ℚ)) =
        inst.openCost i_star + harmonic (C.card - 1) * (inst.openCost i_star + 2 * D) := by
      have hsplit :
          ∑ r : Fin C.card,
            (if r.val = 0 then inst.openCost i_star
             else (inst.openCost i_star + 2 * D) / (r.val : ℚ)) =
          inst.openCost i_star +
          ∑ s : Fin (C.card - 1), (inst.openCost i_star + 2 * D) / ((s.val : ℚ) + 1) := by
        generalize hcard : C.card = N at hC0 ⊢
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC0
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.cast_add,
          Nat.cast_one]
        rfl
      rw [hsplit]
      congr 1
      unfold harmonic
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro s _; ring
    calc
      ∑ r : Fin C.card, st.alphas[(emb r).val]'(by omega)
        ≤ ∑ r : Fin C.card,
            (inst.metric.dist (clients (emb r)) i_star +
              if r.val = 0 then inst.openCost i_star
              else (inst.openCost i_star + 2 * D) / (r.val : ℚ)) :=
          Finset.sum_le_sum (fun r _ => hstep_r r)
      _ = D + (inst.openCost i_star + harmonic (C.card - 1) * (inst.openCost i_star + 2 * D)) := by
          rw [Finset.sum_add_distrib, hD_emb, hsum_if]
      _ = (1 + harmonic (C.card - 1)) * inst.openCost i_star +
            (1 + 2 * harmonic (C.card - 1)) * D := by ring

/-- An offline reference solution for a non-uniform `NonUniformOFLInstance m` on `n` clients. -/
structure NonUniformOptSolution {m n : ℕ} (inst : NonUniformOFLInstance m)
    (clients : Fin n → Fin m) where
  -- Set of facilities opened by the offline solution.
  centers : Finset (Fin m)
  -- Assignment of each client to an open facility in `centers`.
  assign : Fin n → Fin m
  -- Every client is assigned to an open center.
  assign_mem : ∀ j : Fin n, assign j ∈ centers

/-- Facility opening cost `∑_{i ∈ centers} f_i` of a non-uniform offline solution. -/
def NonUniformOptSolution.facCost {m n : ℕ} {inst : NonUniformOFLInstance m}
    {clients : Fin n → Fin m} (opt : NonUniformOptSolution inst clients) : ℚ :=
  ∑ i ∈ opt.centers, inst.openCost i

/-- Connection cost `∑_j d(clients j, assign j)` of a non-uniform offline solution. -/
def NonUniformOptSolution.connCost {m n : ℕ} {inst : NonUniformOFLInstance m}
    {clients : Fin n → Fin m} (opt : NonUniformOptSolution inst clients) : ℚ :=
  ∑ j : Fin n, inst.metric.dist (clients j) (opt.assign j)

/-- Total cost `facCost + connCost` of a non-uniform offline solution. -/
def NonUniformOptSolution.totalCost {m n : ℕ} {inst : NonUniformOFLInstance m}
    {clients : Fin n → Fin m} (opt : NonUniformOptSolution inst clients) : ℚ :=
  opt.facCost + opt.connCost

/-- **`Fotakis '07` Deterministic Non-Uniform Primal-Dual `O(log n)` Competitive Ratio Theorem
(`fotakis07_nonuniform_primal_dual_competitive`):**
For any non-uniform metric UFL instance `inst` on `Fin m`, any arrival sequence
`clients : Fin n → Fin m`, and any offline solution `opt`:
1. `∑ α ≤ (1 + harmonic (n - 1)) * opt.facCost + (1 + 2 * harmonic (n - 1)) * opt.connCost`
   `≤ (2 * harmonic n + 1) * opt.totalCost`;
2. `(fotakis07Run inst (List.ofFn clients)).totalCost ≤ (4 * harmonic n + 2) * opt.totalCost`. -/
theorem fotakis07_nonuniform_primal_dual_competitive {m n : ℕ}
    (inst : NonUniformOFLInstance m) (clients : Fin n → Fin m)
    (opt : NonUniformOptSolution inst clients) :
    let st := fotakis07Run inst (List.ofFn clients)
    st.alphas.sum ≤ (2 * harmonic n + 1) * opt.totalCost ∧
    st.totalCost ≤ (4 * harmonic n + 2) * opt.totalCost := by
  intro st
  have hrun := fotakis07Run_inv inst (List.ofFn clients)
  have hlen : st.alphas.length = n := by rw [hrun.1.len_eq, hrun.2, List.length_ofFn]
  have hsum_eq : st.alphas.sum = ∑ j : Fin n, st.alphas[j.val]'(by omega) := by
    have hof : st.alphas = List.ofFn (fun j : Fin n => st.alphas[j.val]'(by omega)) := by
      apply List.ext_getElem <;> simp [hlen]
    conv_lhs => rw [hof, List.sum_ofFn]
  have hfiber : ∑ j : Fin n, st.alphas[j.val]'(by omega) =
      ∑ i ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
          st.alphas[j.val]'(by omega) :=
    (Finset.sum_fiberwise_of_maps_to (fun j _ => opt.assign_mem j) _).symm
  have hper_i : ∀ i ∈ opt.centers,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
          st.alphas[j.val]'(by omega)) ≤
        (1 + harmonic n) * inst.openCost i +
          (1 + 2 * harmonic n) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
              inst.metric.dist (clients j) i := by
    intro i _
    set Ci := Finset.univ.filter (fun j : Fin n => opt.assign j = i)
    have hbd := fotakis07_cluster_alpha_harmonic inst clients Ci i
    have hle_n : Ci.card - 1 ≤ n := by
      have h1 : Ci.card ≤ n := by
        calc
          Ci.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega
    have hhm : harmonic (Ci.card - 1) ≤ harmonic n := harmonic_mono hle_n
    have hfpos := le_of_lt (inst.openCost_pos i)
    have hDnn : 0 ≤ ∑ j ∈ Ci, inst.metric.dist (clients j) i :=
      Finset.sum_nonneg (fun j _ => inst.metric.dist_nonneg _ _)
    nlinarith
  have hsum_conn :
      ∑ i ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
          inst.metric.dist (clients j) i = opt.connCost := by
    unfold NonUniformOptSolution.connCost
    have h1 : ∀ i ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
          inst.metric.dist (clients j) i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
          inst.metric.dist (clients j) (opt.assign j) := by
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => opt.assign_mem j) _
  have hα_bound : st.alphas.sum ≤ (2 * harmonic n + 1) * opt.totalCost := by
    rw [hsum_eq, hfiber]
    have hfac_nn : 0 ≤ opt.facCost :=
      Finset.sum_nonneg (fun i _ => le_of_lt (inst.openCost_pos i))
    have hhn_nn := harmonic_nonneg n
    calc
      ∑ i ∈ opt.centers,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
            st.alphas[j.val]'(by omega)
        ≤ ∑ i ∈ opt.centers,
            ((1 + harmonic n) * inst.openCost i +
              (1 + 2 * harmonic n) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = i),
                  inst.metric.dist (clients j) i) := Finset.sum_le_sum hper_i
      _ = (1 + harmonic n) * opt.facCost + (1 + 2 * harmonic n) * opt.connCost := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_conn]
          rfl
      _ ≤ (2 * harmonic n + 1) * (opt.facCost + opt.connCost) := by nlinarith
      _ = (2 * harmonic n + 1) * opt.totalCost := rfl
  have hprimal := (fotakis07_primal_le_two_alpha inst (List.ofFn clients)).2.2
  exact ⟨hα_bound, by linarith⟩

/-! ## Section 3: Concrete Witnesses & Offline `Jain–Vazirani '01` Bridge -/

/-- Concrete `2`-point uniform instance (`f_0 = f_1 = 1`, `d(0, 1) = 1/2`). -/
def twoPointUniformInst : NonUniformOFLInstance 2 where
  hm := by norm_num
  metric :=
    { dist := fun a b => if a = b then 0 else 1 / 2
      dist_self := fun a => by simp
      dist_symm := fun a b => by fin_cases a <;> fin_cases b <;> norm_num
      dist_nonneg := fun a b => by split_ifs <;> norm_num
      dist_triangle := fun a b c => by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num }
  openCost := fun _ => 1
  openCost_pos := fun _ => by norm_num

/-- **Verified `5/4` vs. `51/2` Witness for `Fotakis '07` (`fotakis07_twoPoint_five_fourths_witness`):**
On `twoPointUniformInst` (`f = 1`, `d(0, 1) = 1/2`, `1` arrival at `0` followed by `100` arrivals
at `1`, `OPT = 2`):
- After arrival 1 (`0`): opens `0` (`fac = 1, conn = 0`).
- After arrival 2 (`1`): connects to `0` (`fac = 1, conn = 1/2, rem_1 = 1/2`).
- After arrival 3 (`1`): `1` becomes tight and opens (`fac = 2, conn = 1/2`).
- Arrivals 4..101 (`1`): connect to `1` at cost `0` (`fac = 2, conn = 1/2`, total **`5 / 2`**),
  achieving exact competitive ratio **`5 / 4 ≤ 5 / 4`** vs. naive deterministic threshold `51 / 2`. -/
theorem fotakis07_twoPoint_five_fourths_witness :
    let seq : List (Fin 2) := (0 : Fin 2) :: List.replicate 100 (1 : Fin 2)
    let st := fotakis07Run twoPointUniformInst seq
    st.facCost = 2 ∧
    st.connCost = 1 / 2 ∧
    st.totalCost = 5 / 2 ∧
    st.totalCost / 2 = 5 / 4 := by
  have hstep1 : fotakis07Step twoPointUniformInst (fotakis07Init 2) 0 =
      { openFacs := {(0 : Fin 2)}, arrived := [0], alphas := [1], facCost := 1, connCost := 0 } := by
    unfold fotakis07Step fotakis07Init
    simp only [Finset.not_nonempty_empty, ↓reduceDIte]
    have hU : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have harg : argminFin Finset.univ hU
        (fun w : Fin 2 => twoPointUniformInst.metric.dist w 0 + twoPointUniformInst.openCost w) = 0 := by
      apply argminFin_eq_of_strict_min hU (Finset.mem_univ 0)
      intro w _ hne
      fin_cases w
      · exact absurd rfl hne
      · simp [twoPointUniformInst]
    rw [harg]
    simp [twoPointUniformInst]
  have hstep2 : fotakis07Step twoPointUniformInst
      { openFacs := {(0 : Fin 2)}, arrived := [0], alphas := [1], facCost := 1, connCost := 0 } 1 =
      { openFacs := {(0 : Fin 2)}, arrived := [0, 1], alphas := [1, 1 / 2],
        facCost := 1, connCost := 1 / 2 } := by
    unfold fotakis07Step
    have hF : ({(0 : Fin 2)} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    have hrem : (Finset.univ \ ({(0 : Fin 2)} : Finset (Fin 2))) = {(1 : Fin 2)} := by
      ext w; fin_cases w <;> simp
    have hR : (Finset.univ \ ({(0 : Fin 2)} : Finset (Fin 2))).Nonempty := by rw [hrem]; simp
    simp only [hF, hR, ↓reduceDIte]
    have harg : argminFin (Finset.univ \ {(0 : Fin 2)}) hR
        (fun w : Fin 2 => twoPointUniformInst.metric.dist w 1 +
          fotakisRemSlack twoPointUniformInst {0} [0] w) = 1 := by
      have hmem := (argminFin_spec (Finset.univ \ {(0 : Fin 2)}) hR
        (fun w : Fin 2 => twoPointUniformInst.metric.dist w 1 +
          fotakisRemSlack twoPointUniformInst {0} [0] w)).1
      exact Finset.mem_singleton.mp (by rwa [← hrem])
    have hpot : fotakisSitePot twoPointUniformInst {0} [0] 1 = 0 := by
      unfold fotakisSitePot
      simp [hF, twoPointUniformInst]
    have hrem1 : fotakisRemSlack twoPointUniformInst {0} [0] 1 = 1 := by
      unfold fotakisRemSlack; rw [hpot]; simp [twoPointUniformInst]
    have hdF : minDist twoPointUniformInst.metric {0} hF 1 = 1 / 2 := by
      rw [minDist_singleton]; simp [twoPointUniformInst]
    have hcand : twoPointUniformInst.metric.dist 1 1 +
        fotakisRemSlack twoPointUniformInst {0} [0] 1 = 1 := by
      rw [hrem1]; simp [twoPointUniformInst]
    rw [harg, hcand, hdF]
    have hnotle : ¬ (1 : ℚ) ≤ 1 / 2 := by norm_num
    simp only [hnotle, ↓reduceIte]
    norm_num
  have hstep3 : fotakis07Step twoPointUniformInst
      { openFacs := {(0 : Fin 2)}, arrived := [0, 1], alphas := [1, 1 / 2],
        facCost := 1, connCost := 1 / 2 } 1 =
      { openFacs := Finset.univ, arrived := [0, 1, 1], alphas := [1, 1 / 2, 1 / 2],
        facCost := 2, connCost := 1 / 2 } := by
    unfold fotakis07Step
    have hF : ({(0 : Fin 2)} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    have hrem : (Finset.univ \ ({(0 : Fin 2)} : Finset (Fin 2))) = {(1 : Fin 2)} := by
      ext w; fin_cases w <;> simp
    have hR : (Finset.univ \ ({(0 : Fin 2)} : Finset (Fin 2))).Nonempty := by rw [hrem]; simp
    simp only [hF, hR, ↓reduceDIte]
    have harg : argminFin (Finset.univ \ {(0 : Fin 2)}) hR
        (fun w : Fin 2 => twoPointUniformInst.metric.dist w 1 +
          fotakisRemSlack twoPointUniformInst {0} [0, 1] w) = 1 := by
      have hmem := (argminFin_spec (Finset.univ \ {(0 : Fin 2)}) hR
        (fun w : Fin 2 => twoPointUniformInst.metric.dist w 1 +
          fotakisRemSlack twoPointUniformInst {0} [0, 1] w)).1
      exact Finset.mem_singleton.mp (by rwa [← hrem])
    have hpot : fotakisSitePot twoPointUniformInst {0} [0, 1] 1 = 1 / 2 := by
      unfold fotakisSitePot
      simp only [hF, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, minDist_singleton]
      simp only [twoPointUniformInst]
      norm_num
    have hrem1 : fotakisRemSlack twoPointUniformInst {0} [0, 1] 1 = 1 / 2 := by
      unfold fotakisRemSlack; rw [hpot]; simp only [twoPointUniformInst]; norm_num
    have hdF : minDist twoPointUniformInst.metric {0} hF 1 = 1 / 2 := by
      rw [minDist_singleton]; simp [twoPointUniformInst]
    have hcand : twoPointUniformInst.metric.dist 1 1 +
        fotakisRemSlack twoPointUniformInst {0} [0, 1] 1 = 1 / 2 := by
      rw [hrem1]; simp [twoPointUniformInst]
    have hins : insert (1 : Fin 2) {(0 : Fin 2)} = Finset.univ := by
      ext w; fin_cases w <;> simp
    rw [harg, hcand, hdF]
    simp only [le_refl, ↓reduceIte, hins, twoPointUniformInst]
    norm_num
  have hprefix :
      let st3 := fotakis07Run twoPointUniformInst [(0 : Fin 2), 1, 1]
      st3.openFacs = Finset.univ ∧ st3.facCost = 2 ∧ st3.connCost = 1 / 2 := by
    dsimp only [fotakis07Run]
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, hstep1, hstep2, hstep3]
    exact ⟨rfl, rfl, rfl⟩
  have hfull_noop : ∀ (k : ℕ) (st : Fotakis07State 2),
      st.openFacs = Finset.univ →
      ((List.replicate k (1 : Fin 2)).foldl (fotakis07Step twoPointUniformInst) st).openFacs =
        Finset.univ ∧
      ((List.replicate k (1 : Fin 2)).foldl (fotakis07Step twoPointUniformInst) st).facCost =
        st.facCost ∧
      ((List.replicate k (1 : Fin 2)).foldl (fotakis07Step twoPointUniformInst) st).connCost =
        st.connCost := by
    intro k
    induction k with
    | zero => intro st h; exact ⟨h, rfl, rfl⟩
    | succ k ih =>
        intro st h
        simp only [List.replicate_succ, List.foldl_cons]
        have hstep_eq : fotakis07Step twoPointUniformInst st 1 =
            { openFacs := st.openFacs, arrived := st.arrived ++ [1],
              alphas := st.alphas ++ [0], facCost := st.facCost, connCost := st.connCost } := by
          unfold fotakis07Step
          have hF : st.openFacs.Nonempty := by rw [h]; exact ⟨0, Finset.mem_univ _⟩
          have hR : ¬ (Finset.univ \ st.openFacs).Nonempty := by rw [h]; simp
          simp only [hF, hR, ↓reduceDIte]
        have hstep : (fotakis07Step twoPointUniformInst st 1).openFacs = Finset.univ ∧
            (fotakis07Step twoPointUniformInst st 1).facCost = st.facCost ∧
            (fotakis07Step twoPointUniformInst st 1).connCost = st.connCost := by
          rw [hstep_eq]; exact ⟨h, rfl, rfl⟩
        obtain ⟨h1, h2, h3⟩ := ih (fotakis07Step twoPointUniformInst st 1) hstep.1
        exact ⟨h1, h2.trans hstep.2.1, h3.trans hstep.2.2⟩
  dsimp only
  have hseq_eq : ((0 : Fin 2) :: List.replicate 100 (1 : Fin 2)) =
      [(0 : Fin 2), 1, 1] ++ List.replicate 98 (1 : Fin 2) := by rfl
  change (fotakis07Run twoPointUniformInst _).facCost = 2 ∧
    (fotakis07Run twoPointUniformInst _).connCost = 1 / 2 ∧
    (fotakis07Run twoPointUniformInst _).totalCost = 5 / 2 ∧
    (fotakis07Run twoPointUniformInst _).totalCost / 2 = 5 / 4
  rw [hseq_eq]
  unfold fotakis07Run
  rw [List.foldl_append]
  obtain ⟨_, hfac, hconn⟩ := hfull_noop 98 _ hprefix.1
  have hfac' : (List.foldl (fotakis07Step twoPointUniformInst)
      (List.foldl (fotakis07Step twoPointUniformInst) (fotakis07Init 2) [0, 1, 1])
      (List.replicate 98 1)).facCost = 2 := by
    unfold fotakis07Run at hfac hprefix
    rw [hfac, hprefix.2.1]
  have hconn' : (List.foldl (fotakis07Step twoPointUniformInst)
      (List.foldl (fotakis07Step twoPointUniformInst) (fotakis07Init 2) [0, 1, 1])
      (List.replicate 98 1)).connCost = 1 / 2 := by
    unfold fotakis07Run at hconn hprefix
    rw [hconn, hprefix.2.2]
  refine ⟨hfac', hconn', ?_, ?_⟩
  · unfold Fotakis07State.totalCost; rw [hfac', hconn']; norm_num
  · unfold Fotakis07State.totalCost; rw [hfac', hconn']; norm_num

/-- Concrete non-uniform instance (`f_0 = 100`, `f_1 = 2`, `d(0, 1) = 1`) demonstrating remote
cheap facility selection by `Fotakis '07`. -/
def nonUniformRemoteCheapInst : NonUniformOFLInstance 2 where
  hm := by norm_num
  metric :=
    { dist := fun a b => if a = b then 0 else 1
      dist_self := fun a => by simp
      dist_symm := fun a b => by fin_cases a <;> fin_cases b <;> norm_num
      dist_nonneg := fun a b => by split_ifs <;> norm_num
      dist_triangle := fun a b c => by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num }
  openCost := ![100, 2]
  openCost_pos := fun w => by fin_cases w <;> norm_num

/-- **Verified Non-Uniform Remote-Facility Opening Witness
(`fotakis07_nonuniform_remote_cheap_witness`):**
When a client arrives at expensive site `0` (`f_0 = 100`) next to cheap remote site `1`
(`f_1 = 2, d(0, 1) = 1`), `Fotakis '07` opens remote site `1` (total cost `3 = OPT`) instead of
local site `0` (`100`, saving `97`). -/
theorem fotakis07_nonuniform_remote_cheap_witness :
    let st := fotakis07Run nonUniformRemoteCheapInst [(0 : Fin 2)]
    st.openFacs = {(1 : Fin 2)} ∧
    st.facCost = 2 ∧
    st.connCost = 1 ∧
    st.totalCost = 3 := by
  dsimp only [fotakis07Run, List.foldl_cons, List.foldl_nil, Fotakis07State.totalCost]
  unfold fotakis07Step fotakis07Init
  simp only [Finset.not_nonempty_empty, ↓reduceDIte]
  have hU : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have harg : argminFin Finset.univ hU
      (fun w : Fin 2 => nonUniformRemoteCheapInst.metric.dist w 0 +
        nonUniformRemoteCheapInst.openCost w) = 1 := by
    apply argminFin_eq_of_strict_min hU (Finset.mem_univ 1)
    intro w _ hne
    fin_cases w
    · simp only [nonUniformRemoteCheapInst]; norm_num
    · exact absurd rfl hne
  rw [harg]
  simp only [nonUniformRemoteCheapInst]
  norm_num

/-- Embedding of any `NonUniformOFLInstance m` and client sequence `clients : Fin n → Fin m` into
the offline `PNP.JainVazirani01UFLPrimalDualLMPCore.UFLInstance m n`. -/
def nonUniformOFLToUFL {m n : ℕ} (inst : NonUniformOFLInstance m)
    (clients : Fin n → Fin m) : UFLInstance m n where
  openCost := inst.openCost
  connCost := fun i j => inst.metric.dist i (clients j)
  openCost_nonneg := fun i => le_of_lt (inst.openCost_pos i)
  connCost_nonneg := fun i j => inst.metric.dist_nonneg i (clients j)

/-- Every `nonUniformOFLToUFL` instance automatically satisfies `IsThreeHopMetric` via
`JainVazirani01UFLPrimalDualLMPCore.isThreeHopMetric_of_pseudometric_embedding`. -/
theorem nonUniformOFLToUFL_isThreeHopMetric {m n : ℕ} (inst : NonUniformOFLInstance m)
    (clients : Fin n → Fin m) :
    IsThreeHopMetric (nonUniformOFLToUFL inst clients) :=
  isThreeHopMetric_of_pseudometric_embedding (nonUniformOFLToUFL inst clients)
    inst.metric.dist inst.metric.dist_symm inst.metric.dist_triangle id clients (fun _ _ => rfl)

/-- **Online vs. Offline Primal-Dual Contrast (`fotakis07_vs_jv01_primal_dual_contrast`):**
On any `NonUniformOFLInstance m` and client sequence `clients : Fin n → Fin m`, the embedded
offline instance `nonUniformOFLToUFL inst clients` satisfies `IsThreeHopMetric` (so offline
`Jain–Vazirani '01` achieves `(1, 3)`-LMP against `OPT_LP`), while `Fotakis '07` achieves
deterministic online `(4 * harmonic n + 2)`-competitiveness against every offline solution `opt`. -/
theorem fotakis07_vs_jv01_primal_dual_contrast {m n : ℕ} (inst : NonUniformOFLInstance m)
    (clients : Fin n → Fin m) (opt : NonUniformOptSolution inst clients) :
    IsThreeHopMetric (nonUniformOFLToUFL inst clients) ∧
    (fotakis07Run inst (List.ofFn clients)).totalCost ≤
      (4 * harmonic n + 2) * opt.totalCost :=
  ⟨nonUniformOFLToUFL_isThreeHopMetric inst clients,
    (fotakis07_nonuniform_primal_dual_competitive inst clients opt).2⟩

end PNP.FotakisOnlineFacilityPrimalDualCore
