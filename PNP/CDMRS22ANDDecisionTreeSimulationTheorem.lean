/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CDMRS22DecisionTreeSizeSimulationTheorem
import PNP.KLMY21ANDLogRankAndLiftingTheorem

/-!
# AND-Decision Trees, `0`-Depth Complexity, and Theorem 4.5 (CDMRS '22, §4.2 & Theorem 1.4)

This module formalizes Section 4.2 and Theorem 1.4 of Arkadev Chattopadhyay, Yogesh Dahiya,
Nikhil S. Mande, Jaikumar Radhakrishnan, and Swagato Sanyal,
*"Randomized versus Deterministic Decision Tree Size"*, *ECCC* TR22-185
(`https://eccc.weizmann.ac.il/report/2022/185/`) and *STOC '23*
(`https://doi.org/10.1145/3564246.3585199`):

1. **Deterministic & Randomized `0`-Depth and `AND`-Decision Tree Measures (Section 1):**
   - Defines `dZeroDT`, `randZeroDTDepth`, `HasRandZeroDTDepth`, `rZeroDT`, `dANDDT`, `RandANDDT`,
     `HasRandANDDTDepth`, and `rANDDT`.
   - Proves both deterministic and randomized versions of **KLMY '21 Claim 2.12** via direct
     pointwise lifting of `KLMY21ANDLogRankAndLiftingTheorem.klmy21_claim_4_4_zeroDT_le_anddt`
     and `klmy21_claim_4_4_anddt_le_zeroDT_mul_clog`.
   - Proves **CDMRS '22 Eq. (4)** (`rSizeDT f ε hε ≤ (n + 1) ^ min (rZeroDT f ε hε) n`): any
     `0`-depth `d` decision tree pruned of repeated queries has at most
     `∑_{j ≤ min d n} C(n, j)` leaves.
2. **Yao-Free Section 4.2 `FHSC⁰` Upper Bound — Lemma 4.6 (`lem_4_6_fhsc_le_rZeroDT`):**
   - Proves `fhsc fR ≤ rZeroDT f ε / (1 - 2 * ε)` (and `≤ 3 * rZeroDT f (1 / 3)`) without
     LP duality or Yao's minimax principle, clamping zero-query mass onto a dummy coordinate when
     `Q^0_t(z) = ∅` (`[CDMRS22-E4]`).
3. **Ehrenfeucht–Haussler `0`-Depth Construction — Lemma 4.7 (`lem_4_7_dZeroDT_le_fhsc_log`):**
   - Builds an explicit adaptive `0`-depth tree shrinking `|C₀| · |C₁|` by `1 - 1 / fhsc(f)` on
     every `0`-branch, yielding `D^{0-dt}(f) ≤ ⌊FHSC⁰(f) · ln(N₀(f) · N₁(f))⌋ + 1` (with exact
     `N₀(f) · N₁(f) = 0 → D^{0-dt}(f) = 0` guard), and links to `[CDMRS22-E1]` anchor
     `KLMY21ANDLogRankAndLiftingTheorem.klmy21_lemma_4_6_zeroDT_le_fmbs_log#L1429`.
4. **Resolution of the KLMY '21 Conjecture — Theorem 4.5 & Theorem 1.4:**
   - Proves **Theorem 4.5** (`thm_4_5_anddt_det_le_cube_rand`):
     `D^{∧-dt}(f) ≤ 626 · R^{∧-dt}(f)³ · ⌈log₂(max 2 n)⌉⁴` and the `Real.logb 2` bound
     `D^{∧-dt}(f) ≤ 10016 · R^{∧-dt}(f)³ · (log₂(max 2 n))⁴`.
   - Proves **Theorem 1.4** (`thm_1_4_anddt_char`), combining the `FHSC⁰(f)` and
     `(log N(f) / log³ n)^{1/2}` lower bounds on `R^{∧-dt}(f)` with the `FHSC⁰(f) · log N · log n`
     upper bound and `claim_2_15_global`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.CDMRS22ANDDecisionTreeSimulationTheorem

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal bitVal_true bitVal_false)
open PNP.LovettDiscrepancyAndRankCore (matRank)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtLeaves_pos dtComputeFn
  HasDTDepth HasCCCost fullQueryDT fullQueryDT_spec)
open PNP.KLMY21MonomialHittingSetLPAndMBS (assignZero assignOr setToAssign assignToSet
  empty_notMem_sensBlocks nonempty_of_mem_sensBlocks mem_sensBlocks nonconstMonos spar mbs fmbs
  fhsc fhscAt fhscAt_le_fhsc claim_2_15_chain claim_2_15_global IsHittingDistOn
  fhscAt_hitting_dist_iff hsc one_le_fmbsSetSystem_of_nonempty fhscSetSystem_empty)
open PNP.KLMY21ANDLogRankAndLiftingTheorem (ANDDT HasANDDTDepth zeroDepth HasZeroDTDepth
  klmy21_claim_4_4_zeroDT_le_anddt klmy21_claim_4_4_anddt_le_zeroDT_mul_clog
  klmy21_lemma_4_6_zeroDT_le_fmbs_log klmy21_theorem_1_2_log_rank_and_functions
  klmy21_theorem_1_3_deterministic_and_lifting andLift)
open PNP.CDMRS22BlockNumberAndSubcubeCoverCore
open PNP.CDMRS22DecisionTreeSizeSimulationTheorem

/-! ## Section 1: Zero-Depth / AND-DT Measures, Claim 2.12, & Eq. (4) -/

/-- `zeroDepth t ≤ dtDepth t` for every `QueryDT n α`. -/
theorem zeroDepth_le_dtDepth {n : ℕ} {α : Type} :
    ∀ t : QueryDT n α, zeroDepth t ≤ dtDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch _ k => by
      have hF := zeroDepth_le_dtDepth (k false)
      have hT := zeroDepth_le_dtDepth (k true)
      dsimp only [zeroDepth, dtDepth]
      omega

/-- Every `QueryDT n α` with `zeroDepth t = 0` must be a `.leaf`. -/
theorem exists_leaf_of_zeroDepth_eq_zero {n : ℕ} {α : Type} :
    ∀ {t : QueryDT n α}, zeroDepth t = 0 → ∃ a : α, t = .leaf a
  | .leaf a, _ => ⟨a, rfl⟩
  | .branch _ _, h => by dsimp only [zeroDepth] at h; omega

/-- Convert an ordinary `QueryDT n α` into a singleton-query `ANDDT n α` preserving depth and
evaluation. -/
def queryDTToSingletonANDDT {n : ℕ} {α : Type} : QueryDT n α → ANDDT n α
  | .leaf a => .leaf a
  | .branch q k =>
      .branch {q} (queryDTToSingletonANDDT (k false)) (queryDTToSingletonANDDT (k true))

/-- Depth preservation for `queryDTToSingletonANDDT`. -/
theorem queryDTToSingletonANDDT_depth {n : ℕ} {α : Type} :
    ∀ t : QueryDT n α, (queryDTToSingletonANDDT t).depth = dtDepth t
  | .leaf _ => rfl
  | .branch _ k => by
      dsimp only [queryDTToSingletonANDDT, ANDDT.depth, dtDepth]
      rw [queryDTToSingletonANDDT_depth (k false), queryDTToSingletonANDDT_depth (k true)]

/-- Evaluation preservation for `queryDTToSingletonANDDT`. -/
theorem queryDTToSingletonANDDT_eval {n : ℕ} {α : Type} :
    ∀ (t : QueryDT n α) (x : Assignment n), (queryDTToSingletonANDDT t).eval x = t.eval x
  | .leaf _, _ => rfl
  | .branch q k, x => by
      dsimp only [queryDTToSingletonANDDT, ANDDT.eval, PNP.QueryTFNP.QueryDT.eval]
      have hiff : (∀ i ∈ ({q} : Finset (Fin n)), x i = true) ↔ x q = true := by simp
      cases hxq : x q
      · rw [ite_eq_right]
        · exact queryDTToSingletonANDDT_eval (k false) x
        · intro h; have := hiff.mp h; rw [hxq] at this; cases this
      · rw [ite_eq_left (hiff.mpr hxq)]
        exact queryDTToSingletonANDDT_eval (k true) x

/-- Every total function `f : Assignment n → α` satisfies `HasZeroDTDepth f n` and
`HasANDDTDepth f n`. -/
theorem hasZeroAndANDDTDepth_n {n : ℕ} {α : Type} (f : Assignment n → α) :
    HasZeroDTDepth f n ∧ HasANDDTDepth f n := by
  obtain ⟨hdep, hcomp⟩ := fullQueryDT_spec f
  refine ⟨⟨fullQueryDT f, (zeroDepth_le_dtDepth _).trans hdep, hcomp⟩,
    ⟨queryDTToSingletonANDDT (fullQueryDT f),
      (queryDTToSingletonANDDT_depth (fullQueryDT f)).symm ▸ hdep,
      fun x => (queryDTToSingletonANDDT_eval (fullQueryDT f) x).trans (hcomp x)⟩⟩

/-- Deterministic `0`-depth complexity `D^{0-dt}(f)`. -/
noncomputable def dZeroDT {n : ℕ} (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find (p := fun d => HasZeroDTDepth f d) ⟨n, (hasZeroAndANDDTDepth_n f).1⟩

/-- Witness extraction for `dZeroDT f`. -/
theorem dZeroDT_spec {n : ℕ} (f : Assignment n → Bool) : HasZeroDTDepth f (dZeroDT f) := by
  classical
  exact Nat.find_spec (p := fun d => HasZeroDTDepth f d) ⟨n, (hasZeroAndANDDTDepth_n f).1⟩

/-- Minimality criterion for `dZeroDT f`. -/
theorem dZeroDT_le_of_hasZeroDTDepth {n : ℕ} {f : Assignment n → Bool} {d : ℕ}
    (h : HasZeroDTDepth f d) : dZeroDT f ≤ d := by
  classical
  exact Nat.find_min' (p := fun k => HasZeroDTDepth f k) ⟨n, (hasZeroAndANDDTDepth_n f).1⟩ h

/-- Deterministic AND-decision-tree depth complexity `D^{∧-dt}(f)`. -/
noncomputable def dANDDT {n : ℕ} (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find (p := fun d => HasANDDTDepth f d) ⟨n, (hasZeroAndANDDTDepth_n f).2⟩

/-- Witness extraction for `dANDDT f`. -/
theorem dANDDT_spec {n : ℕ} (f : Assignment n → Bool) : HasANDDTDepth f (dANDDT f) := by
  classical
  exact Nat.find_spec (p := fun d => HasANDDTDepth f d) ⟨n, (hasZeroAndANDDTDepth_n f).2⟩

/-- Minimality criterion for `dANDDT f`. -/
theorem dANDDT_le_of_hasANDDTDepth {n : ℕ} {f : Assignment n → Bool} {d : ℕ}
    (h : HasANDDTDepth f d) : dANDDT f ≤ d := by
  classical
  exact Nat.find_min' (p := fun k => HasANDDTDepth f k) ⟨n, (hasZeroAndANDDTDepth_n f).2⟩ h

/-- Maximum `0`-depth across all deterministic trees in `T.entries`. -/
def randZeroDTDepth {n : ℕ} {α : Type} (T : RandDT n α) : ℕ :=
  T.entries.foldr (fun e acc => max (zeroDepth e.2) acc) 0

/-- Every entry `e ∈ T.entries` has `zeroDepth e.2 ≤ randZeroDTDepth T`. -/
theorem zeroDepth_le_randZeroDTDepth {n : ℕ} {α : Type} (T : RandDT n α) :
    ∀ e ∈ T.entries, zeroDepth e.2 ≤ randZeroDTDepth T := by
  dsimp only [randZeroDTDepth]
  induction T.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact (ih e hrest).trans (Nat.le_max_right _ _)

/-- Upper bound criterion for `randZeroDTDepth`. -/
theorem randZeroDTDepth_le_of_all {n : ℕ} {α : Type} (T : RandDT n α) {d : ℕ}
    (h : ∀ e ∈ T.entries, zeroDepth e.2 ≤ d) : randZeroDTDepth T ≤ d := by
  dsimp only [randZeroDTDepth]
  have haux : ∀ L : List (ℚ × QueryDT n α), (∀ e ∈ L, zeroDepth e.2 ≤ d) →
      L.foldr (fun e acc => max (zeroDepth e.2) acc) 0 ≤ d := fun L hL => by
    induction L with
    | nil => exact Nat.zero_le d
    | cons a rest ih =>
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux T.entries h

/-- Predicate `HasRandZeroDTDepth f ε d`: `f` has an `ε`-error randomized tree of `0`-depth `≤ d`. -/
def HasRandZeroDTDepth {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (d : ℕ) : Prop :=
  ∃ T : RandDT n Bool, randZeroDTDepth T ≤ d ∧ ∀ x : Assignment n, T.errProb f x ≤ ε

/-- Randomized `0`-depth complexity `R^{0-dt}_ε(f)`. -/
noncomputable def rZeroDT {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) : ℕ := by
  classical
  exact Nat.find (p := fun d => HasRandZeroDTDepth f ε d)
    (let t := fullQueryDT f
     let hspec := fullQueryDT_spec f
     ⟨n, RatFinDist.pure t,
       randZeroDTDepth_le_of_all _ (fun e he => by
         rcases List.mem_singleton.mp he with rfl
         exact (zeroDepth_le_dtDepth t).trans hspec.1),
       fun x => by
         dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
         have hce : t.eval x = f x := hspec.2 x
         simp [hce]; exact hε⟩)

/-- Witness extraction for `rZeroDT f ε hε`. -/
theorem rZeroDT_spec {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    HasRandZeroDTDepth f ε (rZeroDT f ε hε) := by
  classical
  exact Nat.find_spec (p := fun d => HasRandZeroDTDepth f ε d) _

/-- Minimality criterion for `rZeroDT f ε hε`. -/
theorem rZeroDT_le_of_hasRandZeroDTDepth {n : ℕ} {f : Assignment n → Bool} {ε : ℚ} (hε : 0 ≤ ε)
    {d : ℕ} (h : HasRandZeroDTDepth f ε d) : rZeroDT f ε hε ≤ d := by
  classical
  exact Nat.find_min' (p := fun k => HasRandZeroDTDepth f ε k) _ h

/-- Randomized AND-decision tree `RandANDDT n α := RatFinDist (ANDDT n α)`. -/
abbrev RandANDDT (n : ℕ) (α : Type) := RatFinDist (ANDDT n α)

/-- Maximum depth across all deterministic AND-trees in `U.entries`. -/
def RandANDDT.depth {n : ℕ} {α : Type} (U : RandANDDT n α) : ℕ :=
  U.entries.foldr (fun e acc => max e.2.depth acc) 0

/-- Every entry `e ∈ U.entries` satisfies `e.2.depth ≤ U.depth`. -/
theorem RandANDDT.depth_le {n : ℕ} {α : Type} (U : RandANDDT n α) :
    ∀ e ∈ U.entries, e.2.depth ≤ U.depth := by
  dsimp only [RandANDDT.depth]
  induction U.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact (ih e hrest).trans (Nat.le_max_right _ _)

/-- Upper bound criterion for `RandANDDT.depth`. -/
theorem RandANDDT.depth_le_of_all {n : ℕ} {α : Type} (U : RandANDDT n α) {d : ℕ}
    (h : ∀ e ∈ U.entries, e.2.depth ≤ d) : U.depth ≤ d := by
  dsimp only [RandANDDT.depth]
  have haux : ∀ L : List (ℚ × ANDDT n α), (∀ e ∈ L, e.2.depth ≤ d) →
      L.foldr (fun e acc => max e.2.depth acc) 0 ≤ d := fun L hL => by
    induction L with
    | nil => exact Nat.zero_le d
    | cons a rest ih =>
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux U.entries h

/-- Worst-case error probability of `U : RandANDDT n α` against `f` at `x`. -/
noncomputable def RandANDDT.errProb {n : ℕ} {α : Type} [DecidableEq α] (U : RandANDDT n α)
    (f : Assignment n → α) (x : Assignment n) : ℚ :=
  U.prob fun u => decide (u.eval x ≠ f x)

/-- Predicate `HasRandANDDTDepth f ε d`: `f` has an `ε`-error randomized AND-DT of depth `≤ d`. -/
def HasRandANDDTDepth {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (d : ℕ) : Prop :=
  ∃ U : RandANDDT n Bool, U.depth ≤ d ∧ ∀ x : Assignment n, U.errProb f x ≤ ε

/-- Randomized AND-decision-tree complexity `R^{∧-dt}_ε(f)`. -/
noncomputable def rANDDT {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) : ℕ := by
  classical
  exact Nat.find (p := fun d => HasRandANDDTDepth f ε d)
    (let u := queryDTToSingletonANDDT (fullQueryDT f)
     let hspec := fullQueryDT_spec f
     ⟨n, RatFinDist.pure u,
       RandANDDT.depth_le_of_all _ (fun e he => by
         rcases List.mem_singleton.mp he with rfl
         rw [queryDTToSingletonANDDT_depth]
         exact hspec.1),
       fun x => by
         dsimp only [RandANDDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
         have hce : u.eval x = f x :=
           (queryDTToSingletonANDDT_eval (fullQueryDT f) x).trans (hspec.2 x)
         simp [hce]; exact hε⟩)

/-- Witness extraction for `rANDDT f ε hε`. -/
theorem rANDDT_spec {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    HasRandANDDTDepth f ε (rANDDT f ε hε) := by
  classical
  exact Nat.find_spec (p := fun d => HasRandANDDTDepth f ε d) _

/-- Minimality criterion for `rANDDT f ε hε`. -/
theorem rANDDT_le_of_hasRandANDDTDepth {n : ℕ} {f : Assignment n → Bool} {ε : ℚ} (hε : 0 ≤ ε)
    {d : ℕ} (h : HasRandANDDTDepth f ε d) : rANDDT f ε hε ≤ d := by
  classical
  exact Nat.find_min' (p := fun k => HasRandANDDTDepth f ε k) _ h

/-- Deterministic bounds are upper bounds for randomized complexity:
`rZeroDT f ε ≤ dZeroDT f` and `rANDDT f ε ≤ dANDDT f`. -/
theorem rand_le_det_zeroAndANDDT {n : ℕ} (f : Assignment n → Bool) {ε : ℚ} (hε : 0 ≤ ε) :
    rZeroDT f ε hε ≤ dZeroDT f ∧ rANDDT f ε hε ≤ dANDDT f := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, htd, hte⟩ := dZeroDT_spec f
    exact rZeroDT_le_of_hasRandZeroDTDepth hε ⟨RatFinDist.pure t,
      randZeroDTDepth_le_of_all _ (fun e he => by
        rcases List.mem_singleton.mp he with rfl; exact htd),
      fun x => by
        dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
        simp [hte x]; exact hε⟩
  · obtain ⟨u, hud, hue⟩ := dANDDT_spec f
    exact rANDDT_le_of_hasRandANDDTDepth hε ⟨RatFinDist.pure u,
      RandANDDT.depth_le_of_all _ (fun e he => by
        rcases List.mem_singleton.mp he with rfl; exact hud),
      fun x => by
        dsimp only [RandANDDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
        simp [hue x]; exact hε⟩

/-- **KLMY '21 Claim 2.12 (Deterministic and Randomized):**
1. `D^{0-dt}(f) ≤ D^{∧-dt}(f) ≤ D^{0-dt}(f) · ⌈log₂(n + 1)⌉`;
2. `R^{0-dt}_ε(f) ≤ R^{∧-dt}_ε(f) ≤ R^{0-dt}_ε(f) · ⌈log₂(n + 1)⌉`. -/
theorem claim_2_12_zeroDT_anddt_equiv {n : ℕ} (f : Assignment n → Bool)
    {ε : ℚ} (hε : 0 ≤ ε) :
    (dZeroDT f ≤ dANDDT f ∧ dANDDT f ≤ dZeroDT f * Nat.clog 2 (n + 1)) ∧
    (rZeroDT f ε hε ≤ rANDDT f ε hε ∧ rANDDT f ε hε ≤ rZeroDT f ε hε * Nat.clog 2 (n + 1)) := by
  classical
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact dZeroDT_le_of_hasZeroDTDepth (klmy21_claim_4_4_zeroDT_le_anddt (dANDDT_spec f))
  · exact dANDDT_le_of_hasANDDTDepth (klmy21_claim_4_4_anddt_le_zeroDT_mul_clog (dZeroDT_spec f))
  · obtain ⟨U, hUd, hUe⟩ := rANDDT_spec f ε hε
    let conv : ANDDT n Bool → QueryDT n Bool := fun u =>
      Classical.choose (klmy21_claim_4_4_zeroDT_le_anddt (f := u.eval) (d := u.depth)
        ⟨u, le_refl _, fun _ => rfl⟩)
    have hconv : ∀ u : ANDDT n Bool, zeroDepth (conv u) ≤ u.depth ∧
        ∀ x, (conv u).eval x = u.eval x := fun u =>
      Classical.choose_spec (klmy21_claim_4_4_zeroDT_le_anddt (f := u.eval) (d := u.depth)
        ⟨u, le_refl _, fun _ => rfl⟩)
    let T : RandDT n Bool := U.map conv
    refine rZeroDT_le_of_hasRandZeroDTDepth hε ⟨T, ?_, ?_⟩
    · refine randZeroDTDepth_le_of_all _ fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact (hconv e₀.2).1.trans ((U.depth_le e₀ he₀).trans hUd)
    · intro x
      have heq : T.errProb f x = U.errProb f x := by
        dsimp only [RandDT.errProb, RandANDDT.errProb, RatFinDist.prob, RatFinDist.expect, T,
          RatFinDist.map]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        dsimp only [Function.comp_def]
        exact congrArg (fun y : Bool =>
          e.1 * if decide (y ≠ f x) = true then (1 : ℚ) else 0) ((hconv e.2).2 x)
      rw [heq]
      exact hUe x
  · obtain ⟨T, hTd, hTe⟩ := rZeroDT_spec f ε hε
    let conv : QueryDT n Bool → ANDDT n Bool := fun t =>
      Classical.choose (klmy21_claim_4_4_anddt_le_zeroDT_mul_clog (f := t.eval) (d := zeroDepth t)
        ⟨t, le_refl _, fun _ => rfl⟩)
    have hconv : ∀ t : QueryDT n Bool,
        (conv t).depth ≤ zeroDepth t * Nat.clog 2 (n + 1) ∧ ∀ x, (conv t).eval x = t.eval x :=
      fun t => Classical.choose_spec (klmy21_claim_4_4_anddt_le_zeroDT_mul_clog
        (f := t.eval) (d := zeroDepth t) ⟨t, le_refl _, fun _ => rfl⟩)
    let U : RandANDDT n Bool := T.map conv
    refine rANDDT_le_of_hasRandANDDTDepth hε ⟨U, ?_, ?_⟩
    · refine RandANDDT.depth_le_of_all _ fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have hzd : zeroDepth e₀.2 ≤ rZeroDT f ε hε :=
        (zeroDepth_le_randZeroDTDepth T e₀ he₀).trans hTd
      exact (hconv e₀.2).1.trans (Nat.mul_le_mul_right _ hzd)
    · intro x
      have heq : U.errProb f x = T.errProb f x := by
        dsimp only [RandANDDT.errProb, RandDT.errProb, RatFinDist.prob, RatFinDist.expect, U,
          RatFinDist.map]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        dsimp only [Function.comp_def]
        exact congrArg (fun y : Bool =>
          e.1 * if decide (y ≠ f x) = true then (1 : ℚ) else 0) ((hconv e.2).2 x)
      rw [heq]
      exact hTe x

/-- If `rZeroDT f ε hε0 = 0` with `ε < 1 / 2` (or `rANDDT f ε hε0 = 0`), then `f` is constant. -/
theorem const_of_rZeroDT_eq_zero {n : ℕ} {f : Assignment n → Bool} {ε : ℚ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (h0 : rZeroDT f ε hε0 = 0) :
    ∀ x y : Assignment n, f x = f y := by
  obtain ⟨T, hTd, hTe⟩ := rZeroDT_spec f ε hε0
  rw [h0] at hTd
  have hleaf : ∀ e ∈ T.entries, ∃ b : Bool, e.2 = .leaf b := fun e he =>
    exists_leaf_of_zeroDepth_eq_zero (Nat.le_zero.mp ((zeroDepth_le_randZeroDTDepth T e he).trans hTd))
  have hconst_eval : ∀ x y : Assignment n,
      T.prob (fun t => decide (t.eval x = true)) = T.prob (fun t => decide (t.eval y = true)) := by
    intro x y
    dsimp only [RatFinDist.prob, RatFinDist.expect]
    have haux : ∀ L : List (ℚ × QueryDT n Bool),
        (∀ e ∈ L, ∃ b : Bool, e.2 = .leaf b) →
        (L.map fun e => e.1 * if decide (e.2.eval x = true) = true then 1 else 0).sum =
        (L.map fun e => e.1 * if decide (e.2.eval y = true) = true then 1 else 0).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons e es ih =>
          obtain ⟨b, hb⟩ := hL e List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, hb, PNP.QueryTFNP.QueryDT.eval,
            ih fun z hz => hL z (List.mem_cons_of_mem e hz)]
    exact haux T.entries hleaf
  intro x y
  set p := T.prob (fun t => decide (t.eval (assignZero n) = true))
  have herr_val : ∀ z : Assignment n,
      (f z = true → 1 - p ≤ ε) ∧ (f z = false → p ≤ ε) := fun z => by
    have hz : RatFinDist.prob T (fun t => decide (t.eval z ≠ f z)) ≤ ε := hTe z
    have hnot : T.prob (fun t => !decide (t.eval z = true)) = 1 - p := by
      rw [RatFinDist.prob_not, hconst_eval z (assignZero n)]
    constructor
    · intro hfz
      have heq : T.prob (fun t => decide (t.eval z ≠ f z)) =
          T.prob (fun t => !decide (t.eval z = true)) := by
        congr 1; funext t; simp [hfz]
      rw [heq, hnot] at hz
      exact hz
    · intro hfz
      have heq : T.prob (fun t => decide (t.eval z ≠ f z)) =
          T.prob (fun t => decide (t.eval z = true)) := by
        congr 1; funext t; simp [hfz]
      rw [heq, hconst_eval z (assignZero n)] at hz
      exact hz
  cases hfx : f x <;> cases hfy : f y
  · rfl
  · exfalso; have hpx := (herr_val x).2 hfx; have hpy := (herr_val y).1 hfy; linarith
  · exfalso; have hpx := (herr_val x).1 hfx; have hpy := (herr_val y).2 hfy; linarith
  · rfl

/-- If `f` is constant, then `dZeroDT f = 0`, `dANDDT f = 0`, `rZeroDT f ε = 0`, and
`rANDDT f ε = 0`. -/
theorem zeroAndANDDT_eq_zero_of_const {n : ℕ} {f : Assignment n → Bool}
    (hc : ∀ x y : Assignment n, f x = f y) {ε : ℚ} (hε : 0 ≤ ε) :
    dZeroDT f = 0 ∧ dANDDT f = 0 ∧ rZeroDT f ε hε = 0 ∧ rANDDT f ε hε = 0 := by
  have hd0 : dZeroDT f = 0 := Nat.le_zero.mp (dZeroDT_le_of_hasZeroDTDepth
    ⟨.leaf (f (assignZero n)), Nat.le_refl 0,
      fun x => by simp [PNP.QueryTFNP.QueryDT.eval, hc (assignZero n) x]⟩)
  have ha0 : dANDDT f = 0 := Nat.le_zero.mp (dANDDT_le_of_hasANDDTDepth
    ⟨.leaf (f (assignZero n)), Nat.le_refl 0,
      fun x => by simp [ANDDT.eval, hc (assignZero n) x]⟩)
  have hle := rand_le_det_zeroAndANDDT f hε
  exact ⟨hd0, ha0, by omega, by omega⟩

/-- Pruning repeated queries never increases `zeroDepth`. -/
theorem zeroDepth_pruneDT_le {n : ℕ} {α : Type} (t : QueryDT n α) :
    ∀ known : Fin n → Option Bool, zeroDepth (pruneDT known t) ≤ zeroDepth t := by
  induction t with
  | leaf _ => intro _; exact Nat.le_refl 0
  | branch q k ih =>
      intro known
      cases hq : known q with
      | some b =>
          simp only [pruneDT, hq]
          have h1 := ih b known
          cases b <;> dsimp only [zeroDepth] <;> omega
      | none =>
          simp only [pruneDT, hq, zeroDepth]
          have hF := ih false (Function.update known q (some false))
          have hT := ih true (Function.update known q (some true))
          omega

/-- Any irredundant decision tree `t` (`NoRepeatOn active t`) satisfies
`dtLeaves t ≤ binomSum active.card (min (zeroDepth t) active.card)`. -/
theorem dtLeaves_le_binomSum_min_zeroDepth {n : ℕ} {α : Type} :
    ∀ (t : QueryDT n α) (active : Finset (Fin n)),
      NoRepeatOn active t →
      dtLeaves t ≤ binomSum active.card (min (zeroDepth t) active.card)
  | .leaf _, active, _ => by simp [dtLeaves, zeroDepth, binomSum]
  | .branch q k, active, hno => by
      obtain ⟨hq, hk⟩ := hno
      have hcard : active.card = (active.erase q).card + 1 := (Finset.card_erase_add_one hq).symm
      have hF := dtLeaves_le_binomSum_min_zeroDepth (k false) (active.erase q) (hk false)
      have hT := dtLeaves_le_binomSum_min_zeroDepth (k true) (active.erase q) (hk true)
      dsimp only [dtLeaves, zeroDepth]
      set m := (active.erase q).card
      set d0 := zeroDepth (k false)
      set d1 := zeroDepth (k true)
      have hmin_pos : 1 ≤ min (max (d0 + 1) d1) active.card := by omega
      obtain ⟨r', hr'⟩ : ∃ r', min (max (d0 + 1) d1) active.card = r' + 1 :=
        ⟨min (max (d0 + 1) d1) active.card - 1, by omega⟩
      rw [hr', hcard, binomSum_succ_succ m r']
      have hr0 : min d0 m ≤ r' := by omega
      have hr1 : min d1 m ≤ r' + 1 := by omega
      exact Nat.add_le_add (hF.trans (binomSum_mono_right m hr0))
        (hT.trans (binomSum_mono_right m hr1))

/-- **Equation (4) (`eq_4_rSizeDT_le_zeroDT`):**
For every Boolean function `f` and error `ε ≥ 0`,
`RSize^{dt}_ε(f) ≤ (n + 1) ^ min (R^{0-dt}_ε(f)) n`, and
`log₂ RSize^{dt}_ε(f) ≤ 2 · R^{0-dt}_ε(f) · log₂(max 2 n)`. -/
theorem eq_4_rSizeDT_le_zeroDT {n : ℕ} (f : Assignment n → Bool) {ε : ℚ} (hε : 0 ≤ ε) :
    rSizeDT f ε hε ≤ (n + 1) ^ min (rZeroDT f ε hε) n ∧
    Real.logb 2 (rSizeDT f ε hε : ℝ) ≤
      2 * (rZeroDT f ε hε : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ) := by
  obtain ⟨T, hTd, hTe⟩ := rZeroDT_spec f ε hε
  let conv : QueryDT n Bool → QueryDT n Bool := fun t => pruneDT (fun _ => none) t
  have hconv_eval : ∀ t x, (conv t).eval x = t.eval x := fun t x =>
    pruneDT_eval t (fun _ => none) x fun _ _ h => by cases h
  have hconv_leaves : ∀ t, dtLeaves (conv t) ≤ (n + 1) ^ min (zeroDepth t) n := fun t => by
    have hno : NoRepeatOn Finset.univ (conv t) :=
      pruneDT_noRepeatOn t _ _ fun _ _ => Finset.mem_univ _
    have hbinom := dtLeaves_le_binomSum_min_zeroDepth (conv t) Finset.univ hno
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    rw [hcard] at hbinom
    have hmin : min (zeroDepth (conv t)) n ≤ min (zeroDepth t) n :=
      min_le_min (zeroDepth_pruneDT_le t _) (le_refl n)
    exact (hbinom.trans (binomSum_mono_right n hmin)).trans (binomSum_le_pow n _)
  let T' : RandDT n Bool := T.map conv
  have hr_le : rSizeDT f ε hε ≤ (n + 1) ^ min (rZeroDT f ε hε) n := by
    refine rSizeDT_le_of_hasRandDTSize hε ⟨T', ?_, ?_⟩
    · refine T'.size_le_of_all (Nat.one_le_pow _ _ (by omega)) fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have hzd : zeroDepth e₀.2 ≤ rZeroDT f ε hε :=
        (zeroDepth_le_randZeroDTDepth T e₀ he₀).trans hTd
      exact (hconv_leaves e₀.2).trans
        (Nat.pow_le_pow_right (by omega) (min_le_min hzd (le_refl n)))
    · intro x
      have heq : T'.errProb f x = T.errProb f x := by
        dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect, T', RatFinDist.map]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        dsimp only [Function.comp_def]
        exact congrArg (fun y : Bool =>
          e.1 * if decide (y ≠ f x) = true then (1 : ℚ) else 0) (hconv_eval e.2 x)
      rw [heq]
      exact hTe x
  refine ⟨hr_le, ?_⟩
  have hn_sq : n + 1 ≤ (max 2 n) ^ 2 := by
    by_cases hn : n ≤ 2
    · interval_cases n <;> decide
    · have hm : max 2 n = n := max_eq_right (by omega)
      rw [hm]; nlinarith
  have hS_max : (rSizeDT f ε hε : ℝ) ≤ ((max 2 n : ℕ) : ℝ) ^ (2 * rZeroDT f ε hε) := by
    have h1 : rSizeDT f ε hε ≤ ((max 2 n) ^ 2) ^ min (rZeroDT f ε hε) n :=
      hr_le.trans (Nat.pow_le_pow_left hn_sq _)
    have h2 : ((max 2 n) ^ 2) ^ min (rZeroDT f ε hε) n ≤ (max 2 n) ^ (2 * rZeroDT f ε hε) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (min_le_left _ n))
    exact_mod_cast h1.trans h2
  have hpos : (0 : ℝ) < (rSizeDT f ε hε : ℝ) := by exact_mod_cast one_le_rSizeDT f ε hε
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hS_max
  rw [Real.logb_pow] at hl
  simpa [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hl

/-! ## Section 2: Yao-Free Section 4.2 `FHSC⁰` Upper Bound (`Lemma 4.6`, `[CDMRS22-E4]`) -/

-- Any `0`-sensitive block in `KLMY21.sensBlocks fR z` is a `BoolSubcube`-level `IsSensBlock`.
private theorem sensBlocks_imp_isSensBlock {n : ℕ} {f : Assignment n → Bool} {z : Assignment n}
    {B : Finset (Fin n)} (hB : B ∈ PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks
      (fun x => bitVal ℝ (f x)) z) :
    CDMRS22BlockNumberAndSubcubeCoverCore.IsSensBlock f z B := by
  obtain ⟨hdisj, hne⟩ := (mem_sensBlocks _ z B).mp hB
  have hflip : CDMRS22BlockNumberAndSubcubeCoverCore.flipBlock z B = assignOr z (setToAssign B) := by
    funext i
    dsimp only [CDMRS22BlockNumberAndSubcubeCoverCore.flipBlock, assignOr, setToAssign]
    by_cases hi : i ∈ B
    · have hzi : z i = false := by
        by_contra hzt
        have hmem : i ∈ assignToSet z :=
          (PNP.KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet z i).mpr
            (Bool.eq_true_of_not_eq_false hzt)
        exact Finset.disjoint_left.mp hdisj hi hmem
      simp [hi, hzi]
    · simp [hi]
  dsimp only [CDMRS22BlockNumberAndSubcubeCoverCore.IsSensBlock]
  rw [hflip]
  exact fun heq => hne (congrArg (bitVal ℝ) heq)

-- Coordinates queried by `t` on `z` whose answer bit is `false`.
private def zeroQueryFinset {n : ℕ} (t : QueryDT n Bool) (z : Assignment n) : Finset (Fin n) :=
  (t.trace z).toFinset.filter fun q => z q = false

private theorem zeroQueryFinset_card_le {n : ℕ} :
    ∀ (t : QueryDT n Bool) (z : Assignment n), (zeroQueryFinset t z).card ≤ zeroDepth t
  | .leaf _, _ => by simp [zeroQueryFinset, PNP.QueryTFNP.QueryDT.trace, zeroDepth]
  | .branch q k, z => by
      dsimp only [zeroQueryFinset, PNP.QueryTFNP.QueryDT.trace, zeroDepth]
      cases hzq : z q
      · have hsub : (Finset.filter (fun i => z i = false) (q :: (k false).trace z).toFinset) ⊆
            insert q (zeroQueryFinset (k false) z) := by
          intro i hi
          obtain ⟨hil, hiz⟩ := Finset.mem_filter.mp hi
          rcases List.mem_cons.mp (List.mem_toFinset.mp hil) with rfl | hrest
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrest, hiz⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hih := zeroQueryFinset_card_le (k false) z
        omega
      · have heq : Finset.filter (fun i => z i = false) (q :: (k true).trace z).toFinset =
            zeroQueryFinset (k true) z := by
          ext i
          simp only [zeroQueryFinset, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          constructor
          · rintro ⟨rfl | hrest, hiz⟩
            · rw [hzq] at hiz; cases hiz
            · exact ⟨hrest, hiz⟩
          · rintro ⟨hrest, hiz⟩
            exact ⟨Or.inr hrest, hiz⟩
        rw [heq]
        have hih := zeroQueryFinset_card_le (k true) z
        omega

/-- **Lemma 4.6 (`lem_4_6_fhsc_le_rZeroDT`, Yao-free, `[CDMRS22-E4]`):**
For every `f : {0, 1}^n → Bool` and error `0 ≤ ε < 1 / 2`:
- `FHSC⁰(f) ≤ R^{0-dt}_ε(f) / (1 - 2 ε)`;
- at `ε = 1 / 3`, `FHSC⁰(f) ≤ 3 · R^{0-dt}_{1/3}(f)`. -/
theorem lem_4_6_fhsc_le_rZeroDT {n : ℕ} (f : Assignment n → Bool) :
    (∀ {ε : ℚ} (hε0 : 0 ≤ ε), ε < 1 / 2 →
      fhsc (fun x => bitVal ℝ (f x)) ≤ (rZeroDT f ε hε0 : ℝ) / (1 - 2 * (ε : ℝ))) ∧
    fhsc (fun x => bitVal ℝ (f x)) ≤ 3 * (rZeroDT f (1 / 3) (by norm_num) : ℝ) := by
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  have hgen : ∀ {ε : ℚ} (hε0 : 0 ≤ ε), ε < 1 / 2 →
      fhsc fR ≤ (rZeroDT f ε hε0 : ℝ) / (1 - 2 * (ε : ℝ)) := by
    intro ε hε0 hε
    have hden_pos : (0 : ℝ) < 1 - 2 * (ε : ℝ) := by
      exact_mod_cast (by linarith : (0 : ℚ) < 1 - 2 * ε)
    obtain ⟨T, hTd, hTe⟩ := rZeroDT_spec f ε hε0
    set d := rZeroDT f ε hε0
    refine Finset.sup'_le Finset.univ_nonempty _ fun z _ => ?_
    by_cases hne : (PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks fR z).Nonempty
    · obtain ⟨B0, hB0⟩ := hne
      obtain ⟨i0, _⟩ := nonempty_of_mem_sensBlocks hB0
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hdz : d = 0 := by omega
        have hprob0 : ∀ t : QueryDT n Bool, t ∈ T.entries.map Prod.snd →
            (∀ q ∈ t.trace z, q ∉ B0) := by
          intro t ht q hqt hqB
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
          have hle := (zeroDepth_le_randZeroDTDepth T e he).trans hTd
          rw [hdz] at hle
          obtain ⟨a, ha⟩ := exists_leaf_of_zeroDepth_eq_zero (Nat.le_zero.mp hle)
          rw [ha] at hqt
          cases hqt
        have hmiss : T.prob (fun t => decide (∀ q ∈ t.trace z, q ∉ B0)) = 1 := by
          dsimp only [RatFinDist.prob, RatFinDist.expect]
          have hsum_all : ∀ L : List (ℚ × QueryDT n Bool),
              (∀ e ∈ L, ∀ q ∈ e.2.trace z, q ∉ B0) →
              (L.map fun e => e.1 * if decide (∀ q ∈ e.2.trace z, q ∉ B0) then (1 : ℚ) else 0).sum =
                (L.map Prod.fst).sum := fun L hL => by
            induction L with
            | nil => simp
            | cons e es ih =>
                simp only [List.map_cons, List.sum_cons]
                have he0 : ∀ q ∈ e.2.trace z, q ∉ B0 := hL e List.mem_cons_self
                simp only [decide_eq_true he0, ↓reduceIte, mul_one]
                rw [ih fun u hu => hL u (List.mem_cons_of_mem e hu)]
          rw [hsum_all T.entries fun e he => hprob0 e.2 (List.mem_map.mpr ⟨e, he, rfl⟩),
            T.sum_one]
        have h210 := (lem_2_10 hε0 T hTe z).1 B0 (sensBlocks_imp_isSensBlock hB0)
        linarith
      have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      let w : QueryDT n Bool → Fin n → ℝ := fun t i =>
        (if i ∈ zeroQueryFinset t z then (1 : ℝ) / (d : ℝ) else 0) +
        (if i = i0 then 1 - ((zeroQueryFinset t z).card : ℝ) / (d : ℝ) else 0)
      let D : Fin n → ℝ := fun i => (T.entries.map fun e => (e.1 : ℝ) * w e.2 i).sum
      have hw_nn : ∀ e ∈ T.entries, ∀ i : Fin n, 0 ≤ w e.2 i := fun e he i => by
        have hcard : (zeroQueryFinset e.2 z).card ≤ d :=
          (zeroQueryFinset_card_le e.2 z).trans ((zeroDepth_le_randZeroDTDepth T e he).trans hTd)
        have hratio : ((zeroQueryFinset e.2 z).card : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdR_pos]; exact_mod_cast hcard
        dsimp only [w]
        refine add_nonneg ?_ ?_
        · split_ifs <;> positivity
        · split_ifs <;> linarith
      have hD_nn : ∀ i : Fin n, 0 ≤ D i := fun i => by
        dsimp only [D]
        have haux : ∀ L : List (ℚ × QueryDT n Bool),
            (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, 0 ≤ w e.2 i) →
            0 ≤ (L.map fun e => (e.1 : ℝ) * w e.2 i).sum := fun L h1 h2 => by
          induction L with
          | nil => simp
          | cons e es ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (h1 e List.mem_cons_self))
                (h2 e List.mem_cons_self))
                (ih (fun u hu => h1 u (List.mem_cons_of_mem e hu))
                  (fun u hu => h2 u (List.mem_cons_of_mem e hu)))
        exact haux T.entries T.nonneg fun e he => hw_nn e he i
      have hsum_w : ∀ t : QueryDT n Bool, ∑ i : Fin n, w t i = 1 := fun t => by
        dsimp only [w]
        rw [Finset.sum_add_distrib]
        have h1 : ∑ i : Fin n, (if i ∈ zeroQueryFinset t z then (1 : ℝ) / (d : ℝ) else 0) =
            ((zeroQueryFinset t z).card : ℝ) / (d : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one_div]
        have h2 : ∑ i : Fin n, (if i = i0 then
            1 - ((zeroQueryFinset t z).card : ℝ) / (d : ℝ) else 0) =
            1 - ((zeroQueryFinset t z).card : ℝ) / (d : ℝ) := by
          simp
        rw [h1, h2]
        ring
      have hD_sum : ∑ i : Fin n, D i = 1 := by
        dsimp only [D]
        have hswap : ∀ L : List (ℚ × QueryDT n Bool),
            ∑ i : Fin n, (L.map fun e => (e.1 : ℝ) * w e.2 i).sum =
              (L.map fun e => (e.1 : ℝ)).sum := fun L => by
          induction L with
          | nil => simp
          | cons e es ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
                hsum_w e.2, mul_one, ih]
        rw [hswap T.entries]
        have hsumQ : ((T.entries.map Prod.fst).sum : ℝ) = (1 : ℝ) := by
          exact_mod_cast T.sum_one
        have hlist :
            (T.entries.map fun e => (e.1 : ℝ)).sum = ((T.entries.map Prod.fst).sum : ℝ) := by
          clear hD_nn
          induction T.entries with
          | nil => simp
          | cons e es ih => simp [List.map_cons, List.sum_cons, ih]
        rw [hlist, hsumQ]
      let p : ℝ := (1 - 2 * (ε : ℝ)) / (d : ℝ)
      have hp_pos : 0 < p := div_pos hden_pos hdR_pos
      have hD_hit : ∀ B ∈ PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks fR z,
          p ≤ ∑ i ∈ B, D i := by
        intro B hB
        have hdisj := ((mem_sensBlocks fR z B).mp hB).1
        have h210 := (lem_2_10 hε0 T hTe z).1 B (sensBlocks_imp_isSensBlock hB)
        have hprob_hit : (1 - 2 * ε : ℚ) ≤
            T.prob (fun t => decide (∃ q ∈ t.trace z, q ∈ B)) := by
          have heq : (fun t : QueryDT n Bool => decide (∃ q ∈ t.trace z, q ∈ B)) =
              fun t => !decide (∀ q ∈ t.trace z, q ∉ B) := by
            funext t
            by_cases h : ∃ q ∈ t.trace z, q ∈ B
            · rw [decide_eq_true h, eq_comm, Bool.not_eq_true', decide_eq_false_iff_not]
              push Not; exact h
            · rw [decide_eq_false h, eq_comm, Bool.not_eq_false', decide_eq_true_iff]
              push Not at h; exact h
          rw [heq, T.prob_not]
          linarith
        have hrem_nn : ∀ e ∈ T.entries,
            0 ≤ 1 - ((zeroQueryFinset e.2 z).card : ℝ) / (d : ℝ) := fun e he => by
          have hcard : (zeroQueryFinset e.2 z).card ≤ d :=
            (zeroQueryFinset_card_le e.2 z).trans ((zeroDepth_le_randZeroDTDepth T e he).trans hTd)
          have hratio : ((zeroQueryFinset e.2 z).card : ℝ) / (d : ℝ) ≤ 1 := by
            rw [div_le_one hdR_pos]; exact_mod_cast hcard
          linarith
        have hsum_ge : ∀ L : List (ℚ × QueryDT n Bool),
            (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, ∀ i, 0 ≤ w e.2 i) →
            (∀ e ∈ L, 0 ≤ 1 - ((zeroQueryFinset e.2 z).card : ℝ) / (d : ℝ)) →
            (L.map fun e => (e.1 : ℝ) *
                if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ) else 0).sum / (d : ℝ) ≤
              ∑ i ∈ B, (L.map fun e => (e.1 : ℝ) * w e.2 i).sum := fun L hnn hw0 hrem => by
          induction L with
          | nil => simp
          | cons e es ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hstep : ((e.1 : ℝ) *
                    (if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ) else 0)) /
                  (d : ℝ) ≤ (e.1 : ℝ) * ∑ i ∈ B, w e.2 i := by
                have henn : (0 : ℝ) ≤ (e.1 : ℝ) := Rat.cast_nonneg.mpr (hnn e List.mem_cons_self)
                by_cases hhit : ∃ q ∈ e.2.trace z, q ∈ B
                · obtain ⟨q, hqt, hqB⟩ := hhit
                  have hqz : z q = false := by
                    by_contra hzt
                    have hmem : q ∈ assignToSet z :=
                      (PNP.KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet z q).mpr
                        (Bool.eq_true_of_not_eq_false hzt)
                    exact Finset.disjoint_left.mp hdisj hqB hmem
                  have hq0 : q ∈ zeroQueryFinset e.2 z :=
                    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqt, hqz⟩
                  have h1d : (1 : ℝ) / (d : ℝ) ≤ ∑ i ∈ B, w e.2 i := by
                    calc (1 : ℝ) / (d : ℝ)
                        ≤ w e.2 q := by
                            dsimp only [w]
                            simp only [hq0, ↓reduceIte]
                            have hle : 0 ≤ if q = i0 then
                                1 - ((zeroQueryFinset e.2 z).card : ℝ) / (d : ℝ) else 0 := by
                              split_ifs
                              · exact hrem e List.mem_cons_self
                              · exact le_rfl
                            linarith
                      _ ≤ ∑ i ∈ B, w e.2 i :=
                            Finset.single_le_sum (fun i _ => hw0 e List.mem_cons_self i) hqB
                  have hhit' : ∃ q ∈ e.2.trace z, q ∈ B := ⟨q, hqt, hqB⟩
                  have hc : ((e.1 : ℝ) * (if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ)
                      else 0)) / (d : ℝ) = (e.1 : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
                    simp only [decide_eq_true hhit', ↓reduceIte, mul_one]
                    ring
                  rw [hc]
                  exact mul_le_mul_of_nonneg_left h1d henn
                · have hcz : ((e.1 : ℝ) * (if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ)
                      else 0)) / (d : ℝ) = 0 := by
                    simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte, mul_zero,
                      zero_div]
                  rw [hcz]
                  exact mul_nonneg henn (Finset.sum_nonneg fun i _ => hw0 e List.mem_cons_self i)
              have ih_val := ih (fun u hu => hnn u (List.mem_cons_of_mem e hu))
                (fun u hu => hw0 u (List.mem_cons_of_mem e hu))
                (fun u hu => hrem u (List.mem_cons_of_mem e hu))
              rw [add_div]
              exact add_le_add hstep ih_val
        have hcast_prob :
            ((T.prob (fun t => decide (∃ q ∈ t.trace z, q ∈ B)) : ℚ) : ℝ) =
              (T.entries.map fun e => (e.1 : ℝ) *
                if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ) else 0).sum := by
          dsimp only [RatFinDist.prob, RatFinDist.expect]
          have haux : ∀ L : List (ℚ × QueryDT n Bool),
              ((L.map fun e => e.1 * if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℚ)
                else 0).sum : ℝ) =
              (L.map fun e => (e.1 : ℝ) *
                if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ) else 0).sum := fun L => by
            induction L with
            | nil => simp
            | cons e es ih =>
                simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, ih]
                split_ifs <;> simp
          exact haux T.entries
        have hprobR : p ≤
            (T.entries.map fun e => (e.1 : ℝ) *
              if decide (∃ q ∈ e.2.trace z, q ∈ B) = true then (1 : ℝ) else 0).sum / (d : ℝ) := by
          dsimp only [p]
          refine div_le_div_of_nonneg_right ?_ hdR_pos.le
          rw [← hcast_prob]
          have hq : ((1 - 2 * ε : ℚ) : ℝ) ≤
              ((T.prob (fun t => decide (∃ q ∈ t.trace z, q ∈ B)) : ℚ) : ℝ) := by
            exact_mod_cast hprob_hit
          simpa using hq
        exact hprobR.trans (hsum_ge T.entries T.nonneg hw_nn hrem_nn)
      have hneZ : (PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks fR z).Nonempty := ⟨B0, hB0⟩
      have hfhsc_inv := (fhscAt_hitting_dist_iff hneZ).2 p hp_pos ⟨D, hD_nn, hD_sum, hD_hit⟩
      have hfhsc_ge1 : 1 ≤ fhscAt fR z := by
        rw [← (claim_2_15_chain fR z).2.1]
        exact one_le_fmbsSetSystem_of_nonempty (empty_notMem_sensBlocks fR z) hneZ
      have hfhsc_pos : 0 < fhscAt fR z := lt_of_lt_of_le zero_lt_one hfhsc_ge1
      have hmul : fhscAt fR z * p ≤ 1 := by
        calc fhscAt fR z * p
            ≤ fhscAt fR z * (fhscAt fR z)⁻¹ := mul_le_mul_of_nonneg_left hfhsc_inv hfhsc_pos.le
          _ = 1 := mul_inv_cancel₀ hfhsc_pos.ne'
      dsimp only [p] at hmul
      rw [← mul_div_assoc, div_le_one hdR_pos] at hmul
      exact (le_div_iff₀ hden_pos).mpr (by linarith)
    · have hempty : PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks fR z = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      dsimp only [fhscAt]
      rw [hempty, fhscSetSystem_empty]
      exact div_nonneg (Nat.cast_nonneg _) hden_pos.le
  refine ⟨hgen, ?_⟩
  have h13 := hgen (by norm_num : (0 : ℚ) ≤ 1 / 3) (by norm_num)
  norm_num at h13
  linarith

/-! ## Section 3: Ehrenfeucht–Haussler `0`-Depth Construction (`Lemma 4.7`, `[CDMRS22-E1]`) -/

-- Assignment compatibility with partial map `known : Fin n → Option Bool`.
private def AgreeKnown {n : ℕ} (known : Fin n → Option Bool) (x : Assignment n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, known i = some b → x i = b

-- Cover consistency with `known`: every cube in `C` agrees with every coordinate fixed by `known`.
private def ConsistentWith {n : ℕ} (known : Fin n → Option Bool)
    (C : List (BoolSubcube n)) : Prop :=
  ∀ c ∈ C, ∀ i : Fin n, ∀ b : Bool, known i = some b → i ∈ c.fixed → c.assign i = b

-- Combined cover invariant on the subcube defined by `known`.
private def ValidCovers {n : ℕ} (known : Fin n → Option Bool) (f : Assignment n → Bool)
    (C0 C1 : List (BoolSubcube n)) : Prop :=
  (∀ c ∈ C0, IsMonochromaticCube false f c) ∧
  (∀ c ∈ C1, IsMonochromaticCube true f c) ∧
  (∀ x : Assignment n, AgreeKnown known x → f x = false → ∃ c ∈ C0, c.mem x = true) ∧
  (∀ x : Assignment n, AgreeKnown known x → f x = true → ∃ c ∈ C1, c.mem x = true)

-- Subcube survival filter when variable `i` is revealed to be `b`.
private noncomputable def surviveCube {n : ℕ} (i : Fin n) (b : Bool) (c : BoolSubcube n) : Bool :=
  @decide (i ∈ c.fixed → c.assign i = b) (Classical.propDecidable _)

-- Sensitive `0`-block extracted from cube `c` at `z` (unset coordinates forced to `true` in `c`).
private noncomputable def hitBlock {n : ℕ} (known : Fin n → Option Bool)
    (c : BoolSubcube n) : Finset (Fin n) := by
  classical
  exact c.fixed.filter fun j => known j = none ∧ c.assign j = true

private theorem validCovers_filter {n : ℕ} {known : Fin n → Option Bool} {f : Assignment n → Bool}
    {C0 C1 : List (BoolSubcube n)} (hv : ValidCovers known f C0 C1) (hc0 : ConsistentWith known C0)
    (hc1 : ConsistentWith known C1) {i : Fin n} (hi : known i = none) (b : Bool) :
    ValidCovers (Function.update known i (some b)) f
      (C0.filter (surviveCube i b)) (C1.filter (surviveCube i b)) ∧
    ConsistentWith (Function.update known i (some b)) (C0.filter (surviveCube i b)) ∧
    ConsistentWith (Function.update known i (some b)) (C1.filter (surviveCube i b)) := by
  have hag_upd : ∀ x, AgreeKnown (Function.update known i (some b)) x →
      AgreeKnown known x ∧ x i = b := fun x hx =>
    ⟨fun j b' hj => by
      by_cases hji : j = i
      · subst hji; rw [hi] at hj; cases hj
      · exact hx j b' (by rw [Function.update_of_ne hji]; exact hj),
     hx i b (by simp)⟩
  have hcons_upd : ∀ (C : List (BoolSubcube n)), ConsistentWith known C →
      ConsistentWith (Function.update known i (some b)) (C.filter (surviveCube i b)) :=
    fun C hc c hc_mem j b' hjb' hjf => by
      obtain ⟨hcC, hsurv⟩ := List.mem_filter.mp hc_mem
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq] at hjb'
        subst hjb'
        exact (@of_decide_eq_true _ (Classical.propDecidable _) hsurv) hjf
      · rw [Function.update_of_ne hji] at hjb'
        exact hc c hcC j b' hjb' hjf
  refine ⟨⟨fun c hc => hv.1 c (List.mem_filter.mp hc).1,
    fun c hc => hv.2.1 c (List.mem_filter.mp hc).1,
    fun x hx hfx => ?_, fun x hx hfx => ?_⟩,
    hcons_upd C0 hc0, hcons_upd C1 hc1⟩
  · obtain ⟨hax, hxi⟩ := hag_upd x hx
    obtain ⟨c, hcC, hcm⟩ := hv.2.2.1 x hax hfx
    refine ⟨c, List.mem_filter.mpr ⟨hcC, @decide_eq_true _ (Classical.propDecidable _) fun hif => ?_⟩,
      hcm⟩
    rw [← (BoolSubcube.mem_iff c x).mp hcm i hif, hxi]
  · obtain ⟨hax, hxi⟩ := hag_upd x hx
    obtain ⟨c, hcC, hcm⟩ := hv.2.2.2 x hax hfx
    refine ⟨c, List.mem_filter.mpr ⟨hcC, @decide_eq_true _ (Classical.propDecidable _) fun hif => ?_⟩,
      hcm⟩
    rw [← (BoolSubcube.mem_iff c x).mp hcm i hif, hxi]

private theorem hitBlock_mem_sensBlocks {n : ℕ} (known : Fin n → Option Bool)
    (f : Assignment n → Bool) (C0 C1 : List (BoolSubcube n)) (hv : ValidCovers known f C0 C1)
    (hc0 : ConsistentWith known C0) (hc1 : ConsistentWith known C1) :
    let z : Assignment n := fun j => match known j with | some b => b | none => false
    (f z = false → ∀ c ∈ C1, hitBlock known c ∈
      PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks (fun x => bitVal ℝ (f x)) z) ∧
    (f z = true → ∀ c ∈ C0, hitBlock known c ∈
      PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks (fun x => bitVal ℝ (f x)) z) := by
  intro z
  have hmem_core : ∀ (val : Bool) (c : BoolSubcube n), IsMonochromaticCube val f c →
      ConsistentWith known [c] → f z = !val →
      hitBlock known c ∈
        PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks (fun x => bitVal ℝ (f x)) z :=
    fun val c hmono hcons hfz => by
      rw [mem_sensBlocks]
      refine ⟨Finset.disjoint_left.mpr fun j hj hjm => ?_, ?_⟩
      · have hjn : known j = none := (Finset.mem_filter.mp hj).2.1
        have hzj : z j = false := by dsimp only [z]; rw [hjn]
        have hzt : z j = true :=
          (PNP.KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet z j).mp hjm
        rw [hzj] at hzt; cases hzt
      · let y := assignOr z (setToAssign (hitBlock known c))
        have hcm : c.mem y = true := by
          refine (BoolSubcube.mem_iff c y).mpr fun j hjc => ?_
          dsimp only [y, assignOr, setToAssign]
          cases hkj : known j with
          | some b =>
              have hjn : j ∉ hitBlock known c := fun h => by
                have := (Finset.mem_filter.mp h).2.1; rw [hkj] at this; cases this
              have hzj : z j = b := by dsimp only [z]; rw [hkj]
              have hca : c.assign j = b := hcons c List.mem_cons_self j b hkj hjc
              simp [hzj, hjn, hca]
          | none =>
              have hzj : z j = false := by dsimp only [z]; rw [hkj]
              cases hca : c.assign j
              · have hjn : j ∉ hitBlock known c := fun h => by
                  have := (Finset.mem_filter.mp h).2.2; rw [hca] at this; cases this
                simp [hzj, hjn]
              · have hjh : j ∈ hitBlock known c :=
                  Finset.mem_filter.mpr ⟨hjc, hkj, hca⟩
                simp [hzj, hjh]
        have hfy : f y = val := hmono y hcm
        change bitVal ℝ (f y) ≠ bitVal ℝ (f z)
        rw [hfy, hfz]
        cases val <;> simp [bitVal]
  refine ⟨fun hfz c hc1_mem => hmem_core true c (hv.2.1 c hc1_mem)
      (fun _ h => hc1 _ (by rcases List.mem_singleton.mp h with rfl; exact hc1_mem)) (by simp [hfz]),
    fun hfz c hc0_mem => hmem_core false c (hv.1 c hc0_mem)
      (fun _ h => hc0 _ (by rcases List.mem_singleton.mp h with rfl; exact hc0_mem)) (by simp [hfz])⟩

private theorem list_filter_disjoint_length_le {α : Type*} (p q : α → Bool) :
    ∀ L : List α, (∀ a ∈ L, p a = true → q a = false) →
      (L.filter p).length + (L.filter q).length ≤ L.length
  | [], _ => by simp
  | a :: as, hdisj => by
      simp only [List.filter_cons, List.length_cons]
      have ih := list_filter_disjoint_length_le p q as fun x hx =>
        hdisj x (List.mem_cons_of_mem a hx)
      cases hp : p a
      · cases hq : q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hq : q a = false := hdisj a List.mem_cons_self hp
        simp only [hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

private theorem exists_heavy_hit_coord {n : ℕ} (f : Assignment n → Bool)
    (known : Fin n → Option Bool) (z : Assignment n) (Ctarget : List (BoolSubcube n))
    (hneC : Ctarget ≠ [])
    (hmem : ∀ c ∈ Ctarget, hitBlock known c ∈
      PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks (fun x => bitVal ℝ (f x)) z) :
    1 ≤ fhsc (fun x => bitVal ℝ (f x)) ∧
    ∃ i : Fin n, known i = none ∧
      (Ctarget.length : ℝ) / fhsc (fun x => bitVal ℝ (f x)) ≤
        ((Ctarget.filter fun c => @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length :
          ℝ) := by
  classical
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil Ctarget hneC
  have hw0 := hmem c0 hc0
  have hneW : (PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks fR z).Nonempty := ⟨hitBlock known c0, hw0⟩
  have h1_fhscAt : 1 ≤ fhscAt fR z := by
    rw [← (claim_2_15_chain fR z).2.1]
    exact one_le_fmbsSetSystem_of_nonempty (empty_notMem_sensBlocks fR z) hneW
  have hfhsc_ge1 : 1 ≤ fhsc fR := h1_fhscAt.trans (fhscAt_le_fhsc fR z)
  have hfhsc_pos : 0 < fhsc fR := lt_of_lt_of_le zero_lt_one hfhsc_ge1
  refine ⟨hfhsc_ge1, ?_⟩
  obtain ⟨D, hD_nn, hD_sum, hD_hit⟩ := (fhscAt_hitting_dist_iff hneW).1
  let Sfree : Finset (Fin n) := Finset.univ.filter fun j => known j = none
  have hhit_sub : ∀ c : BoolSubcube n, hitBlock known c ⊆ Sfree := fun c j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  have hsum_lb : (Ctarget.length : ℝ) / fhsc fR ≤
      ∑ i ∈ Sfree, D i *
        ((Ctarget.filter fun c => @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length
          : ℝ) := by
    have hinv_le : (fhsc fR)⁻¹ ≤ (fhscAt fR z)⁻¹ :=
      inv_anti₀ (lt_of_lt_of_le zero_lt_one h1_fhscAt) (fhscAt_le_fhsc fR z)
    have hterm : ∀ c ∈ Ctarget, (fhsc fR)⁻¹ ≤
        ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0 := fun c hc => by
      have h1 : (fhscAt fR z)⁻¹ ≤ ∑ i ∈ hitBlock known c, D i := hD_hit _ (hmem c hc)
      have h2 : ∑ i ∈ hitBlock known c, D i =
          ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext j; simp only [Finset.mem_filter, Sfree, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨(Finset.mem_filter.mp h).2.1, h⟩, fun h => h.2⟩) fun _ _ => rfl
      exact hinv_le.trans (h1.trans_eq h2)
    have hmap_sum : (Ctarget.length : ℝ) / fhsc fR ≤
        (Ctarget.map fun c => ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0).sum := by
      have haux : ∀ L : List (BoolSubcube n),
          (∀ c ∈ L, (fhsc fR)⁻¹ ≤ ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0) →
          (L.length : ℝ) * (fhsc fR)⁻¹ ≤
            (L.map fun c => ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0).sum := fun L hL => by
        induction L with
        | nil => simp
        | cons c cs ih =>
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
              List.map_cons, List.sum_cons]
            rw [add_comm (∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0)]
            exact add_le_add (ih fun u hu => hL u (List.mem_cons_of_mem c hu))
              (hL c List.mem_cons_self)
      rw [div_eq_mul_inv]
      exact haux Ctarget hterm
    have hswap : (Ctarget.map fun c => ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0).sum =
        ∑ i ∈ Sfree, D i *
          ((Ctarget.filter fun c =>
            @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length : ℝ) := by
      have hgen : ∀ L : List (BoolSubcube n),
          (L.map fun c => ∑ i ∈ Sfree, if i ∈ hitBlock known c then D i else 0).sum =
            ∑ i ∈ Sfree, D i *
              ((L.filter fun c =>
                @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ hitBlock known c
            · have hdec : @decide (i ∈ hitBlock known c) (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) hi
              rw [List.filter_cons, hdec]
              simp only [hi, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
              ring
            · have hdec : @decide (i ∈ hitBlock known c) (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) hi
              rw [List.filter_cons, hdec]
              simp only [hi, ↓reduceIte, Bool.false_eq_true]
              ring
      exact hgen Ctarget
    exact hmap_sum.trans_eq hswap
  by_contra hnone
  push Not at hnone
  have hCpos : (0 : ℝ) < (Ctarget.length : ℝ) := by
    exact_mod_cast List.length_pos_iff_ne_nil.mpr hneC
  have hbound_pos : 0 < (Ctarget.length : ℝ) / fhsc fR := div_pos hCpos hfhsc_pos
  have hD_sub : ∑ i ∈ Sfree, D i ≤ 1 := by
    calc ∑ i ∈ Sfree, D i ≤ ∑ i : Fin n, D i := Finset.sum_le_univ_sum_of_nonneg hD_nn
      _ = 1 := hD_sum
  by_cases hexD : ∃ i ∈ Sfree, 0 < D i
  · obtain ⟨i₀, hi0S, hi0D⟩ := hexD
    have hlt_sum : ∑ i ∈ Sfree, D i *
        ((Ctarget.filter fun c =>
          @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length : ℝ) <
        ∑ i ∈ Sfree, D i * ((Ctarget.length : ℝ) / fhsc fR) := by
      refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
        (le_of_lt (hnone i (Finset.mem_filter.mp hi).2)) (hD_nn i))
        ⟨i₀, hi0S, mul_lt_mul_of_pos_left (hnone i₀ (Finset.mem_filter.mp hi0S).2) hi0D⟩
    have hmul_sum : ∑ i ∈ Sfree, D i * ((Ctarget.length : ℝ) / fhsc fR) ≤
        (Ctarget.length : ℝ) / fhsc fR := by
      rw [← Finset.sum_mul]
      calc (∑ i ∈ Sfree, D i) * ((Ctarget.length : ℝ) / fhsc fR)
          ≤ 1 * ((Ctarget.length : ℝ) / fhsc fR) :=
            mul_le_mul_of_nonneg_right hD_sub hbound_pos.le
        _ = (Ctarget.length : ℝ) / fhsc fR := one_mul _
    linarith
  · push Not at hexD
    have hsum0 : ∑ i ∈ Sfree, D i *
        ((Ctarget.filter fun c =>
          @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 : D i = 0 := le_antisymm (hexD i hi) (hD_nn i)
      simp [hi0]
    linarith

-- Inductive `0`-depth tree construction from `0`- and `1`-covers.
private theorem build_zeroDT_from_covers {n : ℕ} (f : Assignment n → Bool)
    (K : ℝ) (hK : fhsc (fun x => bitVal ℝ (f x)) ≤ K) :
    ∀ (d vars : ℕ) (known : Fin n → Option Bool) (C0 C1 : List (BoolSubcube n)),
      (Finset.univ.filter fun j : Fin n => known j = none).card ≤ vars →
      ValidCovers known f C0 C1 → ConsistentWith known C0 → ConsistentWith known C1 →
      (C0.length = 0 ∨ C1.length = 0 ∨
        (1 - 1 / K) ^ d * ((C0.length * C1.length : ℕ) : ℝ) < 1) →
      ∃ t : QueryDT n Bool, zeroDepth t ≤ d ∧ ∀ x : Assignment n, AgreeKnown known x → t.eval x = f x := by
  intro d
  induction d with
  | zero =>
      intro vars known C0 C1 _ hv _ _ hcond
      rcases hcond with h0 | h1 | hlt
      · refine ⟨.leaf true, Nat.le_refl 0, fun x hx => ?_⟩
        dsimp only [PNP.QueryTFNP.QueryDT.eval]
        by_contra hne
        have hfx : f x = false := Bool.eq_false_iff.mpr (fun h => hne h.symm)
        obtain ⟨c, hc, _⟩ := hv.2.2.1 x hx hfx
        rw [List.eq_nil_of_length_eq_zero h0] at hc
        exact absurd hc List.not_mem_nil
      · refine ⟨.leaf false, Nat.le_refl 0, fun x hx => ?_⟩
        dsimp only [PNP.QueryTFNP.QueryDT.eval]
        by_contra hne
        have hfx : f x = true := Bool.eq_true_of_not_eq_false (fun h => hne h.symm)
        obtain ⟨c, hc, _⟩ := hv.2.2.2 x hx hfx
        rw [List.eq_nil_of_length_eq_zero h1] at hc
        exact absurd hc List.not_mem_nil
      · have hzero : C0.length * C1.length = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ ((C0.length * C1.length : ℕ) : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hne
          simp only [pow_zero, one_mul] at hlt
          linarith
        rcases Nat.mul_eq_zero.mp hzero with h0 | h1
        · refine ⟨.leaf true, Nat.le_refl 0, fun x hx => ?_⟩
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          by_contra hne
          have hfx : f x = false := Bool.eq_false_iff.mpr (fun h => hne h.symm)
          obtain ⟨c, hc, _⟩ := hv.2.2.1 x hx hfx
          rw [List.eq_nil_of_length_eq_zero h0] at hc
          exact absurd hc List.not_mem_nil
        · refine ⟨.leaf false, Nat.le_refl 0, fun x hx => ?_⟩
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          by_contra hne
          have hfx : f x = true := Bool.eq_true_of_not_eq_false (fun h => hne h.symm)
          obtain ⟨c, hc, _⟩ := hv.2.2.2 x hx hfx
          rw [List.eq_nil_of_length_eq_zero h1] at hc
          exact absurd hc List.not_mem_nil
  | succ d ih_d =>
      intro vars
      induction vars with
      | zero =>
          intro known C0 C1 hvars hv hc0 hc1 _
          have hnone : ∀ i : Fin n, known i ≠ none := fun i hi => by
            have hc : 0 < (Finset.univ.filter fun j : Fin n => known j = none).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
            omega
          let z : Assignment n := fun j => match known j with | some b => b | none => false
          have hfz_const : ∀ x : Assignment n, AgreeKnown known x → f x = f z := fun x hx => by
            have hxz : x = z := funext fun j => by
              cases hkj : known j with
              | none => exact absurd hkj (hnone j)
              | some b =>
                  have hx1 := hx j b hkj
                  have hz1 : z j = b := by dsimp only [z]; rw [hkj]
                  exact hx1.trans hz1.symm
            rw [hxz]
          refine ⟨.leaf (f z), Nat.zero_le _, fun x hx => (hfz_const x hx).symm⟩
      | succ vars ih_v =>
          intro known C0 C1 hvars hv hc0 hc1 hcond
          by_cases hC0 : C0.length = 0
          · refine ⟨.leaf true, Nat.zero_le _, fun x hx => ?_⟩
            dsimp only [PNP.QueryTFNP.QueryDT.eval]
            by_contra hne
            have hfx : f x = false := Bool.eq_false_iff.mpr (fun h => hne h.symm)
            obtain ⟨c, hc, _⟩ := hv.2.2.1 x hx hfx
            rw [List.eq_nil_of_length_eq_zero hC0] at hc
            exact absurd hc List.not_mem_nil
          · by_cases hC1 : C1.length = 0
            · refine ⟨.leaf false, Nat.zero_le _, fun x hx => ?_⟩
              dsimp only [PNP.QueryTFNP.QueryDT.eval]
              by_contra hne
              have hfx : f x = true := Bool.eq_true_of_not_eq_false (fun h => hne h.symm)
              obtain ⟨c, hc, _⟩ := hv.2.2.2 x hx hfx
              rw [List.eq_nil_of_length_eq_zero hC1] at hc
              exact absurd hc List.not_mem_nil
            · have hdec : (1 - 1 / K) ^ (d + 1) * ((C0.length * C1.length : ℕ) : ℝ) < 1 := by
                rcases hcond with h | h | h
                · exact absurd h hC0
                · exact absurd h hC1
                · exact h
              let z : Assignment n := fun j => match known j with | some b => b | none => false
              have hblocks := hitBlock_mem_sensBlocks known f C0 C1 hv hc0 hc1
              dsimp only at hblocks
              change (f z = false → ∀ c ∈ C1, hitBlock known c ∈
                  PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks (fun x => bitVal ℝ (f x)) z) ∧
                (f z = true → ∀ c ∈ C0, hitBlock known c ∈
                  PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks (fun x => bitVal ℝ (f x)) z) at hblocks
              have hchoose : 1 ≤ fhsc (fun x => bitVal ℝ (f x)) ∧
                  ∃ i : Fin n, known i = none ∧
                    (((C0.filter (surviveCube i false)).length *
                      (C1.filter (surviveCube i false)).length : ℕ) : ℝ) ≤
                      (1 - 1 / K) * ((C0.length * C1.length : ℕ) : ℝ) := by
                have hlen0_pos : 0 < C0.length := Nat.pos_of_ne_zero hC0
                have hlen1_pos : 0 < C1.length := Nat.pos_of_ne_zero hC1
                have hstep_gen : ∀ (Ct Co : List (BoolSubcube n)),
                    Ct ≠ [] →
                    (∀ c ∈ Ct, hitBlock known c ∈
                      PNP.KLMY21MonomialHittingSetLPAndMBS.sensBlocks
                        (fun x => bitVal ℝ (f x)) z) →
                    1 ≤ fhsc (fun x => bitVal ℝ (f x)) ∧
                    ∃ i : Fin n, known i = none ∧
                      (((Ct.filter (surviveCube i false)).length *
                        (Co.filter (surviveCube i false)).length : ℕ) : ℝ) ≤
                        (1 - 1 / K) * ((Ct.length * Co.length : ℕ) : ℝ) := by
                  intro Ct Co hneCt hmemCt
                  obtain ⟨hfhsc1, i, hi_none, hhit_le⟩ :=
                    exists_heavy_hit_coord f known z Ct hneCt hmemCt
                  have hK_ge1 : 1 ≤ K := hfhsc1.trans hK
                  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
                  have hfhsc_pos : 0 < fhsc (fun x => bitVal ℝ (f x)) :=
                    lt_of_lt_of_le zero_lt_one hfhsc1
                  have h1m_nn : 0 ≤ 1 - 1 / K := by
                    have hinv : 1 / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
                    linarith
                  have hdisj : ∀ c ∈ Ct, surviveCube i false c = true →
                      @decide (i ∈ hitBlock known c) (Classical.propDecidable _) = false := by
                    intro c _ hsurv
                    by_contra hht
                    have hht' : i ∈ hitBlock known c :=
                      @of_decide_eq_true _ (Classical.propDecidable _)
                        (Bool.eq_true_of_not_eq_false hht)
                    obtain ⟨hif, _, hca⟩ := Finset.mem_filter.mp hht'
                    have hc0 := (@of_decide_eq_true _ (Classical.propDecidable _) hsurv) hif
                    rw [hc0] at hca
                    cases hca
                  have hsum_len := list_filter_disjoint_length_le (surviveCube i false)
                    (fun c => @decide (i ∈ hitBlock known c) (Classical.propDecidable _))
                    Ct hdisj
                  have hCt_le : ((Ct.filter (surviveCube i false)).length : ℝ) ≤
                      (1 - 1 / K) * (Ct.length : ℝ) := by
                    have hsub1 : ((Ct.filter (surviveCube i false)).length : ℝ) ≤
                        (Ct.length : ℝ) -
                          ((Ct.filter fun c =>
                            @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length :
                            ℝ) := by
                      have hnat : ((Ct.filter (surviveCube i false)).length +
                          (Ct.filter fun c =>
                            @decide (i ∈ hitBlock known c) (Classical.propDecidable _)).length : ℝ) ≤
                          (Ct.length : ℝ) := by
                        exact_mod_cast hsum_len
                      linarith
                    have hdiv_le : (Ct.length : ℝ) / K ≤
                        (Ct.length : ℝ) / fhsc (fun x => bitVal ℝ (f x)) :=
                      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfhsc_pos hK
                    have heq : (1 - 1 / K) * (Ct.length : ℝ) = (Ct.length : ℝ) - (Ct.length : ℝ) / K := by
                      ring
                    rw [heq]
                    linarith
                  have hCo_le : ((Co.filter (surviveCube i false)).length : ℝ) ≤ (Co.length : ℝ) := by
                    exact_mod_cast List.length_filter_le _ _
                  refine ⟨hfhsc1, i, hi_none, ?_⟩
                  have hcast : (((Ct.filter (surviveCube i false)).length *
                      (Co.filter (surviveCube i false)).length : ℕ) : ℝ) =
                      ((Ct.filter (surviveCube i false)).length : ℝ) *
                        ((Co.filter (surviveCube i false)).length : ℝ) := by push_cast; rfl
                  have hcastR : (1 - 1 / K) * ((Ct.length * Co.length : ℕ) : ℝ) =
                      ((1 - 1 / K) * (Ct.length : ℝ)) * (Co.length : ℝ) := by push_cast; ring
                  rw [hcast, hcastR]
                  exact mul_le_mul hCt_le hCo_le (Nat.cast_nonneg _)
                    (mul_nonneg h1m_nn (Nat.cast_nonneg _))
                cases hfz : f z
                · have hne1 : C1 ≠ [] := List.ne_nil_of_length_pos hlen1_pos
                  obtain ⟨h1, i, hi_none, hprod⟩ := hstep_gen C1 C0 hne1 (hblocks.1 hfz)
                  refine ⟨h1, i, hi_none, ?_⟩
                  simpa [Nat.mul_comm] using hprod
                · have hne0 : C0 ≠ [] := List.ne_nil_of_length_pos hlen0_pos
                  exact hstep_gen C0 C1 hne0 (hblocks.2 hfz)
              obtain ⟨hfhsc1, i, hi_none, hprod_false⟩ := hchoose
              have hK_ge1 : 1 ≤ K := hfhsc1.trans hK
              have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
              have h1m_nn : 0 ≤ 1 - 1 / K := by
                have hinv : 1 / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
                linarith
              have hvars_upd : ∀ b : Bool,
                  (Finset.univ.filter fun j : Fin n =>
                    Function.update known i (some b) j = none).card ≤ vars := fun b => by
                let S0 := Finset.univ.filter fun j : Fin n => known j = none
                let S1 := Finset.univ.filter fun j : Fin n =>
                  Function.update known i (some b) j = none
                have heq : S1 = S0.erase i := by
                  ext j
                  simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_erase]
                  by_cases hji : j = i
                  · subst hji; simp
                  · rw [Function.update_of_ne hji]; exact ⟨fun h => ⟨hji, h⟩, fun h => h.2⟩
                have himem : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_none⟩
                have hcard := Finset.card_erase_add_one himem
                rw [← heq] at hcard
                change S1.card ≤ vars
                dsimp only [S0] at hcard
                have hvars' : S0.card ≤ vars + 1 := hvars
                dsimp only [S0] at hvars'
                omega
              let knownF := Function.update known i (some false)
              let C0F := C0.filter (surviveCube i false)
              let C1F := C1.filter (surviveCube i false)
              obtain ⟨hvF, hc0F, hc1F⟩ := validCovers_filter hv hc0 hc1 hi_none false
              have hdecF : (1 - 1 / K) ^ d * ((C0F.length * C1F.length : ℕ) : ℝ) < 1 := by
                have hmul1 : (1 - 1 / K) ^ d * ((C0F.length * C1F.length : ℕ) : ℝ) ≤
                    (1 - 1 / K) ^ d * ((1 - 1 / K) * ((C0.length * C1.length : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hprod_false (pow_nonneg h1m_nn d)
                have hmul2 : (1 - 1 / K) ^ d * ((1 - 1 / K) * ((C0.length * C1.length : ℕ) : ℝ)) =
                    (1 - 1 / K) ^ (d + 1) * ((C0.length * C1.length : ℕ) : ℝ) := by
                  rw [pow_succ']; ring
                exact hmul1.trans_lt (hmul2.symm ▸ hdec)
              obtain ⟨T0, hT0d, hT0e⟩ := ih_d vars knownF C0F C1F (hvars_upd false) hvF hc0F hc1F
                (Or.inr (Or.inr hdecF))
              let knownT := Function.update known i (some true)
              let C0T := C0.filter (surviveCube i true)
              let C1T := C1.filter (surviveCube i true)
              obtain ⟨hvT, hc0T, hc1T⟩ := validCovers_filter hv hc0 hc1 hi_none true
              have hdecT : (1 - 1 / K) ^ (d + 1) * ((C0T.length * C1T.length : ℕ) : ℝ) < 1 := by
                have h0le : C0T.length ≤ C0.length := List.length_filter_le _ _
                have h1le : C1T.length ≤ C1.length := List.length_filter_le _ _
                have hprodT : ((C0T.length * C1T.length : ℕ) : ℝ) ≤
                    ((C0.length * C1.length : ℕ) : ℝ) := by
                  exact_mod_cast Nat.mul_le_mul h0le h1le
                have hmul1 : (1 - 1 / K) ^ (d + 1) * ((C0T.length * C1T.length : ℕ) : ℝ) ≤
                    (1 - 1 / K) ^ (d + 1) * ((C0.length * C1.length : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hprodT (pow_nonneg h1m_nn (d + 1))
                exact hmul1.trans_lt hdec
              obtain ⟨T1, hT1d, hT1e⟩ := ih_v knownT C0T C1T (hvars_upd true) hvT hc0T hc1T
                (Or.inr (Or.inr hdecT))
              refine ⟨.branch i (fun b => if b then T1 else T0), ?_, fun x hx => ?_⟩
              · dsimp only [zeroDepth]
                simp only [Bool.false_eq_true, ↓reduceIte]
                omega
              · dsimp only [PNP.QueryTFNP.QueryDT.eval]
                cases hxi : x i
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine hT0e x fun j b hjb => ?_
                  by_cases hji : j = i
                  · subst hji
                    simp only [knownF, Function.update_self, Option.some.injEq] at hjb
                    rw [← hjb, hxi]
                  · rw [show knownF j = Function.update known i (some false) j from rfl,
                      Function.update_of_ne hji] at hjb
                    exact hx j b hjb
                · simp only [↓reduceIte]
                  refine hT1e x fun j b hjb => ?_
                  by_cases hji : j = i
                  · subst hji
                    simp only [knownT, Function.update_self, Option.some.injEq] at hjb
                    rw [← hjb, hxi]
                  · rw [show knownT j = Function.update known i (some true) j from rfl,
                      Function.update_of_ne hji] at hjb
                    exact hx j b hjb

/-- **Lemma 4.7 (`lem_4_7_dZeroDT_le_fhsc_log`):**
For every Boolean function `f : {0, 1}^n → Bool`:
- if `N₀(f) · N₁(f) = 0`, then `D^{0-dt}(f) = 0`;
- if `1 ≤ N₀(f) · N₁(f)`, then `D^{0-dt}(f) ≤ ⌊FHSC⁰(f) · ln(N₀(f) · N₁(f))⌋ + 1`. -/
theorem lem_4_7_dZeroDT_le_fhsc_log {n : ℕ} (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    (coverNum0 f * coverNum1 f = 0 → dZeroDT f = 0) ∧
    (1 ≤ coverNum0 f * coverNum1 f →
      dZeroDT f ≤ Nat.floor (fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ)) + 1) := by
  intro fR
  constructor
  · intro h0
    have hconst : ∀ x y : Assignment n, f x = f y := by
      rcases Nat.mul_eq_zero.mp h0 with hc0 | hc1
      · have htrue := (coverNum0_eq_zero_iff f).mp hc0
        intro x y; rw [htrue x, htrue y]
      · have hfalse := (coverNum1_eq_zero_iff f).mp hc1
        intro x y; rw [hfalse x, hfalse y]
    exact (zeroAndANDDT_eq_zero_of_const hconst (le_refl (0 : ℚ))).1
  · intro h1
    obtain ⟨C0, hC0, hlen0⟩ := coverNum0_spec f
    obtain ⟨C1, hC1, hlen1⟩ := coverNum1_spec f
    have hv : ValidCovers (fun _ => none) f C0 C1 :=
      ⟨hC0.1, hC1.1, fun x _ hx => hC0.2 x hx, fun x _ hx => hC1.2 x hx⟩
    have hc0 : ConsistentWith (fun _ => none) C0 := fun _ _ _ _ h => by cases h
    have hc1 : ConsistentWith (fun _ => none) C1 := fun _ _ _ _ h => by cases h
    have hlen0_pos : 0 < C0.length := by
      have : 1 ≤ coverNum0 f * coverNum1 f := h1
      rw [← hlen0] at this
      exact Nat.pos_of_mul_pos_right this
    have hlen1_pos : 0 < C1.length := by
      have : 1 ≤ coverNum0 f * coverNum1 f := h1
      rw [← hlen1] at this
      exact Nat.pos_of_mul_pos_left this
    have hfhsc1 : 1 ≤ fhsc fR := by
      have hblocks := hitBlock_mem_sensBlocks (fun _ => none) f C0 C1 hv hc0 hc1
      cases hfz : f (assignZero n)
      · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C1 (List.ne_nil_of_length_pos hlen1_pos)
        have hmem := hblocks.1 hfz c hc
        have h1at : 1 ≤ fhscAt fR (assignZero n) := by
          rw [← (claim_2_15_chain fR _).2.1]
          exact one_le_fmbsSetSystem_of_nonempty (empty_notMem_sensBlocks fR _) ⟨_, hmem⟩
        exact h1at.trans (fhscAt_le_fhsc fR _)
      · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C0 (List.ne_nil_of_length_pos hlen0_pos)
        have hmem := hblocks.2 hfz c hc
        have h1at : 1 ≤ fhscAt fR (assignZero n) := by
          rw [← (claim_2_15_chain fR _).2.1]
          exact one_le_fmbsSetSystem_of_nonempty (empty_notMem_sensBlocks fR _) ⟨_, hmem⟩
        exact h1at.trans (fhscAt_le_fhsc fR _)
    let M : ℕ := coverNum0 f * coverNum1 f
    let K : ℝ := fhsc fR
    let d : ℕ := Nat.floor (K * Real.log (M : ℝ)) + 1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast h1
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hfhsc1
    have hdec : (1 - 1 / K) ^ d * ((C0.length * C1.length : ℕ) : ℝ) < 1 := by
      have heqM : C0.length * C1.length = M := by rw [hlen0, hlen1]
      rw [heqM]
      rcases eq_or_lt_of_le hfhsc1 with hK1 | hKgt1
      · have hzero : 1 - 1 / K = 0 := by dsimp only [K]; rw [← hK1]; norm_num
        have hd_pos : d ≠ 0 := by simp [d]
        rw [hzero, zero_pow hd_pos, zero_mul]
        norm_num
      · have hexp_le : 1 - 1 / K ≤ Real.exp (-(1 / K)) := by
          have := Real.add_one_le_exp (-(1 / K))
          linarith
        have h1m_nn : 0 ≤ 1 - 1 / K := by
          have : 1 / K ≤ 1 := (div_le_one hKpos).mpr hfhsc1
          linarith
        have hpow_le : (1 - 1 / K) ^ d ≤ Real.exp (-((d : ℝ) / K)) := by
          calc (1 - 1 / K) ^ d
              ≤ (Real.exp (-(1 / K))) ^ d := pow_le_pow_left₀ h1m_nn hexp_le d
            _ = Real.exp ((d : ℝ) * -(1 / K)) := (Real.exp_nat_mul (-(1 / K)) d).symm
            _ = Real.exp (-((d : ℝ) / K)) := by congr 1; ring
        have hlt_floor : K * Real.log (M : ℝ) < (d : ℝ) := by
          dsimp only [d]; rw [Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one _
        have hneg : -((d : ℝ) / K) + Real.log (M : ℝ) < 0 := by
          have h1 : Real.log (M : ℝ) < (d : ℝ) / K := (lt_div_iff₀ hKpos).mpr (by linarith)
          linarith
        calc (1 - 1 / K) ^ d * (M : ℝ)
            ≤ Real.exp (-((d : ℝ) / K)) * (M : ℝ) := mul_le_mul_of_nonneg_right hpow_le hMpos.le
          _ = Real.exp (-((d : ℝ) / K)) * Real.exp (Real.log (M : ℝ)) := by rw [Real.exp_log hMpos]
          _ = Real.exp (-((d : ℝ) / K) + Real.log (M : ℝ)) := (Real.exp_add _ _).symm
          _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
          _ = 1 := Real.exp_zero
    have hvars : (Finset.univ.filter fun j : Fin n => (none : Option Bool) = none).card ≤ n := by
      simp [Fintype.card_fin]
    obtain ⟨t, htd, hte⟩ := build_zeroDT_from_covers f K le_rfl d n (fun _ => none) C0 C1 hvars
      hv hc0 hc1 (Or.inr (Or.inr hdec))
    exact dZeroDT_le_of_hasZeroDTDepth ⟨t, htd, fun x => hte x fun _ _ h => by cases h⟩

/-- **`[CDMRS22-E1]` Anchored Bridge to `KLMY21ANDLogRankAndLiftingTheorem.klmy21_lemma_4_6_zeroDT_le_fmbs_log#L1429`:**
Both CDMRS '22 Lemma 4.7 (`FHSC⁰ · ln(N₀ N₁)`) and KLMY '21 Lemma 4.6 (`FMBS · ln |M(f)|`)
yield deterministic `0`-depth upper bounds linked identically by `FMBS(f) = FHSC⁰(f)`
(`KLMY21MonomialHittingSetLPAndMBS.claim_2_15_global`). -/
theorem cdmrs22_lem_4_7_and_klmy21_lem_4_6_bridge {n : ℕ} (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    fmbs fR = fhsc fR ∧
    (1 ≤ coverNum0 f * coverNum1 f →
      dZeroDT f ≤ Nat.floor (fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ)) + 1) ∧
    (1 ≤ (nonconstMonos fR).card →
      HasZeroDTDepth f (Nat.floor (fmbs fR * Real.log ((nonconstMonos fR).card : ℝ)) + 1) ∧
      dZeroDT f ≤ Nat.floor (fmbs fR * Real.log ((nonconstMonos fR).card : ℝ)) + 1) := by
  intro fR
  refine ⟨(claim_2_15_global fR).2.1, (lem_4_7_dZeroDT_le_fhsc_log f).2, fun hM => ?_⟩
  have hk := (klmy21_lemma_4_6_zeroDT_le_fmbs_log f).2 hM
  exact ⟨hk, dZeroDT_le_of_hasZeroDTDepth hk⟩

/-! ## Section 4: Theorem 4.5 (KLMY '21 Conjecture Resolution) & Theorem 1.4 -/

private theorem clog_two_le_two_mul_logb_and (m : ℕ) (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
  have hc_pos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have hpow_lt : (2 ^ (Nat.clog 2 m - 1) : ℕ) < m := by
    by_contra hge
    have hle : m ≤ 2 ^ (Nat.clog 2 m - 1) := by omega
    have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    omega
  have hpow_ltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hpow_lt
  have hlog_gt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_ltR
    simpa [Real.logb_pow] using this
  have hge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm2
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
  have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
  linarith

/-- **Theorem 4.5 (Resolution of the KLMY '21 Conjecture, `thm_4_5_anddt_det_le_cube_rand`):**
For every Boolean function `f : {0, 1}^n → Bool`, letting `R = R^{∧-dt}_{1/3}(f)` and
`Ln = ⌈log₂(max 2 n)⌉`:
1. `D^{∧-dt}(f) ≤ 626 · R³ · Ln⁴`;
2. `D^{∧-dt}(f) ≤ 10016 · R³ · (log₂(max 2 n))⁴`. -/
theorem thm_4_5_anddt_det_le_cube_rand {n : ℕ} (f : Assignment n → Bool) :
    let R := rANDDT f (1 / 3) (by norm_num)
    let Ln := Nat.clog 2 (max 2 n)
    dANDDT f ≤ 626 * R ^ 3 * Ln ^ 4 ∧
    (dANDDT f : ℝ) ≤ 10016 * (R : ℝ) ^ 3 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 := by
  intro R Ln
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  by_cases hR0 : R = 0
  · have hr0 : rZeroDT f (1 / 3) (by norm_num) ≤ R :=
      (claim_2_12_zeroDT_anddt_equiv f (by norm_num : (0 : ℚ) ≤ 1 / 3)).2.1
    have hrz0 : rZeroDT f (1 / 3) (by norm_num) = 0 := by omega
    have hconst := const_of_rZeroDT_eq_zero (by norm_num) (by norm_num) hrz0
    have hd0 := (zeroAndANDDT_eq_zero_of_const hconst (by norm_num : (0 : ℚ) ≤ 1 / 3)).2.1
    rw [hd0, hR0]
    refine ⟨by norm_num, ?_⟩
    simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, le_refl]
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    have hLn_pos : 1 ≤ Ln := Nat.clog_pos (by decide) (by omega : 1 < max 2 n)
    have hn1_clog : Nat.clog 2 (n + 1) ≤ 2 * Ln := by
      have h1 : n + 1 ≤ 2 * max 2 n := by omega
      have h2 : 2 * max 2 n ≤ 2 * 2 ^ Ln := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
      have h3 : 2 * 2 ^ Ln = 2 ^ (Ln + 1) := by rw [pow_succ']
      have h4 : 2 ^ (Ln + 1) ≤ 2 ^ (2 * Ln) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr (h1.trans (h2.trans (h3.trans_le h4)))
    have hd_nat : dANDDT f ≤ 626 * R ^ 3 * Ln ^ 4 := by
      by_cases hcov0 : coverNum0 f * coverNum1 f = 0
      · have hzd0 := (lem_4_7_dZeroDT_le_fhsc_log f).1 hcov0
        have ha_le := (claim_2_12_zeroDT_anddt_equiv f (by norm_num : (0 : ℚ) ≤ 1 / 3)).1.2
        rw [hzd0, Nat.zero_mul] at ha_le
        have ha0 : dANDDT f = 0 := Nat.le_zero.mp ha_le
        rw [ha0]
        exact Nat.zero_le _
      · have hcov_pos : 1 ≤ coverNum0 f * coverNum1 f := Nat.pos_of_ne_zero hcov0
        have hr0_le : rZeroDT f (1 / 3) (by norm_num) ≤ R :=
          (claim_2_12_zeroDT_anddt_equiv f (by norm_num)).2.1
        have hfhsc_le : fhsc fR ≤ 3 * (R : ℝ) := by
          have h1 := (lem_4_6_fhsc_le_rZeroDT f).2
          have h2 : (rZeroDT f (1 / 3) (by norm_num) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr0_le
          linarith
        have hS_pow : rSizeDT f (1 / 3) (by norm_num) ≤ 2 ^ (2 * R * Ln) := by
          have h4 := (eq_4_rSizeDT_le_zeroDT f (by norm_num : (0 : ℚ) ≤ 1 / 3)).1
          have hn1_pow : n + 1 ≤ 2 ^ (2 * Ln) := Nat.le_pow_clog (by decide) _ |>.trans
            (Nat.pow_le_pow_right (by decide) hn1_clog)
          have h1 : (n + 1) ^ min (rZeroDT f (1 / 3) (by norm_num)) n ≤ (2 ^ (2 * Ln)) ^ R :=
            (Nat.pow_le_pow_left hn1_pow _).trans (Nat.pow_le_pow_right
              (Nat.one_le_pow _ _ (by decide)) ((min_le_left _ n).trans hr0_le))
          rw [← pow_mul] at h1
          have hmul : 2 * Ln * R = 2 * R * Ln := by ring
          exact h4.trans (h1.trans_eq (by rw [hmul]))
        have hLs_le : Nat.clog 2 (rSizeDT f (1 / 3) (by norm_num)) ≤ 2 * R * Ln :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr hS_pow
        have hcov_le : coverNum f ≤ 2 ^ (52 * R ^ 2 * Ln ^ 3) := by
          have h31 := (thm_3_1_coverNum_and_dSizeDT f).1
          have hexp : 13 * (Nat.clog 2 (rSizeDT f (1 / 3) (by norm_num))) ^ 2 * Ln ≤
              52 * R ^ 2 * Ln ^ 3 := by
            have h1 : (Nat.clog 2 (rSizeDT f (1 / 3) (by norm_num))) ^ 2 ≤ (2 * R * Ln) ^ 2 :=
              Nat.pow_le_pow_left hLs_le 2
            nlinarith
          exact h31.trans (Nat.pow_le_pow_right (by decide) hexp)
        have hprod_pow : coverNum0 f * coverNum1 f ≤ 2 ^ (104 * R ^ 2 * Ln ^ 3) := by
          have hmul : coverNum0 f * coverNum1 f ≤ coverNum f ^ 2 := by
            dsimp only [coverNum]
            nlinarith
          have hpow : coverNum f ^ 2 ≤ (2 ^ (52 * R ^ 2 * Ln ^ 3)) ^ 2 :=
            Nat.pow_le_pow_left hcov_le 2
          rw [← pow_mul] at hpow
          have hEq : 52 * R ^ 2 * Ln ^ 3 * 2 = 104 * R ^ 2 * Ln ^ 3 := by ring
          exact hmul.trans (hpow.trans_eq (by rw [hEq]))
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hlog_prod : Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ) ≤
            104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3 := by
          have h1 : Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ) ≤
              Real.log (((2 ^ (104 * R ^ 2 * Ln ^ 3) : ℕ) : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hcov_pos) (by exact_mod_cast hprod_pow)
          have h2 : Real.log (((2 ^ (104 * R ^ 2 * Ln ^ 3) : ℕ) : ℝ)) =
              ((104 * R ^ 2 * Ln ^ 3 : ℕ) : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Real.log_pow]
            push_cast
            ring
          have hcast : ((104 * R ^ 2 * Ln ^ 3 : ℕ) : ℝ) = 104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3 := by
            push_cast; ring
          have hnn : 0 ≤ 104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3 := by positivity
          calc Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ)
              ≤ (104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3) * Real.log 2 := h1.trans_eq (h2.trans (by rw [hcast]))
            _ ≤ (104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3) * 1 := mul_le_mul_of_nonneg_left hlog2_le hnn
            _ = 104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3 := mul_one _
        have hlog_nn : 0 ≤ Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hcov_pos)
        have hprod_real : fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ) ≤
            ((312 * R ^ 3 * Ln ^ 3 : ℕ) : ℝ) := by
          have h1 : fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ) ≤
              (3 * (R : ℝ)) * (104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3) :=
            mul_le_mul hfhsc_le hlog_prod hlog_nn (by positivity)
          have h2 : (3 * (R : ℝ)) * (104 * (R : ℝ) ^ 2 * (Ln : ℝ) ^ 3) =
              ((312 * R ^ 3 * Ln ^ 3 : ℕ) : ℝ) := by push_cast; ring
          exact h1.trans_eq h2
        have hzd_le : dZeroDT f ≤ 313 * R ^ 3 * Ln ^ 3 := by
          have h47 := (lem_4_7_dZeroDT_le_fhsc_log f).2 hcov_pos
          change dZeroDT f ≤
            Nat.floor (fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ)) + 1 at h47
          have hfl : Nat.floor (fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ)) ≤
              312 * R ^ 3 * Ln ^ 3 := Nat.floor_le_of_le hprod_real
          have h1RL : 1 ≤ R ^ 3 * Ln ^ 3 := Nat.mul_pos (Nat.one_le_pow _ _ hR1) (Nat.one_le_pow _ _ hLn_pos)
          have hadd : 312 * R ^ 3 * Ln ^ 3 + 1 ≤ 312 * R ^ 3 * Ln ^ 3 + R ^ 3 * Ln ^ 3 :=
            Nat.add_le_add_left h1RL _
          have heq : 312 * R ^ 3 * Ln ^ 3 + R ^ 3 * Ln ^ 3 = 313 * R ^ 3 * Ln ^ 3 := by ring
          exact h47.trans ((Nat.add_le_add_right hfl 1).trans (hadd.trans_eq heq))
        have ha_le : dANDDT f ≤ dZeroDT f * Nat.clog 2 (n + 1) :=
          (claim_2_12_zeroDT_anddt_equiv f (by norm_num : (0 : ℚ) ≤ 1 / 3)).1.2
        have hmul_fin : (313 * R ^ 3 * Ln ^ 3) * (2 * Ln) = 626 * R ^ 3 * Ln ^ 4 := by ring
        exact ha_le.trans ((Nat.mul_le_mul hzd_le hn1_clog).trans_eq hmul_fin)
    refine ⟨hd_nat, ?_⟩
    have hLn_le : (Ln : ℝ) ≤ 2 * Real.logb 2 ((max 2 n : ℕ) : ℝ) :=
      clog_two_le_two_mul_logb_and (max 2 n) (le_max_left 2 n)
    have hLn_nn : 0 ≤ (Ln : ℝ) := Nat.cast_nonneg Ln
    have hpow4 : (Ln : ℝ) ^ 4 ≤ (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hLn_nn hLn_le 4
    have hd_real : (dANDDT f : ℝ) ≤ 626 * (R : ℝ) ^ 3 * (Ln : ℝ) ^ 4 := by exact_mod_cast hd_nat
    have hmul : 626 * (R : ℝ) ^ 3 * (Ln : ℝ) ^ 4 ≤
        626 * (R : ℝ) ^ 3 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow4 (by positivity)
    have hEq : 626 * (R : ℝ) ^ 3 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 =
        10016 * (R : ℝ) ^ 3 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 := by ring
    exact hd_real.trans (hmul.trans_eq hEq)

/-- **Theorem 1.4 (Combinatorial Characterization of `R^{∧-dt}(f)` and `D^{∧-dt}(f)`):**
For every Boolean function `f : {0, 1}^n → Bool`, letting `R = R^{∧-dt}_{1/3}(f)`:
1. `FHSC⁰(f) ≤ 3 · R` and `log₂ N(f) ≤ 416 · R² · (log₂(max 2 n))³`
   (lower-bounding `R` by `max { Ω(FHSC⁰(f)), Ω̃((log N(f))^{1/2}) }`);
2. `R ≤ D^{∧-dt}(f)`;
3. `D^{∧-dt}(f) = 0` if `N₀(f) · N₁(f) = 0`, and otherwise
   `D^{∧-dt}(f) ≤ (⌊FHSC⁰(f) · ln(N₀(f) · N₁(f))⌋ + 1) · ⌈log₂(n + 1)⌉`
   (`= O(FHSC⁰(f) · (log N₀(f) + log N₁(f)) · log n)`);
4. `MBS(f) ≤ FMBS(f) = FHSC⁰(f) ≤ HSC(f)` (`KLMY21MonomialHittingSetLPAndMBS.claim_2_15_global`). -/
theorem thm_1_4_anddt_char {n : ℕ} (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    let R := rANDDT f (1 / 3) (by norm_num)
    (fhsc fR ≤ 3 * (R : ℝ) ∧
      Real.logb 2 (coverNum f : ℝ) ≤
        416 * (R : ℝ) ^ 2 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3) ∧
    R ≤ dANDDT f ∧
    (coverNum0 f * coverNum1 f = 0 → dANDDT f = 0) ∧
    (1 ≤ coverNum0 f * coverNum1 f →
      dANDDT f ≤ (Nat.floor (fhsc fR * Real.log ((coverNum0 f * coverNum1 f : ℕ) : ℝ)) + 1) *
        Nat.clog 2 (n + 1)) ∧
    ((mbs fR : ℝ) ≤ fmbs fR ∧ fmbs fR = fhsc fR ∧ fhsc fR ≤ (hsc fR : ℝ)) := by
  intro fR R
  have hr0_le : rZeroDT f (1 / 3) (by norm_num) ≤ R :=
    (claim_2_12_zeroDT_anddt_equiv f (by norm_num)).2.1
  have hfhsc : fhsc fR ≤ 3 * (R : ℝ) := by
    have h1 := (lem_4_6_fhsc_le_rZeroDT f).2
    have h2 : (rZeroDT f (1 / 3) (by norm_num) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr0_le
    linarith
  have hlogN : Real.logb 2 (coverNum f : ℝ) ≤
      416 * (R : ℝ) ^ 2 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by
    have h31 := (thm_3_1_coverNum_and_dSizeDT f).2.2.1
    have h4 := (eq_4_rSizeDT_le_zeroDT f (by norm_num : (0 : ℚ) ≤ 1 / 3)).2
    have hS_le : Real.logb 2 (rSizeDT f (1 / 3) (by norm_num) : ℝ) ≤
        2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ) := by
      have hLn_nn : 0 ≤ Real.logb 2 ((max 2 n : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ max 2 n))
      have h2 : (rZeroDT f (1 / 3) (by norm_num) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr0_le
      nlinarith
    have hS_nn : 0 ≤ Real.logb 2 (rSizeDT f (1 / 3) (by norm_num) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_rSizeDT f _ _)
    have hLn_nn : 0 ≤ Real.logb 2 ((max 2 n : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ max 2 n))
    have hsq : (Real.logb 2 (rSizeDT f (1 / 3) (by norm_num) : ℝ)) ^ 2 ≤
        (2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hS_nn hS_le 2
    have hmul : 104 * (Real.logb 2 (rSizeDT f (1 / 3) (by norm_num) : ℝ)) ^ 2 *
        Real.logb 2 ((max 2 n : ℕ) : ℝ) ≤
        104 * (2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 2 *
          Real.logb 2 ((max 2 n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hLn_nn
    have hEq : 104 * (2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 2 *
        Real.logb 2 ((max 2 n : ℕ) : ℝ) =
        416 * (R : ℝ) ^ 2 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by ring
    exact h31.trans (hmul.trans_eq hEq)
  refine ⟨⟨hfhsc, hlogN⟩, (rand_le_det_zeroAndANDDT f (by norm_num)).2, ?_, ?_,
    claim_2_15_global fR⟩
  · intro h0
    have hzd0 := (lem_4_7_dZeroDT_le_fhsc_log f).1 h0
    have ha := (claim_2_12_zeroDT_anddt_equiv f (by norm_num : (0 : ℚ) ≤ 1 / 3)).1.2
    rw [hzd0, Nat.zero_mul] at ha
    exact Nat.le_zero.mp ha
  · intro h1
    exact (claim_2_12_zeroDT_anddt_equiv f (by norm_num : (0 : ℚ) ≤ 1 / 3)).1.2.trans
      (Nat.mul_le_mul_right _ ((lem_4_7_dZeroDT_le_fhsc_log f).2 h1))

end PNP.CDMRS22ANDDecisionTreeSimulationTheorem
