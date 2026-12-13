/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GM07SuccinctCellProbeCore
import PNP.IK10MomentMethodChernoffCore

/-!
# Yin '16 Average-Case Cell-Sampling Richness Core (`§§2–3`, Inline `Claim 3.4`)

This module formalizes Sections 2–3 of Yitong Yin, *"Simple average-case lower bounds for
approximate near-neighbor from isoperimetric inequalities"*, ICALP 2016 (LIPIcs Vol. 55,
Art. 84, `https://doi.org/10.4230/LIPIcs.ICALP.2016.84`; `https://arxiv.org/abs/1602.05391`):

1. **Adaptive Deterministic & Las Vegas Cell-Probe Schemes (`Section 1`):**
   - `DetCellProbeScheme`: wraps `PNP.GM07SuccinctCellProbeCore.CellProbeTree` over `s` cells of
     `w`-bit words `Fin (2 ^ w)`, with `eval`, `probedCells`, `probeCount`, and `pathLen`.
   - `LasVegasCellProbeScheme`: finite coin distribution over deterministic schemes solving a
     promise problem on every supported coin, with coin-fixing reduction `las_vegas_fix_coins`.
2. **Good-Database Averaging (`Section 2`, `Claim 3.3`):**
   - `claim33_good_databases`: extracts `Ygood ⊆ Y` of `ν`-mass `≥ α / 4` where every `y ∈ Ygood`
     has `μ(X_y^+) ≥ α / 2` and conditional expected probe count `≤ 8 t / α^2` (including `t = 0`).
3. **Inline Zero-Black-Box `Claim 3.4` (`Section 3`):**
   - Pure-`Nat` binomial subset ratio `choose_sub_ratio_ge` (`Pr_Γ[E ⊆ Γ] ≥ (Δ / (2s))^k` for
     `2 k ≤ Δ ≤ s`), elementary `1 + u ≤ exp u` discrete Jensen inequality
     `rpow_convex_jensen_finite`, Markov heavy-edge truncation `claim34_cell_sampling_subset`, and
     `claim34_good_db_resolved`, eliminating external `[21]` with zero measure theory.
4. **Certificates & Average-Case Richness Lemma (`Section 4`, `Props 3.2 & 3.5`, `Lemma 3.1`):**
   - `bestCellSample`, `cellSampleCert`, `proposition_3_2_same_cert_same_queries`,
     `proposition_3_5_popular_cert`, elementary `C(s, Δ) ≤ (e s / Δ)^Δ` bound
     `choose_le_exp_div_pow`, and `yin16_lemma_3_1_richness` / `yin16_lemma_3_1_las_vegas`.
-/

set_option autoImplicit false

namespace PNP.Yin16RichnessAndClaim34Core

open scoped BigOperators
open PNP.GM07SuccinctCellProbeCore (CellProbeTree)
open PNP.IK10MomentMethodChernoffCore
  (ProbDist probEvent expect probEvent_nonneg probEvent_le_one probEvent_mono
   expect_const expect_const_mul expect_le_expect)

/-- Probability mass `μ(A) = ∑ x ∈ A, μ.p x` of a `Finset` under `μ : ProbDist X`. -/
noncomputable def probSet {X : Type} [Fintype X] (μ : ProbDist X) (A : Finset X) : ℝ :=
  ∑ x ∈ A, μ.p x

/-- `probSet μ A` equals `probEvent μ (· ∈ A)` for any `[DecidableEq X]`. -/
theorem probSet_eq_probEvent {X : Type} [Fintype X] [DecidableEq X]
    (μ : ProbDist X) (A : Finset X) :
    probSet μ A = probEvent μ (fun x => x ∈ A) := by
  unfold probSet probEvent
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- `probSet μ A` is nonnegative. -/
theorem probSet_nonneg {X : Type} [Fintype X] (μ : ProbDist X) (A : Finset X) :
    0 ≤ probSet μ A :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

/-- `probSet μ A` is at most `1`. -/
theorem probSet_le_one {X : Type} [Fintype X] (μ : ProbDist X) (A : Finset X) :
    probSet μ A ≤ 1 := by
  unfold probSet
  rw [← μ.sum_one]
  exact Finset.sum_le_univ_sum_of_nonneg μ.nonneg

/-- `probSet` is monotone under set inclusion. -/
theorem probSet_mono {X : Type} [Fintype X] (μ : ProbDist X) {A B : Finset X} (h : A ⊆ B) :
    probSet μ A ≤ probSet μ B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => μ.nonneg x

/-- Complement identity `probSet μ (Finset.univ \ A) = 1 - probSet μ A`. -/
theorem probSet_sdiff_univ {X : Type} [Fintype X] [DecidableEq X]
    (μ : ProbDist X) (A : Finset X) :
    probSet μ (Finset.univ \ A) = 1 - probSet μ A := by
  have h := Finset.sum_sdiff (Finset.subset_univ A) (f := μ.p)
  rw [μ.sum_one] at h
  unfold probSet
  linarith

/-! ## Section 1: Adaptive Deterministic & Las Vegas Cell-Probe Schemes -/

section CellProbeModel

/-- Number of sequential cell probes executed by a `CellProbeTree` on memory state `mem`. -/
def treePathLen {s : Nat} {W A : Type} : CellProbeTree s W A → (Fin s → W) → Nat
  | .leaf _, _ => 0
  | .branch c next, mem => 1 + treePathLen (next (mem c)) mem

/-- Distinct cells probed never exceed the sequential probe count `treePathLen`. -/
theorem probedCells_card_le_treePathLen {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (mem : Fin s → W) :
    (T.probedCells mem).card ≤ treePathLen T mem := by
  induction T with
  | leaf _ => simp [CellProbeTree.probedCells, treePathLen]
  | branch c next ih =>
      simp only [CellProbeTree.probedCells, treePathLen]
      calc (insert c ((next (mem c)).probedCells mem)).card
          ≤ ((next (mem c)).probedCells mem).card + 1 := Finset.card_insert_le _ _
        _ ≤ treePathLen (next (mem c)) mem + 1 := Nat.add_le_add_right (ih (mem c)) 1
        _ = 1 + treePathLen (next (mem c)) mem := Nat.add_comm _ _

/-- Deterministic static adaptive cell-probe scheme using `s` cells of `w`-bit words. -/
structure DetCellProbeScheme (X Y Z : Type) (s w : Nat) where
  -- Preprocessing table mapping each database `y` to `s` memory cells of `w` bits.
  table : Y → (Fin s → Fin (2 ^ w))
  -- Adaptive query decision tree for each query `x`.
  query : X → CellProbeTree s (Fin (2 ^ w)) Z

/-- Output value of deterministic scheme `S` on query `x` and database `y`. -/
def DetCellProbeScheme.eval {X Y Z : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (x : X) (y : Y) : Z :=
  (S.query x).eval (S.table y)

/-- Set of cell indices probed by `S` on query `x` and database `y`. -/
def DetCellProbeScheme.probedCells {X Y Z : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (x : X) (y : Y) : Finset (Fin s) :=
  (S.query x).probedCells (S.table y)

/-- Number of distinct cells probed by `S` on query `x` and database `y`. -/
def DetCellProbeScheme.probeCount {X Y Z : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (x : X) (y : Y) : Nat :=
  (S.probedCells x y).card

/-- Sequential number of cell probes executed by `S` on query `x` and database `y`. -/
def DetCellProbeScheme.pathLen {X Y Z : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (x : X) (y : Y) : Nat :=
  treePathLen (S.query x) (S.table y)

/-- Distinct probed cells never exceed sequential probes on any input `(x, y)`. -/
theorem DetCellProbeScheme.probeCount_le_pathLen {X Y Z : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (x : X) (y : Y) :
    S.probeCount x y ≤ S.pathLen x y :=
  probedCells_card_le_treePathLen (S.query x) (S.table y)

/-- Independent product distribution `μ × ν` over `X × Y`. -/
noncomputable def pairProbDist {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist X) (ν : ProbDist Y) : ProbDist (X × Y) where
  p xy := μ.p xy.1 * ν.p xy.2
  nonneg xy := mul_nonneg (μ.nonneg xy.1) (ν.nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc ∑ x : X, ∑ y : Y, μ.p x * ν.p y
        = ∑ x : X, μ.p x * ∑ y : Y, ν.p y :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : X, μ.p x := Finset.sum_congr rfl fun x _ => by rw [ν.sum_one, mul_one]
      _ = 1 := μ.sum_one

/-- Product-distribution expectation formula over `X × Y`. -/
theorem expect_pairProbDist {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist X) (ν : ProbDist Y) (g : X → Y → ℝ) :
    expect (pairProbDist μ ν) (fun xy => g xy.1 xy.2) =
      ∑ y : Y, ν.p y * ∑ x : X, μ.p x * g x y := by
  unfold expect pairProbDist
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Event probability under `pairProbDist μ ν` equals the `ν`-expectation of conditional `μ`-masses. -/
theorem probEvent_pairProbDist {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist X) (ν : ProbDist Y) (E : X → Y → Prop) [∀ x y, Decidable (E x y)] :
    probEvent (pairProbDist μ ν) (fun xy => E xy.1 xy.2) =
      ∑ y : Y, ν.p y * probEvent μ (fun x => E x y) := by
  let g : X → Y → ℝ := fun x y => if E x y then (1 : ℝ) else 0
  have h1 : probEvent (pairProbDist μ ν) (fun xy => E xy.1 xy.2) =
      expect (pairProbDist μ ν) (fun xy => g xy.1 xy.2) := by
    unfold probEvent expect
    refine Finset.sum_congr rfl fun xy _ => ?_
    dsimp only [g]
    split_ifs <;> simp
  have h2 : ∀ y : Y, probEvent μ (fun x => E x y) = ∑ x : X, μ.p x * g x y := by
    intro y
    unfold probEvent
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g]
    split_ifs <;> simp
  rw [h1, expect_pairProbDist μ ν g]
  refine Finset.sum_congr rfl fun y _ => by rw [h2 y]

/-- Expected number of distinct cells probed by `S` under `μ × ν`. -/
noncomputable def DetCellProbeScheme.expProbes {X Y Z : Type} [Fintype X] [Fintype Y] {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (μ : ProbDist X) (ν : ProbDist Y) : ℝ :=
  expect (pairProbDist μ ν) (fun xy => (S.probeCount xy.1 xy.2 : ℝ))

/-- Expected sequential cell probes executed by `S` under `μ × ν`. -/
noncomputable def DetCellProbeScheme.expPathLen {X Y Z : Type} [Fintype X] [Fintype Y] {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (μ : ProbDist X) (ν : ProbDist Y) : ℝ :=
  expect (pairProbDist μ ν) (fun xy => (S.pathLen xy.1 xy.2 : ℝ))

/-- Expected distinct probed cells are bounded by expected sequential probes. -/
theorem DetCellProbeScheme.expProbes_le_expPathLen {X Y Z : Type} [Fintype X] [Fintype Y]
    {s w : Nat} (S : DetCellProbeScheme X Y Z s w) (μ : ProbDist X) (ν : ProbDist Y) :
    S.expProbes μ ν ≤ S.expPathLen μ ν :=
  expect_le_expect (pairProbDist μ ν) fun xy =>
    Nat.cast_le.mpr (S.probeCount_le_pathLen xy.1 xy.2)

/-- Expected probe count is always nonnegative. -/
theorem DetCellProbeScheme.expProbes_nonneg {X Y Z : Type} [Fintype X] [Fintype Y] {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (μ : ProbDist X) (ν : ProbDist Y) :
    0 ≤ S.expProbes μ ν := by
  unfold expProbes expect
  exact Finset.sum_nonneg fun xy _ =>
    mul_nonneg ((pairProbDist μ ν).nonneg xy) (Nat.cast_nonneg _)

/-- Promise correctness for a Boolean deterministic cell-probe scheme: `false` on `Rel0` and `true`
on `Rel1`. -/
def DetCellProbeScheme.SolvesPromise {X Y : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (Rel0 Rel1 : X → Y → Prop) : Prop :=
  (∀ x y, Rel0 x y → S.eval x y = false) ∧ (∀ x y, Rel1 x y → S.eval x y = true)

/-- Total function correctness for a deterministic cell-probe scheme. -/
def DetCellProbeScheme.ComputesFn {X Y Z : Type} {s w : Nat}
    (S : DetCellProbeScheme X Y Z s w) (f : X → Y → Z) : Prop :=
  ∀ x y, S.eval x y = f x y

/-- Las Vegas randomized cell-probe scheme with finite coin distribution `coins`. -/
structure LasVegasCellProbeScheme (X Y Z Rand : Type) [Fintype Rand] (s w : Nat) where
  -- Finite probability distribution over internal random coins.
  coins : ProbDist Rand
  -- Deterministic scheme selected for each random coin outcome.
  scheme : Rand → DetCellProbeScheme X Y Z s w

/-- Expected distinct probed cells under `μ × ν` and internal random coins. -/
noncomputable def LasVegasCellProbeScheme.expProbes {X Y Z Rand : Type}
    [Fintype X] [Fintype Y] [Fintype Rand] {s w : Nat}
    (L : LasVegasCellProbeScheme X Y Z Rand s w) (μ : ProbDist X) (ν : ProbDist Y) : ℝ :=
  expect L.coins (fun r => (L.scheme r).expProbes μ ν)

/-- Expected sequential probes under `μ × ν` and internal random coins. -/
noncomputable def LasVegasCellProbeScheme.expPathLen {X Y Z Rand : Type}
    [Fintype X] [Fintype Y] [Fintype Rand] {s w : Nat}
    (L : LasVegasCellProbeScheme X Y Z Rand s w) (μ : ProbDist X) (ν : ProbDist Y) : ℝ :=
  expect L.coins (fun r => (L.scheme r).expPathLen μ ν)

/-- Expected distinct probed cells of a Las Vegas scheme are bounded by expected sequential probes. -/
theorem LasVegasCellProbeScheme.expProbes_le_expPathLen {X Y Z Rand : Type}
    [Fintype X] [Fintype Y] [Fintype Rand] {s w : Nat}
    (L : LasVegasCellProbeScheme X Y Z Rand s w) (μ : ProbDist X) (ν : ProbDist Y) :
    L.expProbes μ ν ≤ L.expPathLen μ ν :=
  expect_le_expect L.coins fun r => (L.scheme r).expProbes_le_expPathLen μ ν

/-- Las Vegas zero-error promise correctness: every positively weighted coin outcome is correct. -/
def LasVegasCellProbeScheme.SolvesPromise {X Y Rand : Type} [Fintype Rand] {s w : Nat}
    (L : LasVegasCellProbeScheme X Y Bool Rand s w) (Rel0 Rel1 : X → Y → Prop) : Prop :=
  ∀ r : Rand, 0 < L.coins.p r → (L.scheme r).SolvesPromise Rel0 Rel1

/-- **Coin-Fixing Principle (`Yin16 §3.1`):** any Las Vegas scheme solving `(Rel0, Rel1)` with
expected probe count `≤ t` yields a deterministic scheme solving `(Rel0, Rel1)` with expected probe
count `≤ t`. -/
theorem las_vegas_fix_coins {X Y Rand : Type} [Fintype X] [Fintype Y] [Fintype Rand]
    {s w : Nat} (L : LasVegasCellProbeScheme X Y Bool Rand s w)
    (μ : ProbDist X) (ν : ProbDist Y)
    {Rel0 Rel1 : X → Y → Prop} (hsol : L.SolvesPromise Rel0 Rel1)
    {t : ℝ} (ht : L.expProbes μ ν ≤ t) :
    ∃ r : Rand, (L.scheme r).SolvesPromise Rel0 Rel1 ∧ (L.scheme r).expProbes μ ν ≤ t := by
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ r : Rand, 0 < L.coins.p r → t < (L.scheme r).expProbes μ ν := fun r hr =>
    hnone r (hsol r hr)
  have hpos_exists : ∃ r : Rand, 0 < L.coins.p r := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ r : Rand, L.coins.p r = 0 :=
      Finset.sum_eq_zero fun r _ => le_antisymm (h0 r) (L.coins.nonneg r)
    linarith [L.coins.sum_one]
  obtain ⟨r₀, hr₀⟩ := hpos_exists
  have hlt_sum : t < L.expProbes μ ν := by
    calc t = ∑ r : Rand, L.coins.p r * t := by rw [← Finset.sum_mul, L.coins.sum_one, one_mul]
      _ < ∑ r : Rand, L.coins.p r * (L.scheme r).expProbes μ ν := by
          refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
          · rcases (L.coins.nonneg r).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hstrict r hpos).le hpos.le
          · exact mul_lt_mul_of_pos_left (hstrict r₀ hr₀) hr₀
  linarith

end CellProbeModel

/-! ## Section 2: Averaging Chain (`Claim 3.3`) -/

section Claim33

/-- Set of queries `x` on which scheme `S` outputs `true` for database `y`. -/
def posQueries {X Y : Type} [Fintype X] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (y : Y) : Finset X :=
  Finset.univ.filter fun x => S.eval x y = true

/-- **`Claim 3.3` (`Yin16 §3.1`):** if `S.eval` has `α`-density (`0 < α`) and expected probe count
`≤ t` under `μ × ν`, then there exists a good database set `Ygood` with `ν(Ygood) ≥ α / 4` such
that every `y ∈ Ygood` has `μ(X_y^+) ≥ α / 2` and conditional expected probe count `≤ 8 t / α^2`
over `X_y^+`. -/
theorem claim33_good_databases {X Y : Type} [Fintype X] [Fintype Y] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    {α t : ℝ} (hα : 0 < α)
    (hdense : α ≤ probEvent (pairProbDist μ ν) (fun xy => S.eval xy.1 xy.2 = true))
    (ht : S.expProbes μ ν ≤ t) :
    ∃ Ygood : Finset Y,
      α / 4 ≤ probSet ν Ygood ∧
      ∀ y ∈ Ygood,
        α / 2 ≤ probSet μ (posQueries S y) ∧
        (∑ x ∈ posQueries S y, μ.p x * (S.probeCount x y : ℝ)) ≤
          (8 * t / α ^ 2) * probSet μ (posQueries S y) := by
  classical
  let posM : Y → ℝ := fun y => probSet μ (posQueries S y)
  have hposM_eq : ∀ y : Y, posM y = probEvent μ (fun x => S.eval x y = true) := by
    intro y
    dsimp only [posM, probSet, posQueries]
    unfold probEvent
    rw [← Finset.sum_filter]
  have hposM_nn : ∀ y : Y, 0 ≤ posM y := fun y => probSet_nonneg μ _
  have hposM_le1 : ∀ y : Y, posM y ≤ 1 := fun y => probSet_le_one μ _
  let Ydense : Finset Y := Finset.univ.filter fun y => α / 2 ≤ posM y
  have hdense_sum : α ≤ ∑ y : Y, ν.p y * posM y := by
    rw [probEvent_pairProbDist μ ν (fun x y => S.eval x y = true)] at hdense
    simp_rw [← hposM_eq] at hdense
    exact hdense
  have hsplit_dense :
      (∑ y : Y, ν.p y * posM y) =
        (∑ y ∈ Ydense, ν.p y * posM y) + (∑ y ∈ Finset.univ \ Ydense, ν.p y * posM y) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Ydense)]
    ring
  have hpart1 : (∑ y ∈ Ydense, ν.p y * posM y) ≤ probSet ν Ydense := by
    calc (∑ y ∈ Ydense, ν.p y * posM y)
        ≤ ∑ y ∈ Ydense, ν.p y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hposM_le1 y) (ν.nonneg y)
      _ = probSet ν Ydense := by simp [probSet]
  have hpart2 : (∑ y ∈ Finset.univ \ Ydense, ν.p y * posM y) ≤
      (1 - probSet ν Ydense) * (α / 2) := by
    have hcomp : ∑ y ∈ Finset.univ \ Ydense, ν.p y = 1 - probSet ν Ydense := probSet_sdiff_univ ν Ydense
    calc ∑ y ∈ Finset.univ \ Ydense, ν.p y * posM y
        ≤ ∑ y ∈ Finset.univ \ Ydense, ν.p y * (α / 2) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hnot : ¬ (α / 2 ≤ posM y) := by
            have := (Finset.mem_sdiff.mp hy).2
            simpa [Ydense] using this
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hnot) (ν.nonneg y)
      _ = (∑ y ∈ Finset.univ \ Ydense, ν.p y) * (α / 2) := (Finset.sum_mul _ _ _).symm
      _ = (1 - probSet ν Ydense) * (α / 2) := by rw [hcomp]
  have hYdense_lb : α / 2 ≤ probSet ν Ydense := by
    have hnu_nn : 0 ≤ probSet ν Ydense := probSet_nonneg ν _
    have hbd : α ≤ probSet ν Ydense + (1 - probSet ν Ydense) * (α / 2) :=
      le_trans hdense_sum (by rw [hsplit_dense]; exact add_le_add hpart1 hpart2)
    have hprod_le : probSet ν Ydense * (α / 2) ≥ 0 := mul_nonneg hnu_nn (by positivity)
    linarith
  let avgT : Y → ℝ := fun y => ∑ x : X, μ.p x * (S.probeCount x y : ℝ)
  have havgT_nn : ∀ y : Y, 0 ≤ avgT y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (Nat.cast_nonneg _)
  have havgT_tot : ∑ y : Y, ν.p y * avgT y ≤ t := by
    have heq : ∑ y : Y, ν.p y * avgT y = S.expProbes μ ν :=
      (expect_pairProbDist μ ν (fun x y => (S.probeCount x y : ℝ))).symm
    linarith
  let Ygood : Finset Y := Ydense.filter fun y => avgT y ≤ 4 * t / α
  have hbad_le : probSet ν (Ydense \ Ygood) ≤ α / 4 := by
    rcases (S.expProbes_nonneg μ ν).trans ht |>.eq_or_lt with ht0 | ht_pos
    · have hsum_zero : ∑ y ∈ Ydense \ Ygood, ν.p y * avgT y = 0 := by
        have h1 : 0 ≤ ∑ y ∈ Ydense \ Ygood, ν.p y * avgT y :=
          Finset.sum_nonneg fun y _ => mul_nonneg (ν.nonneg y) (havgT_nn y)
        have h2 : ∑ y ∈ Ydense \ Ygood, ν.p y * avgT y ≤ ∑ y : Y, ν.p y * avgT y :=
          Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (ν.nonneg y) (havgT_nn y)
        linarith
      have hnu0 : ∀ y ∈ Ydense \ Ygood, ν.p y = 0 := by
        intro y hy
        have hy_gt : 0 < avgT y := by
          have := Finset.mem_sdiff.mp hy
          have hnot : ¬ (avgT y ≤ 4 * t / α) := fun hle =>
            this.2 (Finset.mem_filter.mpr ⟨this.1, hle⟩)
          have h4t : 4 * t / α = 0 := by rw [← ht0]; ring
          linarith
        have hterm0 : ν.p y * avgT y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (ν.nonneg z) (havgT_nn z)).mp
            hsum_zero y hy
        exact (mul_eq_zero.mp hterm0).resolve_right hy_gt.ne'
      unfold probSet
      rw [Finset.sum_eq_zero hnu0]
      positivity
    · have h4ta_pos : 0 < 4 * t / α := by positivity
      have hmul_le : probSet ν (Ydense \ Ygood) * (4 * t / α) ≤ t := by
        unfold probSet
        rw [Finset.sum_mul]
        calc ∑ y ∈ Ydense \ Ygood, ν.p y * (4 * t / α)
            ≤ ∑ y ∈ Ydense \ Ygood, ν.p y * avgT y := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hmem := Finset.mem_sdiff.mp hy
              have hgt : 4 * t / α < avgT y := by
                by_contra hle
                exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, not_lt.mp hle⟩)
              exact mul_le_mul_of_nonneg_left hgt.le (ν.nonneg y)
          _ ≤ ∑ y : Y, ν.p y * avgT y :=
              Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (ν.nonneg y) (havgT_nn y)
          _ ≤ t := havgT_tot
      have hdiv : probSet ν (Ydense \ Ygood) ≤ t / (4 * t / α) :=
        (le_div_iff₀ h4ta_pos).mpr hmul_le
      have hsimp : t / (4 * t / α) = α / 4 := by field_simp [ht_pos.ne', hα.ne']
      linarith
  have hYgood_lb : α / 4 ≤ probSet ν Ygood := by
    have hsplit : probSet ν Ygood + probSet ν (Ydense \ Ygood) = probSet ν Ydense := by
      unfold probSet
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    linarith
  refine ⟨Ygood, hYgood_lb, fun y hy => ?_⟩
  have hy_mem := Finset.mem_filter.mp hy
  have hy_dense : α / 2 ≤ posM y := (Finset.mem_filter.mp hy_mem.1).2
  have hy_avg : avgT y ≤ 4 * t / α := hy_mem.2
  refine ⟨hy_dense, ?_⟩
  have hsub_sum : (∑ x ∈ posQueries S y, μ.p x * (S.probeCount x y : ℝ)) ≤ avgT y := by
    dsimp only [avgT]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (μ.nonneg x) (Nat.cast_nonneg _)
  have h4t_eq : 4 * t / α = (8 * t / α ^ 2) * (α / 2) := by field_simp [hα.ne']; ring
  have ht_nn : 0 ≤ t := (S.expProbes_nonneg μ ν).trans ht
  have hscale : (8 * t / α ^ 2) * (α / 2) ≤ (8 * t / α ^ 2) * posM y :=
    mul_le_mul_of_nonneg_left hy_dense (by positivity)
  calc (∑ x ∈ posQueries S y, μ.p x * (S.probeCount x y : ℝ))
      ≤ avgT y := hsub_sum
    _ ≤ 4 * t / α := hy_avg
    _ = (8 * t / α ^ 2) * (α / 2) := h4t_eq
    _ ≤ (8 * t / α ^ 2) * posM y := hscale

end Claim33

/-! ## Section 3: Inline Zero-Black-Box `Claim 3.4` (Hypergraph Cell Sampling & Discrete Jensen) -/

section Claim34

private theorem choose_sub_mul_descFactorial (s Δ k : Nat) (hkΔ : k ≤ Δ) (hΔs : Δ ≤ s) :
    Nat.choose (s - k) (Δ - k) * s.descFactorial k = Nat.choose s Δ * Δ.descFactorial k := by
  have hks : k ≤ s := le_trans hkΔ hΔs
  have hsub_eq : (s - k) - (Δ - k) = s - Δ := by omega
  have hmul1 : (s - k).factorial =
      Nat.choose (s - k) (Δ - k) * (Δ - k).factorial * (s - Δ).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : Δ - k ≤ s - k)
    rw [hsub_eq] at h1
    exact h1.symm
  have hmul2 : s.factorial = Nat.choose s Δ * Δ.factorial * (s - Δ).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hΔs).symm
  have hΔfac : Δ.descFactorial k * (Δ - k).factorial = Δ.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
    exact Nat.choose_mul_factorial_mul_factorial hkΔ
  have hsfac : s.descFactorial k * (s - k).factorial = s.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
    exact Nat.choose_mul_factorial_mul_factorial hks
  have hpos : 0 < (Δ - k).factorial * (s - Δ).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hprod_eq :
      (Nat.choose (s - k) (Δ - k) * s.descFactorial k) * ((Δ - k).factorial * (s - Δ).factorial) =
      (Nat.choose s Δ * Δ.descFactorial k) * ((Δ - k).factorial * (s - Δ).factorial) := by
    calc
      (Nat.choose (s - k) (Δ - k) * s.descFactorial k) * ((Δ - k).factorial * (s - Δ).factorial)
          = s.descFactorial k *
              (Nat.choose (s - k) (Δ - k) * (Δ - k).factorial * (s - Δ).factorial) := by ring
      _ = s.descFactorial k * (s - k).factorial := by rw [← hmul1]
      _ = s.factorial := hsfac
      _ = Nat.choose s Δ * Δ.factorial * (s - Δ).factorial := hmul2
      _ = Nat.choose s Δ * (Δ.descFactorial k * (Δ - k).factorial) * (s - Δ).factorial := by
          rw [← hΔfac]
      _ = (Nat.choose s Δ * Δ.descFactorial k) * ((Δ - k).factorial * (s - Δ).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hprod_eq

private theorem pow_le_two_pow_mul_descFactorial {Δ k : Nat} (hk : 2 * k ≤ Δ) :
    Δ ^ k ≤ 2 ^ k * Δ.descFactorial k := by
  induction k with
  | zero => simp
  | succ j ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.descFactorial_succ]
      have hih := ih (by omega)
      have hstep : Δ ≤ 2 * (Δ - j) := by omega
      calc Δ ^ j * Δ
          ≤ (2 ^ j * Δ.descFactorial j) * (2 * (Δ - j)) := Nat.mul_le_mul hih hstep
        _ = (2 ^ j * 2) * ((Δ - j) * Δ.descFactorial j) := by ring

private theorem descFactorial_le_pow (s k : Nat) : s.descFactorial k ≤ s ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
      rw [Nat.descFactorial_succ, Nat.pow_succ]
      calc (s - j) * s.descFactorial j ≤ s * s ^ j := Nat.mul_le_mul (Nat.sub_le s j) ih
        _ = s ^ j * s := mul_comm _ _

/-- **Pure-`Nat` Binomial Sampling Ratio (`Claim 3.4`):**
for `2 * k ≤ Δ ≤ s`, `C(s, Δ) * Δ^k ≤ C(s - k, Δ - k) * (2 * s)^k`. -/
theorem choose_sub_ratio_nat {s Δ k : Nat} (hk : 2 * k ≤ Δ) (hΔs : Δ ≤ s) :
    Nat.choose s Δ * Δ ^ k ≤ Nat.choose (s - k) (Δ - k) * (2 * s) ^ k := by
  have hkΔ : k ≤ Δ := by omega
  have h1 := pow_le_two_pow_mul_descFactorial hk
  have h2 := choose_sub_mul_descFactorial s Δ k hkΔ hΔs
  have h3 := descFactorial_le_pow s k
  calc Nat.choose s Δ * Δ ^ k
      ≤ Nat.choose s Δ * (2 ^ k * Δ.descFactorial k) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ k * (Nat.choose s Δ * Δ.descFactorial k) := by ring
    _ = 2 ^ k * (Nat.choose (s - k) (Δ - k) * s.descFactorial k) := by rw [← h2]
    _ ≤ 2 ^ k * (Nat.choose (s - k) (Δ - k) * s ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = Nat.choose (s - k) (Δ - k) * (2 * s) ^ k := by rw [Nat.mul_pow]; ring

/-- Real-valued version of `choose_sub_ratio_nat`: `((Δ : ℝ) / (2 * s))^k ≤ C(s - k, Δ - k) / C(s, Δ)`. -/
theorem choose_sub_ratio_ge {s Δ k : Nat} (hs : 1 ≤ s) (hk : 2 * k ≤ Δ) (hΔs : Δ ≤ s) :
    ((Δ : ℝ) / (2 * (s : ℝ))) ^ k ≤
      (Nat.choose (s - k) (Δ - k) : ℝ) / (Nat.choose s Δ : ℝ) := by
  have hnat := choose_sub_ratio_nat hk hΔs
  have hreal : (Nat.choose s Δ : ℝ) * (Δ : ℝ) ^ k ≤
      (Nat.choose (s - k) (Δ - k) : ℝ) * (2 * (s : ℝ)) ^ k := by
    exact_mod_cast hnat
  have hc_pos : (0 : ℝ) < (Nat.choose s Δ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hΔs)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h2s_pos : (0 : ℝ) < (2 * (s : ℝ)) ^ k := by positivity
  rw [div_pow, div_le_div_iff₀ h2s_pos hc_pos]
  linarith

private theorem count_supersets_powersetCard {s Δ k : Nat} (E : Finset (Fin s))
    (hEk : E.card = k) (hkΔ : k ≤ Δ) :
    ((Finset.powersetCard Δ (Finset.univ : Finset (Fin s))).filter (fun Γ => E ⊆ Γ)).card =
      Nat.choose (s - k) (Δ - k) := by
  classical
  let rest := (Finset.univ : Finset (Fin s)) \ E
  have hrest_card : rest.card = s - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hEk]
  rw [← hrest_card, ← Finset.card_powersetCard (Δ - k) rest]
  refine Finset.card_bij (fun Γ _ => Γ \ E) ?_ ?_ ?_
  · intro Γ hΓ
    have hmem := Finset.mem_filter.mp hΓ
    have hcard := (Finset.mem_powersetCard.mp hmem.1).2
    have hEΓ := hmem.2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEΓ, hcard, hEk]
  · intro Γ₁ h₁ Γ₂ h₂ heq
    have hE₁ := (Finset.mem_filter.mp h₁).2
    have hE₂ := (Finset.mem_filter.mp h₂).2
    rw [← Finset.union_sdiff_of_subset hE₁, ← Finset.union_sdiff_of_subset hE₂, heq]
  · intro F hF
    have hFmem := Finset.mem_powersetCard.mp hF
    have hdisj : Disjoint E F := by
      rw [Finset.disjoint_right]
      intro x hxF hxE
      exact (Finset.mem_sdiff.mp (hFmem.1 hxF)).2 hxE
    refine ⟨E ∪ F, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.subset_union_left⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hEk, hFmem.2]
      omega
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxE | hxF, hxnot⟩
        · exact absurd hxE hxnot
        · exact hxF
      · intro hxF
        exact ⟨Or.inr hxF, fun hxE => (Finset.disjoint_left.mp hdisj) hxE hxF⟩

/-- **Elementary Discrete Jensen Inequality (`0` `MeasureTheory`):**
for `0 < r ≤ 1`, nonnegative weights `w` on `H` summing to `1`, and mean `∑ x ∈ H, w x * τ x ≤ M`,
`r ^ M ≤ ∑ x ∈ H, w x * r ^ (τ x)` proved purely via `Real.add_one_le_exp`. -/
theorem rpow_convex_jensen_finite {α : Type} (H : Finset α) (w : α → ℝ) (τ : α → Nat)
    (hw_nn : ∀ x ∈ H, 0 ≤ w x) (hw_sum : ∑ x ∈ H, w x = 1)
    {r M : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hM : ∑ x ∈ H, w x * (τ x : ℝ) ≤ M) :
    r ^ M ≤ ∑ x ∈ H, w x * r ^ (τ x) := by
  let m : ℝ := ∑ x ∈ H, w x * (τ x : ℝ)
  have hmM : r ^ M ≤ r ^ m := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hM
  have hpt : ∀ x ∈ H, r ^ m * (1 + ((τ x : ℝ) - m) * Real.log r) ≤ r ^ (τ x) := by
    intro x _
    have hexp : 1 + ((τ x : ℝ) - m) * Real.log r ≤ Real.exp (((τ x : ℝ) - m) * Real.log r) := by
      linarith [Real.add_one_le_exp (((τ x : ℝ) - m) * Real.log r)]
    have hmul : r ^ m * (1 + ((τ x : ℝ) - m) * Real.log r) ≤
        r ^ m * Real.exp (((τ x : ℝ) - m) * Real.log r) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hr0.le m)
    have hr_eq : r ^ m * Real.exp (((τ x : ℝ) - m) * Real.log r) = r ^ (τ x) := by
      rw [Real.rpow_def_of_pos hr0 m, ← Real.exp_add]
      have harg : Real.log r * m + ((τ x : ℝ) - m) * Real.log r = Real.log r * (τ x : ℝ) := by ring
      rw [harg, ← Real.rpow_def_of_pos hr0 (τ x : ℝ), Real.rpow_natCast]
    linarith
  have hsum : r ^ m ≤ ∑ x ∈ H, w x * r ^ (τ x) := by
    have hlin : ∑ x ∈ H, w x * (r ^ m * (1 + ((τ x : ℝ) - m) * Real.log r)) = r ^ m := by
      have hsplit : ∀ x ∈ H,
          w x * (r ^ m * (1 + ((τ x : ℝ) - m) * Real.log r)) =
            r ^ m * w x + (r ^ m * Real.log r) * (w x * (τ x : ℝ) - m * w x) := by
        intro x _; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_one,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, mul_one]
      change r ^ m + r ^ m * Real.log r * (m - m) = r ^ m
      ring
    calc r ^ m
        = ∑ x ∈ H, w x * (r ^ m * (1 + ((τ x : ℝ) - m) * Real.log r)) := hlin.symm
      _ ≤ ∑ x ∈ H, w x * r ^ (τ x) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpt x hx) (hw_nn x hx)
  exact le_trans hmM hsum

/-- **Inline `Claim 3.4` Core (`0`-BB):** given a probability distribution `μp` on `X`, subsets
`P x ⊆ Fin s` with expected size `≤ M` (`0 ≤ M`), and `4 * M ≤ Δ ≤ s`, there exists a `Δ`-cell
subset `Γ` resolving `≥ (1 / 2) * (Δ / (2 s))^M` of `μp`. -/
theorem claim34_cell_sampling_subset {X : Type} [Fintype X] {s Δ : Nat}
    (μp : ProbDist X) (P : X → Finset (Fin s)) {M : ℝ} (hM0 : 0 ≤ M)
    (hMΔ : 4 * M ≤ (Δ : ℝ)) (hΔs : Δ ≤ s)
    (hexp : expect μp (fun x => ((P x).card : ℝ)) ≤ M) :
    ∃ Γ : Finset (Fin s), Γ.card = Δ ∧
      (1 / 2 : ℝ) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ M ≤ probEvent μp (fun x => P x ⊆ Γ) := by
  classical
  let Cset : Finset (Finset (Fin s)) := Finset.powersetCard Δ (Finset.univ : Finset (Fin s))
  have hCset_card : Cset.card = Nat.choose s Δ := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hCset_pos : 0 < Cset.card := by
    rw [hCset_card]
    exact Nat.choose_pos hΔs
  have hCset_ne : Cset.Nonempty := Finset.card_pos.mp hCset_pos
  rcases hM0.eq_or_lt with hM_zero | hM_pos
  · subst hM_zero
    obtain ⟨Γ, hΓ⟩ := hCset_ne
    have hΓcard : Γ.card = Δ := (Finset.mem_powersetCard.mp hΓ).2
    have hzero : ∀ x : X, 0 < μp.p x → P x = ∅ := by
      intro x hx
      by_contra hne
      have hcard_pos : (0 : ℝ) < ((P x).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      have hle : μp.p x * ((P x).card : ℝ) ≤ expect μp (fun z => ((P z).card : ℝ)) := by
        unfold expect
        exact Finset.single_le_sum (f := fun z : X => μp.p z * ((P z).card : ℝ))
          (fun z _ => mul_nonneg (μp.nonneg z) (Nat.cast_nonneg _)) (Finset.mem_univ x)
      have hpos : 0 < μp.p x * ((P x).card : ℝ) := mul_pos hx hcard_pos
      linarith
    have hprob1 : probEvent μp (fun x => P x ⊆ Γ) = 1 := by
      unfold probEvent
      rw [← μp.sum_one]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases (μp.nonneg x).eq_or_lt with hx0 | hxp
      · split_ifs <;> simp [← hx0]
      · simp [hzero x hxp]
    refine ⟨Γ, hΓcard, ?_⟩
    rw [hprob1, Real.rpow_zero, mul_one]
    norm_num
  · have hΔ1 : 1 ≤ Δ := by
      by_contra hlt
      have hΔ0 : Δ = 0 := by omega
      rw [hΔ0, Nat.cast_zero] at hMΔ
      linarith
    have hs1 : 1 ≤ s := le_trans hΔ1 hΔs
    let Hsmall : Finset X := Finset.univ.filter fun x => ((P x).card : ℝ) ≤ 2 * M
    let p_small : ℝ := probEvent μp (fun x => x ∈ Hsmall)
    have hp_eq : p_small = ∑ x ∈ Hsmall, μp.p x := by
      unfold p_small probEvent
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsum_tail : (1 - p_small) * (2 * M) ≤
        ∑ x ∈ Finset.univ \ Hsmall, μp.p x * ((P x).card : ℝ) := by
      have hcomp : ∑ x ∈ Finset.univ \ Hsmall, μp.p x = 1 - p_small := by
        have h1 := Finset.sum_sdiff (Finset.subset_univ Hsmall) (f := μp.p)
        rw [μp.sum_one, ← hp_eq] at h1
        linarith
      rw [← hcomp, Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx => ?_
      have hnot : ¬ (((P x).card : ℝ) ≤ 2 * M) := by
        have := (Finset.mem_sdiff.mp hx).2
        simpa [Hsmall] using this
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hnot) (μp.nonneg x)
    have hsplit_exp : (∑ x ∈ Hsmall, μp.p x * ((P x).card : ℝ)) +
        (∑ x ∈ Finset.univ \ Hsmall, μp.p x * ((P x).card : ℝ)) =
        expect μp (fun x => ((P x).card : ℝ)) := by
      unfold expect
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ Hsmall)
    have hhead_nn : 0 ≤ ∑ x ∈ Hsmall, μp.p x * ((P x).card : ℝ) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (μp.nonneg x) (Nat.cast_nonneg _)
    have hp_ge_half : (1 / 2 : ℝ) ≤ p_small := by
      have h2M : (1 - p_small) * (2 * M) ≤ M := by linarith
      have hdiv : 1 - p_small ≤ 1 / 2 := by nlinarith
      linarith
    have hp_le_one : p_small ≤ 1 := probEvent_le_one μp _
    have hp_pos : 0 < p_small := lt_of_lt_of_le (by norm_num) hp_ge_half
    have hmean_small : ∑ x ∈ Hsmall, (μp.p x / p_small) * ((P x).card : ℝ) ≤ M := by
      have hhead_le : ∑ x ∈ Hsmall, μp.p x * ((P x).card : ℝ) ≤ M - (1 - p_small) * (2 * M) := by
        linarith
      have h2p : M - (1 - p_small) * (2 * M) ≤ p_small * M := by nlinarith
      have hnum : ∑ x ∈ Hsmall, μp.p x * ((P x).card : ℝ) ≤ p_small * M := le_trans hhead_le h2p
      have hdiv_eq : ∑ x ∈ Hsmall, (μp.p x / p_small) * ((P x).card : ℝ) =
          (∑ x ∈ Hsmall, μp.p x * ((P x).card : ℝ)) / p_small := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hdiv_eq, div_le_iff₀ hp_pos]
      linarith
    let r : ℝ := (Δ : ℝ) / (2 * (s : ℝ))
    have hr_pos : 0 < r := by
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      positivity
    have hr_le_one : r ≤ 1 := by
      have hΔs_real : (Δ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hΔs
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      dsimp only [r]
      rw [div_le_one (by positivity)]
      linarith
    have hw_nn : ∀ x ∈ Hsmall, 0 ≤ μp.p x / p_small := fun x _ =>
      div_nonneg (μp.nonneg x) hp_pos.le
    have hw_sum : ∑ x ∈ Hsmall, μp.p x / p_small = 1 := by
      rw [← Finset.sum_div, ← hp_eq]
      exact div_self hp_pos.ne'
    have hjensen := rpow_convex_jensen_finite Hsmall (fun x => μp.p x / p_small)
      (fun x => (P x).card) hw_nn hw_sum hr_pos hr_le_one hmean_small
    have hsmall_pow_lb : (1 / 2 : ℝ) * r ^ M ≤ ∑ x ∈ Hsmall, μp.p x * r ^ ((P x).card) := by
      have hmul := mul_le_mul_of_nonneg_left hjensen hp_pos.le
      have hfac : p_small * ∑ x ∈ Hsmall, (μp.p x / p_small) * r ^ ((P x).card) =
          ∑ x ∈ Hsmall, μp.p x * r ^ ((P x).card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by field_simp [hp_pos.ne']
      have hhalf : (1 / 2 : ℝ) * r ^ M ≤ p_small * r ^ M :=
        mul_le_mul_of_nonneg_right hp_ge_half (Real.rpow_nonneg hr_pos.le M)
      linarith
    have havg_lb : (1 / 2 : ℝ) * r ^ M * (Cset.card : ℝ) ≤
        ∑ Γ ∈ Cset, probEvent μp (fun x => P x ⊆ Γ) := by
      have hswap : ∑ Γ ∈ Cset, probEvent μp (fun x => P x ⊆ Γ) =
          ∑ x : X, μp.p x * ((Cset.filter (fun Γ => P x ⊆ Γ)).card : ℝ) := by
        have hpt : ∀ Γ : Finset (Fin s),
            probEvent μp (fun x => P x ⊆ Γ) = ∑ x : X, if P x ⊆ Γ then μp.p x else 0 := fun _ => rfl
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Γ _ => ?_
        split_ifs <;> simp
      have hsub_sum : ∑ x ∈ Hsmall, μp.p x * ((Cset.filter (fun Γ => P x ⊆ Γ)).card : ℝ) ≤
          ∑ x : X, μp.p x * ((Cset.filter (fun Γ => P x ⊆ Γ)).card : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (μp.nonneg x) (Nat.cast_nonneg _)
      have hterm_lb : ∀ x ∈ Hsmall,
          (Cset.card : ℝ) * r ^ ((P x).card) ≤ ((Cset.filter (fun Γ => P x ⊆ Γ)).card : ℝ) := by
        intro x hx
        have hx2M : ((P x).card : ℝ) ≤ 2 * M := (Finset.mem_filter.mp hx).2
        have h2k_real : (2 * ((P x).card : ℝ)) ≤ (Δ : ℝ) := by linarith
        have h2k : 2 * (P x).card ≤ Δ := by exact_mod_cast h2k_real
        have hkΔ : (P x).card ≤ Δ := by clear * - h2k; omega
        have hcnt := count_supersets_powersetCard (P x) rfl hkΔ
        have hrat := choose_sub_ratio_ge hs1 h2k hΔs
        rw [hCset_card, hcnt]
        have hcpos : (0 : ℝ) < (Nat.choose s Δ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hΔs)
        rw [← le_div_iff₀' hcpos]
        exact hrat
      calc (1 / 2 : ℝ) * r ^ M * (Cset.card : ℝ)
          ≤ (∑ x ∈ Hsmall, μp.p x * r ^ ((P x).card)) * (Cset.card : ℝ) :=
            mul_le_mul_of_nonneg_right hsmall_pow_lb (Nat.cast_nonneg _)
        _ = ∑ x ∈ Hsmall, μp.p x * ((Cset.card : ℝ) * r ^ ((P x).card)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ x ∈ Hsmall, μp.p x * ((Cset.filter (fun Γ => P x ⊆ Γ)).card : ℝ) :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hterm_lb x hx) (μp.nonneg x)
        _ ≤ ∑ x : X, μp.p x * ((Cset.filter (fun Γ => P x ⊆ Γ)).card : ℝ) := hsub_sum
        _ = ∑ Γ ∈ Cset, probEvent μp (fun x => P x ⊆ Γ) := hswap.symm
    obtain ⟨Γ, hΓmem, hΓmax⟩ := Finset.exists_max_image Cset
      (fun Γ => probEvent μp (fun x => P x ⊆ Γ)) hCset_ne
    have hsum_le_max : ∑ Γ' ∈ Cset, probEvent μp (fun x => P x ⊆ Γ') ≤
        (Cset.card : ℝ) * probEvent μp (fun x => P x ⊆ Γ) := by
      calc ∑ Γ' ∈ Cset, probEvent μp (fun x => P x ⊆ Γ')
          ≤ ∑ _Γ' ∈ Cset, probEvent μp (fun x => P x ⊆ Γ) := Finset.sum_le_sum hΓmax
        _ = (Cset.card : ℝ) * probEvent μp (fun x => P x ⊆ Γ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hCpos : (0 : ℝ) < (Cset.card : ℝ) := Nat.cast_pos.mpr hCset_pos
    refine ⟨Γ, (Finset.mem_powersetCard.mp hΓmem).2, ?_⟩
    nlinarith

/-- **`Claim 3.4` Applied to Every Good Database (`Yin16 §3.1`):**
for every `y ∈ Ygood` and any `Δ` with `32 * t / α^2 ≤ Δ ≤ s`, there exists a `Δ`-subset `Γ`
resolving at least `(α / 4) * (Δ / (2s))^{8 t / α^2}` of positive queries on `y`. -/
theorem claim34_good_db_resolved {X Y : Type} [Fintype X] [Fintype Y] {s w Δ : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X)
    {α t : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t)
    (hΔ_lo : 32 * t / α ^ 2 ≤ (Δ : ℝ)) (hΔ_hi : Δ ≤ s)
    {y : Y} (hy_dense : α / 2 ≤ probSet μ (posQueries S y))
    (hy_probe : (∑ x ∈ posQueries S y, μ.p x * (S.probeCount x y : ℝ)) ≤
      (8 * t / α ^ 2) * probSet μ (posQueries S y)) :
    ∃ Γ : Finset (Fin s), Γ.card = Δ ∧
      (α / 4) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2) ≤
        probSet μ ((posQueries S y).filter fun x => S.probedCells x y ⊆ Γ) := by
  classical
  let mY := probSet μ (posQueries S y)
  have hmY_pos : 0 < mY := lt_of_lt_of_le (by positivity) hy_dense
  let μ_pos : ProbDist X :=
    { p := fun x => if x ∈ posQueries S y then μ.p x / mY else 0
      nonneg := fun x => by
        split_ifs
        · exact div_nonneg (μ.nonneg x) hmY_pos.le
        · exact le_rfl
      sum_one := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
        exact div_self hmY_pos.ne' }
  have hexp_pos : expect μ_pos (fun x => ((S.probedCells x y).card : ℝ)) ≤ 8 * t / α ^ 2 := by
    unfold expect
    dsimp only [μ_pos]
    have hsplit : ∑ x : X, (if x ∈ posQueries S y then μ.p x / mY else 0) * ((S.probedCells x y).card : ℝ) =
        (∑ x ∈ posQueries S y, μ.p x * (S.probeCount x y : ℝ)) / mY := by
      have hpt : ∀ x : X,
          (if x ∈ posQueries S y then μ.p x / mY else 0) * ((S.probedCells x y).card : ℝ) =
            if x ∈ posQueries S y then (μ.p x * (S.probeCount x y : ℝ)) / mY else 0 := by
        intro x
        split_ifs <;> simp [DetCellProbeScheme.probeCount, div_mul_eq_mul_div]
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    rw [hsplit, div_le_iff₀ hmY_pos]
    exact hy_probe
  have hM0 : 0 ≤ 8 * t / α ^ 2 := by positivity
  have hMΔ : 4 * (8 * t / α ^ 2) ≤ (Δ : ℝ) := by
    rw [show (4 : ℝ) * (8 * t / α ^ 2) = 32 * t / α ^ 2 by ring]
    exact hΔ_lo
  obtain ⟨Γ, hΓcard, hprob⟩ :=
    claim34_cell_sampling_subset μ_pos (fun x => S.probedCells x y) hM0 hMΔ hΔ_hi hexp_pos
  have hprob_eq : probEvent μ_pos (fun x => S.probedCells x y ⊆ Γ) * mY =
      probSet μ ((posQueries S y).filter fun x => S.probedCells x y ⊆ Γ) := by
    have hsub : Finset.univ.filter (fun x => x ∈ posQueries S y ∧ S.probedCells x y ⊆ Γ) =
        (posQueries S y).filter (fun x => S.probedCells x y ⊆ Γ) := by
      ext x; simp
    unfold probEvent probSet
    rw [Finset.sum_mul, ← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [μ_pos]
    by_cases hx : x ∈ posQueries S y <;> by_cases hsub' : S.probedCells x y ⊆ Γ <;>
      simp [hx, hsub', div_mul_cancel₀ _ hmY_pos.ne']
  refine ⟨Γ, hΓcard, ?_⟩
  have hrpow_nn : 0 ≤ ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _
  calc (α / 4) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2)
      = ((1 / 2 : ℝ) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2)) * (α / 2) := by ring
    _ ≤ probEvent μ_pos (fun x => S.probedCells x y ⊆ Γ) * mY :=
        mul_le_mul hprob hy_dense (by positivity) (probEvent_nonneg _ _)
    _ = probSet μ ((posQueries S y).filter fun x => S.probedCells x y ⊆ Γ) := hprob_eq

end Claim34

/-! ## Section 4: Certificates & Average-Case Richness Lemma (`Props 3.2 & 3.5`, `Lemma 3.1`) -/

section Lemma31

/-- Positive queries on database `y` resolved solely by probing cells in `Γ`. -/
def resolvedPosQueries {X Y : Type} [Fintype X] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (y : Y) (Γ : Finset (Fin s)) : Finset X :=
  (posQueries S y).filter fun x => S.probedCells x y ⊆ Γ

/-- Deterministically chosen maximizing `Δ`-cell sample `Γ^*_y` for database `y`. -/
noncomputable def bestCellSample {X Y : Type} [Fintype X] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (Δ : Nat) (hΔs : Δ ≤ s) (y : Y) :
    { Γ : Finset (Fin s) // Γ ∈ Finset.powersetCard Δ (Finset.univ : Finset (Fin s)) } :=
  let Cset := Finset.powersetCard Δ (Finset.univ : Finset (Fin s))
  have hne : Cset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hc : Cset.card = 0 := by rw [h0]; rfl
    rw [Finset.card_powersetCard, Finset.card_fin] at hc
    exact (Nat.choose_pos hΔs).ne' hc
  let Γ := Classical.choose (Finset.exists_max_image Cset
    (fun Γ => probSet μ (resolvedPosQueries S y Γ)) hne)
  ⟨Γ, (Classical.choose_spec (Finset.exists_max_image Cset
    (fun Γ => probSet μ (resolvedPosQueries S y Γ)) hne)).1⟩

/-- `bestCellSample` attains at least the `μ`-measure of resolved positive queries for every
`Δ`-subset `Γ`. -/
theorem bestCellSample_max {X Y : Type} [Fintype X] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (Δ : Nat) (hΔs : Δ ≤ s) (y : Y)
    {Γ : Finset (Fin s)} (hΓ : Γ.card = Δ) :
    probSet μ (resolvedPosQueries S y Γ) ≤
      probSet μ (resolvedPosQueries S y (bestCellSample S μ Δ hΔs y).1) := by
  let Cset := Finset.powersetCard Δ (Finset.univ : Finset (Fin s))
  have hne : Cset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hc : Cset.card = 0 := by rw [h0]; rfl
    rw [Finset.card_powersetCard, Finset.card_fin] at hc
    exact (Nat.choose_pos hΔs).ne' hc
  have hspec := (Classical.choose_spec (Finset.exists_max_image Cset
    (fun Γ' => probSet μ (resolvedPosQueries S y Γ')) hne)).2
  exact hspec Γ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hΓ⟩)

/-- Explicit finite certificate space `(Γ, T[Γ])` of size `C(s, Δ) * 2^(Δ * w)`. -/
abbrev CellSampleCert (s w Δ : Nat) : Type :=
  Sigma fun Γ : { Γ : Finset (Fin s) // Γ ∈ Finset.powersetCard Δ (Finset.univ : Finset (Fin s)) } =>
    ({ i : Fin s // i ∈ Γ.1 } → Fin (2 ^ w))

/-- Cardinality of `CellSampleCert s w Δ` equals `Nat.choose s Δ * 2 ^ (Δ * w)`. -/
theorem card_cellSampleCert (s w Δ : Nat) :
    Fintype.card (CellSampleCert s w Δ) = Nat.choose s Δ * 2 ^ (Δ * w) := by
  classical
  rw [Fintype.card_sigma]
  have hfiber : ∀ Γ : { Γ : Finset (Fin s) // Γ ∈ Finset.powersetCard Δ (Finset.univ : Finset (Fin s)) },
      Fintype.card ({ i : Fin s // i ∈ Γ.1 } → Fin (2 ^ w)) = 2 ^ (Δ * w) := by
    intro Γ
    have hcard : Γ.1.card = Δ := (Finset.mem_powersetCard.mp Γ.2).2
    rw [Fintype.card_fun, Fintype.card_coe, hcard, Fintype.card_fin, ← Nat.pow_mul, mul_comm w Δ]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]

/-- Certificate assigned to database `y` by the deterministic cell-sampling procedure. -/
noncomputable def cellSampleCert {X Y : Type} [Fintype X] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (Δ : Nat) (hΔs : Δ ≤ s) (y : Y) :
    CellSampleCert s w Δ :=
  let Γ := bestCellSample S μ Δ hΔs y
  ⟨Γ, fun i => S.table y i.1⟩

private theorem cert_mk_eq {s w Δ : Nat}
    {a₁ a₂ : { Γ : Finset (Fin s) // Γ ∈ Finset.powersetCard Δ (Finset.univ : Finset (Fin s)) }}
    {f₁ : { i : Fin s // i ∈ a₁.1 } → Fin (2 ^ w)}
    {f₂ : { i : Fin s // i ∈ a₂.1 } → Fin (2 ^ w)}
    (h : (⟨a₁, f₁⟩ : CellSampleCert s w Δ) = ⟨a₂, f₂⟩) :
    a₁ = a₂ ∧ ∀ i (hi₁ : i ∈ a₁.1) (hi₂ : i ∈ a₂.1), f₁ ⟨i, hi₁⟩ = f₂ ⟨i, hi₂⟩ := by
  cases h
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- **`Proposition 3.2` (`Yin16 §3.1`):** databases sharing the same cell-sampling certificate resolve
the exact same set of positive queries. -/
theorem proposition_3_2_same_cert_same_queries {X Y : Type} [Fintype X] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (Δ : Nat) (hΔs : Δ ≤ s)
    {y₁ y₂ : Y} (hcert : cellSampleCert S μ Δ hΔs y₁ = cellSampleCert S μ Δ hΔs y₂) :
    resolvedPosQueries S y₁ (bestCellSample S μ Δ hΔs y₁).1 =
      resolvedPosQueries S y₂ (bestCellSample S μ Δ hΔs y₂).1 := by
  obtain ⟨hΓeq, hvals⟩ := cert_mk_eq hcert
  have hagree : ∀ i ∈ (bestCellSample S μ Δ hΔs y₁).1, S.table y₁ i = S.table y₂ i := by
    intro i hi
    have hi2 : i ∈ (bestCellSample S μ Δ hΔs y₂).1 := by rw [← hΓeq]; exact hi
    exact hvals i hi hi2
  ext x
  simp only [resolvedPosQueries, posQueries, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hΓeq]
  constructor
  · rintro ⟨heval, hsub⟩
    have hp_eq := (S.query x).probedCells_eq_of_agrees_on_probed (S.table y₁) (S.table y₂)
      (bestCellSample S μ Δ hΔs y₁).1 hsub hagree
    have he_eq := (S.query x).eval_eq_of_agrees_on_probed (S.table y₁) (S.table y₂)
      (bestCellSample S μ Δ hΔs y₁).1 hsub hagree
    exact ⟨by simpa [DetCellProbeScheme.eval, he_eq] using heval,
      by simpa [DetCellProbeScheme.probedCells, hp_eq] using hsub⟩
  · rintro ⟨heval, hsub⟩
    have hagree' : ∀ i ∈ (bestCellSample S μ Δ hΔs y₁).1, S.table y₂ i = S.table y₁ i :=
      fun i hi => (hagree i hi).symm
    have hp_eq := (S.query x).probedCells_eq_of_agrees_on_probed (S.table y₂) (S.table y₁)
      (bestCellSample S μ Δ hΔs y₁).1 hsub hagree'
    have he_eq := (S.query x).eval_eq_of_agrees_on_probed (S.table y₂) (S.table y₁)
      (bestCellSample S μ Δ hΔs y₁).1 hsub hagree'
    exact ⟨by simpa [DetCellProbeScheme.eval, he_eq] using heval,
      by simpa [DetCellProbeScheme.probedCells, hp_eq] using hsub⟩

/-- **`Proposition 3.5` (`Yin16 §3.1`):** by pigeonhole over `CellSampleCert`, some certificate `ω`
collects at least `ν(Ygood) / (C(s, Δ) * 2^(Δ * w))` mass from `Ygood`. -/
theorem proposition_3_5_popular_cert {X Y : Type} [Fintype X] [Fintype Y] {s w : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    (Δ : Nat) (hΔs : Δ ≤ s) (Ygood : Finset Y) :
    ∃ ω : CellSampleCert s w Δ,
      probSet ν Ygood / ((Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)) ≤
        probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω) := by
  classical
  have hcert_pos : 0 < Fintype.card (CellSampleCert s w Δ) := by
    rw [card_cellSampleCert]
    exact Nat.mul_pos (Nat.choose_pos hΔs) (Nat.two_pow_pos _)
  have hne : (Finset.univ : Finset (CellSampleCert s w Δ)).Nonempty :=
    Finset.card_pos.mp hcert_pos
  have hsum_eq :
      ∑ ω : CellSampleCert s w Δ,
        probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω) =
        probSet ν Ygood := by
    unfold probSet
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  obtain ⟨ω, _, hω_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (CellSampleCert s w Δ))
    (fun ω => probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω)) hne
  have hsum_le : probSet ν Ygood ≤
      (Fintype.card (CellSampleCert s w Δ) : ℝ) *
        probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω) := by
    calc probSet ν Ygood
        = ∑ ω' : CellSampleCert s w Δ,
            probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω') := hsum_eq.symm
      _ ≤ ∑ _ω' : CellSampleCert s w Δ,
            probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω) :=
          Finset.sum_le_sum fun ω' hω' => hω_max ω' hω'
      _ = (Fintype.card (CellSampleCert s w Δ) : ℝ) *
            probSet ν (Ygood.filter fun y => cellSampleCert S μ Δ hΔs y = ω) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_cast : (Fintype.card (CellSampleCert s w Δ) : ℝ) =
      (Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w) := by
    rw [card_cellSampleCert]
    push_cast
    rfl
  have hcard_pos : (0 : ℝ) < (Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w) := by
    rw [← hcard_cast]
    exact Nat.cast_pos.mpr hcert_pos
  rw [hcard_cast] at hsum_le
  exact ⟨ω, (div_le_iff₀' hcard_pos).mpr hsum_le⟩

/-- Elementary `1 + x ≤ exp x` upper bound on binomial coefficients:
`C(s, Δ) ≤ (e * s / Δ)^Δ` for `1 ≤ Δ ≤ s`. -/
theorem choose_le_exp_div_pow {s Δ : Nat} (hΔ1 : 1 ≤ Δ) (hΔs : Δ ≤ s) :
    (Nat.choose s Δ : ℝ) ≤ (Real.exp 1 * (s : ℝ) / (Δ : ℝ)) ^ Δ := by
  have hs1 : 1 ≤ s := le_trans hΔ1 hΔs
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
  let x : ℝ := (Δ : ℝ) / (s : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hterm_le : (Nat.choose s Δ : ℝ) * x ^ Δ ≤ (1 + x) ^ s := by
    rw [add_comm 1 x, add_pow]
    have hmem : Δ ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => x ^ k * 1 ^ (s - k) * (Nat.choose s k : ℝ))
      (fun k _ => by positivity) hmem
    simpa [mul_comm, mul_assoc] using hle
  have hpow_exp : (1 + x) ^ s ≤ Real.exp (Δ : ℝ) := by
    have h1x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ s
        ≤ (Real.exp x) ^ s := pow_le_pow_left₀ (by positivity) h1x s
      _ = Real.exp ((s : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Δ : ℝ) := by
          congr 1
          dsimp only [x]
          field_simp [hs_pos.ne']
  have hΔ_exp : (Real.exp 1) ^ Δ = Real.exp (Δ : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hx_pos : 0 < x := by positivity
  have h1 : (Nat.choose s Δ : ℝ) ≤ Real.exp (Δ : ℝ) / x ^ Δ :=
    (le_div_iff₀ (pow_pos hx_pos Δ)).mpr (le_trans hterm_le hpow_exp)
  have h2 : Real.exp (Δ : ℝ) / x ^ Δ = (Real.exp 1 * (s : ℝ) / (Δ : ℝ)) ^ Δ := by
    dsimp only [x]
    rw [← hΔ_exp, mul_div_assoc, mul_pow, div_pow, div_pow, div_div_eq_mul_div]
    ring
  linarith

/-- Base-2 form of the certificate counting bound: for `1 ≤ Δ ≤ s`,
`C(s, Δ) * 2^(Δ * w) ≤ 2 ^ (Δ * (w + log₂(s / Δ) + 2))`. -/
theorem cert_card_le_two_pow {s w Δ : Nat} (hΔ1 : 1 ≤ Δ) (hΔs : Δ ≤ s) :
    (Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w) ≤
      (2 : ℝ) ^ ((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) := by
  have hs1 : 1 ≤ s := le_trans hΔ1 hΔs
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
  have hchoose := choose_le_exp_div_pow hΔ1 hΔs
  have hexp_lt_4 : Real.exp 1 < 4 := by
    have hlt := Real.exp_one_lt_d9
    linarith
  have hbase_le : Real.exp 1 * (s : ℝ) / (Δ : ℝ) ≤ 4 * ((s : ℝ) / (Δ : ℝ)) := by
    have hr : 0 ≤ (s : ℝ) / (Δ : ℝ) := by positivity
    calc Real.exp 1 * (s : ℝ) / (Δ : ℝ)
        = Real.exp 1 * ((s : ℝ) / (Δ : ℝ)) := by ring
      _ ≤ 4 * ((s : ℝ) / (Δ : ℝ)) := mul_le_mul_of_nonneg_right hexp_lt_4.le hr
  have hpow_le : (Real.exp 1 * (s : ℝ) / (Δ : ℝ)) ^ Δ ≤
      (4 * ((s : ℝ) / (Δ : ℝ))) ^ Δ :=
    pow_le_pow_left₀ (by positivity) hbase_le Δ
  have hrpow_4 : (4 : ℝ) * ((s : ℝ) / (Δ : ℝ)) =
      (2 : ℝ) ^ (Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hlog := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (div_pos hs_pos hΔ_pos)
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog, ← h4]
    ring
  have h2_eq : ((2 : ℝ) ^ (Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) ^ Δ * (2 : ℝ) ^ (Δ * w) =
      (2 : ℝ) ^ ((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) Δ,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) (Δ * w),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  calc (Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)
      ≤ (Real.exp 1 * (s : ℝ) / (Δ : ℝ)) ^ Δ * (2 : ℝ) ^ (Δ * w) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ ≤ (4 * ((s : ℝ) / (Δ : ℝ))) ^ Δ * (2 : ℝ) ^ (Δ * w) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = ((2 : ℝ) ^ (Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) ^ Δ * (2 : ℝ) ^ (Δ * w) := by
        rw [hrpow_4]
    _ = (2 : ℝ) ^ ((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) := h2_eq

/-- **Average-Case Cell-Probe Richness Lemma (`Yin16 Lemma 3.1`):**
if `S.eval` is `α`-dense (`0 < α`) under `μ × ν` with expected probe count `≤ t` (`0 ≤ t`),
then for every `Δ` satisfying `32 * t / α^2 ≤ Δ ≤ s`, there exists a monochromatic `1`-rectangle
`A × B` with `μ(A) ≥ (α / 4) * (Δ / (2 s))^{8 t / α^2}` and
`ν(B) ≥ (α / 4) / (C(s, Δ) * 2^{Δ w})`. -/
theorem yin16_lemma_3_1_richness {X Y : Type} [Fintype X] [Fintype Y] {s w Δ : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    {α t : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t)
    (hdense : α ≤ probEvent (pairProbDist μ ν) (fun xy => S.eval xy.1 xy.2 = true))
    (ht : S.expProbes μ ν ≤ t)
    (hΔ_lo : 32 * t / α ^ 2 ≤ (Δ : ℝ)) (hΔ_hi : Δ ≤ s) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, S.eval x y = true) ∧
      (α / 4) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2) ≤ probSet μ A ∧
      (α / 4) / ((Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)) ≤ probSet ν B := by
  classical
  obtain ⟨Ygood, hYgood_lb, hYgood_spec⟩ := claim33_good_databases S μ ν hα hdense ht
  obtain ⟨ω, hω_lb⟩ := proposition_3_5_popular_cert S μ ν Δ hΔ_hi Ygood
  let B : Finset Y := Ygood.filter fun y => cellSampleCert S μ Δ hΔ_hi y = ω
  have hB_lb : (α / 4) / ((Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)) ≤ probSet ν B := by
    have hdenom_pos : (0 : ℝ) < (Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w) :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hΔ_hi)) (by positivity)
    exact le_trans (div_le_div_of_nonneg_right hYgood_lb hdenom_pos.le) hω_lb
  have hB_ne : B.Nonempty := by
    by_contra hB_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hB_empty
    have hB0 : probSet ν B = 0 := by simp [probSet, hB_empty]
    have hpos : 0 < (α / 4) / ((Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)) :=
      div_pos (by positivity) (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hΔ_hi)) (by positivity))
    linarith
  obtain ⟨y₀, hy₀⟩ := hB_ne
  let A : Finset X := resolvedPosQueries S y₀ (bestCellSample S μ Δ hΔ_hi y₀).1
  refine ⟨A, B, ?_, ?_, hB_lb⟩
  · intro x hx y hy
    have hcert_eq : cellSampleCert S μ Δ hΔ_hi y₀ = cellSampleCert S μ Δ hΔ_hi y :=
      (Finset.mem_filter.mp hy₀).2.trans (Finset.mem_filter.mp hy).2.symm
    have hq_eq := proposition_3_2_same_cert_same_queries S μ Δ hΔ_hi hcert_eq
    have hx' : x ∈ resolvedPosQueries S y (bestCellSample S μ Δ hΔ_hi y).1 := by
      rw [← hq_eq]; exact hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
  · have hy₀_good : y₀ ∈ Ygood := (Finset.mem_filter.mp hy₀).1
    obtain ⟨hy₀_dense, hy₀_probe⟩ := hYgood_spec y₀ hy₀_good
    obtain ⟨Γ, hΓcard, hΓprob⟩ :=
      claim34_good_db_resolved S μ hα ht0 hΔ_lo hΔ_hi hy₀_dense hy₀_probe
    have hmax := bestCellSample_max S μ Δ hΔ_hi y₀ hΓcard
    exact le_trans hΓprob hmax

/-- Base-2 form of `yin16_lemma_3_1_richness` for `1 ≤ Δ ≤ s`, matching Yin16 Eq. `(1)`. -/
theorem yin16_lemma_3_1_richness_base2 {X Y : Type} [Fintype X] [Fintype Y] {s w Δ : Nat}
    (S : DetCellProbeScheme X Y Bool s w) (μ : ProbDist X) (ν : ProbDist Y)
    {α t : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t)
    (hdense : α ≤ probEvent (pairProbDist μ ν) (fun xy => S.eval xy.1 xy.2 = true))
    (ht : S.expProbes μ ν ≤ t)
    (hΔ1 : 1 ≤ Δ) (hΔ_lo : 32 * t / α ^ 2 ≤ (Δ : ℝ)) (hΔ_hi : Δ ≤ s) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, S.eval x y = true) ∧
      (α / 4) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2) ≤ probSet μ A ∧
      (α / 4) * (2 : ℝ) ^ (-((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2))) ≤
        probSet ν B := by
  obtain ⟨A, B, hmono, hA, hB⟩ := yin16_lemma_3_1_richness S μ ν hα ht0 hdense ht hΔ_lo hΔ_hi
  refine ⟨A, B, hmono, hA, ?_⟩
  have hcert := cert_card_le_two_pow (w := w) hΔ1 hΔ_hi
  have hdenom_pos : (0 : ℝ) < (Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hΔ_hi)) (by positivity)
  have hdiv : (α / 4) / (2 : ℝ) ^ ((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)) ≤
      (α / 4) / ((Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)) :=
    div_le_div_of_nonneg_left (by positivity) hdenom_pos hcert
  have hrpow_neg :
      (2 : ℝ) ^ (-((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2))) =
        ((2 : ℝ) ^ ((Δ : ℝ) * ((w : ℝ) + Real.logb 2 ((s : ℝ) / (Δ : ℝ)) + 2)))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [hrpow_neg, ← div_eq_mul_inv]
  exact le_trans hdiv hB

/-- Las Vegas form of `yin16_lemma_3_1_richness`: fixes random coins via `las_vegas_fix_coins` and
returns the deterministic scheme realizing the dense monochromatic `1`-rectangle. -/
theorem yin16_lemma_3_1_las_vegas {X Y Rand : Type} [Fintype X] [Fintype Y] [Fintype Rand]
    {s w Δ : Nat} (L : LasVegasCellProbeScheme X Y Bool Rand s w)
    (μ : ProbDist X) (ν : ProbDist Y) {Rel0 Rel1 : X → Y → Prop}
    [∀ x y, Decidable (Rel1 x y)]
    (hsol : L.SolvesPromise Rel0 Rel1)
    {α t : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t)
    (hdense : α ≤ probEvent (pairProbDist μ ν) (fun xy => Rel1 xy.1 xy.2))
    (ht : L.expProbes μ ν ≤ t)
    (hΔ_lo : 32 * t / α ^ 2 ≤ (Δ : ℝ)) (hΔ_hi : Δ ≤ s) :
    ∃ r : Rand, (L.scheme r).SolvesPromise Rel0 Rel1 ∧
      ∃ (A : Finset X) (B : Finset Y),
        (∀ x ∈ A, ∀ y ∈ B, (L.scheme r).eval x y = true) ∧
        (α / 4) * ((Δ : ℝ) / (2 * (s : ℝ))) ^ (8 * t / α ^ 2) ≤ probSet μ A ∧
        (α / 4) / ((Nat.choose s Δ : ℝ) * (2 : ℝ) ^ (Δ * w)) ≤ probSet ν B := by
  obtain ⟨r, hr_sol, hr_t⟩ := las_vegas_fix_coins L μ ν hsol ht
  have hr_dense : α ≤ probEvent (pairProbDist μ ν) (fun xy => (L.scheme r).eval xy.1 xy.2 = true) :=
    le_trans hdense (probEvent_mono (pairProbDist μ ν) fun xy hxy => hr_sol.2 xy.1 xy.2 hxy)
  obtain ⟨A, B, hmono, hA, hB⟩ :=
    yin16_lemma_3_1_richness (L.scheme r) μ ν hα ht0 hr_dense hr_t hΔ_lo hΔ_hi
  exact ⟨r, hr_sol, A, B, hmono, hA, hB⟩

end Lemma31

end PNP.Yin16RichnessAndClaim34Core
