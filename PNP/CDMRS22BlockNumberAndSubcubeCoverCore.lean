/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore
import PNP.NisanZuckermanExtractorCore
import PNP.KLMY21MonomialHittingSetLPAndMBS

/-!
# Block Number, Monochromatic Subcube Covers, and Decision Tree Size (CDMRS '22, §§2–3)

This module formalizes the combinatorial foundations and Section 3 core theorems of
Arkadev Chattopadhyay, Yogesh Dahiya, Nikhil S. Mande, Jaikumar Radhakrishnan, and Swagato Sanyal,
*"Randomized versus Deterministic Decision Tree Size"*, *ECCC* TR22-185
(`https://eccc.weizmann.ac.il/report/2022/185/`) and *STOC '23*
(`https://doi.org/10.1145/3564246.3585199`):

1. **Monochromatic Subcubes, Cover Number `N(f)`, and Proposition 2.8 (`Section 1`):**
   - Defines `BoolSubcube n` (with bidirectional bridge to `DeterministicQueryLiftingCore.Subcube`),
     minimal cover numbers `coverNum0 f`, `coverNum1 f`, `coverNum f = N₀(f) + N₁(f)`, and
     deterministic decision tree size complexity `dSizeDT f = DSize^{dt}(f)`.
   - Proves **Proposition 2.8** (`prop_2_8_coverNum_le_dSizeDT`): `N(f) ≤ DSize^{dt}(f)` via
     pruned root-to-leaf subcube partitioning (`SubcubePartition f`).
2. **Inline Ehrenfeucht–Haussler (1989) Theorem (`Theorem 2.9`, `Section 2`):**
   - Defines decision tree rank `dtRank` and proves `eh89_lemma_1_dtLeaves_le_binomSum`
     (`dtLeaves t ≤ ∑_{j ≤ r} C(n, j) ≤ (n + 1) ^ r`) for irredundant trees.
   - Proves **Theorem 2.9** (`thm_2_9_ehrenfeucht_haussler`): an explicit rank-bounded deterministic
     decision tree from any `0`-cover and `1`-cover, yielding
     `DSize^{dt}(f) ≤ (n + 1) ^ (2 * (Nat.log 2 (coverNum f) + 1) ^ 2)`.
3. **Minimal Sensitive Blocks, Block Number `#bs(f)`, & Query-Tree Boosting (`Section 3`):**
   - Defines `flipBlock`, `minSensBlocks f x` (`W(f, x)`), `blockNumberAt f x` (`#bs(f, x)`), and
     `blockNumber f` (`#bs(f)`), proving antichain separation and minimal-block flip sensitivity.
   - Defines rational finite distributions `RatFinDist`, randomized decision trees `RandDT`,
     independent `ℓ`-fold repetition `repDist`, and proves **Lemma 2.10** and **Proposition 2.11**.
4. **Repaired Block-Number Lower & Upper Bounds (`Lemmas 3.2–3.3`, `Section 4`):**
   - Proves **Lemma 3.2** (`lem_3_2_blockNumber_le`) and **Lemma 3.3** (`lem_3_3_coverNum_le`)
     with the exact constant-function guard (`#bs(f) = 0 → N(f) = 1`) and repaired integer
     repetition count `ℓ = 2 * ⌈log₂ M⌉ + 2` (ensuring `(2 / 3)^ℓ · M ≤ 4 / 9 < 1 / 2` for all
     `M ≥ 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.CDMRS22BlockNumberAndSubcubeCoverCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtLeaves_pos dtComputeFn
  HasDTDepth Subcube SubcubePartition)
open PNP.KLMY21MonomialHittingSetLPAndMBS (assignZero assignOne assignOr setToAssign assignToSet)

/-! ## Section 1: Monochromatic Subcubes, Cover Number `N(f)`, & Proposition 2.8 -/

/-- A combinatorial Boolean subcube over `Fin n`, fixing the coordinates in `fixed` to the
Boolean values specified by `assign`. -/
structure BoolSubcube (n : ℕ) where
  -- Coordinates fixed by the subcube.
  fixed : Finset (Fin n)
  -- Target Boolean assignment on fixed coordinates.
  assign : Fin n → Bool

instance {n : ℕ} : DecidableEq (BoolSubcube n) := fun a b =>
  if h1 : a.fixed = b.fixed then
    if h2 : a.assign = b.assign then
      isTrue (by cases a; cases b; subst h1 h2; rfl)
    else isFalse (fun h => h2 (congrArg BoolSubcube.assign h))
  else isFalse (fun h => h1 (congrArg BoolSubcube.fixed h))

/-- Membership test for `x : Assignment n` in `c : BoolSubcube n`. -/
def BoolSubcube.mem {n : ℕ} (c : BoolSubcube n) (x : Assignment n) : Bool :=
  decide (∀ i ∈ c.fixed, x i = c.assign i)

/-- Equivalence characterization for `BoolSubcube.mem`. -/
@[simp] theorem BoolSubcube.mem_iff {n : ℕ} (c : BoolSubcube n) (x : Assignment n) :
    c.mem x = true ↔ ∀ i ∈ c.fixed, x i = c.assign i := by
  simp [BoolSubcube.mem]

/-- Convert a `BoolSubcube n` labeled with `val : Bool` into `DeterministicQueryLiftingCore.Subcube`. -/
noncomputable def BoolSubcube.toSubcube {n : ℕ} (c : BoolSubcube n) (val : Bool) : Subcube n Bool where
  fixed := c.fixed.toList
  fixed_nodup := c.fixed.nodup_toList
  assign := c.assign
  val := val

/-- `BoolSubcube.toSubcube` preserves membership identically. -/
theorem BoolSubcube.toSubcube_mem {n : ℕ} (c : BoolSubcube n) (val : Bool) (x : Assignment n) :
    (c.toSubcube val).mem x = c.mem x := by
  classical
  dsimp only [Subcube.mem, BoolSubcube.toSubcube, BoolSubcube.mem]
  by_cases h : ∀ i ∈ c.fixed, x i = c.assign i
  · have hall : (c.fixed.toList.all fun v => x v == c.assign v) = true :=
      List.all_eq_true.mpr fun v hv => beq_iff_eq.mpr (h v (Finset.mem_toList.mp hv))
    rw [hall, decide_eq_true h]
  · have hnot := h
    push Not at hnot
    obtain ⟨i, hi, hne⟩ := hnot
    have hall : (c.fixed.toList.all fun v => x v == c.assign v) = false :=
      List.all_eq_false.mpr ⟨i, Finset.mem_toList.mpr hi, by simp [hne]⟩
    rw [hall, decide_eq_false h]

/-- Convert a `DeterministicQueryLiftingCore.Subcube n Bool` back to a `BoolSubcube n`. -/
def BoolSubcube.ofSubcube {n : ℕ} (c : Subcube n Bool) : BoolSubcube n where
  fixed := c.fixed.toFinset
  assign := c.assign

/-- `BoolSubcube.ofSubcube` preserves membership identically. -/
theorem BoolSubcube.ofSubcube_mem {n : ℕ} (c : Subcube n Bool) (x : Assignment n) :
    (BoolSubcube.ofSubcube c).mem x = c.mem x := by
  classical
  dsimp only [BoolSubcube.mem, BoolSubcube.ofSubcube, Subcube.mem]
  by_cases h : ∀ i ∈ c.fixed.toFinset, x i = c.assign i
  · have hall : (c.fixed.all fun v => x v == c.assign v) = true :=
      List.all_eq_true.mpr fun v hv => beq_iff_eq.mpr (h v (List.mem_toFinset.mpr hv))
    rw [decide_eq_true h, hall]
  · have hnot := h
    push Not at hnot
    obtain ⟨i, hi, hne⟩ := hnot
    have hall : (c.fixed.all fun v => x v == c.assign v) = false :=
      List.all_eq_false.mpr ⟨i, List.mem_toFinset.mp hi, by simp [hne]⟩
    rw [decide_eq_false h, hall]

/-- Subcube `c` is `b`-monochromatic with respect to `f`. -/
def IsMonochromaticCube {n : ℕ} (b : Bool) (f : Assignment n → Bool) (c : BoolSubcube n) : Prop :=
  ∀ x : Assignment n, c.mem x = true → f x = b

/-- A list `C` of subcubes is a `b`-monochromatic cover of `f` if every cube in `C` is
`b`-monochromatic for `f` and every `x ∈ f⁻¹(b)` lies in some cube in `C`. -/
def IsSubcubeCover {n : ℕ} (b : Bool) (f : Assignment n → Bool) (C : List (BoolSubcube n)) : Prop :=
  (∀ c ∈ C, IsMonochromaticCube b f c) ∧ ∀ x : Assignment n, f x = b → ∃ c ∈ C, c.mem x = true

/-- Every Boolean function admits a trivial `b`-cover of size at most `2 ^ n` using point
subcubes. -/
theorem exists_trivial_subcubeCover {n : ℕ} (b : Bool) (f : Assignment n → Bool) :
    ∃ C : List (BoolSubcube n), IsSubcubeCover b f C ∧ C.length ≤ 2 ^ n := by
  classical
  let xs : List (Assignment n) := (Finset.univ.filter fun x : Assignment n => f x = b).toList
  let C : List (BoolSubcube n) := xs.map fun x => ⟨Finset.univ, x⟩
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    have hfy : f y = b := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    intro x hx
    have hxy : x = y := funext fun i => (BoolSubcube.mem_iff _ _).mp hx i (Finset.mem_univ i)
    exact hxy ▸ hfy
  · intro x hfx
    have hx : x ∈ xs := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)
    refine ⟨⟨Finset.univ, x⟩, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    simp
  · dsimp only [C, xs]
    rw [List.length_map, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)

/-- Zero-cover number `N₀(f)`: minimum size of a `false`-monochromatic subcube cover of `f`. -/
noncomputable def coverNum0 {n : ℕ} (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find (p := fun k => ∃ C : List (BoolSubcube n), IsSubcubeCover false f C ∧ C.length = k)
    (let ⟨C, hC, _⟩ := exists_trivial_subcubeCover false f; ⟨C.length, C, hC, rfl⟩)

/-- One-cover number `N₁(f)`: minimum size of a `true`-monochromatic subcube cover of `f`. -/
noncomputable def coverNum1 {n : ℕ} (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find (p := fun k => ∃ C : List (BoolSubcube n), IsSubcubeCover true f C ∧ C.length = k)
    (let ⟨C, hC, _⟩ := exists_trivial_subcubeCover true f; ⟨C.length, C, hC, rfl⟩)

/-- Total subcube cover number `N(f) = N₀(f) + N₁(f)`. -/
noncomputable def coverNum {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  coverNum0 f + coverNum1 f

/-- Witness extraction for `coverNum0 f`. -/
theorem coverNum0_spec {n : ℕ} (f : Assignment n → Bool) :
    ∃ C : List (BoolSubcube n), IsSubcubeCover false f C ∧ C.length = coverNum0 f := by
  classical
  exact Nat.find_spec
    (p := fun k => ∃ C : List (BoolSubcube n), IsSubcubeCover false f C ∧ C.length = k)
    (let ⟨C, hC, _⟩ := exists_trivial_subcubeCover false f; ⟨C.length, C, hC, rfl⟩)

/-- Witness extraction for `coverNum1 f`. -/
theorem coverNum1_spec {n : ℕ} (f : Assignment n → Bool) :
    ∃ C : List (BoolSubcube n), IsSubcubeCover true f C ∧ C.length = coverNum1 f := by
  classical
  exact Nat.find_spec
    (p := fun k => ∃ C : List (BoolSubcube n), IsSubcubeCover true f C ∧ C.length = k)
    (let ⟨C, hC, _⟩ := exists_trivial_subcubeCover true f; ⟨C.length, C, hC, rfl⟩)

/-- Upper bound criterion for `coverNum0 f`. -/
theorem coverNum0_le {n : ℕ} {f : Assignment n → Bool} {C : List (BoolSubcube n)}
    (hC : IsSubcubeCover false f C) : coverNum0 f ≤ C.length := by
  classical
  exact Nat.find_min'
    (p := fun k => ∃ C : List (BoolSubcube n), IsSubcubeCover false f C ∧ C.length = k)
    _ ⟨C, hC, rfl⟩

/-- Upper bound criterion for `coverNum1 f`. -/
theorem coverNum1_le {n : ℕ} {f : Assignment n → Bool} {C : List (BoolSubcube n)}
    (hC : IsSubcubeCover true f C) : coverNum1 f ≤ C.length := by
  classical
  exact Nat.find_min'
    (p := fun k => ∃ C : List (BoolSubcube n), IsSubcubeCover true f C ∧ C.length = k)
    _ ⟨C, hC, rfl⟩

/-- Every Boolean function has `coverNum0 f ≤ 2 ^ n` and `coverNum1 f ≤ 2 ^ n`. -/
theorem coverNum_le_two_pow {n : ℕ} (f : Assignment n → Bool) :
    coverNum0 f ≤ 2 ^ n ∧ coverNum1 f ≤ 2 ^ n := by
  obtain ⟨C0, hC0, hl0⟩ := exists_trivial_subcubeCover false f
  obtain ⟨C1, hC1, hl1⟩ := exists_trivial_subcubeCover true f
  exact ⟨(coverNum0_le hC0).trans hl0, (coverNum1_le hC1).trans hl1⟩

/-- Every Boolean function satisfies `1 ≤ coverNum f`. -/
theorem one_le_coverNum {n : ℕ} (f : Assignment n → Bool) : 1 ≤ coverNum f := by
  obtain ⟨C0, hC0, hl0⟩ := coverNum0_spec f
  obtain ⟨C1, hC1, hl1⟩ := coverNum1_spec f
  dsimp only [coverNum]
  cases hf : f (assignZero n)
  · obtain ⟨c, hc, _⟩ := hC0.2 (assignZero n) hf
    have hpos : 0 < C0.length := List.length_pos_of_mem hc
    omega
  · obtain ⟨c, hc, _⟩ := hC1.2 (assignZero n) hf
    have hpos : 0 < C1.length := List.length_pos_of_mem hc
    omega

/-- `coverNum0 f = 0` iff `f` is identically `true`. -/
theorem coverNum0_eq_zero_iff {n : ℕ} (f : Assignment n → Bool) :
    coverNum0 f = 0 ↔ ∀ x : Assignment n, f x = true := by
  constructor
  · intro h0 x
    obtain ⟨C0, hC0, hl0⟩ := coverNum0_spec f
    rw [h0] at hl0
    have hnil : C0 = [] := List.eq_nil_of_length_eq_zero hl0
    by_contra hne
    have hfx : f x = false := Bool.eq_false_iff.mpr hne
    obtain ⟨c, hc, _⟩ := hC0.2 x hfx
    rw [hnil] at hc
    exact absurd hc List.not_mem_nil
  · intro hall
    have hcov : IsSubcubeCover false f ([] : List (BoolSubcube n)) :=
      ⟨fun _ h => absurd h List.not_mem_nil, fun x hx => by rw [hall x] at hx; cases hx⟩
    exact Nat.le_zero.mp (coverNum0_le hcov)

/-- `coverNum1 f = 0` iff `f` is identically `false`. -/
theorem coverNum1_eq_zero_iff {n : ℕ} (f : Assignment n → Bool) :
    coverNum1 f = 0 ↔ ∀ x : Assignment n, f x = false := by
  constructor
  · intro h0 x
    obtain ⟨C1, hC1, hl1⟩ := coverNum1_spec f
    rw [h0] at hl1
    have hnil : C1 = [] := List.eq_nil_of_length_eq_zero hl1
    by_contra hne
    have hfx : f x = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨c, hc, _⟩ := hC1.2 x hfx
    rw [hnil] at hc
    exact absurd hc List.not_mem_nil
  · intro hall
    have hcov : IsSubcubeCover true f ([] : List (BoolSubcube n)) :=
      ⟨fun _ h => absurd h List.not_mem_nil, fun x hx => by rw [hall x] at hx; cases hx⟩
    exact Nat.le_zero.mp (coverNum1_le hcov)

/-- Constant functions have `coverNum f = 1`. -/
theorem coverNum_eq_one_of_const {n : ℕ} (f : Assignment n → Bool)
    (hconst : ∀ x y : Assignment n, f x = f y) : coverNum f = 1 := by
  cases hb : f (assignZero n)
  · have h1 : coverNum1 f = 0 := (coverNum1_eq_zero_iff f).mpr fun x => (hconst x (assignZero n)).trans hb
    have h0 : coverNum0 f ≤ 1 := by
      refine coverNum0_le (C := [⟨∅, assignZero n⟩]) ⟨fun c hc x _ => ?_, fun x _ => ?_⟩
      · rcases List.mem_singleton.mp hc with rfl
        exact (hconst x (assignZero n)).trans hb
      · exact ⟨⟨∅, assignZero n⟩, List.mem_singleton_self _, by simp⟩
    have hge := one_le_coverNum f
    dsimp only [coverNum] at hge ⊢
    omega
  · have h0 : coverNum0 f = 0 := (coverNum0_eq_zero_iff f).mpr fun x => (hconst x (assignZero n)).trans hb
    have h1 : coverNum1 f ≤ 1 := by
      refine coverNum1_le (C := [⟨∅, assignZero n⟩]) ⟨fun c hc x _ => ?_, fun x _ => ?_⟩
      · rcases List.mem_singleton.mp hc with rfl
        exact (hconst x (assignZero n)).trans hb
      · exact ⟨⟨∅, assignZero n⟩, List.mem_singleton_self _, by simp⟩
    have hge := one_le_coverNum f
    dsimp only [coverNum] at hge ⊢
    omega

/-- Predicate `HasDTSize f s`: `f` is computed by a deterministic `QueryDT` with at most `s` leaves. -/
def HasDTSize {n : ℕ} {α : Type} (f : Assignment n → α) (s : ℕ) : Prop :=
  ∃ t : QueryDT n α, dtLeaves t ≤ s ∧ dtComputeFn t f

/-- Deterministic decision tree size complexity `DSize^{dt}(f)`. -/
noncomputable def dSizeDT {n : ℕ} (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find (p := fun s => ∃ t : QueryDT n Bool, dtLeaves t = s ∧ dtComputeFn t f)
    ⟨dtLeaves (PNP.DeterministicQueryLiftingCore.fullQueryDT f),
      PNP.DeterministicQueryLiftingCore.fullQueryDT f, rfl,
      (PNP.DeterministicQueryLiftingCore.fullQueryDT_spec f).2⟩

/-- Witness extraction for `dSizeDT f`. -/
theorem dSizeDT_spec {n : ℕ} (f : Assignment n → Bool) :
    ∃ t : QueryDT n Bool, dtLeaves t = dSizeDT f ∧ dtComputeFn t f := by
  classical
  exact Nat.find_spec
    (p := fun s => ∃ t : QueryDT n Bool, dtLeaves t = s ∧ dtComputeFn t f)
    ⟨dtLeaves (PNP.DeterministicQueryLiftingCore.fullQueryDT f),
      PNP.DeterministicQueryLiftingCore.fullQueryDT f, rfl,
      (PNP.DeterministicQueryLiftingCore.fullQueryDT_spec f).2⟩

/-- Upper bound characterization for `dSizeDT f`. -/
theorem dSizeDT_le_iff {n : ℕ} (f : Assignment n → Bool) (s : ℕ) :
    dSizeDT f ≤ s ↔ HasDTSize f s := by
  classical
  constructor
  · intro hs
    obtain ⟨t, ht, hcomp⟩ := dSizeDT_spec f
    exact ⟨t, ht ▸ hs, hcomp⟩
  · rintro ⟨t, ht, hcomp⟩
    have hfind : dSizeDT f ≤ dtLeaves t := Nat.find_min'
      (p := fun k => ∃ t : QueryDT n Bool, dtLeaves t = k ∧ dtComputeFn t f)
      _ ⟨t, rfl, hcomp⟩
    exact hfind.trans ht

/-- Every Boolean function satisfies `1 ≤ dSizeDT f`. -/
theorem one_le_dSizeDT {n : ℕ} (f : Assignment n → Bool) : 1 ≤ dSizeDT f := by
  obtain ⟨t, ht, _⟩ := dSizeDT_spec f
  rw [← ht]
  exact dtLeaves_pos t

/-- Prune repeated coordinate queries along every root-to-leaf path of a `QueryDT`. -/
def pruneDT {n : ℕ} {α : Type} (known : Fin n → Option Bool) : QueryDT n α → QueryDT n α
  | .leaf v => .leaf v
  | .branch q k =>
      match known q with
      | some b => pruneDT known (k b)
      | none => .branch q fun b => pruneDT (Function.update known q (some b)) (k b)

/-- `pruneDT` preserves evaluation on every assignment consistent with `known`. -/
theorem pruneDT_eval {n : ℕ} {α : Type} (t : QueryDT n α) :
    ∀ (known : Fin n → Option Bool) (x : Assignment n),
      (∀ i b, known i = some b → x i = b) → (pruneDT known t).eval x = t.eval x := by
  induction t with
  | leaf _ => intro _ _ _; rfl
  | branch q k ih =>
      intro known x hcons
      cases hq : known q with
      | some b =>
          have hxb : x q = b := hcons q b hq
          simp only [pruneDT, hq, PNP.QueryTFNP.QueryDT.eval, hxb]
          exact ih b known x hcons
      | none =>
          simp only [pruneDT, hq, PNP.QueryTFNP.QueryDT.eval]
          refine ih (x q) (Function.update known q (some (x q))) x fun i b hi => ?_
          by_cases hiq : i = q
          · subst hiq; simp only [Function.update_self, Option.some.injEq] at hi; exact hi
          · simp only [Function.update_of_ne hiq] at hi; exact hcons i b hi

/-- `pruneDT` never increases leaf count `dtLeaves`. -/
theorem dtLeaves_pruneDT_le {n : ℕ} {α : Type} (t : QueryDT n α) :
    ∀ known : Fin n → Option Bool, dtLeaves (pruneDT known t) ≤ dtLeaves t := by
  induction t with
  | leaf _ => intro _; exact Nat.le_refl 1
  | branch q k ih =>
      intro known
      cases hq : known q with
      | some b =>
          simp only [pruneDT, hq]
          have hb := ih b known
          cases b <;> dsimp only [dtLeaves] <;> omega
      | none =>
          simp only [pruneDT, hq, dtLeaves]
          have hF := ih false (Function.update known q (some false))
          have hT := ih true (Function.update known q (some true))
          omega

/-- Predicate asserting that `t : QueryDT n α` queries only coordinates in `active` and never
repeats a coordinate along any root-to-leaf path. -/
def NoRepeatOn {n : ℕ} {α : Type} (active : Finset (Fin n)) : QueryDT n α → Prop
  | .leaf _ => True
  | .branch q k => q ∈ active ∧ ∀ b, NoRepeatOn (active.erase q) (k b)

/-- `pruneDT` produces a tree satisfying `NoRepeatOn active`. -/
theorem pruneDT_noRepeatOn {n : ℕ} {α : Type} (t : QueryDT n α) :
    ∀ (known : Fin n → Option Bool) (active : Finset (Fin n)),
      (∀ i, known i = none → i ∈ active) →
      NoRepeatOn active (pruneDT known t) := by
  induction t with
  | leaf _ => intro _ _ _; trivial
  | branch q k ih =>
      intro known active hact
      cases hq : known q with
      | some b =>
          simp only [pruneDT, hq]
          exact ih b known active hact
      | none =>
          simp only [pruneDT, hq, NoRepeatOn]
          refine ⟨hact q hq, fun b => ih b (Function.update known q (some b)) (active.erase q) ?_⟩
          intro i hi
          by_cases hiq : i = q
          · subst hiq; simp at hi
          · rw [Function.update_of_ne hiq] at hi
            exact Finset.mem_erase.mpr ⟨hiq, hact i hi⟩

-- Clean Finset-backed root-to-leaf subcube extraction for `NoRepeatOn`.
private def treeToBoolCubesAux {n : ℕ} :
    QueryDT n Bool → Finset (Fin n) → (Fin n → Bool) → List (BoolSubcube n × Bool)
  | .leaf b, fixed, assign => [(⟨fixed, assign⟩, b)]
  | .branch q k, fixed, assign =>
      treeToBoolCubesAux (k false) (insert q fixed) (Function.update assign q false) ++
      treeToBoolCubesAux (k true) (insert q fixed) (Function.update assign q true)

private theorem treeToBoolCubesAux_length {n : ℕ} (t : QueryDT n Bool)
    (fixed : Finset (Fin n)) (assign : Fin n → Bool) :
    (treeToBoolCubesAux t fixed assign).length = dtLeaves t := by
  induction t generalizing fixed assign with
  | leaf _ => rfl
  | branch q k ih =>
      simp only [treeToBoolCubesAux, List.length_append, dtLeaves]
      rw [ih false, ih true]

private theorem treeToBoolCubesAux_spec {n : ℕ} (t : QueryDT n Bool)
    (active fixed : Finset (Fin n)) (hdisj : Disjoint active fixed) (hno : NoRepeatOn active t)
    (assign : Fin n → Bool) :
    (∀ p ∈ treeToBoolCubesAux t fixed assign,
      fixed ⊆ p.1.fixed ∧ (∀ j ∈ fixed, p.1.assign j = assign j) ∧
      (∀ x : Assignment n, (∀ i ∈ fixed, x i = assign i) → p.1.mem x = true → t.eval x = p.2)) ∧
    ∀ x : Assignment n, (∀ i ∈ fixed, x i = assign i) →
      ((treeToBoolCubesAux t fixed assign).filter fun p => p.1.mem x).length = 1 := by
  induction t generalizing active fixed assign with
  | leaf b =>
      refine ⟨fun p hp => ?_, fun x hx => ?_⟩
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨Finset.Subset.refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩
      · simp only [treeToBoolCubesAux, List.filter_cons, BoolSubcube.mem,
          List.filter_nil, List.length_nil]
        rw [decide_eq_true hx]
        rfl
  | branch q k ih =>
      obtain ⟨hq_act, hk_no⟩ := hno
      have hq_not_fix : q ∉ fixed := fun hq => Finset.disjoint_left.mp hdisj hq_act hq
      have hdisj' : Disjoint (active.erase q) (insert q fixed) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        rcases Finset.mem_erase.mp hi with ⟨hine, hi_act⟩
        rcases Finset.mem_insert.mp hi' with rfl | hi_fix
        · exact hine rfl
        · exact Finset.disjoint_left.mp hdisj hi_act hi_fix
      have ihF := ih false (active.erase q) (insert q fixed) hdisj' (hk_no false)
        (Function.update assign q false)
      have ihT := ih true (active.erase q) (insert q fixed) hdisj' (hk_no true)
        (Function.update assign q true)
      have hag_upd : ∀ (b : Bool) (x : Assignment n),
          (∀ i ∈ fixed, x i = assign i) → x q = b →
          ∀ i ∈ insert q fixed, x i = Function.update assign q b i := by
        intro b x hx hxb i hi
        rcases Finset.mem_insert.mp hi with rfl | hif
        · simpa using hxb
        · have hine : i ≠ q := fun h => hq_not_fix (h ▸ hif)
          rw [Function.update_of_ne hine]
          exact hx i hif
      constructor
      · intro p hp
        rcases List.mem_append.mp hp with hpF | hpT
        · obtain ⟨hsub, hassign, heval⟩ := ihF.1 p hpF
          refine ⟨(Finset.subset_insert q fixed).trans hsub, fun j hj => ?_, fun x hx hpm => ?_⟩
          · have hjq : j ≠ q := fun h => hq_not_fix (h ▸ hj)
            rw [hassign j (Finset.mem_insert_of_mem hj), Function.update_of_ne hjq]
          · have hxq : x q = false := by
              have hqmem : q ∈ p.1.fixed := hsub (Finset.mem_insert_self q fixed)
              have hqeq := (BoolSubcube.mem_iff p.1 x).mp hpm q hqmem
              rw [hassign q (Finset.mem_insert_self q fixed)] at hqeq
              simpa using hqeq
            dsimp only [PNP.QueryTFNP.QueryDT.eval]
            rw [hxq]
            exact heval x (hag_upd false x hx hxq) hpm
        · obtain ⟨hsub, hassign, heval⟩ := ihT.1 p hpT
          refine ⟨(Finset.subset_insert q fixed).trans hsub, fun j hj => ?_, fun x hx hpm => ?_⟩
          · have hjq : j ≠ q := fun h => hq_not_fix (h ▸ hj)
            rw [hassign j (Finset.mem_insert_of_mem hj), Function.update_of_ne hjq]
          · have hxq : x q = true := by
              have hqmem : q ∈ p.1.fixed := hsub (Finset.mem_insert_self q fixed)
              have hqeq := (BoolSubcube.mem_iff p.1 x).mp hpm q hqmem
              rw [hassign q (Finset.mem_insert_self q fixed)] at hqeq
              simpa using hqeq
            dsimp only [PNP.QueryTFNP.QueryDT.eval]
            rw [hxq]
            exact heval x (hag_upd true x hx hxq) hpm
      · intro x hx
        simp only [treeToBoolCubesAux, List.filter_append, List.length_append]
        have hzero : ∀ (L : List (BoolSubcube n × Bool)) (b : Bool),
            (∀ p ∈ L, insert q fixed ⊆ p.1.fixed ∧ p.1.assign q = b) →
            x q = !b → (L.filter fun p => p.1.mem x).length = 0 := by
          intro L b hL hxb
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp
          have hp_spec := hL p hp
          intro hmem
          have hqx := (BoolSubcube.mem_iff p.1 x).mp hmem q (hp_spec.1 (Finset.mem_insert_self _ _))
          rw [hp_spec.2, hxb] at hqx
          cases b <;> cases hqx
        cases hxq : x q
        · have hT0 := hzero (treeToBoolCubesAux (k true) (insert q fixed)
            (Function.update assign q true)) true
            (fun p hp => let h := ihT.1 p hp; ⟨h.1, by simpa using h.2.1 q (Finset.mem_insert_self _ _)⟩)
            (by simp [hxq])
          rw [hT0, Nat.add_zero]
          exact ihF.2 x (hag_upd false x hx hxq)
        · have hF0 := hzero (treeToBoolCubesAux (k false) (insert q fixed)
            (Function.update assign q false)) false
            (fun p hp => let h := ihF.1 p hp; ⟨h.1, by simpa using h.2.1 q (Finset.mem_insert_self _ _)⟩)
            (by simp [hxq])
          rw [hF0, Nat.zero_add]
          exact ihT.2 x (hag_upd true x hx hxq)

/-- Convert any deterministic `QueryDT n Bool` computing `f` into a `SubcubePartition f` of
size at most `dtLeaves t`. -/
noncomputable def queryDTToSubcubePartition {n : ℕ} (f : Assignment n → Bool) (t : QueryDT n Bool)
    (ht : dtComputeFn t f) : SubcubePartition f :=
  let t' := pruneDT (fun _ => none) t
  let pairs := treeToBoolCubesAux t' ∅ (fun _ => false)
  have hno : NoRepeatOn Finset.univ t' := pruneDT_noRepeatOn t _ _ fun _ _ => Finset.mem_univ _
  have hspec := treeToBoolCubesAux_spec t' Finset.univ ∅ (Finset.disjoint_empty_right _) hno (fun _ => false)
  have hev' : ∀ x, t'.eval x = f x := fun x =>
    (pruneDT_eval t (fun _ => none) x fun _ _ h => by cases h).trans (ht x)
  { cubes := pairs.map fun p => p.1.toSubcube p.2
    unique := fun z => by
      have hlen : ((pairs.map fun p => p.1.toSubcube p.2).filter fun c => c.mem z).length =
          (pairs.filter fun p => p.1.mem z).length := by
        clear hspec hev' hno
        induction pairs with
        | nil => rfl
        | cons p ps ih =>
            simp only [List.map_cons, List.filter_cons, BoolSubcube.toSubcube_mem]
            cases hp : p.1.mem z <;> simp [hp, ih]
      rw [hlen]
      exact hspec.2 z fun _ h => absurd h (Finset.notMem_empty _)
    monochromatic := fun c hc z hmem => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      rw [BoolSubcube.toSubcube_mem] at hmem
      have h1 := (hspec.1 p hp).2.2 z (fun _ h => absurd h (Finset.notMem_empty _)) hmem
      rw [← hev' z, h1]
      rfl }

/-- Size of `queryDTToSubcubePartition f t ht` is at most `dtLeaves t`. -/
theorem queryDTToSubcubePartition_size_le {n : ℕ} (f : Assignment n → Bool) (t : QueryDT n Bool)
    (ht : dtComputeFn t f) : (queryDTToSubcubePartition f t ht).size ≤ dtLeaves t := by
  dsimp only [SubcubePartition.size, queryDTToSubcubePartition]
  rw [List.length_map, treeToBoolCubesAux_length]
  exact dtLeaves_pruneDT_le t _

/-- **Proposition 2.8 (`prop_2_8_coverNum_le_dSizeDT`):**
For every Boolean function `f : {0, 1}^n → Bool`, `N(f) ≤ DSize^{dt}(f)` (and every `t` computing
`f` induces `0`- and `1`-covers of total size at most `dtLeaves t`). -/
theorem prop_2_8_coverNum_le_dSizeDT {n : ℕ} (f : Assignment n → Bool) :
    coverNum f ≤ dSizeDT f := by
  obtain ⟨t, hleaves, hcomp⟩ := dSizeDT_spec f
  let t' := pruneDT (fun _ => none) t
  let pairs := treeToBoolCubesAux t' ∅ (fun _ => false)
  have hno : NoRepeatOn Finset.univ t' := pruneDT_noRepeatOn t _ _ fun _ _ => Finset.mem_univ _
  have hspec := treeToBoolCubesAux_spec t' Finset.univ ∅ (Finset.disjoint_empty_right _) hno (fun _ => false)
  have hev' : ∀ x, t'.eval x = f x := fun x =>
    (pruneDT_eval t (fun _ => none) x fun _ _ h => by cases h).trans (hcomp x)
  let C0 : List (BoolSubcube n) := (pairs.filter fun p => !p.2).map Prod.fst
  let C1 : List (BoolSubcube n) := (pairs.filter fun p => p.2).map Prod.fst
  have hC0 : IsSubcubeCover false f C0 := by
    refine ⟨fun c hc x hmem => ?_, fun x hx => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hp_in, hp_val⟩ := List.mem_filter.mp hp
      have hp_false : p.2 = false := by cases h : p.2 <;> simp [h] at hp_val ⊢
      have he := (hspec.1 p hp_in).2.2 x (fun _ h => absurd h (Finset.notMem_empty _)) hmem
      rw [← hev' x, he, hp_false]
    · have hlen := hspec.2 x fun _ h => absurd h (Finset.notMem_empty _)
      change (pairs.filter fun p => p.1.mem x).length = 1 at hlen
      have hex : ∃ p ∈ pairs, p.1.mem x = true := by
        have hpos : 0 < (pairs.filter fun p => p.1.mem x).length := by omega
        obtain ⟨p, hp⟩ := List.length_pos_iff_exists_mem.mp hpos
        exact ⟨p, (List.mem_filter.mp hp).1, (List.mem_filter.mp hp).2⟩
      obtain ⟨p, hp_in, hp_mem⟩ := hex
      have he := (hspec.1 p hp_in).2.2 x (fun _ h => absurd h (Finset.notMem_empty _)) hp_mem
      have hp_false : p.2 = false := by rw [← he, hev' x, hx]
      refine ⟨p.1, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_in, by simp [hp_false]⟩, rfl⟩, hp_mem⟩
  have hC1 : IsSubcubeCover true f C1 := by
    refine ⟨fun c hc x hmem => ?_, fun x hx => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hp_in, hp_val⟩ := List.mem_filter.mp hp
      have he := (hspec.1 p hp_in).2.2 x (fun _ h => absurd h (Finset.notMem_empty _)) hmem
      rw [← hev' x, he, hp_val]
    · have hlen := hspec.2 x fun _ h => absurd h (Finset.notMem_empty _)
      change (pairs.filter fun p => p.1.mem x).length = 1 at hlen
      have hex : ∃ p ∈ pairs, p.1.mem x = true := by
        have hpos : 0 < (pairs.filter fun p => p.1.mem x).length := by omega
        obtain ⟨p, hp⟩ := List.length_pos_iff_exists_mem.mp hpos
        exact ⟨p, (List.mem_filter.mp hp).1, (List.mem_filter.mp hp).2⟩
      obtain ⟨p, hp_in, hp_mem⟩ := hex
      have he := (hspec.1 p hp_in).2.2 x (fun _ h => absurd h (Finset.notMem_empty _)) hp_mem
      have hp_true : p.2 = true := by rw [← he, hev' x, hx]
      refine ⟨p.1, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_in, hp_true⟩, rfl⟩, hp_mem⟩
  have hsum : C0.length + C1.length = pairs.length := by
    dsimp only [C0, C1]
    rw [List.length_map, List.length_map]
    clear hC0 hC1 hspec hev' hno
    induction pairs with
    | nil => simp
    | cons p ps ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p.2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  have hpairs : pairs.length ≤ dtLeaves t := by
    dsimp only [pairs]; rw [treeToBoolCubesAux_length]; exact dtLeaves_pruneDT_le t _
  have h0 := coverNum0_le hC0
  have h1 := coverNum1_le hC1
  dsimp only [coverNum]
  omega

/-! ## Section 2: Inline Ehrenfeucht–Haussler (1989) Theorem (`Theorem 2.9`) -/

/-- Decision-tree rank (`dtRank`) in the sense of Ehrenfeucht and Haussler (1989): leaves have
rank `0`; an internal node takes `r + 1` when both children have rank `r`, and `max r₀ r₁`
otherwise. -/
def dtRank {n : ℕ} {α : Type} : QueryDT n α → ℕ
  | .leaf _ => 0
  | .branch _ k =>
      let r0 := dtRank (k false)
      let r1 := dtRank (k true)
      if r0 = r1 then r0 + 1 else max r0 r1

/-- Prefix sum of binomial coefficients `∑_{j ≤ r} C(m, j)`. -/
def binomSum (m r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r + 1), Nat.choose m j

/-- Monotonicity of `binomSum` in the rank bound `r`. -/
theorem binomSum_mono_right (m : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : binomSum m r₁ ≤ binomSum m r₂ := by
  dsimp only [binomSum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- Pascal recurrence for `binomSum`: `binomSum (m + 1) (r + 1) = binomSum m r + binomSum m (r + 1)`. -/
theorem binomSum_succ_succ (m r : ℕ) :
    binomSum (m + 1) (r + 1) = binomSum m r + binomSum m (r + 1) := by
  dsimp only [binomSum]
  rw [Finset.sum_range_succ' (fun j => Nat.choose (m + 1) j) (r + 1)]
  simp only [Nat.choose_zero_right]
  have hpas : ∑ j ∈ Finset.range (r + 1), Nat.choose (m + 1) (j + 1) =
      ∑ j ∈ Finset.range (r + 1), (Nat.choose m j + Nat.choose m (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Nat.choose_succ_succ m j
  rw [hpas, Finset.sum_add_distrib]
  have hshift : (∑ j ∈ Finset.range (r + 1), Nat.choose m (j + 1)) + 1 =
      ∑ j ∈ Finset.range (r + 1 + 1), Nat.choose m j := by
    rw [Finset.sum_range_succ' (fun j => Nat.choose m j) (r + 1), Nat.choose_zero_right]
  omega

/-- **Ehrenfeucht–Haussler Lemma 1 (`eh89_lemma_1_dtLeaves_le_binomSum`):**
Any irredundant decision tree `t` querying only coordinates from `active` has at most
`∑_{j ≤ dtRank t} C(|active|, j)` leaves. -/
theorem eh89_lemma_1_dtLeaves_le_binomSum {n : ℕ} {α : Type} :
    ∀ (t : QueryDT n α) (active : Finset (Fin n)),
      NoRepeatOn active t → dtLeaves t ≤ binomSum active.card (dtRank t)
  | .leaf _, active, _ => by
      simp [dtLeaves, dtRank, binomSum]
  | .branch q k, active, hno => by
      obtain ⟨hq, hk⟩ := hno
      have hcard : active.card = (active.erase q).card + 1 := (Finset.card_erase_add_one hq).symm
      have hF := eh89_lemma_1_dtLeaves_le_binomSum (k false) (active.erase q) (hk false)
      have hT := eh89_lemma_1_dtLeaves_le_binomSum (k true) (active.erase q) (hk true)
      dsimp only [dtLeaves, dtRank]
      rw [hcard]
      set m := (active.erase q).card
      set r0 := dtRank (k false)
      set r1 := dtRank (k true)
      by_cases heq : r0 = r1
      · simp only [heq, ↓reduceIte]
        rw [binomSum_succ_succ m r1]
        have hmono := binomSum_mono_right m (by omega : r1 ≤ r1 + 1)
        have hF1 : dtLeaves (k false) ≤ binomSum m r1 := by simpa [heq] using hF
        omega
      · simp only [heq, ↓reduceIte]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hmax : max r0 r1 = r1 := Nat.max_eq_right (le_of_lt hlt)
          rw [hmax]
          obtain ⟨r', hr'⟩ : ∃ r', r1 = r' + 1 := ⟨r1 - 1, by omega⟩
          rw [hr', binomSum_succ_succ m r']
          have h0' : r0 ≤ r' := by omega
          have hmono := binomSum_mono_right m h0'
          have hT1 : dtLeaves (k true) ≤ binomSum m (r' + 1) := by simpa [hr'] using hT
          omega
        · have hmax : max r0 r1 = r0 := Nat.max_eq_left (le_of_lt hgt)
          rw [hmax]
          obtain ⟨r', hr'⟩ : ∃ r', r0 = r' + 1 := ⟨r0 - 1, by omega⟩
          rw [hr', binomSum_succ_succ m r']
          have h1' : r1 ≤ r' := by omega
          have hmono := binomSum_mono_right m h1'
          have hF1 : dtLeaves (k false) ≤ binomSum m (r' + 1) := by simpa [hr'] using hF
          omega

/-- Elementary polynomial bound `∑_{j ≤ r} C(m, j) ≤ (m + 1) ^ r`. -/
theorem binomSum_le_pow (m r : ℕ) : binomSum m r ≤ (m + 1) ^ r := by
  have hchoose : ∀ j : ℕ, Nat.choose m j ≤ m ^ j := fun j => by
    have h1 := Nat.choose_le_descFactorial m j
    have h2 := Nat.descFactorial_le_pow m j
    exact h1.trans h2
  have hgeom : ∀ r' : ℕ, (∑ j ∈ Finset.range (r' + 1), m ^ j) ≤ (m + 1) ^ r' := by
    intro r'
    induction r' with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ' (fun j => m ^ j) (k + 1), pow_zero]
        have hmul : ∑ j ∈ Finset.range (k + 1), m ^ (j + 1) =
            m * ∑ j ∈ Finset.range (k + 1), m ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        rw [hmul, pow_succ']
        have h1 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos m)
        have h2 := Nat.mul_le_mul_left m ih
        nlinarith
  calc binomSum m r
      ≤ ∑ j ∈ Finset.range (r + 1), m ^ j := Finset.sum_le_sum fun j _ => hchoose j
    _ ≤ (m + 1) ^ r := hgeom r

/-- Restriction agreement predicate: `x` agrees with `ρ` on all coordinates outside `active`. -/
def CubeAgree {n : ℕ} (active : Finset (Fin n)) (ρ x : Assignment n) : Prop :=
  ∀ i : Fin n, i ∉ active → x i = ρ i

instance decidableCubeAgree {n : ℕ} (active : Finset (Fin n)) (ρ x : Assignment n) :
    Decidable (CubeAgree active ρ x) :=
  decidable_of_iff (∀ i : Fin n, i ∉ active → x i = ρ i) Iff.rfl

/-- Cover invariant on the subcube `(active, ρ)`: every cube in `C` only constrains variables in
`active` and is `b`-monochromatic on `{x | CubeAgree active ρ x}`, and every `b`-input in that
subcube lies in some cube of `C`. -/
def IsCoverOn {n : ℕ} (active : Finset (Fin n)) (ρ : Fin n → Bool) (b : Bool)
    (f : Assignment n → Bool) (C : List (BoolSubcube n)) : Prop :=
  (∀ c ∈ C, c.fixed ⊆ active ∧ ∀ x : Assignment n, CubeAgree active ρ x → c.mem x = true → f x = b) ∧
  (∀ x : Assignment n, CubeAgree active ρ x → f x = b → ∃ c ∈ C, c.mem x = true)

-- Count assignments agreeing with `g` on `S`.
private theorem card_agree_on {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Bool) :
    ((Finset.univ : Finset (Assignment n)).filter fun x => ∀ i ∈ S, x i = g i).card =
      2 ^ (n - S.card) := by
  classical
  let e : {x : Assignment n // ∀ i ∈ S, x i = g i} ≃ (↥(Sᶜ) → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ S then g i else y ⟨i, Finset.mem_compl.mpr hi⟩, fun i hi => by
          simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ S
        · simp [hi, hx i hi]
        · simp [hi]
      right_inv := fun y => by
        funext ⟨i, hi⟩
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hnot] }
  have h1 : ((Finset.univ : Finset (Assignment n)).filter fun x => ∀ i ∈ S, x i = g i).card =
      Fintype.card {x : Assignment n // ∀ i ∈ S, x i = g i} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    Fintype.card_bool, Fintype.card_fin]

-- Count assignments in `(active, ρ)` satisfying `c.mem`.
private theorem card_cubeAgree_mem {n : ℕ} (active : Finset (Fin n)) (ρ : Fin n → Bool)
    (c : BoolSubcube n) (hc : c.fixed ⊆ active) :
    ((Finset.univ : Finset (Assignment n)).filter fun x =>
      CubeAgree active ρ x ∧ c.mem x = true).card = 2 ^ (active.card - c.fixed.card) := by
  classical
  let S := activeᶜ ∪ c.fixed
  let g : Fin n → Bool := fun i => if i ∈ activeᶜ then ρ i else c.assign i
  have hdisj : Disjoint activeᶜ c.fixed := Finset.disjoint_left.mpr fun i hi hfc =>
    (Finset.mem_compl.mp hi) (hc hfc)
  have hS_card : S.card = (n - active.card) + c.fixed.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Fintype.card_fin]
  have hact_le : active.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ active
  have hc_le : c.fixed.card ≤ active.card := Finset.card_le_card hc
  have hfilt : (Finset.univ.filter fun x : Assignment n => CubeAgree active ρ x ∧ c.mem x = true) =
      Finset.univ.filter fun x : Assignment n => ∀ i ∈ S, x i = g i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CubeAgree, BoolSubcube.mem_iff, S, g]
    constructor
    · rintro ⟨hag, hmem⟩ i hi
      rcases Finset.mem_union.mp hi with hi' | hi'
      · simp only [hi', ↓reduceIte]
        exact hag i (Finset.mem_compl.mp hi')
      · have hnot : i ∉ activeᶜ := fun h => Finset.disjoint_left.mp hdisj h hi'
        simp only [hnot, ↓reduceIte]
        exact hmem i hi'
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i ∈ activeᶜ := Finset.mem_compl.mpr hi
        have eq := h i (Finset.mem_union_left _ hi')
        simpa [hi'] using eq
      · have hnot : i ∉ activeᶜ := fun h => Finset.disjoint_left.mp hdisj h hi
        have eq := h i (Finset.mem_union_right _ hi)
        simpa [hnot] using eq
  rw [hfilt, card_agree_on S g, hS_card]
  congr 1
  omega

-- Total number of assignments agreeing with `(active, ρ)` is `2 ^ active.card`.
private theorem card_cubeAgree {n : ℕ} (active : Finset (Fin n)) (ρ : Fin n → Bool) :
    ((Finset.univ : Finset (Assignment n)).filter fun x => CubeAgree active ρ x).card =
      2 ^ active.card := by
  have h := card_cubeAgree_mem active ρ ⟨∅, ρ⟩ (Finset.empty_subset _)
  simpa using h

-- Multiplicative step counter `multSteps D k`: number of `k ↦ k - ⌈k / D⌉` steps to reach `0`.
private def multSteps (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if _hD : D = 0 then 0
      else
        let step := (k + 1 + D - 1) / D
        multSteps D ((k + 1) - step) + 1
termination_by k => k
decreasing_by
  have hpos : 0 < D := Nat.pos_of_ne_zero _hD
  have hstep : 1 ≤ (k + 1 + D - 1) / D := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  omega

private theorem multSteps_step_eq {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    multSteps D k = multSteps D (k - (k + D - 1) / D) + 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  conv_lhs => rw [multSteps]
  simp [Nat.ne_of_gt hD]

private theorem multSteps_mono (D : ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    multSteps D k₁ ≤ multSteps D k₂ := by
  induction k₂ using Nat.strong_induction_on generalizing k₁ with
  | h k₂ ih =>
      rcases Nat.eq_zero_or_pos k₁ with rfl | hk1
      · simp [multSteps]
      · have hk2 : 1 ≤ k₂ := Nat.le_trans hk1 hle
        by_cases hD0 : D = 0
        · subst hD0
          obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
          obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk2)
          simp [multSteps]
        · have hD : 1 ≤ D := Nat.pos_of_ne_zero hD0
          rw [multSteps_step_eq hD hk1, multSteps_step_eq hD hk2]
          have hstep2 : 1 ≤ (k₂ + D - 1) / D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
          have hsub_le : k₁ - (k₁ + D - 1) / D ≤ k₂ - (k₂ + D - 1) / D := by
            set s₁ := (k₁ + D - 1) / D
            set s₂ := (k₂ + D - 1) / D
            by_contra hlt
            have hgt : k₂ - s₂ + 1 ≤ k₁ - s₁ := by omega
            have hdiff : s₂ - s₁ ≥ k₂ - k₁ + 1 := by omega
            have hl1 : s₁ * D + D > k₁ + D - 1 := by
              have hmod := Nat.div_add_mod (k₁ + D - 1) D
              have hltm := Nat.mod_lt (k₁ + D - 1) hD
              change D * s₁ + (k₁ + D - 1) % D = k₁ + D - 1 at hmod
              rw [Nat.mul_comm D s₁] at hmod
              omega
            have hu2 : s₂ * D ≤ k₂ + D - 1 := by
              have hmod := Nat.div_add_mod (k₂ + D - 1) D
              change D * s₂ + (k₂ + D - 1) % D = k₂ + D - 1 at hmod
              rw [Nat.mul_comm D s₂] at hmod
              omega
            have hmul : (s₂ - s₁) * D ≤ k₂ - k₁ + D - 1 := by
              rw [Nat.sub_mul]
              omega
            have hbig : (k₂ - k₁ + 1) * D ≤ (s₂ - s₁) * D := Nat.mul_le_mul_right D hdiff
            rw [Nat.add_mul, Nat.one_mul] at hbig
            have hmulk : k₂ - k₁ ≤ (k₂ - k₁) * D := Nat.le_mul_of_pos_right _ hD
            omega
          exact Nat.add_le_add_right (ih (k₂ - (k₂ + D - 1) / D) (by omega) hsub_le) 1

private theorem multSteps_shrink_le {D d k : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) (hk : 1 ≤ k) :
    multSteps D (k - (k + d - 1) / d) + 1 ≤ multSteps D k := by
  have hD : 1 ≤ D := hd.trans hdD
  rw [multSteps_step_eq hD hk]
  have hk_le_d : k ≤ ((k + d - 1) / d) * d := by
    have hmod := Nat.div_add_mod (k + d - 1) d
    have hltm := Nat.mod_lt (k + d - 1) hd
    rw [Nat.mul_comm d _] at hmod
    omega
  have hk_le_D : k ≤ ((k + d - 1) / d) * D := hk_le_d.trans (Nat.mul_le_mul_left _ hdD)
  have hdiv : (k + D - 1) / D ≤ (k + d - 1) / d := by
    set q := (k + d - 1) / d
    have hle1 : k + D - 1 ≤ q * D + (D - 1) := by omega
    have h1 : (k + D - 1) / D ≤ (q * D + (D - 1)) / D := Nat.div_le_div_right hle1
    have hlt2 : ((q * D + (D - 1)) / D) * D ≤ q * D + (D - 1) := Nat.div_mul_le_self _ D
    have hlt_q : (q * D + (D - 1)) / D < q + 1 := by
      refine (Nat.div_lt_iff_lt_mul hD).mpr ?_
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  exact Nat.add_le_add_right (multSteps_mono D (Nat.sub_le_sub_left hdiv k)) 1

private theorem two_mul_pow_le_succ_pow (m : ℕ) : 2 * m ^ (m + 1) ≤ (m + 1) ^ (m + 1) := by
  have hbern : ∀ k : ℕ, 1 ≤ k → m ^ k + k * m ^ (k - 1) ≤ (m + 1) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
        rcases r with _ | r
        · simp
        · have ihr := ih (Nat.succ_pos _)
          rw [Nat.succ_sub_one] at ihr ⊢
          calc m ^ (r + 2) + (r + 2) * m ^ (r + 1)
              = (m ^ (r + 1) + (r + 1) * m ^ r) * m + m ^ (r + 1) := by ring
            _ ≤ (m + 1) ^ (r + 1) * m + (m + 1) ^ (r + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_right m ihr) (Nat.pow_le_pow_left (Nat.le_succ m) _)
            _ = (m + 1) ^ (r + 2) := by ring
  have h1 := hbern (m + 1) (Nat.succ_pos m)
  rw [Nat.add_sub_cancel] at h1
  have h2 : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.le_succ m)
  omega

private theorem multSteps_le_mul_log (D : ℕ) (hD : 1 ≤ D) :
    ∀ k : ℕ, 1 ≤ k → multSteps D k ≤ D * (Nat.log 2 k + 1) := by
  let stepFn : ℕ → ℕ := fun x => if x = 0 then 0 else x - (x + D - 1) / D
  have hstep_mul : ∀ x : ℕ, D * stepFn x ≤ (D - 1) * x := fun x => by
    dsimp only [stepFn]
    split_ifs with hx
    · subst hx; simp
    · have hxpos : 1 ≤ x := Nat.pos_of_ne_zero hx
      have hceil : x ≤ D * ((x + D - 1) / D) := by
        have hrem : x + D - 1 < D * ((x + D - 1) / D) + D := by
          rw [mul_comm]; exact Nat.lt_div_mul_add hD
        omega
      have hle : (x + D - 1) / D ≤ x := by
        have hxxD : x ≤ x * D := Nat.le_mul_of_pos_right x hD
        have := Nat.div_le_div_right (c := D) (by omega : x + D - 1 ≤ x * D + (D - 1))
        have hmod : (x * D + (D - 1)) / D = x := by
          rw [Nat.mul_comm x D, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        exact this.trans_eq hmod
      zify [hD, hle]
      nlinarith
  have hiter_mul : ∀ t x : ℕ, D ^ t * (stepFn^[t] x) ≤ (D - 1) ^ t * x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
        intro x
        rw [Function.iterate_succ_apply', pow_succ, pow_succ]
        calc D ^ t * D * stepFn (stepFn^[t] x)
            = D ^ t * (D * stepFn (stepFn^[t] x)) := by ring
          _ ≤ D ^ t * ((D - 1) * stepFn^[t] x) := Nat.mul_le_mul_left _ (hstep_mul _)
          _ = (D - 1) * (D ^ t * stepFn^[t] x) := by ring
          _ ≤ (D - 1) * ((D - 1) ^ t * x) := Nat.mul_le_mul_left _ (ih x)
          _ = (D - 1) ^ t * (D - 1) * x := by ring
  have hhalf : ∀ x : ℕ, 2 * (stepFn^[D] x) ≤ x := fun x => by
    have hpow := hiter_mul D x
    have h2 : 2 * (D - 1) ^ D ≤ D ^ D := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hD)
      rw [hm]
      simpa using two_mul_pow_le_succ_pow m
    have hDpos : 0 < D ^ D := Nat.pow_pos hD
    have hcmp : D ^ D * (2 * (stepFn^[D] x)) ≤ D ^ D * x := by
      calc D ^ D * (2 * (stepFn^[D] x))
          = 2 * (D ^ D * (stepFn^[D] x)) := by ring
        _ ≤ 2 * ((D - 1) ^ D * x) := Nat.mul_le_mul_left 2 hpow
        _ = (2 * (D - 1) ^ D) * x := by ring
        _ ≤ D ^ D * x := Nat.mul_le_mul_right x h2
    exact Nat.le_of_mul_le_mul_left hcmp hDpos
  have hmult_stepFn : ∀ t x : ℕ, multSteps D x ≤ t + multSteps D (stepFn^[t] x) := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
        intro x
        rw [Function.iterate_succ_apply]
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · simp [stepFn, multSteps]
        · have h1 := ih (stepFn x)
          have h2 : multSteps D x = multSteps D (stepFn x) + 1 := by
            rw [multSteps_step_eq hD hx]
            simp [stepFn, Nat.ne_of_gt hx]
          omega
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        rw [multSteps_step_eq hD (le_refl 1)]
        have hstep1 : 1 - (1 + D - 1) / D = 0 := by
          have : 1 ≤ (1 + D - 1) / D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
          omega
        rw [hstep1]
        simp [multSteps]
        exact hD
      · have hk2 : 2 ≤ k := by omega
        have hD_step := hmult_stepFn D k
        set k' := stepFn^[D] k
        rcases Nat.eq_zero_or_pos k' with hk0 | hk'pos
        · rw [hk0] at hD_step
          simp only [multSteps, Nat.add_zero] at hD_step
          exact hD_step.trans (Nat.le_mul_of_pos_right D (Nat.succ_pos _))
        · have hk'_half : k' ≤ k / 2 := by
            have := hhalf k
            omega
          have hk'_lt : k' < k := by omega
          have ih' := ih k' hk'_lt hk'pos
          have hlog : Nat.log 2 k' + 1 ≤ Nat.log 2 k := by
            refine (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ?_
            rw [pow_succ']
            have hpw : 2 ^ Nat.log 2 k' ≤ k' := Nat.pow_log_le_self 2 (Nat.ne_of_gt hk'pos)
            have hh := hhalf k
            omega
          calc multSteps D k
              ≤ D + multSteps D k' := hD_step
            _ ≤ D + D * (Nat.log 2 k' + 1) := Nat.add_le_add_left ih' D
            _ ≤ D + D * Nat.log 2 k := Nat.add_le_add_left (Nat.mul_le_mul_left D hlog) D
            _ = D * (Nat.log 2 k + 1) := by ring

-- Construct the Ehrenfeucht–Haussler tree from `0`-cover `C0` and `1`-cover `C1`.
private theorem eh89_build {n : ℕ} (D : ℕ) (f : Assignment n → Bool) :
    ∀ (m : ℕ) (active : Finset (Fin n)) (ρ : Fin n → Bool)
      (C0 C1 : List (BoolSubcube n)),
      C0.length + C1.length ≤ m →
      Nat.log 2 (C0.length + C1.length) ≤ D →
      IsCoverOn active ρ false f C0 →
      IsCoverOn active ρ true f C1 →
      ∃ T : QueryDT n Bool,
        NoRepeatOn active T ∧
        (∀ x : Assignment n, CubeAgree active ρ x → T.eval x = f x) ∧
        dtRank T ≤ multSteps D C0.length + multSteps D C1.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro active ρ C0 C1 hm hDlog hC0 hC1
      by_cases h0 : C0 = []
      · refine ⟨.leaf true, trivial, fun x hx => ?_, Nat.zero_le _⟩
        dsimp only [PNP.QueryTFNP.QueryDT.eval]
        by_contra hne
        have hfx : f x = false := by cases hf : f x <;> simp_all
        obtain ⟨c, hc, _⟩ := hC0.2 x hx hfx
        rw [h0] at hc
        exact absurd hc List.not_mem_nil
      · by_cases h1 : C1 = []
        · refine ⟨.leaf false, trivial, fun x hx => ?_, Nat.zero_le _⟩
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          by_contra hne
          have hfx : f x = true := by cases hf : f x <;> simp_all
          obtain ⟨c, hc, _⟩ := hC1.2 x hx hfx
          rw [h1] at hc
          exact absurd hc List.not_mem_nil
        · have hk0_pos : 0 < C0.length := List.length_pos_of_ne_nil h0
          have hk1_pos : 0 < C1.length := List.length_pos_of_ne_nil h1
          let both : List (BoolSubcube n × Bool) :=
            C0.map (fun c => (c, false)) ++ C1.map (fun c => (c, true))
          have hboth_ne : both ≠ [] := by
            intro heq
            have : C0.map (fun c => (c, false)) = [] := (List.append_eq_nil_iff.mp heq).1
            exact h0 (List.map_eq_nil_iff.mp this)
          have hex_min : ∃ p ∈ both, ∀ q ∈ both, p.1.fixed.card ≤ q.1.fixed.card := by
            let s := both.toFinset
            have hsne : s.Nonempty := by
              obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil both hboth_ne
              exact ⟨p, List.mem_toFinset.mpr hp⟩
            obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s (fun q => q.1.fixed.card) hsne
            exact ⟨p, List.mem_toFinset.mp hp, fun q hq => hmin q (List.mem_toFinset.mpr hq)⟩
          obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := hex_min
          set SStar := pStar.1
          set dmin := SStar.fixed.card
          have hSStar_sub : SStar.fixed ⊆ active := by
            rcases List.mem_append.mp hpStar_mem with hL | hR
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL
              exact (hC0.1 c hc).1
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
              exact (hC1.1 c hc).1
          have hclash_gen : ∀ (c0 c1 : BoolSubcube n),
              c0 ∈ C0 → c1 ∈ C1 →
              ∃ i ∈ c0.fixed, i ∈ c1.fixed ∧ c0.assign i ≠ c1.assign i := by
            intro c0 c1 hc0 hc1
            by_contra hnone
            push Not at hnone
            let x : Assignment n := fun i =>
              if i ∈ c0.fixed then c0.assign i else if i ∈ c1.fixed then c1.assign i else ρ i
            have hx_ag : CubeAgree active ρ x := by
              intro i hi
              have hni0 : i ∉ c0.fixed := fun h => hi ((hC0.1 c0 hc0).1 h)
              have hni1 : i ∉ c1.fixed := fun h => hi ((hC1.1 c1 hc1).1 h)
              simp [x, hni0, hni1]
            have hx0 : c0.mem x = true := (BoolSubcube.mem_iff c0 x).mpr fun i hi => by
              simp [x, hi]
            have hx1 : c1.mem x = true := (BoolSubcube.mem_iff c1 x).mpr fun i hi => by
              dsimp only [x]
              split_ifs with h0i
              · exact (hnone i h0i hi)
              · rfl
            have hf0 := (hC0.1 c0 hc0).2 x hx_ag hx0
            have hf1 := (hC1.1 c1 hc1).2 x hx_ag hx1
            rw [hf0] at hf1
            cases hf1
          have hdmin_pos : 1 ≤ dmin := by
            by_contra h0d
            have hd0 : dmin = 0 := by omega
            have hSempty : SStar.fixed = ∅ := Finset.card_eq_zero.mp hd0
            rcases List.mem_append.mp hpStar_mem with hL | hR
            · obtain ⟨c0, hc0, hpEq⟩ := List.mem_map.mp hL
              obtain ⟨c1, hc1⟩ := List.exists_mem_of_ne_nil C1 h1
              have hceq : c0 = SStar := congrArg Prod.fst hpEq
              obtain ⟨i, hi, _⟩ := hclash_gen c0 c1 hc0 hc1
              rw [hceq, hSempty] at hi
              exact absurd hi (Finset.notMem_empty i)
            · obtain ⟨c1, hc1, hpEq⟩ := List.mem_map.mp hR
              obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil C0 h0
              have hceq : c1 = SStar := congrArg Prod.fst hpEq
              obtain ⟨i, _, hi, _⟩ := hclash_gen c0 c1 hc0 hc1
              rw [hceq, hSempty] at hi
              exact absurd hi (Finset.notMem_empty i)
          have h2dmin : 2 ^ dmin ≤ C0.length + C1.length := by
            have hdmin_le_act : dmin ≤ active.card := Finset.card_le_card hSStar_sub
            let U := (Finset.univ : Finset (Assignment n)).filter fun x => CubeAgree active ρ x
            let cubeSet : BoolSubcube n → Finset (Assignment n) := fun c =>
              Finset.univ.filter fun x => CubeAgree active ρ x ∧ c.mem x = true
            have hcovU : U ⊆ (both.map (fun p => cubeSet p.1)).foldr (· ∪ ·) ∅ := by
              intro x hx
              have hxag : CubeAgree active ρ x := (Finset.mem_filter.mp hx).2
              have hmem_both : ∃ p ∈ both, x ∈ cubeSet p.1 := by
                cases hfx : f x
                · obtain ⟨c, hc, hcm⟩ := hC0.2 x hxag hfx
                  exact ⟨(c, false), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxag, hcm⟩⟩
                · obtain ⟨c, hc, hcm⟩ := hC1.2 x hxag hfx
                  exact ⟨(c, true), List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxag, hcm⟩⟩
              obtain ⟨p, hp, hxp⟩ := hmem_both
              have hfold : ∀ (L : List (BoolSubcube n × Bool)),
                  p ∈ L → x ∈ (L.map (fun q => cubeSet q.1)).foldr (· ∪ ·) ∅ := by
                intro L hL
                induction L with
                | nil => cases hL
                | cons q qs ihL =>
                    rcases List.mem_cons.mp hL with rfl | hqs
                    · exact Finset.mem_union_left _ hxp
                    · exact Finset.mem_union_right _ (ihL hqs)
              exact hfold both hp
            have hcard_fold : ((both.map (fun p => cubeSet p.1)).foldr (· ∪ ·) ∅).card ≤
                (both.map (fun p => (cubeSet p.1).card)).sum := by
              have haux : ∀ L : List (BoolSubcube n × Bool),
                  ((L.map (fun p => cubeSet p.1)).foldr (· ∪ ·) ∅).card ≤
                    (L.map (fun p => (cubeSet p.1).card)).sum := by
                intro L
                induction L with
                | nil => simp
                | cons q qs ihL =>
                    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
                    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ihL _)
              exact haux both
            have hterm_le : (both.map (fun p => (cubeSet p.1).card)).sum ≤
                both.length * 2 ^ (active.card - dmin) := by
              have hall : ∀ p ∈ both, (cubeSet p.1).card ≤ 2 ^ (active.card - dmin) := by
                intro p hp
                have hpsub : p.1.fixed ⊆ active := by
                  rcases List.mem_append.mp hp with hL | hR
                  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL; exact (hC0.1 c hc).1
                  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR; exact (hC1.1 c hc).1
                rw [show (cubeSet p.1).card = 2 ^ (active.card - p.1.fixed.card) from
                  card_cubeAgree_mem active ρ p.1 hpsub]
                exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hpStar_min p hp) _)
              have haux : ∀ L : List (BoolSubcube n × Bool),
                  (∀ p ∈ L, (cubeSet p.1).card ≤ 2 ^ (active.card - dmin)) →
                  (L.map (fun p => (cubeSet p.1).card)).sum ≤ L.length * 2 ^ (active.card - dmin) := by
                intro L hL
                induction L with
                | nil => simp
                | cons q qs ihL =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                    have h1 := hL q List.mem_cons_self
                    have h2 := ihL fun r hr => hL r (List.mem_cons_of_mem _ hr)
                    omega
              exact haux both hall
            have hU_card : U.card = 2 ^ active.card := card_cubeAgree active ρ
            have hboth_len : both.length = C0.length + C1.length := by simp [both]
            have hcomb : 2 ^ active.card ≤ (C0.length + C1.length) * 2 ^ (active.card - dmin) := by
              rw [← hU_card, ← hboth_len]
              exact (Finset.card_le_card hcovU).trans (hcard_fold.trans hterm_le)
            have hpow_eq : 2 ^ active.card = 2 ^ dmin * 2 ^ (active.card - dmin) := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hdmin_le_act]
            rw [hpow_eq] at hcomb
            exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by decide))
          have hdmin_le_D : dmin ≤ D := by
            have h1 : dmin ≤ Nat.log 2 (C0.length + C1.length) :=
              (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2dmin
            exact h1.trans hDlog
          have hD_pos : 1 ≤ D := hdmin_pos.trans hdmin_le_D
          let restrictList : Fin n → Bool → List (BoolSubcube n) → List (BoolSubcube n) :=
            fun i b C => (C.filter fun c => decide (i ∈ c.fixed → c.assign i = b)).map
              fun c => ⟨c.fixed.erase i, c.assign⟩
          have hrestrict_cov : ∀ (i : Fin n) (hi : i ∈ active) (b : Bool) (val : Bool)
              (C : List (BoolSubcube n)),
              IsCoverOn active ρ val f C →
              IsCoverOn (active.erase i) (Function.update ρ i b) val f (restrictList i b C) := by
            intro i hi b val C hC
            refine ⟨fun c' hc' => ?_, fun x hxag hfx => ?_⟩
            · obtain ⟨c, hc_filt, rfl⟩ := List.mem_map.mp hc'
              obtain ⟨hc_in, hc_ok⟩ := List.mem_filter.mp hc_filt
              have hcons : i ∈ c.fixed → c.assign i = b := decide_eq_true_eq.mp hc_ok
              refine ⟨Finset.erase_subset_erase i (hC.1 c hc_in).1, fun x hxag hxmem => ?_⟩
              have hxag' : CubeAgree active ρ x := fun j hj =>
                have hjne : j ≠ i := fun h => hj (h ▸ hi)
                by simpa [Function.update_of_ne hjne] using
                  hxag j fun hmem => hj (Finset.mem_erase.mp hmem).2
              have hxmem' : c.mem x = true := (BoolSubcube.mem_iff c x).mpr fun j hj => by
                by_cases hji : j = i
                · subst hji
                  have hxi : x j = b := by
                    simpa using hxag j (Finset.notMem_erase j active)
                  rw [hxi, hcons hj]
                · exact (BoolSubcube.mem_iff _ x).mp hxmem j (Finset.mem_erase.mpr ⟨hji, hj⟩)
              exact (hC.1 c hc_in).2 x hxag' hxmem'
            · have hxag' : CubeAgree active ρ x := fun j hj =>
                have hjne : j ≠ i := fun h => hj (h ▸ hi)
                by simpa [Function.update_of_ne hjne] using
                  hxag j fun hmem => hj (Finset.mem_erase.mp hmem).2
              obtain ⟨c, hc_in, hc_mem⟩ := hC.2 x hxag' hfx
              have hcons : i ∈ c.fixed → c.assign i = b := fun hic => by
                have hxi : x i = b := by simpa using hxag i (Finset.notMem_erase i active)
                rw [← hxi, (BoolSubcube.mem_iff c x).mp hc_mem i hic]
              refine ⟨⟨c.fixed.erase i, c.assign⟩, List.mem_map.mpr ⟨c,
                List.mem_filter.mpr ⟨hc_in, decide_eq_true hcons⟩, rfl⟩, ?_⟩
              exact (BoolSubcube.mem_iff _ x).mpr fun j hj =>
                (BoolSubcube.mem_iff c x).mp hc_mem j (Finset.mem_of_mem_erase hj)
          have hbranch : ∀ (oppC sameC : List (BoolSubcube n)),
              SStar ∈ oppC →
              (∀ cO ∈ oppC, ∀ cS ∈ sameC,
                ∃ i ∈ cO.fixed, i ∈ cS.fixed ∧ cO.assign i ≠ cS.assign i) →
              ∃ iStar ∈ SStar.fixed,
                (restrictList iStar (!SStar.assign iStar) oppC).length ≤ oppC.length - 1 ∧
                (restrictList iStar (SStar.assign iStar) sameC).length ≤
                  sameC.length - (sameC.length + dmin - 1) / dmin := by
            intro oppC sameC hSStar_in hcl
            let clash : Fin n → ℕ := fun i =>
              (sameC.filter fun c => decide (i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i)).length
            have hsum_ge : sameC.length ≤ ∑ i ∈ SStar.fixed, clash i := by
              have hhit : ∀ c ∈ sameC, ∃ i ∈ SStar.fixed, i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i :=
                fun c hc =>
                  let ⟨i, hi1, hi2, hne⟩ := hcl SStar hSStar_in c hc
                  ⟨i, hi1, hi2, hne.symm⟩
              have hstep : ∀ L : List (BoolSubcube n),
                  (∀ c ∈ L, ∃ i ∈ SStar.fixed, i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i) →
                  L.length ≤ ∑ i ∈ SStar.fixed,
                    (L.filter fun c => decide (i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i)).length := by
                intro L hL
                induction L with
                | nil => simp
                | cons c cs ihL =>
                    obtain ⟨i₀, hi₀S, hi₀c, hne⟩ := hL c List.mem_cons_self
                    have ih' := ihL fun d hd => hL d (List.mem_cons_of_mem _ hd)
                    simp only [List.length_cons, List.filter_cons]
                    have hinc : 1 + ∑ i ∈ SStar.fixed,
                        (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length ≤
                        ∑ i ∈ SStar.fixed,
                          (if decide (i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i) then
                            (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length + 1
                          else
                            (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length) := by
                      have hsum_add : ∑ i ∈ SStar.fixed,
                          (if decide (i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i) then
                            (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length + 1
                          else
                            (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length) =
                          (∑ i ∈ SStar.fixed,
                            (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length) +
                          ∑ i ∈ SStar.fixed,
                            (if decide (i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i) then 1 else 0) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        split_ifs <;> ring
                      rw [hsum_add]
                      have h1le : 1 ≤ ∑ i ∈ SStar.fixed,
                          if decide (i ∈ c.fixed ∧ c.assign i ≠ SStar.assign i) then 1 else 0 := by
                        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀S)
                        simp [hi₀c, hne]
                      omega
                    have ih1 : cs.length + 1 ≤
                        1 + ∑ i ∈ SStar.fixed,
                          (cs.filter fun d => decide (i ∈ d.fixed ∧ d.assign i ≠ SStar.assign i)).length := by
                      omega
                    refine le_trans ih1 ?_
                    refine le_trans hinc (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
                    split_ifs <;> simp [List.length_cons]
              exact hstep sameC hhit
            have hex_i : ∃ i ∈ SStar.fixed, sameC.length ≤ dmin * clash i := by
              by_contra hnone
              push Not at hnone
              have hS_ne : SStar.fixed.Nonempty := Finset.card_pos.mp hdmin_pos
              have hlt : ∑ i ∈ SStar.fixed, dmin * clash i < ∑ _ ∈ SStar.fixed, sameC.length :=
                Finset.sum_lt_sum (fun i hi => Nat.le_of_lt (hnone i hi))
                  (let ⟨i₀, hi₀⟩ := hS_ne; ⟨i₀, hi₀, hnone i₀ hi₀⟩)
              rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
              change dmin * (∑ i ∈ SStar.fixed, clash i) < dmin * sameC.length at hlt
              have hle := Nat.mul_le_mul_left dmin hsum_ge
              omega
            obtain ⟨iStar, hiStar_mem, hiStar_ge⟩ := hex_i
            refine ⟨iStar, hiStar_mem, ?_, ?_⟩
            · dsimp only [restrictList]
              rw [List.length_map]
              have hdrop : ∀ L : List (BoolSubcube n), SStar ∈ L →
                  ¬ (decide (iStar ∈ SStar.fixed → SStar.assign iStar = !SStar.assign iStar) = true) →
                  (L.filter fun c => decide (iStar ∈ c.fixed → c.assign iStar = !SStar.assign iStar)).length ≤
                    L.length - 1 := by
                intro L hSL hbad
                induction L with
                | nil => cases hSL
                | cons c cs ihL =>
                    simp only [List.filter_cons, List.length_cons]
                    rcases List.mem_cons.mp hSL with rfl | hcs
                    · simp only [decide_eq_true_eq] at hbad
                      have hfalse : decide (iStar ∈ SStar.fixed → SStar.assign iStar = !SStar.assign iStar) =
                          false := decide_eq_false hbad
                      rw [hfalse]
                      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                      exact List.length_filter_le _ _
                    · have ih' := ihL hcs
                      have hpos_cs : 1 ≤ cs.length := List.length_pos_of_mem hcs
                      split_ifs
                      · rw [List.length_cons]; omega
                      · omega
              refine hdrop oppC hSStar_in ?_
              simp only [decide_eq_true_eq, not_forall]
              refine ⟨hiStar_mem, ?_⟩
              cases SStar.assign iStar <;> decide
            · dsimp only [restrictList]
              rw [List.length_map]
              have hsplit_aux : ∀ L : List (BoolSubcube n),
                  (L.filter fun c => decide (iStar ∈ c.fixed → c.assign iStar = SStar.assign iStar)).length +
                  (L.filter fun c => decide (iStar ∈ c.fixed ∧ c.assign iStar ≠ SStar.assign iStar)).length =
                  L.length := by
                intro L
                induction L with
                | nil => simp
                | cons c cs ihL =>
                    simp only [List.filter_cons]
                    by_cases hc : iStar ∈ c.fixed ∧ c.assign iStar ≠ SStar.assign iStar
                    · have h1 : decide (iStar ∈ c.fixed → c.assign iStar = SStar.assign iStar) = false :=
                        decide_eq_false fun h => hc.2 (h hc.1)
                      have h2 : decide (iStar ∈ c.fixed ∧ c.assign iStar ≠ SStar.assign iStar) = true :=
                        decide_eq_true hc
                      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                      omega
                    · have h1 : decide (iStar ∈ c.fixed → c.assign iStar = SStar.assign iStar) = true :=
                        decide_eq_true fun h => by
                          by_contra hne; exact hc ⟨h, hne⟩
                      have h2 : decide (iStar ∈ c.fixed ∧ c.assign iStar ≠ SStar.assign iStar) = false :=
                        decide_eq_false hc
                      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                      omega
              have hsplit : (sameC.filter fun c =>
                  decide (iStar ∈ c.fixed → c.assign iStar = SStar.assign iStar)).length +
                  clash iStar = sameC.length := hsplit_aux sameC
              have hdiv : (sameC.length + dmin - 1) / dmin ≤ clash iStar := by
                have hlt : sameC.length + dmin - 1 < (clash iStar + 1) * dmin := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ dmin]; omega
                have hlt2 : ((sameC.length + dmin - 1) / dmin) * dmin < (clash iStar + 1) * dmin :=
                  (Nat.div_mul_le_self _ _).trans_lt hlt
                have hlt3 := Nat.lt_of_mul_lt_mul_right hlt2
                omega
              omega
          -- Dispatch whether `SStar` is from `C0` or `C1`.
          have hrun_step : ∀ (oppC sameC : List (BoolSubcube n)) (oppVal sameVal : Bool)
              (hopp : IsCoverOn active ρ oppVal f oppC) (hsame : IsCoverOn active ρ sameVal f sameC)
              (hopp_in : SStar ∈ oppC) (hne : oppVal ≠ sameVal)
              (hcl : ∀ cO ∈ oppC, ∀ cS ∈ sameC,
                ∃ i ∈ cO.fixed, i ∈ cS.fixed ∧ cO.assign i ≠ cS.assign i),
              oppC.length + sameC.length ≤ m →
              Nat.log 2 (oppC.length + sameC.length) ≤ D →
              1 ≤ oppC.length → 1 ≤ sameC.length →
              ∃ T : QueryDT n Bool, NoRepeatOn active T ∧
                (∀ x : Assignment n, CubeAgree active ρ x → T.eval x = f x) ∧
                dtRank T ≤ multSteps D oppC.length + multSteps D sameC.length := by
            intro oppC sameC oppVal sameVal hopp hsame hopp_in hne hcl hm_step hDlog_step hopp_pos hsame_pos
            obtain ⟨iStar, hiStar_mem, hopp_len, hsame_len⟩ := hbranch oppC sameC hopp_in hcl
            have hiStar_act : iStar ∈ active := hSStar_sub hiStar_mem
            let oppC' := restrictList iStar (!SStar.assign iStar) oppC
            let sameC' := restrictList iStar (SStar.assign iStar) sameC
            let sameOpp := restrictList iStar (SStar.assign iStar) oppC
            let oppSame := restrictList iStar (!SStar.assign iStar) sameC
            have hfilt_le : ∀ (i : Fin n) (b : Bool) (C : List (BoolSubcube n)),
                (restrictList i b C).length ≤ C.length := fun i b C => by
              dsimp only [restrictList]; rw [List.length_map]; exact List.length_filter_le _ _
            have hm_opp : oppC'.length + oppSame.length ≤ m - 1 := by
              have := hfilt_le iStar (!SStar.assign iStar) sameC
              dsimp only [oppC', oppSame] at *; omega
            have hm_same : sameOpp.length + sameC'.length ≤ m - 1 := by
              have := hfilt_le iStar (SStar.assign iStar) oppC
              have hstep_pos : 1 ≤ (sameC.length + dmin - 1) / dmin :=
                (Nat.le_div_iff_mul_le hdmin_pos).mpr (by omega)
              dsimp only [sameOpp, sameC'] at *; omega
            have hD_opp : Nat.log 2 (oppC'.length + oppSame.length) ≤ D := by
              have h1 := Nat.log_mono_right (b := 2) (by
                have := hfilt_le iStar (!SStar.assign iStar) sameC
                dsimp only [oppC', oppSame]; omega : oppC'.length + oppSame.length ≤ oppC.length + sameC.length)
              exact h1.trans hDlog_step
            have hD_same : Nat.log 2 (sameOpp.length + sameC'.length) ≤ D := by
              have h1 := Nat.log_mono_right (b := 2) (by
                have := hfilt_le iStar (SStar.assign iStar) oppC
                have := hfilt_le iStar (SStar.assign iStar) sameC
                dsimp only [sameOpp, sameC']; omega : sameOpp.length + sameC'.length ≤ oppC.length + sameC.length)
              exact h1.trans hDlog_step
            have ih_opp_raw : ∃ T : QueryDT n Bool, NoRepeatOn (active.erase iStar) T ∧
                (∀ x, CubeAgree (active.erase iStar) (Function.update ρ iStar (!SStar.assign iStar)) x →
                  T.eval x = f x) ∧
                dtRank T ≤ multSteps D oppC'.length + multSteps D oppSame.length := by
              cases oppVal
              · have hne1 : sameVal = true := by
                  cases sameVal
                  · exact absurd rfl hne
                  · rfl
                subst hne1
                exact ih (m - 1) (by omega) (active.erase iStar)
                  (Function.update ρ iStar (!SStar.assign iStar)) oppC' oppSame
                  hm_opp hD_opp (hrestrict_cov iStar hiStar_act _ false oppC hopp)
                  (hrestrict_cov iStar hiStar_act _ true sameC hsame)
              · have hne1 : sameVal = false := by
                  cases sameVal
                  · rfl
                  · exact absurd rfl hne
                subst hne1
                have hih := ih (m - 1) (by omega) (active.erase iStar)
                  (Function.update ρ iStar (!SStar.assign iStar)) oppSame oppC'
                  (by rw [add_comm]; exact hm_opp) (by rw [add_comm]; exact hD_opp)
                  (hrestrict_cov iStar hiStar_act _ false sameC hsame)
                  (hrestrict_cov iStar hiStar_act _ true oppC hopp)
                obtain ⟨T, hT1, hT2, hT3⟩ := hih
                exact ⟨T, hT1, hT2, by omega⟩
            have ih_same_raw : ∃ T : QueryDT n Bool, NoRepeatOn (active.erase iStar) T ∧
                (∀ x, CubeAgree (active.erase iStar) (Function.update ρ iStar (SStar.assign iStar)) x →
                  T.eval x = f x) ∧
                dtRank T ≤ multSteps D sameOpp.length + multSteps D sameC'.length := by
              cases oppVal
              · have hne1 : sameVal = true := by
                  cases sameVal
                  · exact absurd rfl hne
                  · rfl
                subst hne1
                exact ih (m - 1) (by omega) (active.erase iStar)
                  (Function.update ρ iStar (SStar.assign iStar)) sameOpp sameC'
                  hm_same hD_same (hrestrict_cov iStar hiStar_act _ false oppC hopp)
                  (hrestrict_cov iStar hiStar_act _ true sameC hsame)
              · have hne1 : sameVal = false := by
                  cases sameVal
                  · rfl
                  · exact absurd rfl hne
                subst hne1
                have hih := ih (m - 1) (by omega) (active.erase iStar)
                  (Function.update ρ iStar (SStar.assign iStar)) sameC' sameOpp
                  (by rw [add_comm]; exact hm_same) (by rw [add_comm]; exact hD_same)
                  (hrestrict_cov iStar hiStar_act _ false sameC hsame)
                  (hrestrict_cov iStar hiStar_act _ true oppC hopp)
                obtain ⟨T, hT1, hT2, hT3⟩ := hih
                exact ⟨T, hT1, hT2, by omega⟩
            obtain ⟨Topp, hTopp_nr, hTopp_ev, hTopp_rk⟩ := ih_opp_raw
            obtain ⟨Tsame, hTsame_nr, hTsame_ev, hTsame_rk⟩ := ih_same_raw
            let T : QueryDT n Bool := .branch iStar fun b =>
              if b = SStar.assign iStar then Tsame else Topp
            have hT_nr : NoRepeatOn active T := ⟨hiStar_act, fun b => by
              dsimp only [T]
              split_ifs
              · exact hTsame_nr
              · exact hTopp_nr⟩
            have hT_ev : ∀ x : Assignment n, CubeAgree active ρ x → T.eval x = f x := by
              intro x hx
              dsimp only [T, PNP.QueryTFNP.QueryDT.eval]
              have hcons : ∀ b : Bool, x iStar = b →
                  CubeAgree (active.erase iStar) (Function.update ρ iStar b) x := by
                intro b hxb j hj
                by_cases hji : j = iStar
                · subst hji; simpa using hxb
                · have hj_act : j ∉ active := fun hja => hj (Finset.mem_erase.mpr ⟨hji, hja⟩)
                  rw [Function.update_of_ne hji]
                  exact hx j hj_act
              by_cases hb : x iStar = SStar.assign iStar
              · simp only [hb, ↓reduceIte]
                exact hTsame_ev x (hcons (SStar.assign iStar) hb)
              · have hnb : x iStar = !SStar.assign iStar := by
                  cases hxv : x iStar <;> cases hsv : SStar.assign iStar <;>
                    first | rfl | exact absurd (hxv.trans hsv.symm) hb
                simp only [hb, ↓reduceIte]
                exact hTopp_ev x (hcons (!SStar.assign iStar) hnb)
            have hrk_opp : dtRank Topp ≤ multSteps D oppC.length + multSteps D sameC.length := by
              have h1 := multSteps_mono D (hopp_len.trans (Nat.sub_le _ 1))
              have h2 := multSteps_mono D (hfilt_le iStar (!SStar.assign iStar) sameC)
              change multSteps D oppC'.length ≤ multSteps D oppC.length at h1
              change multSteps D oppSame.length ≤ multSteps D sameC.length at h2
              omega
            have hrk_same : dtRank Tsame + 1 ≤ multSteps D oppC.length + multSteps D sameC.length := by
              have h1 := multSteps_mono D (hfilt_le iStar (SStar.assign iStar) oppC)
              have h2 : multSteps D sameC'.length + 1 ≤ multSteps D sameC.length :=
                (Nat.add_le_add_right (multSteps_mono D hsame_len) 1).trans
                  (multSteps_shrink_le hdmin_pos hdmin_le_D hsame_pos)
              change multSteps D sameOpp.length ≤ multSteps D oppC.length at h1
              omega
            have hT_rk : dtRank T ≤ multSteps D oppC.length + multSteps D sameC.length := by
              cases hassign : SStar.assign iStar <;>
                simp only [T, dtRank, hassign] <;> split_ifs <;> omega
            exact ⟨T, hT_nr, hT_ev, hT_rk⟩
          rcases List.mem_append.mp hpStar_mem with hL | hR
          · obtain ⟨c0, hc0, hpEq⟩ := List.mem_map.mp hL
            have hceq : c0 = SStar := congrArg Prod.fst hpEq
            exact hrun_step C0 C1 false true hC0 hC1 (hceq ▸ hc0) (by decide)
              (fun c0' hc0' c1' hc1' => hclash_gen c0' c1' hc0' hc1') hm hDlog hk0_pos hk1_pos
          · obtain ⟨c1, hc1, hpEq⟩ := List.mem_map.mp hR
            have hceq : c1 = SStar := congrArg Prod.fst hpEq
            obtain ⟨T, hT1, hT2, hT3⟩ := hrun_step C1 C0 true false hC1 hC0 (hceq ▸ hc1) (by decide)
              (fun c1' hc1' c0' hc0' => let ⟨i, h1i, h0i, hne⟩ := hclash_gen c0' c1' hc0' hc1'
                ⟨i, h0i, h1i, hne.symm⟩) (by omega) (by rw [add_comm]; exact hDlog) hk1_pos hk0_pos
            exact ⟨T, hT1, hT2, by omega⟩

/-- **Theorem 2.9 (Inline Ehrenfeucht–Haussler 1989 Bound, `thm_2_9_ehrenfeucht_haussler`):**
Every Boolean function `f : {0, 1}^n → Bool` is computed by a deterministic decision tree of rank
at most `2 * (Nat.log 2 (coverNum f) + 1) ^ 2` and size
`DSize^{dt}(f) ≤ (n + 1) ^ (2 * (Nat.log 2 (coverNum f) + 1) ^ 2)`. -/
theorem thm_2_9_ehrenfeucht_haussler {n : ℕ} (f : Assignment n → Bool) :
    ∃ T : QueryDT n Bool,
      dtComputeFn T f ∧
      dtRank T ≤ 2 * (Nat.log 2 (coverNum f) + 1) ^ 2 ∧
      dtLeaves T ≤ (n + 1) ^ (2 * (Nat.log 2 (coverNum f) + 1) ^ 2) ∧
      dSizeDT f ≤ (n + 1) ^ (2 * (Nat.log 2 (coverNum f) + 1) ^ 2) := by
  obtain ⟨C0, hC0, hl0⟩ := coverNum0_spec f
  obtain ⟨C1, hC1, hl1⟩ := coverNum1_spec f
  have hsum : C0.length + C1.length = coverNum f := by rw [hl0, hl1]; rfl
  by_cases h0 : C0 = []
  · refine ⟨.leaf true, fun x => ?_, Nat.zero_le _, ?_, ?_⟩
    · by_contra hne
      have hev : (PNP.QueryTFNP.QueryDT.leaf true : QueryDT n Bool).eval x = true := rfl
      rw [hev] at hne
      have hfx : f x = false := by
        cases hf : f x
        · rfl
        · exact absurd hf.symm hne
      obtain ⟨c, hc, _⟩ := hC0.2 x hfx
      rw [h0] at hc
      exact absurd hc List.not_mem_nil
    · simp only [dtLeaves]; exact Nat.one_le_pow _ _ (Nat.succ_pos n)
    · rw [dSizeDT_le_iff]
      refine ⟨.leaf true, Nat.one_le_pow _ _ (Nat.succ_pos n), fun x => ?_⟩
      by_contra hne
      have hev : (PNP.QueryTFNP.QueryDT.leaf true : QueryDT n Bool).eval x = true := rfl
      rw [hev] at hne
      have hfx : f x = false := by
        cases hf : f x
        · rfl
        · exact absurd hf.symm hne
      obtain ⟨c, hc, _⟩ := hC0.2 x hfx
      rw [h0] at hc
      exact absurd hc List.not_mem_nil
  · by_cases h1 : C1 = []
    · refine ⟨.leaf false, fun x => ?_, Nat.zero_le _, ?_, ?_⟩
      · by_contra hne
        have hev : (PNP.QueryTFNP.QueryDT.leaf false : QueryDT n Bool).eval x = false := rfl
        rw [hev] at hne
        have hfx : f x = true := by
          cases hf : f x
          · exact absurd hf.symm hne
          · rfl
        obtain ⟨c, hc, _⟩ := hC1.2 x hfx
        rw [h1] at hc
        exact absurd hc List.not_mem_nil
      · simp only [dtLeaves]; exact Nat.one_le_pow _ _ (Nat.succ_pos n)
      · rw [dSizeDT_le_iff]
        refine ⟨.leaf false, Nat.one_le_pow _ _ (Nat.succ_pos n), fun x => ?_⟩
        by_contra hne
        have hev : (PNP.QueryTFNP.QueryDT.leaf false : QueryDT n Bool).eval x = false := rfl
        rw [hev] at hne
        have hfx : f x = true := by
          cases hf : f x
          · exact absurd hf.symm hne
          · rfl
        obtain ⟨c, hc, _⟩ := hC1.2 x hfx
        rw [h1] at hc
        exact absurd hc List.not_mem_nil
    · have hk0_pos : 1 ≤ C0.length := List.length_pos_of_ne_nil h0
      have hk1_pos : 1 ≤ C1.length := List.length_pos_of_ne_nil h1
      set D := Nat.log 2 (coverNum f)
      have hD_pos : 1 ≤ D := by
        dsimp only [D]
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have hC0_on : IsCoverOn Finset.univ (fun _ => false) false f C0 :=
        ⟨fun c hc => ⟨Finset.subset_univ _, fun x _ hx => hC0.1 c hc x hx⟩,
         fun x _ hx => hC0.2 x hx⟩
      have hC1_on : IsCoverOn Finset.univ (fun _ => false) true f C1 :=
        ⟨fun c hc => ⟨Finset.subset_univ _, fun x _ hx => hC1.1 c hc x hx⟩,
         fun x _ hx => hC1.2 x hx⟩
      obtain ⟨T, hT_nr, hT_ev, hT_rk⟩ := eh89_build D f (coverNum f) Finset.univ
        (fun _ => false) C0 C1 (by omega) (by rw [hsum]) hC0_on hC1_on
      have hlog0 : Nat.log 2 C0.length ≤ D :=
        Nat.log_mono_right (by omega : C0.length ≤ coverNum f)
      have hlog1 : Nat.log 2 C1.length ≤ D :=
        Nat.log_mono_right (by omega : C1.length ≤ coverNum f)
      have hms0 : multSteps D C0.length ≤ D * (D + 1) :=
        (multSteps_le_mul_log D hD_pos C0.length hk0_pos).trans (Nat.mul_le_mul_left D (by omega))
      have hms1 : multSteps D C1.length ≤ D * (D + 1) :=
        (multSteps_le_mul_log D hD_pos C1.length hk1_pos).trans (Nat.mul_le_mul_left D (by omega))
      have hrk_le : dtRank T ≤ 2 * (D + 1) ^ 2 := by
        calc dtRank T
            ≤ multSteps D C0.length + multSteps D C1.length := hT_rk
          _ ≤ D * (D + 1) + D * (D + 1) := Nat.add_le_add hms0 hms1
          _ ≤ 2 * (D + 1) ^ 2 := by nlinarith
      have hleaves_le : dtLeaves T ≤ (n + 1) ^ (2 * (D + 1) ^ 2) := by
        have h1 := eh89_lemma_1_dtLeaves_le_binomSum T Finset.univ hT_nr
        have h2 : binomSum (Finset.univ : Finset (Fin n)).card (dtRank T) ≤
            binomSum n (2 * (D + 1) ^ 2) := by
          simpa [Finset.card_univ, Fintype.card_fin] using binomSum_mono_right n hrk_le
        exact h1.trans (h2.trans (binomSum_le_pow n _))
      have hcomp : dtComputeFn T f := fun x => hT_ev x fun _ h => absurd (Finset.mem_univ _) h
      refine ⟨T, hcomp, hrk_le, hleaves_le, ?_⟩
      exact (dSizeDT_le_iff f _).mpr ⟨T, hleaves_le, hcomp⟩

/-! ## Section 3: Minimal Sensitive Blocks, Block Number `#bs(f)`, & Query-Tree Boosting -/

/-- Flip the coordinates in block `B ⊆ Fin n` of assignment `x`. -/
def flipBlock {n : ℕ} (x : Assignment n) (B : Finset (Fin n)) : Assignment n :=
  fun i => if i ∈ B then !x i else x i

/-- Flipping a block twice returns the original assignment. -/
@[simp] theorem flipBlock_flipBlock {n : ℕ} (x : Assignment n) (B : Finset (Fin n)) :
    flipBlock (flipBlock x B) B = x := by
  funext i; dsimp only [flipBlock]; split_ifs <;> simp

/-- `B` is a sensitive block of `f` at `x` if `f (flipBlock x B) ≠ f x`. -/
def IsSensBlock {n : ℕ} (f : Assignment n → Bool) (x : Assignment n) (B : Finset (Fin n)) : Prop :=
  f (flipBlock x B) ≠ f x

/-- `B` is a minimal sensitive block of `f` at `x` if `B` is sensitive at `x` and no proper
subset of `B` is sensitive at `x`. -/
def IsMinSensBlock {n : ℕ} (f : Assignment n → Bool) (x : Assignment n) (B : Finset (Fin n)) : Prop :=
  IsSensBlock f x B ∧ ∀ B' : Finset (Fin n), IsSensBlock f x B' → B' ⊆ B → B' = B

/-- Finite set `W(f, x)` of all minimal sensitive blocks of `f` at `x`. -/
noncomputable def minSensBlocks {n : ℕ} (f : Assignment n → Bool) (x : Assignment n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun B => IsMinSensBlock f x B

/-- Local block number `#bs(f, x) = |W(f, x)|`. -/
noncomputable def blockNumberAt {n : ℕ} (f : Assignment n → Bool) (x : Assignment n) : ℕ :=
  (minSensBlocks f x).card

/-- Global block number `#bs(f) = max_x #bs(f, x)`. -/
noncomputable def blockNumber {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup fun x => blockNumberAt f x

/-- Membership characterization for `minSensBlocks f x`. -/
@[simp] theorem mem_minSensBlocks {n : ℕ} (f : Assignment n → Bool) (x : Assignment n)
    (B : Finset (Fin n)) : B ∈ minSensBlocks f x ↔ IsMinSensBlock f x B := by
  classical
  simp [minSensBlocks]

/-- Every sensitive block at `x` contains a minimal sensitive block in `minSensBlocks f x`. -/
theorem exists_minSensBlock_subset {n : ℕ} {f : Assignment n → Bool} {x : Assignment n}
    {B : Finset (Fin n)} (hB : IsSensBlock f x B) :
    ∃ B' ∈ minSensBlocks f x, B' ⊆ B := by
  classical
  let sub := Finset.univ.filter fun B' : Finset (Fin n) => IsSensBlock f x B' ∧ B' ⊆ B
  have hne : sub.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, Finset.Subset.refl B⟩⟩
  obtain ⟨B', hB'm, hmin⟩ := Finset.exists_min_image sub Finset.card hne
  obtain ⟨hB's, hB'sub⟩ := (Finset.mem_filter.mp hB'm).2
  refine ⟨B', (mem_minSensBlocks f x B').mpr ⟨hB's, fun C hCs hCB' => ?_⟩, hB'sub⟩
  have hCm : C ∈ sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCs, hCB'.trans hB'sub⟩
  exact Finset.eq_of_subset_of_card_le hCB' (hmin C hCm)

/-- Distinct minimal sensitive blocks form an inclusion antichain (`B₁ \ B₂` is nonempty). -/
theorem minSensBlocks_antichain {n : ℕ} {f : Assignment n → Bool} {x : Assignment n}
    {B₁ B₂ : Finset (Fin n)} (h1 : B₁ ∈ minSensBlocks f x) (h2 : B₂ ∈ minSensBlocks f x)
    (hne : B₁ ≠ B₂) : (B₁ \ B₂).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hsub : B₁ ⊆ B₂ := Finset.sdiff_eq_empty_iff_subset.mp hemp
  exact hne (((mem_minSensBlocks f x B₂).mp h2).2 B₁ ((mem_minSensBlocks f x B₁).mp h1).1 hsub)

/-- Every coordinate `i` of a minimal sensitive block `B ∈ W(f, x)` is sensitive in `flipBlock x B`. -/
theorem minSensBlocks_flip_singleton {n : ℕ} {f : Assignment n → Bool} {x : Assignment n}
    {B : Finset (Fin n)} (hB : B ∈ minSensBlocks f x) {i : Fin n} (hi : i ∈ B) :
    ({i} : Finset (Fin n)) ∈ minSensBlocks f (flipBlock x B) := by
  obtain ⟨hBs, hBmin⟩ := (mem_minSensBlocks f x B).mp hB
  have heq : flipBlock (flipBlock x B) {i} = flipBlock x (B.erase i) := by
    funext j
    dsimp only [flipBlock]
    by_cases hji : j = i
    · subst hji
      have hnot : j ∉ B.erase j := Finset.notMem_erase j B
      simp [hi, hnot]
    · have hj_mem : j ∈ B.erase i ↔ j ∈ B := Finset.mem_erase.trans (and_iff_right hji)
      simp [hji, hj_mem]
  have hnot_sens : ¬ IsSensBlock f x (B.erase i) := by
    intro hs
    have hEq := hBmin (B.erase i) hs (Finset.erase_subset i B)
    have him : i ∈ B.erase i := hEq.symm ▸ hi
    exact Finset.notMem_erase i B him
  have hfeq : f (flipBlock x (B.erase i)) = f x := by
    by_contra hne; exact hnot_sens hne
  have hsens_i : IsSensBlock f (flipBlock x B) {i} := by
    dsimp only [IsSensBlock]
    rw [heq, hfeq]
    exact Ne.symm hBs
  refine (mem_minSensBlocks f (flipBlock x B) {i}).mpr ⟨hsens_i, fun B' hB's hB'sub => ?_⟩
  rcases Finset.subset_singleton_iff.mp hB'sub with rfl | rfl
  · exfalso
    have hfe : flipBlock (flipBlock x B) ∅ = flipBlock x B := funext fun j => by simp [flipBlock]
    dsimp only [IsSensBlock] at hB's
    rw [hfe] at hB's
    exact hB's rfl
  · rfl

/-- `blockNumber f = 0` iff `f` is a constant Boolean function. -/
theorem blockNumber_eq_zero_iff_const {n : ℕ} (f : Assignment n → Bool) :
    blockNumber f = 0 ↔ ∀ x y : Assignment n, f x = f y := by
  constructor
  · intro h0 x y
    by_contra hne
    let B : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
    have hflip : flipBlock x B = y := by
      funext i
      dsimp only [flipBlock, B]
      by_cases hxy : x i = y i
      · simp [hxy]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxy, not_false_eq_true, ↓reduceIte]
        cases hxi : x i <;> cases hyi : y i <;> simp_all
    have hsens : IsSensBlock f x B := by dsimp only [IsSensBlock]; rw [hflip]; exact Ne.symm hne
    obtain ⟨B', hB'm, _⟩ := exists_minSensBlock_subset hsens
    have hpos : 1 ≤ blockNumberAt f x := Finset.card_pos.mpr ⟨B', hB'm⟩
    have hle : blockNumberAt f x ≤ blockNumber f :=
      Finset.le_sup (f := fun z => blockNumberAt f z) (Finset.mem_univ x)
    omega
  · intro hconst
    dsimp only [blockNumber]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun x _ => Nat.le_zero.mpr ?_
    rw [blockNumberAt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro B hB
    have hs := ((mem_minSensBlocks f x B).mp hB).1
    exact hs (hconst (flipBlock x B) x)

/-- Rational finite probability distribution represented explicitly as a list of `(weight, value)`
entries with nonnegative rational weights summing to `1`. -/
structure RatFinDist (α : Type*) where
  -- Weighted support entries `(weight, element)`.
  entries : List (ℚ × α)
  -- Every entry carries nonnegative probability mass.
  nonneg : ∀ e ∈ entries, 0 ≤ e.1
  -- Total probability mass equals `1`.
  sum_one : (entries.map Prod.fst).sum = 1

namespace RatFinDist

/-- Expected value of `g : α → ℚ` under `D : RatFinDist α`. -/
def expect {α : Type*} (D : RatFinDist α) (g : α → ℚ) : ℚ :=
  (D.entries.map fun e => e.1 * g e.2).sum

/-- Probability that Boolean predicate `P : α → Bool` holds under `D`. -/
def prob {α : Type*} (D : RatFinDist α) (P : α → Bool) : ℚ :=
  D.expect fun a => if P a then 1 else 0

/-- `expect` preserves pointwise bounds. -/
theorem expect_le_expect {α : Type*} (D : RatFinDist α) {g₁ g₂ : α → ℚ}
    (h : ∀ a, g₁ a ≤ g₂ a) : D.expect g₁ ≤ D.expect g₂ := by
  dsimp only [expect]
  have haux : ∀ L : List (ℚ × α), (∀ e ∈ L, 0 ≤ e.1) →
      (L.map fun e => e.1 * g₁ e.2).sum ≤ (L.map fun e => e.1 * g₂ e.2).sum := by
    intro L hnn
    induction L with
    | nil => simp
    | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : e.1 * g₁ e.2 ≤ e.1 * g₂ e.2 :=
          mul_le_mul_of_nonneg_left (h e.2) (hnn e List.mem_cons_self)
        have h2 := ih fun y hy => hnn y (List.mem_cons_of_mem e hy)
        linarith
  exact haux D.entries D.nonneg

/-- `expect` of a constant equals that constant. -/
theorem expect_const {α : Type*} (D : RatFinDist α) (c : ℚ) : D.expect (fun _ => c) = c := by
  dsimp only [expect]
  have haux : ∀ L : List (ℚ × α), (L.map fun e => e.1 * c).sum = (L.map Prod.fst).sum * c := by
    intro L
    induction L with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
  rw [haux, D.sum_one, one_mul]

/-- `expect` of a finite sum commutes with `Finset.sum`. -/
theorem expect_finset_sum {α β : Type*} (D : RatFinDist α) (S : Finset β) (g : β → α → ℚ) :
    D.expect (fun a => ∑ x ∈ S, g x a) = ∑ x ∈ S, D.expect (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simpa using D.expect_const 0
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      have hadd : ∀ (h₁ h₂ : α → ℚ),
          D.expect (fun a => h₁ a + h₂ a) = D.expect h₁ + D.expect h₂ := fun h₁ h₂ => by
        dsimp only [expect]
        have haux : ∀ L : List (ℚ × α),
            (L.map fun e => e.1 * (h₁ e.2 + h₂ e.2)).sum =
            (L.map fun e => e.1 * h₁ e.2).sum + (L.map fun e => e.1 * h₂ e.2).sum := by
          intro L
          induction L with
          | nil => simp
          | cons e es ihL =>
              simp only [List.map_cons, List.sum_cons, ihL]; ring
        exact haux D.entries
      rw [hadd, ih]

/-- `0 ≤ D.prob P` and `D.prob P ≤ 1`. -/
theorem prob_bounds {α : Type*} (D : RatFinDist α) (P : α → Bool) :
    0 ≤ D.prob P ∧ D.prob P ≤ 1 := by
  have h0 : D.expect (fun _ => 0) ≤ D.prob P := D.expect_le_expect fun a => by
    split_ifs <;> norm_num
  have h1 : D.prob P ≤ D.expect (fun _ => 1) := D.expect_le_expect fun a => by
    split_ifs <;> norm_num
  rw [D.expect_const] at h0 h1
  exact ⟨h0, h1⟩

/-- Complement probability: `D.prob (fun a => !P a) = 1 - D.prob P`. -/
theorem prob_not {α : Type*} (D : RatFinDist α) (P : α → Bool) :
    D.prob (fun a => !P a) = 1 - D.prob P := by
  dsimp only [prob, expect]
  have hsum : ∀ L : List (ℚ × α),
      (L.map fun e => e.1 * if (!P e.2) = true then 1 else 0).sum +
      (L.map fun e => e.1 * if P e.2 = true then 1 else 0).sum =
      (L.map Prod.fst).sum := by
    intro L
    induction L with
    | nil => simp
    | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        cases hp : P e.2 <;> simp only [hp, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
          linarith
  have h1 := hsum D.entries
  rw [D.sum_one] at h1
  linarith

/-- Union bound for `RatFinDist.prob` over a `Finset`. -/
theorem prob_exists_finset_le {α β : Type*} (D : RatFinDist α) (S : Finset β)
    (bad : β → α → Bool) :
    D.prob (fun a => @decide (∃ x ∈ S, bad x a = true) (Classical.propDecidable _)) ≤
      ∑ x ∈ S, D.prob (fun a => bad x a) := by
  classical
  dsimp only [prob]
  rw [← D.expect_finset_sum]
  refine D.expect_le_expect fun a => ?_
  by_cases hex : ∃ x ∈ S, bad x a = true
  · have hdec : @decide (∃ x ∈ S, bad x a = true) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) hex
    simp only [hdec, ↓reduceIte]
    obtain ⟨x, hxS, hxbad⟩ := hex
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => by split_ifs <;> norm_num) hxS)
    simp [hxbad]
  · have hdec : @decide (∃ x ∈ S, bad x a = true) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) hex
    simp only [hdec, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num

/-- Witness extraction: if `D.prob P > 0`, there is a positive-weight support element satisfying `P`. -/
theorem exists_mem_of_prob_pos {α : Type*} (D : RatFinDist α) (P : α → Bool)
    (hpos : 0 < D.prob P) : ∃ e ∈ D.entries, 0 < e.1 ∧ P e.2 = true := by
  by_contra hnone
  push Not at hnone
  have hzero : D.prob P = 0 := by
    dsimp only [prob, expect]
    have haux : ∀ L : List (ℚ × α), (∀ e ∈ L, 0 ≤ e.1) →
        (∀ e ∈ L, 0 < e.1 → P e.2 ≠ true) →
        (L.map fun e => e.1 * if P e.2 = true then 1 else 0).sum = 0 := by
      intro L hnn hbad
      induction L with
      | nil => simp
      | cons e es ih =>
          simp only [List.map_cons, List.sum_cons]
          have he0 : e.1 * (if P e.2 = true then (1 : ℚ) else 0) = 0 := by
            rcases eq_or_lt_of_le (hnn e List.mem_cons_self) with hez | hep
            · rw [← hez, zero_mul]
            · have hp : P e.2 = false := Bool.eq_false_iff.mpr (hbad e List.mem_cons_self hep)
              simp [hp]
          rw [he0, zero_add]
          exact ih (fun y hy => hnn y (List.mem_cons_of_mem e hy))
            (fun y hy => hbad y (List.mem_cons_of_mem e hy))
    exact haux D.entries D.nonneg hnone
  linarith

/-- Witness extraction for `expect`: if `c ≤ D.expect g`, some positive-weight support element
achieves `c ≤ g e.2`. -/
theorem exists_mem_of_le_expect {α : Type*} (D : RatFinDist α) (g : α → ℚ) (c : ℚ)
    (hle : c ≤ D.expect g) : ∃ e ∈ D.entries, 0 < e.1 ∧ c ≤ g e.2 := by
  by_contra hnone
  push Not at hnone
  have hlt : D.expect g < D.expect (fun _ => c) := by
    dsimp only [expect]
    have haux : ∀ L : List (ℚ × α), (∀ e ∈ L, 0 ≤ e.1) → 0 < (L.map Prod.fst).sum →
        (∀ e ∈ L, 0 < e.1 → g e.2 < c) →
        (L.map fun e => e.1 * g e.2).sum < (L.map fun e => e.1 * c).sum := by
      intro L
      induction L with
      | nil => intro _ hpos _; simp at hpos
      | cons e es ih =>
          intro hnn hsum hbad
          simp only [List.map_cons, List.sum_cons] at hsum ⊢
          have henn := hnn e List.mem_cons_self
          have hesnn : ∀ y ∈ es, 0 ≤ y.1 := fun y hy => hnn y (List.mem_cons_of_mem e hy)
          have hsum_es : 0 ≤ (es.map Prod.fst).sum := by
            clear ih hsum hbad hnn
            induction es with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons]
                linarith [hesnn y List.mem_cons_self, ihy fun z hz => hesnn z (List.mem_cons_of_mem y hz)]
          rcases eq_or_lt_of_le henn with he0 | hepos
          · rw [← he0, zero_mul, zero_mul, zero_add, zero_add]
            exact ih hesnn (by linarith) fun y hy => hbad y (List.mem_cons_of_mem e hy)
          · have h1 : e.1 * g e.2 < e.1 * c :=
              mul_lt_mul_of_pos_left (hbad e List.mem_cons_self hepos) hepos
            have h2_aux : ∀ M : List (ℚ × α), (∀ y ∈ M, 0 ≤ y.1) →
                (∀ y ∈ M, 0 < y.1 → g y.2 < c) →
                (M.map fun y => y.1 * g y.2).sum ≤ (M.map fun y => y.1 * c).sum := fun M hMn hMb => by
              induction M with
              | nil => simp
              | cons y ys ihy =>
                  simp only [List.map_cons, List.sum_cons]
                  have hy1 : y.1 * g y.2 ≤ y.1 * c := by
                    rcases eq_or_lt_of_le (hMn y List.mem_cons_self) with hy0 | hypos
                    · rw [← hy0, zero_mul, zero_mul]
                    · exact le_of_lt (mul_lt_mul_of_pos_left
                        (hMb y List.mem_cons_self hypos) hypos)
                  have hy2 := ihy (fun z hz => hMn z (List.mem_cons_of_mem y hz))
                    (fun z hz => hMb z (List.mem_cons_of_mem y hz))
                  linarith
            have h2 := h2_aux es hesnn fun y hy => hbad y (List.mem_cons_of_mem e hy)
            linarith
    exact haux D.entries D.nonneg (by rw [D.sum_one]; norm_num) fun e he hp =>
      hnone e he hp
  rw [D.expect_const] at hlt
  linarith

/-- Dirac point mass on `a : α`. -/
def pure {α : Type*} (a : α) : RatFinDist α where
  entries := [(1, a)]
  nonneg := fun e he => by rcases List.mem_singleton.mp he with rfl; norm_num
  sum_one := by simp

/-- Pushforward of `D : RatFinDist α` along `h : α → β`. -/
def map {α β : Type*} (h : α → β) (D : RatFinDist α) : RatFinDist β where
  entries := D.entries.map fun e => (e.1, h e.2)
  nonneg := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact D.nonneg e₀ he₀
  sum_one := by rw [List.map_map]; exact D.sum_one

/-- Product distribution of two independent finite distributions. -/
def prod {α β : Type*} (D₁ : RatFinDist α) (D₂ : RatFinDist β) : RatFinDist (α × β) where
  entries := D₁.entries.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))
  nonneg := fun e he => by
    obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
    exact mul_nonneg (D₁.nonneg e₁ he₁) (D₂.nonneg e₂ he₂)
  sum_one := by
    have haux : ∀ L₁ : List (ℚ × α),
        ((L₁.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))).map
          Prod.fst).sum = (L₁.map Prod.fst).sum * (D₂.entries.map Prod.fst).sum := by
      intro L₁
      induction L₁ with
      | nil => simp
      | cons e₁ rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
            List.map_cons, List.sum_cons, Function.comp_def, ih]
          have hmul : (D₂.entries.map fun e₂ => e₁.1 * e₂.1).sum =
              e₁.1 * (D₂.entries.map Prod.fst).sum := by
            clear ih
            induction D₂.entries with
            | nil => simp
            | cons e₂ r₂ ih₂ =>
                simp only [List.map_cons, List.sum_cons, ih₂]; ring
          rw [hmul, add_mul]
    rw [haux D₁.entries, D₁.sum_one, D₂.sum_one, mul_one]

/-- Product probability of independent conjunctive events. -/
theorem prob_prod {α β : Type*} (D₁ : RatFinDist α) (D₂ : RatFinDist β)
    (P₁ : α → Bool) (P₂ : β → Bool) :
    (D₁.prod D₂).prob (fun ab => P₁ ab.1 && P₂ ab.2) = D₁.prob P₁ * D₂.prob P₂ := by
  dsimp only [prob, expect, prod]
  have haux : ∀ L₁ : List (ℚ × α),
      ((L₁.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))).map
        fun e => e.1 * if (P₁ e.2.1 && P₂ e.2.2) = true then 1 else 0).sum =
      (L₁.map fun e₁ => e₁.1 * if P₁ e₁.2 = true then 1 else 0).sum *
        (D₂.entries.map fun e₂ => e₂.1 * if P₂ e₂.2 = true then 1 else 0).sum := by
    intro L₁
    induction L₁ with
    | nil => simp
    | cons e₁ rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
          List.map_cons, List.sum_cons, Function.comp_def, ih]
        have hinner : (D₂.entries.map fun e₂ =>
            (e₁.1 * e₂.1) * if (P₁ e₁.2 && P₂ e₂.2) = true then 1 else 0).sum =
            (e₁.1 * if P₁ e₁.2 = true then 1 else 0) *
              (D₂.entries.map fun e₂ => e₂.1 * if P₂ e₂.2 = true then 1 else 0).sum := by
          clear ih
          induction D₂.entries with
          | nil => simp
          | cons e₂ r₂ ih₂ =>
              simp only [List.map_cons, List.sum_cons, ih₂]
              cases P₁ e₁.2 <;> cases P₂ e₂.2
              all_goals (simp; try ring)
        rw [hinner, add_mul]
  exact haux D₁.entries

/-- Independent `ℓ`-fold repetition `D^{⊗ ℓ}` producing `List α` of length `ℓ`. -/
def repDist {α : Type*} : ℕ → RatFinDist α → RatFinDist (List α)
  | 0, _ => RatFinDist.pure []
  | ℓ + 1, D => (D.prod (repDist ℓ D)).map fun p => p.1 :: p.2

/-- Every element in the support of `repDist ℓ D` has length `ℓ` and entries from `D.entries`. -/
theorem repDist_mem {α : Type*} :
    ∀ (ℓ : ℕ) (D : RatFinDist α) (e : ℚ × List α), e ∈ (repDist ℓ D).entries →
      e.2.length = ℓ ∧ ∀ a ∈ e.2, ∃ e₀ ∈ D.entries, e₀.2 = a
  | 0, _, e, he => by
      rcases List.mem_singleton.mp he with rfl
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | ℓ + 1, D, e, he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
      have ih := repDist_mem ℓ D e₂ he₂
      refine ⟨by simp [ih.1], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨e₁, he₁, rfl⟩
      · exact ih.2 a ha'

/-- Exact product probability for `List.all` under `repDist ℓ D`. -/
theorem repDist_prob_all {α : Type*} (ℓ : ℕ) (D : RatFinDist α) (P : α → Bool) :
    (repDist ℓ D).prob (fun xs => xs.all P) = (D.prob P) ^ ℓ := by
  induction ℓ with
  | zero => simp [repDist, pure, prob, expect]
  | succ k ih =>
      have hmap : (repDist (k + 1) D).prob (fun xs => xs.all P) =
          (D.prod (repDist k D)).prob (fun ab => P ab.1 && (fun xs => xs.all P) ab.2) := by
        dsimp only [repDist, prob, expect, map]
        rw [List.map_map]
        rfl
      rw [hmap, RatFinDist.prob_prod D (repDist k D) P (fun xs => xs.all P), ih, pow_succ']

end RatFinDist

/-- A rational randomized decision tree `RandDT n α` is a `RatFinDist (QueryDT n α)`. -/
abbrev RandDT (n : ℕ) (α : Type) := RatFinDist (QueryDT n α)

/-- Maximum leaf size of any deterministic tree in `T.entries` (at least `1`). -/
def RandDT.size {n : ℕ} {α : Type} (T : RandDT n α) : ℕ :=
  T.entries.foldr (fun e acc => max (dtLeaves e.2) acc) 1

/-- Every tree in `T.entries` has `dtLeaves e.2 ≤ T.size`. -/
theorem RandDT.dtLeaves_le_size {n : ℕ} {α : Type} (T : RandDT n α) :
    ∀ e ∈ T.entries, dtLeaves e.2 ≤ T.size := by
  dsimp only [RandDT.size]
  induction T.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact (ih e hrest).trans (Nat.le_max_right _ _)

/-- Upper bound criterion for `RandDT.size`. -/
theorem RandDT.size_le_of_all {n : ℕ} {α : Type} (T : RandDT n α) {s : ℕ} (hs : 1 ≤ s)
    (h : ∀ e ∈ T.entries, dtLeaves e.2 ≤ s) : T.size ≤ s := by
  dsimp only [RandDT.size]
  have haux : ∀ L : List (ℚ × QueryDT n α), (∀ e ∈ L, dtLeaves e.2 ≤ s) →
      L.foldr (fun e acc => max (dtLeaves e.2) acc) 1 ≤ s := fun L hL => by
    induction L with
    | nil => exact hs
    | cons a rest ih =>
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux T.entries h

/-- Every `RandDT` has `1 ≤ T.size`. -/
theorem RandDT.one_le_size {n : ℕ} {α : Type} (T : RandDT n α) : 1 ≤ T.size := by
  dsimp only [RandDT.size]
  induction T.entries with
  | nil => exact le_refl 1
  | cons a rest ih => simp only [List.foldr_cons]; exact ih.trans (Nat.le_max_right _ _)

/-- Worst-case error probability of `T : RandDT n α` against `f` at input `x`. -/
noncomputable def RandDT.errProb {n : ℕ} {α : Type} [DecidableEq α] (T : RandDT n α)
    (f : Assignment n → α) (x : Assignment n) : ℚ :=
  T.prob fun t => decide (t.eval x ≠ f x)

/-- Predicate `HasRandDTSize f ε s`: `f` has an `ε`-error randomized DT of size at most `s`. -/
def HasRandDTSize {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (s : ℕ) : Prop :=
  ∃ T : RandDT n Bool, T.size ≤ s ∧ ∀ x : Assignment n, T.errProb f x ≤ ε

/-- Randomized decision tree size complexity `RSize^{dt}_ε(f)` (defined for `0 ≤ ε`). -/
noncomputable def rSizeDT {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) : ℕ := by
  classical
  exact Nat.find (p := fun s => HasRandDTSize f ε s)
    (let t := PNP.DeterministicQueryLiftingCore.fullQueryDT f
     let hc := (PNP.DeterministicQueryLiftingCore.fullQueryDT_spec f).2
     ⟨dtLeaves t, RatFinDist.pure t, by simp [RandDT.size, RatFinDist.pure, dtLeaves_pos t],
       fun x => by
         dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
         have hce : t.eval x = f x := hc x
         simp [hce]; exact hε⟩)

/-- Witness extraction for `rSizeDT f ε hε`. -/
theorem rSizeDT_spec {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    HasRandDTSize f ε (rSizeDT f ε hε) := by
  classical
  exact Nat.find_spec (p := fun s => HasRandDTSize f ε s) _

/-- Minimality property of `rSizeDT f ε hε`. -/
theorem rSizeDT_le_of_hasRandDTSize {n : ℕ} {f : Assignment n → Bool} {ε : ℚ} (hε : 0 ≤ ε)
    {s : ℕ} (h : HasRandDTSize f ε s) : rSizeDT f ε hε ≤ s := by
  classical
  exact Nat.find_min' (p := fun k => HasRandDTSize f ε k) _ h

/-- Every Boolean function satisfies `1 ≤ rSizeDT f ε hε`. -/
theorem one_le_rSizeDT {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    1 ≤ rSizeDT f ε hε := by
  obtain ⟨T, hT, _⟩ := rSizeDT_spec f ε hε
  exact T.one_le_size.trans hT

/-- If `rSizeDT f ε hε = 1` with `ε < 1 / 2`, then `f` must be a constant function. -/
theorem const_of_rSizeDT_eq_one {n : ℕ} {f : Assignment n → Bool} {ε : ℚ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (h1 : rSizeDT f ε hε0 = 1) :
    ∀ x y : Assignment n, f x = f y := by
  obtain ⟨T, hTsize, hTerr⟩ := rSizeDT_spec f ε hε0
  rw [h1] at hTsize
  have hleaf : ∀ e ∈ T.entries, ∃ b : Bool, e.2 = .leaf b := by
    intro e he
    have hle := (T.dtLeaves_le_size e he).trans hTsize
    cases ht : e.2 with
    | leaf b => exact ⟨b, rfl⟩
    | branch q k =>
        rw [ht] at hle
        have hF := dtLeaves_pos (k false)
        have hT := dtLeaves_pos (k true)
        dsimp only [dtLeaves] at hle
        omega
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
    have hz : RatFinDist.prob T (fun t => decide (t.eval z ≠ f z)) ≤ ε := hTerr z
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

/-- **Lemma 2.10 (`lem_2_10`):**
For an `ε`-error randomized decision tree `T` computing `f`, an input `y`, a sensitive block
`B ∈ W(f, y)` (or any sensitive block `B`), and a family `W` of sensitive blocks at `y`:
- (a) `Pr[Q_T(y) ∩ B = ∅] ≤ 2 * ε`;
- (b) `Pr[Q_{T^{⊗ ℓ}}(y) ∩ B = ∅] ≤ (2 * ε) ^ ℓ`;
- (c) `Pr[Q_{T^{⊗ ℓ}}(y) hits every block in W] ≥ 1 - (2 * ε) ^ ℓ * |W|`. -/
theorem lem_2_10 {n : ℕ} {f : Assignment n → Bool} {ε : ℚ} (_hε : 0 ≤ ε)
    (T : RandDT n Bool) (hT : ∀ x, T.errProb f x ≤ ε) (y : Assignment n) :
    (∀ B : Finset (Fin n), IsSensBlock f y B →
      T.prob (fun t => decide (∀ q ∈ t.trace y, q ∉ B)) ≤ 2 * ε) ∧
    (∀ (ℓ : ℕ) (B : Finset (Fin n)), IsSensBlock f y B →
      (RatFinDist.repDist ℓ T).prob
        (fun ts => decide (∀ t ∈ ts, ∀ q ∈ t.trace y, q ∉ B)) ≤ (2 * ε) ^ ℓ) ∧
    (∀ (ℓ : ℕ) (W : Finset (Finset (Fin n))),
      (∀ B ∈ W, IsSensBlock f y B) →
      1 - (2 * ε) ^ ℓ * (W.card : ℚ) ≤
        (RatFinDist.repDist ℓ T).prob
          (fun ts => decide (∀ B ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace y, q ∈ B))) := by
  have hpartA : ∀ B : Finset (Fin n), IsSensBlock f y B →
      T.prob (fun t => decide (∀ q ∈ t.trace y, q ∉ B)) ≤ 2 * ε := by
    intro B hB
    let yB := flipBlock y B
    have hfne : f y ≠ f yB := Ne.symm hB
    have hmiss_imp : ∀ t : QueryDT n Bool, (∀ q ∈ t.trace y, q ∉ B) →
        (t.eval y ≠ f y) ∨ (t.eval yB ≠ f yB) := by
      intro t hmiss
      have heq_on : ∀ q ∈ t.trace y, y q = yB q := fun q hq => by
        have hnot : q ∉ B := hmiss q hq
        simp [yB, flipBlock, hnot]
      have hev : t.eval y = t.eval yB := PNP.QueryTFNP.QueryDT.eval_eq_of_trace_eq t heq_on
      by_contra hboth
      push Not at hboth
      exact hfne (hboth.1.symm.trans (hev.trans hboth.2))
    have hle : T.prob (fun t => decide (∀ q ∈ t.trace y, q ∉ B)) ≤
        T.errProb f y + T.errProb f yB := by
      dsimp only [RandDT.errProb, RatFinDist.prob]
      have hadd : T.expect (fun t => if decide (t.eval y ≠ f y) then 1 else 0) +
          T.expect (fun t => if decide (t.eval yB ≠ f yB) then 1 else 0) =
          T.expect (fun t => (if decide (t.eval y ≠ f y) then (1 : ℚ) else 0) +
            (if decide (t.eval yB ≠ f yB) then 1 else 0)) := by
        dsimp only [RatFinDist.expect]
        have haux : ∀ L : List (ℚ × QueryDT n Bool),
            (L.map fun e => e.1 * if decide (e.2.eval y ≠ f y) then 1 else 0).sum +
            (L.map fun e => e.1 * if decide (e.2.eval yB ≠ f yB) then 1 else 0).sum =
            (L.map fun e => e.1 * ((if decide (e.2.eval y ≠ f y) then 1 else 0) +
              (if decide (e.2.eval yB ≠ f yB) then 1 else 0))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons e es ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                List.map_cons, List.sum_cons, ← ih]
              ring
        exact haux T.entries
      rw [hadd]
      refine T.expect_le_expect fun t => ?_
      by_cases hm : ∀ q ∈ t.trace y, q ∉ B
      · simp only [decide_eq_true hm, ↓reduceIte]
        rcases hmiss_imp t hm with h1 | h2
        · simp only [decide_eq_true h1, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [decide_eq_true h2, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    linarith [hT y, hT yB]
  have hpartB : ∀ (ℓ : ℕ) (B : Finset (Fin n)), IsSensBlock f y B →
      (RatFinDist.repDist ℓ T).prob
        (fun ts => decide (∀ t ∈ ts, ∀ q ∈ t.trace y, q ∉ B)) ≤ (2 * ε) ^ ℓ := by
    intro ℓ B hB
    have heq : (fun ts : List (QueryDT n Bool) => decide (∀ t ∈ ts, ∀ q ∈ t.trace y, q ∉ B)) =
        fun ts => ts.all (fun t => decide (∀ q ∈ t.trace y, q ∉ B)) := by
      funext ts
      by_cases h : ∀ t ∈ ts, ∀ q ∈ t.trace y, q ∉ B
      · rw [decide_eq_true h, eq_comm, List.all_eq_true]
        intro t ht; exact decide_eq_true (h t ht)
      · rw [decide_eq_false h, eq_comm, Bool.eq_false_iff]
        intro hall
        apply h
        intro t ht
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hall t ht)
    rw [heq, RatFinDist.repDist_prob_all]
    exact pow_le_pow_left₀ (T.prob_bounds _).1 (hpartA B hB) ℓ
  have hpartC : ∀ (ℓ : ℕ) (W : Finset (Finset (Fin n))),
      (∀ B ∈ W, IsSensBlock f y B) →
      1 - (2 * ε) ^ ℓ * (W.card : ℚ) ≤
        (RatFinDist.repDist ℓ T).prob
          (fun ts => decide (∀ B ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace y, q ∈ B)) := by
    intro ℓ W hW
    let bad : Finset (Fin n) → List (QueryDT n Bool) → Bool :=
      fun B ts => decide (∀ t ∈ ts, ∀ q ∈ t.trace y, q ∉ B)
    have hcomp : (fun ts => decide (∀ B ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace y, q ∈ B)) =
        fun ts => !(@decide (∃ B ∈ W, bad B ts = true) (Classical.propDecidable _)) := by
      funext ts
      by_cases h : ∀ B ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace y, q ∈ B
      · rw [decide_eq_true h]
        have hdec : @decide (∃ B ∈ W, bad B ts = true) (Classical.propDecidable _) = false := by
          rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
          push Not
          intro B hBW
          dsimp only [bad]
          rw [ne_eq, decide_eq_true_eq]
          push Not
          exact h B hBW
        rw [hdec]; rfl
      · rw [decide_eq_false h]
        have hdec : @decide (∃ B ∈ W, bad B ts = true) (Classical.propDecidable _) = true := by
          rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
          push Not at h
          obtain ⟨B, hBW, hB⟩ := h
          exact ⟨B, hBW, decide_eq_true hB⟩
        rw [hdec]; rfl
    rw [hcomp, RatFinDist.prob_not]
    have hub := RatFinDist.prob_exists_finset_le (RatFinDist.repDist ℓ T) W bad
    have hsum_le : ∑ B ∈ W, (RatFinDist.repDist ℓ T).prob (fun ts => bad B ts) ≤
        (2 * ε) ^ ℓ * (W.card : ℚ) := by
      calc ∑ B ∈ W, (RatFinDist.repDist ℓ T).prob (fun ts => bad B ts)
          ≤ ∑ _ ∈ W, (2 * ε) ^ ℓ :=
            Finset.sum_le_sum fun B hB => hpartB ℓ B (hW B hB)
        _ = (W.card : ℚ) * (2 * ε) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * ε) ^ ℓ * (W.card : ℚ) := mul_comm _ _
    linarith
  exact ⟨hpartA, hpartB, hpartC⟩

/-- **Proposition 2.11 (`prop_2_11_cert_iff_hits_minSensBlocks`):**
A coordinate set `Q ⊆ Fin n` contains a certificate for `f` at `x` iff `Q` intersects every
minimal sensitive block in `minSensBlocks f x`. -/
theorem prop_2_11_cert_iff_hits_minSensBlocks {n : ℕ} (f : Assignment n → Bool) (x : Assignment n)
    (Q : Finset (Fin n)) :
    (∀ y : Assignment n, (∀ i ∈ Q, x i = y i) → f y = f x) ↔
      ∀ B ∈ minSensBlocks f x, ∃ i ∈ Q, i ∈ B := by
  constructor
  · intro hcert B hB
    by_contra hmiss
    push Not at hmiss
    let y := flipBlock x B
    have hag : ∀ i ∈ Q, x i = y i := fun i hi => by
      have hni : i ∉ B := hmiss i hi
      simp [y, flipBlock, hni]
    have hfeq := hcert y hag
    exact ((mem_minSensBlocks f x B).mp hB).1 hfeq
  · intro hhit y hag
    by_contra hne
    let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
    have hflip : flipBlock x S = y := by
      funext i
      dsimp only [flipBlock, S]
      by_cases hxy : x i = y i
      · simp [hxy]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxy, not_false_eq_true, ↓reduceIte]
        cases hxi : x i <;> cases hyi : y i <;> simp_all
    have hsens : IsSensBlock f x S := by dsimp only [IsSensBlock]; rw [hflip]; exact hne
    obtain ⟨B, hBm, hBS⟩ := exists_minSensBlock_subset hsens
    obtain ⟨i, hiQ, hiB⟩ := hhit B hBm
    have hiS : i ∈ S := hBS hiB
    have hne_i : x i ≠ y i := (Finset.mem_filter.mp hiS).2
    exact hne_i (hag i hiQ)

/-! ## Section 4: Leaf Indexing & Repaired Lemmas 3.2–3.3 (`[CDMRS22-E3]`) -/

/-- Canonical leaf index `dtLeafIdx t x : Fin (dtLeaves t)` reached by `t` on input `x`. -/
def dtLeafIdx {n : ℕ} {α : Type} :
    (t : QueryDT n α) → Assignment n → Fin (dtLeaves t)
  | .leaf _, _ => ⟨0, Nat.zero_lt_one⟩
  | .branch q k, x =>
      if _ : x q = false then
        ⟨(dtLeafIdx (k false) x).1,
          lt_of_lt_of_le (dtLeafIdx (k false) x).2 (Nat.le_add_right _ _)⟩
      else
        ⟨dtLeaves (k false) + (dtLeafIdx (k true) x).1, by
          dsimp only [dtLeaves]
          exact Nat.add_lt_add_left (dtLeafIdx (k true) x).2 _⟩

/-- Two inputs reaching the same leaf index in `t` follow identical traces and agree on every
queried coordinate. -/
theorem dtLeafIdx_eq_imp_trace_eq {n : ℕ} {α : Type} :
    ∀ (t : QueryDT n α) (x y : Assignment n),
      dtLeafIdx t x = dtLeafIdx t y → t.trace x = t.trace y ∧ ∀ q ∈ t.trace x, x q = y q
  | .leaf _, _, _, _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | .branch q k, x, y, heq => by
      dsimp only [dtLeafIdx] at heq
      have hfin := congrArg Fin.val heq
      cases hx : x q <;> cases hy : y q <;>
        simp only [hx, hy, Bool.false_eq_true, Bool.true_eq_false, ↓reduceDIte] at hfin
      · have hsub : dtLeafIdx (k false) x = dtLeafIdx (k false) y := Fin.ext hfin
        obtain ⟨htr, hag⟩ := dtLeafIdx_eq_imp_trace_eq (k false) x y hsub
        refine ⟨by simp [PNP.QueryTFNP.QueryDT.trace, hx, hy, htr], fun i hi => ?_⟩
        simp only [PNP.QueryTFNP.QueryDT.trace, hx, List.mem_cons] at hi
        rcases hi with rfl | hi'
        · rw [hx, hy]
        · exact hag i hi'
      · have hlt := (dtLeafIdx (k false) x).2
        omega
      · have hlt := (dtLeafIdx (k false) y).2
        omega
      · have hsub : dtLeafIdx (k true) x = dtLeafIdx (k true) y := Fin.ext (by omega)
        obtain ⟨htr, hag⟩ := dtLeafIdx_eq_imp_trace_eq (k true) x y hsub
        refine ⟨by simp [PNP.QueryTFNP.QueryDT.trace, hx, hy, htr], fun i hi => ?_⟩
        simp only [PNP.QueryTFNP.QueryDT.trace, hx, List.mem_cons] at hi
        rcases hi with rfl | hi'
        · rw [hx, hy]
        · exact hag i hi'

-- Embed leaf indices of a tree list `ts` into `Fin ts.length → Fin S`.
private def tsLeafTuple {n : ℕ} (S : ℕ) (ts : List (QueryDT n Bool))
    (hS : ∀ t ∈ ts, dtLeaves t ≤ S) (x : Assignment n) : Fin ts.length → Fin S :=
  fun idx => ⟨(dtLeafIdx ts[idx.1] x).1,
    lt_of_lt_of_le (dtLeafIdx ts[idx.1] x).2 (hS ts[idx.1] (List.getElem_mem idx.2))⟩

private theorem tsLeafTuple_eq_imp_agree {n : ℕ} (S : ℕ) (ts : List (QueryDT n Bool))
    (hS : ∀ t ∈ ts, dtLeaves t ≤ S) {x y : Assignment n}
    (heq : tsLeafTuple S ts hS x = tsLeafTuple S ts hS y) :
    ∀ t ∈ ts, ∀ q ∈ t.trace x, x q = y q := by
  intro t ht q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  have hk_eq := congrArg Fin.val (congrFun heq ⟨k, hk⟩)
  dsimp only [tsLeafTuple] at hk_eq
  exact (dtLeafIdx_eq_imp_trace_eq ts[k] x y (Fin.ext hk_eq)).2 q hq

-- Exact `(2 / 3) ^ (2 * Nat.clog 2 M + 2) * M ≤ 4 / 9` bound for all `M ≥ 1`.
private theorem two_thirds_rep_mul_le (M : ℕ) (_hM : 1 ≤ M) :
    (2 / 3 : ℚ) ^ (2 * Nat.clog 2 M + 2) * (M : ℚ) ≤ 4 / 9 := by
  set c := Nat.clog 2 M
  have hMp : (M : ℚ) ≤ (2 : ℚ) ^ c := by exact_mod_cast Nat.le_pow_clog (by decide) M
  have hpow : (2 / 3 : ℚ) ^ (2 * c + 2) = (4 / 9 : ℚ) * (4 / 9 : ℚ) ^ c := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hpow]
  calc (4 / 9 : ℚ) * (4 / 9 : ℚ) ^ c * (M : ℚ)
      ≤ (4 / 9 : ℚ) * (4 / 9 : ℚ) ^ c * (2 : ℚ) ^ c :=
        mul_le_mul_of_nonneg_left hMp (by positivity)
    _ = (4 / 9 : ℚ) * ((4 / 9 : ℚ) * 2) ^ c := by rw [mul_pow]; ring
    _ ≤ (4 / 9 : ℚ) * 1 ^ c :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) c) (by norm_num)
    _ = 4 / 9 := by simp

/-- **Repaired Lemma 3.2 (`[CDMRS22-E3]`, `lem_3_2_blockNumber_le`):**
For every Boolean function `f : {0, 1}^n → Bool` and input `x`, letting `S = rSizeDT f (1 / 3)`
and `ℓ = 2 * Nat.clog 2 (max 1 n) + 2`, we have `#bs(f, x) ≤ 2 * S ^ ℓ`
(and globally `#bs(f) ≤ 2 * S ^ ℓ`). -/
theorem lem_3_2_blockNumber_le {n : ℕ} (f : Assignment n → Bool) :
    let S := rSizeDT f (1 / 3) (by norm_num)
    let ℓ := 2 * Nat.clog 2 (max 1 n) + 2
    (∀ x : Assignment n, blockNumberAt f x ≤ 2 * S ^ ℓ) ∧
    blockNumber f ≤ 2 * S ^ ℓ := by
  intro S ℓ
  have hpoint : ∀ x : Assignment n, blockNumberAt f x ≤ 2 * S ^ ℓ := by
    intro x
    by_cases hb0 : blockNumberAt f x = 0
    · rw [hb0]; exact Nat.zero_le _
    · have hb_pos : 1 ≤ blockNumberAt f x := Nat.pos_of_ne_zero hb0
      obtain ⟨T, hTsize, hTerr⟩ := rSizeDT_spec f (1 / 3) (by norm_num)
      change T.size ≤ S at hTsize
      let rep := RatFinDist.repDist ℓ T
      let hitsBlock : Finset (Fin n) → List (QueryDT n Bool) → Bool := fun B ts =>
        @decide (∀ i ∈ B, ∃ t ∈ ts, ∃ q ∈ t.trace (flipBlock x B), q = i)
          (Classical.propDecidable _)
      have hprob_ge : ∀ B ∈ minSensBlocks f x, (1 / 2 : ℚ) ≤ rep.prob (hitsBlock B) := by
        intro B hB
        let yB := flipBlock x B
        let W : Finset (Finset (Fin n)) := B.image singleton
        have hW_sens : ∀ C ∈ W, IsSensBlock f yB C := by
          intro C hC
          obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hC
          exact ((mem_minSensBlocks f yB {i}).mp (minSensBlocks_flip_singleton hB hiB)).1
        have hW_card : W.card ≤ max 1 n := by
          have h1 : W.card ≤ B.card := Finset.card_image_le
          have h2 : B.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ B
          exact (h1.trans h2).trans (le_max_right 1 n)
        have h210 := (lem_2_10 (by norm_num : (0 : ℚ) ≤ 1 / 3) T hTerr yB).2.2 ℓ W hW_sens
        have heq_pred : (fun ts => decide (∀ C ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace yB, q ∈ C)) =
            hitsBlock B := by
          funext ts
          dsimp only [hitsBlock, yB]
          have hiff : (∀ C ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace yB, q ∈ C) ↔
              (∀ i ∈ B, ∃ t ∈ ts, ∃ q ∈ t.trace yB, q = i) := by
            constructor
            · intro h i hi
              obtain ⟨t, ht, q, hq, hqm⟩ := h {i} (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
              exact ⟨t, ht, q, hq, Finset.mem_singleton.mp hqm⟩
            · intro h C hC
              obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hC
              obtain ⟨t, ht, q, hq, rfl⟩ := h i hiB
              exact ⟨t, ht, q, hq, Finset.mem_singleton_self _⟩
          dsimp only [yB] at hiff
          by_cases h1 : ∀ C ∈ W, ∃ t ∈ ts, ∃ q ∈ t.trace (flipBlock x B), q ∈ C
          · rw [decide_eq_true h1, eq_comm]
            exact @decide_eq_true _ (Classical.propDecidable _) (hiff.mp h1)
          · rw [decide_eq_false h1, eq_comm]
            exact @decide_eq_false _ (Classical.propDecidable _) (fun h2 => h1 (hiff.mpr h2))
        rw [heq_pred] at h210
        have hdecay : (2 * (1 / 3 : ℚ)) ^ ℓ * (W.card : ℚ) ≤ 1 / 2 := by
          have hmul : (2 / 3 : ℚ) ^ ℓ * (W.card : ℚ) ≤
              (2 / 3 : ℚ) ^ ℓ * ((max 1 n : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hW_card) (pow_nonneg (by norm_num) ℓ)
          have h49 := two_thirds_rep_mul_le (max 1 n) (le_max_left 1 n)
          change (2 / 3 : ℚ) ^ ℓ * ((max 1 n : ℕ) : ℚ) ≤ 4 / 9 at h49
          norm_num
          linarith
        norm_num at h210
        linarith
      let countHits : List (QueryDT n Bool) → ℚ := fun ts =>
        ∑ B ∈ minSensBlocks f x, if hitsBlock B ts = true then (1 : ℚ) else 0
      have hexp_ge : (blockNumberAt f x : ℚ) / 2 ≤ rep.expect countHits := by
        dsimp only [countHits]
        rw [rep.expect_finset_sum]
        have hsum_ge : ∑ _ ∈ minSensBlocks f x, (1 / 2 : ℚ) ≤
            ∑ B ∈ minSensBlocks f x, rep.prob (hitsBlock B) :=
          Finset.sum_le_sum fun B hB => hprob_ge B hB
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
        dsimp only [RatFinDist.prob] at hsum_ge
        change (blockNumberAt f x : ℚ) * (1 / 2) ≤ _ at hsum_ge
        linarith
      obtain ⟨e, he_mem, _, he_ge⟩ := rep.exists_mem_of_le_expect countHits _ hexp_ge
      obtain ⟨hlen_ts, hsupp_ts⟩ := RatFinDist.repDist_mem ℓ T e he_mem
      have hS_ts : ∀ t ∈ e.2, dtLeaves t ≤ S := fun t ht => by
        obtain ⟨e₀, he₀, rfl⟩ := hsupp_ts t ht
        exact (T.dtLeaves_le_size e₀ he₀).trans hTsize
      let W' := (minSensBlocks f x).filter fun B => hitsBlock B e.2 = true
      have hW'_card : (blockNumberAt f x : ℚ) / 2 ≤ (W'.card : ℚ) := by
        have hcount_eq : countHits e.2 = (W'.card : ℚ) := by
          dsimp only [countHits, W']
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
        linarith
      have hW'_le : W'.card ≤ S ^ ℓ := by
        have hinj : Set.InjOn (fun B => tsLeafTuple S e.2 hS_ts (flipBlock x B)) (W' : Set (Finset (Fin n))) := by
          intro B₁ hB1 B₂ hB2 htuple
          by_contra hne
          have hB1' := (Finset.mem_filter.mp hB1).1
          have hB2' := (Finset.mem_filter.mp hB2).1
          have hhits1 : hitsBlock B₁ e.2 = true := (Finset.mem_filter.mp hB1).2
          obtain ⟨i, hi⟩ := minSensBlocks_antichain hB1' hB2' hne
          obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
          have hhit_i : ∃ t ∈ e.2, ∃ q ∈ t.trace (flipBlock x B₁), q = i :=
            (@of_decide_eq_true _ (Classical.propDecidable _) hhits1) i hi1
          obtain ⟨t, ht, q, hq, rfl⟩ := hhit_i
          have heq_q := tsLeafTuple_eq_imp_agree S e.2 hS_ts htuple t ht q hq
          simp [flipBlock, hi1, hi2] at heq_q
        have hcard := Finset.card_le_card_of_injOn (fun B => tsLeafTuple S e.2 hS_ts (flipBlock x B))
          (fun _ _ => Finset.mem_univ _) hinj
        simpa [Fintype.card_fun, Fintype.card_fin, hlen_ts] using hcard
      have hnat : blockNumberAt f x ≤ 2 * W'.card := by
        have h2 : (blockNumberAt f x : ℚ) ≤ 2 * (W'.card : ℚ) := by linarith
        exact_mod_cast h2
      exact hnat.trans (Nat.mul_le_mul_left 2 hW'_le)
  exact ⟨hpoint, Finset.sup_le fun x _ => hpoint x⟩

/-- **Repaired Lemma 3.3 (`[CDMRS22-E3]`, `lem_3_3_coverNum_le`):**
For every Boolean function `f : {0, 1}^n → Bool`:
- if `#bs(f) = 0`, then `f` is constant and `N(f) = 1`;
- if `1 ≤ #bs(f)`, then letting `S = rSizeDT f (1 / 3)` and `ℓ = 2 * Nat.clog 2 (#bs(f)) + 2`,
  `N(f) ≤ n * S ^ ℓ`. -/
theorem lem_3_3_coverNum_le {n : ℕ} (f : Assignment n → Bool) :
    let S := rSizeDT f (1 / 3) (by norm_num)
    (blockNumber f = 0 → coverNum f = 1) ∧
    (1 ≤ blockNumber f → coverNum f ≤ n * S ^ (2 * Nat.clog 2 (blockNumber f) + 2)) := by
  intro S
  constructor
  · intro hb0
    exact coverNum_eq_one_of_const f ((blockNumber_eq_zero_iff_const f).mp hb0)
  · intro hb1
    have hn_pos : 1 ≤ n := by
      by_contra hn0
      have hnz : n = 0 := by omega
      subst hnz
      have hconst : ∀ x y : Assignment 0, f x = f y := fun x y => by
        have hxy : x = y := funext fun i => Fin.elim0 i
        rw [hxy]
      have hb0 := (blockNumber_eq_zero_iff_const f).mpr hconst
      omega
    let M := blockNumber f
    let ℓ := 2 * Nat.clog 2 M + 2
    obtain ⟨T, hTsize, hTerr⟩ := rSizeDT_spec f (1 / 3) (by norm_num)
    change T.size ≤ S at hTsize
    let rep := RatFinDist.repDist ℓ T
    let repN := RatFinDist.repDist n rep
    let hitsAt : Assignment n → List (QueryDT n Bool) → Bool := fun x ts =>
      @decide (∀ B ∈ minSensBlocks f x, ∃ t ∈ ts, ∃ q ∈ t.trace x, q ∈ B)
        (Classical.propDecidable _)
    have hfail_each : ∀ x : Assignment n, rep.prob (fun ts => !hitsAt x ts) ≤ 4 / 9 := by
      intro x
      have hW_sens : ∀ B ∈ minSensBlocks f x, IsSensBlock f x B := fun B hB =>
        ((mem_minSensBlocks f x B).mp hB).1
      have h210 := (lem_2_10 (by norm_num : (0 : ℚ) ≤ 1 / 3) T hTerr x).2.2 ℓ (minSensBlocks f x) hW_sens
      have heq : (fun ts => decide (∀ B ∈ minSensBlocks f x, ∃ t ∈ ts, ∃ q ∈ t.trace x, q ∈ B)) =
          hitsAt x := by
        funext ts; dsimp only [hitsAt]; simp only [decide_eq_decide]
      rw [heq] at h210
      rw [rep.prob_not]
      have hcard_le : (minSensBlocks f x).card ≤ M :=
        Finset.le_sup (f := fun z => blockNumberAt f z) (Finset.mem_univ x)
      have h49 := two_thirds_rep_mul_le M hb1
      have hmul : (2 / 3 : ℚ) ^ ℓ * ((minSensBlocks f x).card : ℚ) ≤
          (2 / 3 : ℚ) ^ ℓ * (M : ℚ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (pow_nonneg (by norm_num) ℓ)
      norm_num at h210 ⊢
      change (2 / 3 : ℚ) ^ ℓ * (M : ℚ) ≤ 4 / 9 at h49
      linarith
    have hfail_allN : ∀ x : Assignment n,
        repN.prob (fun tss => tss.all fun ts => !hitsAt x ts) < (1 / 2 : ℚ) ^ n := by
      intro x
      rw [RatFinDist.repDist_prob_all]
      have hnn := (rep.prob_bounds (fun ts => !hitsAt x ts)).1
      have hlt : rep.prob (fun ts => !hitsAt x ts) < 1 / 2 := lt_of_le_of_lt (hfail_each x) (by norm_num)
      exact pow_lt_pow_left₀ hlt hnn (Nat.ne_of_gt hn_pos)
    have hbad_lt_one :
        repN.prob (fun tss =>
          @decide (∃ x ∈ (Finset.univ : Finset (Assignment n)),
            (tss.all fun ts => !hitsAt x ts) = true) (Classical.propDecidable _)) < 1 := by
      have hub := RatFinDist.prob_exists_finset_le repN (Finset.univ : Finset (Assignment n))
        (fun x tss => tss.all fun ts => !hitsAt x ts)
      have hsum_lt : ∑ x : Assignment n, repN.prob (fun tss => tss.all fun ts => !hitsAt x ts) <
          ∑ _ : Assignment n, (1 / 2 : ℚ) ^ n :=
        Finset.sum_lt_sum (fun x _ => le_of_lt (hfail_allN x))
          ⟨assignZero n, Finset.mem_univ _, hfail_allN (assignZero n)⟩
      have hsum_one : ∑ _ : Assignment n, (1 / 2 : ℚ) ^ n = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← mul_pow]
        norm_num
      linarith
    have hgood_pos :
        0 < repN.prob (fun tss =>
          !(@decide (∃ x ∈ (Finset.univ : Finset (Assignment n)),
            (tss.all fun ts => !hitsAt x ts) = true) (Classical.propDecidable _))) := by
      rw [repN.prob_not]
      linarith
    obtain ⟨e, he_mem, _, he_good⟩ := repN.exists_mem_of_prob_pos _ hgood_pos
    obtain ⟨hlen_tss, hsupp_tss⟩ := RatFinDist.repDist_mem n rep e he_mem
    have hall_cover : ∀ x : Assignment n, ∃ ts ∈ e.2, hitsAt x ts = true := by
      intro x
      by_contra hnone
      have hex : ∃ x ∈ (Finset.univ : Finset (Assignment n)),
          (e.2.all fun ts => !hitsAt x ts) = true := by
        refine ⟨x, Finset.mem_univ _, List.all_eq_true.mpr fun ts hts => ?_⟩
        have hnf : hitsAt x ts = false := Bool.eq_false_iff.mpr fun h => hnone ⟨ts, hts, h⟩
        simp [hnf]
      have hfalse : (!@decide (∃ x ∈ (Finset.univ : Finset (Assignment n)),
          (e.2.all fun ts => !hitsAt x ts) = true) (Classical.propDecidable _)) = false := by
        rw [@decide_eq_true _ (Classical.propDecidable _) hex]
        rfl
      rw [he_good] at hfalse
      cases hfalse
    -- Build monochromatic subcube covers from each `ts ∈ e.2`.
    let sigmasFor (ts : List (QueryDT n Bool)) (b : Bool) : List (BoolSubcube n) :=
      if hS_ts : ∀ t ∈ ts, dtLeaves t ≤ S then
        (Finset.univ : Finset (Fin ts.length → Fin S)).toList.filterMap fun σ =>
          if h : ∃ x : Assignment n,
              f x = b ∧ hitsAt x ts = true ∧ tsLeafTuple S ts hS_ts x = σ then
            let x := Classical.choose h
            some ⟨(ts.flatMap fun t => t.trace x).toFinset, x⟩
          else none
      else []
    let C0 : List (BoolSubcube n) := e.2.flatMap fun ts => sigmasFor ts false
    let C1 : List (BoolSubcube n) := e.2.flatMap fun ts => sigmasFor ts true
    have hmono_gen : ∀ (b : Bool) (c : BoolSubcube n),
        c ∈ e.2.flatMap (fun ts => sigmasFor ts b) → IsMonochromaticCube b f c := by
      intro b c hc
      obtain ⟨ts, hts_mem, hc_mem⟩ := List.mem_flatMap.mp hc
      dsimp only [sigmasFor] at hc_mem
      split_ifs at hc_mem with hS_ts
      swap
      · cases hc_mem
      obtain ⟨σ, _, hsome⟩ := List.mem_filterMap.mp hc_mem
      split_ifs at hsome with hx_ex
      cases hsome
      have hx_spec := Classical.choose_spec hx_ex
      set x := Classical.choose hx_ex
      intro y hy_mem
      have hag : ∀ q ∈ (ts.flatMap fun t => t.trace x).toFinset, x q = y q := fun q hq =>
        ((BoolSubcube.mem_iff _ y).mp hy_mem q hq).symm
      have hcert := (prop_2_11_cert_iff_hits_minSensBlocks f x
        (ts.flatMap fun t => t.trace x).toFinset).mpr fun B hB => by
        obtain ⟨t, ht, q, hqt, hqB⟩ :=
          (@of_decide_eq_true _ (Classical.propDecidable _) hx_spec.2.1) B hB
        refine ⟨q, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hqt⟩), hqB⟩
      exact (hcert y hag).trans hx_spec.1
    have hcov_gen : ∀ (b : Bool) (x : Assignment n),
        f x = b → ∃ c ∈ e.2.flatMap (fun ts => sigmasFor ts b), c.mem x = true := by
      intro b x hfx
      obtain ⟨ts, hts_mem, hhits⟩ := hall_cover x
      obtain ⟨e', he'_mem, rfl⟩ := hsupp_tss ts hts_mem
      have hS_ts : ∀ t ∈ e'.2, dtLeaves t ≤ S := by
        obtain ⟨_, hsupp⟩ := RatFinDist.repDist_mem ℓ T e' he'_mem
        intro t ht
        obtain ⟨e₀, he₀, rfl⟩ := hsupp t ht
        exact (T.dtLeaves_le_size e₀ he₀).trans hTsize
      let σ := tsLeafTuple S e'.2 hS_ts x
      have hx_ex : ∃ z : Assignment n,
          f z = b ∧ hitsAt z e'.2 = true ∧ tsLeafTuple S e'.2 hS_ts z = σ :=
        ⟨x, hfx, hhits, rfl⟩
      set z := Classical.choose hx_ex
      have hz_spec := Classical.choose_spec hx_ex
      let c : BoolSubcube n := ⟨(e'.2.flatMap fun t => t.trace z).toFinset, z⟩
      have hc_in : c ∈ sigmasFor e'.2 b := by
        dsimp only [sigmasFor]
        split_ifs
        refine List.mem_filterMap.mpr ⟨σ, Finset.mem_toList.mpr (Finset.mem_univ σ), ?_⟩
        split_ifs
        rfl
      refine ⟨c, List.mem_flatMap.mpr ⟨e'.2, hts_mem, hc_in⟩, ?_⟩
      refine (BoolSubcube.mem_iff c x).mpr fun q hq => ?_
      obtain ⟨t, ht, hqt⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hq)
      exact (tsLeafTuple_eq_imp_agree S e'.2 hS_ts hz_spec.2.2 t ht q hqt).symm
    have hC0 : IsSubcubeCover false f C0 := ⟨hmono_gen false, hcov_gen false⟩
    have hC1 : IsSubcubeCover true f C1 := ⟨hmono_gen true, hcov_gen true⟩
    -- Disjointness of `false`-cubes and `true`-cubes per `(ts, σ)` bounds `C0.length + C1.length`.
    have htotal_len : C0.length + C1.length ≤ n * S ^ ℓ := by
      have hpair_len : ∀ ts ∈ e.2,
          (sigmasFor ts false).length + (sigmasFor ts true).length ≤ S ^ ℓ := by
        intro ts hts
        obtain ⟨e', he'_mem, rfl⟩ := hsupp_tss ts hts
        have hlen_ts : e'.2.length = ℓ := (RatFinDist.repDist_mem ℓ T e' he'_mem).1
        dsimp only [sigmasFor]
        by_cases hS_ts : ∀ t ∈ e'.2, dtLeaves t ≤ S
        · split_ifs
          let sigList := (Finset.univ : Finset (Fin e'.2.length → Fin S)).toList
          have hsig_len : sigList.length = S ^ ℓ := by
            dsimp only [sigList]
            rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, hlen_ts]
          have hdisj_sum : ∀ L : List (Fin e'.2.length → Fin S),
              (L.filterMap fun σ =>
                if h : ∃ x : Assignment n,
                    f x = false ∧ hitsAt x e'.2 = true ∧ tsLeafTuple S e'.2 hS_ts x = σ then
                  (some ⟨(e'.2.flatMap fun t => t.trace (Classical.choose h)).toFinset,
                    Classical.choose h⟩ : Option (BoolSubcube n))
                else none).length +
              (L.filterMap fun σ =>
                if h : ∃ x : Assignment n,
                    f x = true ∧ hitsAt x e'.2 = true ∧ tsLeafTuple S e'.2 hS_ts x = σ then
                  (some ⟨(e'.2.flatMap fun t => t.trace (Classical.choose h)).toFinset,
                    Classical.choose h⟩ : Option (BoolSubcube n))
                else none).length ≤ L.length := by
            intro L
            induction L with
            | nil => simp
            | cons σ σs ihL =>
                simp only [List.filterMap_cons, List.length_cons]
                by_cases hf0 : ∃ x : Assignment n,
                    f x = false ∧ hitsAt x e'.2 = true ∧ tsLeafTuple S e'.2 hS_ts x = σ
                · have hno1 : ¬ ∃ x : Assignment n,
                      f x = true ∧ hitsAt x e'.2 = true ∧ tsLeafTuple S e'.2 hS_ts x = σ := by
                    rintro ⟨x₁, hx1, _, hσ1⟩
                    obtain ⟨x₀, hx0, hhits0, hσ0⟩ := hf0
                    have hag : ∀ q ∈ (e'.2.flatMap fun t => t.trace x₀).toFinset, x₀ q = x₁ q := by
                      intro q hq
                      obtain ⟨t, ht, hqt⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hq)
                      exact tsLeafTuple_eq_imp_agree S e'.2 hS_ts (hσ0.trans hσ1.symm) t ht q hqt
                    have hcert := (prop_2_11_cert_iff_hits_minSensBlocks f x₀
                      (e'.2.flatMap fun t => t.trace x₀).toFinset).mpr fun B hB => by
                      obtain ⟨t, ht, q, hqt, hqB⟩ :=
                        (@of_decide_eq_true _ (Classical.propDecidable _) hhits0) B hB
                      exact ⟨q, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hqt⟩), hqB⟩
                    have hfeq := hcert x₁ hag
                    rw [hx0, hx1] at hfeq
                    cases hfeq
                  split_ifs
                  simp only [List.length_cons]
                  omega
                · split_ifs <;> simp only [List.length_cons] <;> omega
          exact (hdisj_sum sigList).trans (le_of_eq hsig_len)
        · split_ifs
          exact Nat.zero_le _
      have hflat : ∀ (L : List (List (QueryDT n Bool))),
          (∀ ts ∈ L, (sigmasFor ts false).length + (sigmasFor ts true).length ≤ S ^ ℓ) →
          (L.flatMap fun ts => sigmasFor ts false).length +
            (L.flatMap fun ts => sigmasFor ts true).length ≤ L.length * S ^ ℓ := by
        intro L hL
        induction L with
        | nil => simp
        | cons ts tss ihL =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := hL ts List.mem_cons_self
            have h2 := ihL fun u hu => hL u (List.mem_cons_of_mem _ hu)
            omega
      calc C0.length + C1.length
          ≤ e.2.length * S ^ ℓ := hflat e.2 hpair_len
        _ = n * S ^ ℓ := by rw [hlen_tss]
    change C0.length + C1.length ≤ n * S ^ (2 * Nat.clog 2 (blockNumber f) + 2) at htotal_len
    have h0 := coverNum0_le hC0
    have h1 := coverNum1_le hC1
    dsimp only [coverNum]
    omega

end PNP.CDMRS22BlockNumberAndSubcubeCoverCore
