/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.RandomizedQueryAndCommCore
import PNP.IK10MomentMethodChernoffCore
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# Zero-Communication Protocols, Relaxed Partition Bound, & Lower-Bound Hierarchy (`KLLRX12` §§3, 5.2, A)

This module is the first of four modules formalizing the zero-black-box core of Iordanis Kerenidis,
Sophie Laplante, Virginie Lerays, Jérémie Roland, and David Xiao, *"Lower Bounds on Information
Complexity via Zero-Communication Protocols and Applications"*, *53rd IEEE Symposium on Foundations
of Computer Science (FOCS 2012)*, pp. 500–509 (`https://doi.org/10.1109/FOCS.2012.68`), *SIAM
Journal on Computing* **44**(5):1550–1572, 2015 (`https://doi.org/10.1137/130928273`), and
`arXiv:1204.1505v2` (`https://doi.org/10.48550/arXiv.1204.1505`).

## Architecture

1. **Partial Functions & Combinatorial Rectangles (`Section 1`):**
   - Models finite partial functions `PartialFn X Y Z` (promise `I ⊆ X × Y`, output `Z`) and
     combinatorial rectangles `Rect X Y := Finset X × Finset Y` bridged directly to
     `CommunicationComplexityClassesCore.BoolRect`.
2. **Zero-Communication Protocols with Abort (`Definition 3.1`, `Section 2`):**
   - Formalizes `DetZeroCommProtocol` (Alice outputs `Option Z`, Bob outputs `Option Z`, output is
     `some z` iff both agree on `z` and `none` otherwise) and public-coin `ZeroCommProtocol` with
     exact conversion to `RandomizedQueryAndCommCore.FinDist`.
   - Proves the exact rectangle characterization (`eval_eq_some_iff_mem_outRect`), the natural
     uniform-label `(R, z)` conversion losing factor `|Z|` (`zeroComm_to_def32_feasible`), and
     deterministic two-call composition (`detZeroCommTwoCall_eval_of_both`).
3. **Relaxed Partition Bound `prt̄_ε^μ(f)` & `prt̄_ε(f)` (`Definition 3.2`, `Claim A.2`, `Section 3`):**
   - Formalizes Definition 3.2 (`IsDef32Feasible`), Claim A.2 primal and dual linear programs
     (`IsPrimalDistFeasible`, `IsPrimalFeasible`, `IsDualDistFeasible`, `IsDualFeasible`), their
     exact change-of-variables equivalence `w_{R,z} = p_{R,z} / η`, elementary weak LP duality
     (`claimA2_weak_duality_dist`, `claimA2_weak_duality`), and the distributional communication
     bound `prt̄_ε^μ(f) ≤ 2^{ccCost π}` for `DeterministicQueryLiftingCore.DetCommProtocol`.
4. **Hierarchy (`Lemma 3.3`), Generalized Corruption (`Theorem 5.4`), & Discrepancy (`Section 4`):**
   - Proves **`Lemma 3.3`**: `srec_ε^z(f) ≤ prt̄_ε(f) ≤ prt_ε(f)` (`Def A.1`, `Def A.3`).
   - Proves **`Theorem 5.4`** (generalized corruption bound via dual `rec_ε^z` Eqs. 10–11) with
     explicit guard `0 < δ ≤ 1`, the exact algebraic discrepancy identity, and a concrete `δ = 2`
     refutation witness showing that the claimed bound fails when `δ > 1`.
   - Proves the standard discrepancy dual witness embedding `disc_μ` directly under `prt̄_ε^μ(f)`
     (with generalized discrepancy and `γ₂` matrix bridges completed in Module 3).
-/

set_option autoImplicit false

namespace PNP.KLLRX12ZeroCommRelaxedPartCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore (ProbDist)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (BoolRect)

/-! ## Section 1: Partial Functions, Combinatorial Rectangles, & `γ₂` Factorization -/

section PartialFnAndRects

/-- A possibly partial two-party function `f : I → Z` on `I ⊆ X × Y` represented explicitly by
its finite promise domain `promise : Finset (X × Y)` and evaluation map `val : X → Y → Z`. -/
structure PartialFn (X Y Z : Type) where
  -- Valid promise domain `I ⊆ X × Y`.
  promise : Finset (X × Y)
  -- Function value `f(x, y)` (meaningful on `promise`).
  val : X → Y → Z

/-- Promote a total function `f : X → Y → Z` to a `PartialFn` with full promise `X × Y`. -/
def totalPartialFn {X Y Z : Type} [Fintype X] [Fintype Y] (f : X → Y → Z) : PartialFn X Y Z where
  promise := Finset.univ
  val := f

/-- The natural function relation `R_f = {(x, y, f(x, y)) : (x, y) ∈ I} ∪ {(x, y, z) : (x, y) ∉ I}`
from KLLRX12 Section 3.4: an output `z` is acceptable on `(x, y)` iff `(x, y) ∈ I → z = f(x, y)`. -/
def PartialFn.accepts {X Y Z : Type} (f : PartialFn X Y Z) (x : X) (y : Y) (z : Z) : Prop :=
  (x, y) ∈ f.promise → z = f.val x y

/-- Decidable instance for `PartialFn.accepts`. -/
instance PartialFn.instDecidableAccepts {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (f : PartialFn X Y Z) (x : X) (y : Y) (z : Z) :
    Decidable (f.accepts x y z) := by
  unfold PartialFn.accepts
  infer_instance

/-- On a total function `totalPartialFn f`, `accepts x y z` is equivalent to `z = f x y`. -/
@[simp] theorem totalPartialFn_accepts {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Z) (x : X) (y : Y) (z : Z) :
    (totalPartialFn f).accepts x y z ↔ z = f x y := by
  simp [totalPartialFn, PartialFn.accepts]

/-- A finite combinatorial rectangle `R = A × B ⊆ X × Y`. -/
abbrev Rect (X Y : Type) := Finset X × Finset Y

/-- Membership predicate `(x, y) ∈ R` for a combinatorial rectangle `R : Rect X Y`. -/
def rectMem {X Y : Type} (R : Rect X Y) (p : X × Y) : Prop :=
  p.1 ∈ R.1 ∧ p.2 ∈ R.2

/-- Decidable instance for `rectMem`. -/
instance instDecidableRectMem {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (R : Rect X Y) (p : X × Y) : Decidable (rectMem R p) := by
  unfold rectMem
  infer_instance

/-- The full rectangle `X × Y`. -/
def rectUniv (X Y : Type) [Fintype X] [Fintype Y] : Rect X Y :=
  (Finset.univ, Finset.univ)

/-- Every input pair lies in `rectUniv X Y`. -/
@[simp] theorem rectMem_rectUniv {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y) :
    rectMem (rectUniv X Y) p :=
  ⟨Finset.mem_univ p.1, Finset.mem_univ p.2⟩

/-- Convert a `CommunicationComplexityClassesCore.BoolRect X Y` to a `Rect X Y`. -/
def rectOfBoolRect {X Y : Type} [Fintype X] [Fintype Y] (R : BoolRect X Y) : Rect X Y :=
  (Finset.univ.filter fun x => R.A x = true, Finset.univ.filter fun y => R.B y = true)

/-- Convert a `Rect X Y` to a `CommunicationComplexityClassesCore.BoolRect X Y`. -/
def boolRectOfRect {X Y : Type} [DecidableEq X] [DecidableEq Y] (R : Rect X Y) : BoolRect X Y where
  A x := decide (x ∈ R.1)
  B y := decide (y ∈ R.2)

/-- `rectOfBoolRect` preserves membership identically. -/
theorem rectMem_rectOfBoolRect_iff {X Y : Type} [Fintype X] [Fintype Y] (R : BoolRect X Y)
    (x : X) (y : Y) : rectMem (rectOfBoolRect R) (x, y) ↔ R.mem x y = true := by
  simp [rectOfBoolRect, rectMem, BoolRect.mem]

/-- `boolRectOfRect` preserves membership identically. -/
theorem mem_boolRectOfRect_iff {X Y : Type} [DecidableEq X] [DecidableEq Y] (R : Rect X Y)
    (x : X) (y : Y) : (boolRectOfRect R).mem x y = true ↔ rectMem R (x, y) := by
  simp [boolRectOfRect, rectMem, BoolRect.mem]

/-- Standard Boolean sign `false ↦ +1, true ↦ -1` in `ℝ`. -/
def boolSgn (b : Bool) : ℝ :=
  if b then -1 else 1

/-- `|boolSgn b| = 1`. -/
@[simp] theorem abs_boolSgn (b : Bool) : |boolSgn b| = 1 := by
  cases b <;> simp [boolSgn]

end PartialFnAndRects

/-! ## Section 2: Zero-Communication Protocols with Abort (`Definition 3.1`) -/

section ZeroCommProtocols

/-- **Deterministic Zero-Communication Protocol with Abort (`Definition 3.1`):**
Alice maps `x ↦ Option Z` and Bob maps `y ↦ Option Z` independently (`none` denotes abort `⊥`). -/
structure DetZeroCommProtocol (X Y Z : Type) where
  -- Alice's local output (`some z` or abort `none`).
  alice : X → Option Z
  -- Bob's local output (`some z` or abort `none`).
  bob : Y → Option Z

/-- Output of a `DetZeroCommProtocol` on `(x, y)`: `some z` iff Alice and Bob both output
`some z`, and `none` (abort `⊥`) otherwise. -/
def DetZeroCommProtocol.eval {X Y Z : Type} [DecidableEq Z] (p : DetZeroCommProtocol X Y Z)
    (x : X) (y : Y) : Option Z :=
  match p.alice x, p.bob y with
  | some a, some b => if a = b then some a else none
  | _, _ => none

/-- Rectangle `R(z)` of inputs on which deterministic zero-communication protocol `p` outputs
`some z`: `{x | p.alice x = some z} × {y | p.bob y = some z}`. -/
def DetZeroCommProtocol.outRect {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (p : DetZeroCommProtocol X Y Z) (z : Z) : Rect X Y :=
  (Finset.univ.filter fun x => p.alice x = some z,
   Finset.univ.filter fun y => p.bob y = some z)

/-- Exact rectangle characterization of deterministic zero-communication protocols:
`p.eval x y = some z ↔ rectMem (p.outRect z) (x, y)`. -/
theorem DetZeroCommProtocol.eval_eq_some_iff_mem_outRect {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq Z] (p : DetZeroCommProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    p.eval x y = some z ↔ rectMem (p.outRect z) (x, y) := by
  unfold DetZeroCommProtocol.eval DetZeroCommProtocol.outRect rectMem
  cases ha : p.alice x <;> cases hb : p.bob y
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · rename_i a b
    by_cases hab : a = b
    · subst hab; simp [ha, hb]
    · simp only [hab, ↓reduceIte, reduceCtorEq, Finset.mem_filter, Finset.mem_univ, true_and,
        ha, hb, Option.some.injEq, false_iff, not_and]
      intro h1 h2
      exact hab (h1.trans h2.symm)

/-- Public-coin randomized zero-communication protocol with abort (`Definition 3.1`): a finite
public-coin probability space `Coin` selecting a `DetZeroCommProtocol X Y Z`. -/
structure ZeroCommProtocol (X Y Z : Type) where
  -- Finite public-coin sample space.
  Coin : Type
  -- Fintype instance on public coins.
  [coinFintype : Fintype Coin]
  -- Nonemptiness witness on public coins.
  [coinNonempty : Nonempty Coin]
  -- Public-coin probability distribution.
  coinDist : ProbDist Coin
  -- Deterministic zero-communication protocol executed on public coin `r`.
  run : Coin → DetZeroCommProtocol X Y Z

attribute [instance] ZeroCommProtocol.coinFintype ZeroCommProtocol.coinNonempty

-- Helper: mapping a `Finset.toList` sums to the `Finset.sum`.
private theorem list_map_toList_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Export a `ZeroCommProtocol` as a `RandomizedQueryAndCommCore.FinDist` over deterministic
zero-communication protocols. -/
noncomputable def ZeroCommProtocol.toFinDist {X Y Z : Type} (π : ZeroCommProtocol X Y Z) :
    PNP.RandomizedQueryAndCommCore.FinDist (DetZeroCommProtocol X Y Z) where
  entries := (Finset.univ : Finset π.Coin).toList.map fun r => (π.coinDist.p r, π.run r)
  nonneg := by
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
    exact π.coinDist.nonneg r
  sum_one := by
    rw [List.map_map]
    change ((Finset.univ : Finset π.Coin).toList.map fun r => π.coinDist.p r).sum = 1
    rw [list_map_toList_sum]
    exact π.coinDist.sum_one

/-- Probability `Pr_r[π(x, y) = some z]` that `π` outputs `z` on `(x, y)`. -/
noncomputable def ZeroCommProtocol.outProb {X Y Z : Type} [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (x : X) (y : Y) (z : Z) : ℝ :=
  ∑ r : π.Coin, if (π.run r).eval x y = some z then π.coinDist.p r else 0

/-- Non-abort probability `Pr_r[π(x, y) ≠ ⊥]` on input `(x, y)`. -/
noncomputable def ZeroCommProtocol.nonAbortProb {X Y Z : Type} [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (x : X) (y : Y) : ℝ :=
  ∑ r : π.Coin, if ((π.run r).eval x y).isSome then π.coinDist.p r else 0

/-- Probability `Pr_r[π(x, y) = some z ∧ f.accepts x y z]` of a non-aborting acceptable output
on input `(x, y)`. -/
noncomputable def ZeroCommProtocol.acceptProb {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (π : ZeroCommProtocol X Y Z) (f : PartialFn X Y Z) (x : X) (y : Y) : ℝ :=
  ∑ r : π.Coin,
    match (π.run r).eval x y with
    | some z => if f.accepts x y z then π.coinDist.p r else 0
    | none => 0

/-- `nonAbortProb π x y` equals `∑ z : Z, outProb π x y z`. -/
theorem ZeroCommProtocol.nonAbortProb_eq_sum_outProb {X Y Z : Type} [Fintype Z] [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (x : X) (y : Y) :
    π.nonAbortProb x y = ∑ z : Z, π.outProb x y z := by
  unfold nonAbortProb outProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases h : (π.run r).eval x y with
  | none => simp
  | some a =>
      simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
      rw [Finset.sum_ite_eq Finset.univ a (fun _ => π.coinDist.p r)]
      simp

/-- `nonAbortProb π x y` is nonnegative and at most `1`. -/
theorem ZeroCommProtocol.nonAbortProb_bounds {X Y Z : Type} [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (x : X) (y : Y) :
    0 ≤ π.nonAbortProb x y ∧ π.nonAbortProb x y ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun r _ => by split_ifs <;> [exact π.coinDist.nonneg r; exact le_rfl],
    ?_⟩
  calc π.nonAbortProb x y
      ≤ ∑ r : π.Coin, π.coinDist.p r := Finset.sum_le_sum fun r _ => by
        split_ifs <;> [exact le_rfl; exact π.coinDist.nonneg r]
    _ = 1 := π.coinDist.sum_one

/-- `outProb π x y z` is nonnegative. -/
theorem ZeroCommProtocol.outProb_nonneg {X Y Z : Type} [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    0 ≤ π.outProb x y z :=
  Finset.sum_nonneg fun r _ => by split_ifs <;> [exact π.coinDist.nonneg r; exact le_rfl]

/-- Pointwise formula for `acceptProb`: equals `outProb π x y (f.val x y)` on `f.promise` and
`nonAbortProb π x y` off `f.promise`. -/
theorem ZeroCommProtocol.acceptProb_eq {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (π : ZeroCommProtocol X Y Z) (f : PartialFn X Y Z) (x : X) (y : Y) :
    π.acceptProb f x y =
      if (x, y) ∈ f.promise then π.outProb x y (f.val x y) else π.nonAbortProb x y := by
  unfold acceptProb outProb nonAbortProb PartialFn.accepts
  by_cases hI : (x, y) ∈ f.promise
  · simp only [hI, true_imp_iff, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases (π.run r).eval x y with
    | none => simp
    | some z => simp
  · simp only [hI, false_imp_iff, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases (π.run r).eval x y <;> simp

/-- Independent two-call composition of deterministic zero-communication protocols `p₁, p₂`
combined by a post-processing map `comb : Z₁ → Z₂ → Z` along input maps `(a₁, b₁)` and `(a₂, b₂)`. -/
def detZeroCommTwoCall {X Y X₁ Y₁ Z₁ X₂ Y₂ Z₂ Z : Type}
    (a₁ : X → X₁) (b₁ : Y → Y₁) (a₂ : X → X₂) (b₂ : Y → Y₂) (comb : Z₁ → Z₂ → Z)
    (p₁ : DetZeroCommProtocol X₁ Y₁ Z₁) (p₂ : DetZeroCommProtocol X₂ Y₂ Z₂) :
    DetZeroCommProtocol X Y Z where
  alice x :=
    match p₁.alice (a₁ x), p₂.alice (a₂ x) with
    | some z₁, some z₂ => some (comb z₁ z₂)
    | _, _ => none
  bob y :=
    match p₁.bob (b₁ y), p₂.bob (b₂ y) with
    | some z₁, some z₂ => some (comb z₁ z₂)
    | _, _ => none

/-- Whenever both component deterministic zero-communication protocols output `some z₁` and
`some z₂`, their two-call composition outputs `some (comb z₁ z₂)`. -/
theorem detZeroCommTwoCall_eval_of_both {X Y X₁ Y₁ Z₁ X₂ Y₂ Z₂ Z : Type}
    [DecidableEq Z₁] [DecidableEq Z₂] [DecidableEq Z]
    (a₁ : X → X₁) (b₁ : Y → Y₁) (a₂ : X → X₂) (b₂ : Y → Y₂) (comb : Z₁ → Z₂ → Z)
    (p₁ : DetZeroCommProtocol X₁ Y₁ Z₁) (p₂ : DetZeroCommProtocol X₂ Y₂ Z₂)
    (x : X) (y : Y) (z₁ : Z₁) (z₂ : Z₂)
    (h₁ : p₁.eval (a₁ x) (b₁ y) = some z₁) (h₂ : p₂.eval (a₂ x) (b₂ y) = some z₂) :
    (detZeroCommTwoCall a₁ b₁ a₂ b₂ comb p₁ p₂).eval x y = some (comb z₁ z₂) := by
  unfold DetZeroCommProtocol.eval at h₁ h₂ ⊢
  unfold detZeroCommTwoCall
  cases ha₁ : p₁.alice (a₁ x) <;> cases hb₁ : p₁.bob (b₁ y) <;> simp [ha₁, hb₁] at h₁
  cases ha₂ : p₂.alice (a₂ x) <;> cases hb₂ : p₂.bob (b₂ y) <;> simp [ha₂, hb₂] at h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  simp [ha₁, hb₁, ha₂, hb₂]

end ZeroCommProtocols

/-! ## Section 3: Relaxed Partition Bound (`Definition 3.2`, `Claim A.2`) & Weak LP Duality -/

section RelaxedPartitionLP

/-- **Definition 3.2 Feasibility (`IsDef32Feasible`):**
`(η, p)` is feasible for the distributional relaxed partition LP `prt̄_ε^μ(f)` iff `η > 0`,
`p_{R,z} ≥ 0`, `∑ p_{R,z} = 1`, `∀ (x, y), ∑_{z, R ∋ (x,y)} p_{R,z} ≤ η`, and
`∑_{(x,y) ∈ I} μ(x,y) ∑_{R ∋ (x,y)} p_{R, f(x,y)} + ∑_{(x,y) ∉ I} μ(x,y) ∑_{z, R ∋ (x,y)} p_{R,z} ≥ (1 - ε) η`. -/
structure IsDef32Feasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (ε η : ℝ)
    (p : Rect X Y → Z → ℝ) : Prop where
  -- Efficiency parameter `η` is strictly positive.
  η_pos : 0 < η
  -- Every labeled rectangle carries nonnegative probability mass.
  nonneg : ∀ R z, 0 ≤ p R z
  -- Constraint (1): distributional correctness at least `(1 - ε) η`.
  correct :
    (1 - ε) * η ≤
      (∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then p R (f.val xy.1 xy.2) else 0) +
      (∑ xy ∈ Finset.univ \ f.promise,
        μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then p R z else 0)
  -- Constraint (2): pointwise non-abort probability at most `η` on ALL `(x, y) ∈ X × Y`.
  pointwise_le : ∀ xy : X × Y, (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then p R z else 0) ≤ η
  -- Constraint (3): `p` is a probability distribution over labeled rectangles.
  sum_one : ∑ R : Rect X Y, ∑ z : Z, p R z = 1

/-- Natural labeled-rectangle distribution `p_{R,z} = (1 / |Z|) ∑_{r : R(z, r) = R} Pr[r]`
extracted from a public-coin zero-communication protocol `π` (KLLRX12 Section 3.2 & Section 3.4). -/
noncomputable def zeroCommToRectDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (R : Rect X Y) (z : Z) : ℝ :=
  (∑ r : π.Coin, if (π.run r).outRect z = R then π.coinDist.p r else 0) / (Fintype.card Z : ℝ)

/-- Summing `zeroCommToRectDist π R z` over all rectangles containing `(x, y)` yields
`π.outProb x y z / |Z|`. -/
theorem sum_zeroCommToRectDist_mem {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : ZeroCommProtocol X Y Z) (xy : X × Y) (z : Z) :
    (∑ R : Rect X Y, if rectMem R xy then zeroCommToRectDist π R z else 0) =
      π.outProb xy.1 xy.2 z / (Fintype.card Z : ℝ) := by
  unfold zeroCommToRectDist ZeroCommProtocol.outProb
  rw [Finset.sum_div]
  have h1 : (∑ R : Rect X Y,
      if rectMem R xy then (∑ r : π.Coin, if (π.run r).outRect z = R then π.coinDist.p r else 0) /
        (Fintype.card Z : ℝ) else 0) =
      ∑ R : Rect X Y, ∑ r : π.Coin,
        if rectMem R xy ∧ (π.run r).outRect z = R then
          π.coinDist.p r / (Fintype.card Z : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hmem : rectMem R xy
    · simp only [hmem, true_and, ↓reduceIte, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    · simp [hmem]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmem_iff := (π.run r).eval_eq_some_iff_mem_outRect xy.1 xy.2 z
  by_cases hev : (π.run r).eval xy.1 xy.2 = some z
  · have hrm : rectMem ((π.run r).outRect z) xy := hmem_iff.mp hev
    simp only [hev, ↓reduceIte]
    rw [Finset.sum_eq_single ((π.run r).outRect z)]
    · simp [hrm]
    · intro R _ hne
      simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hrm : ¬ rectMem ((π.run r).outRect z) xy := fun h => hev (hmem_iff.mpr h)
    simp only [hev, ↓reduceIte, zero_div]
    refine Finset.sum_eq_zero fun R _ => ?_
    by_cases heq : (π.run r).outRect z = R
    · subst heq; simp [hrm]
    · simp [heq]

/-- **Section 3.4 Zero-Communication to Definition 3.2 Conversion (`zeroComm_to_def32_feasible`):**
Any zero-communication protocol `π` with pointwise non-abort probability `≤ η₀` (`η₀ > 0`) and
distributional acceptance probability `∑ μ(x,y) · acceptProb π f x y ≥ (1 - ε) η₀` yields a
feasible Definition 3.2 solution with efficiency `η = η₀ / |Z|`. -/
theorem zeroComm_to_def32_feasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (ε η₀ : ℝ)
    (π : ZeroCommProtocol X Y Z) (hη₀ : 0 < η₀)
    (hpt : ∀ xy : X × Y, π.nonAbortProb xy.1 xy.2 ≤ η₀)
    (hcorr : (1 - ε) * η₀ ≤ ∑ xy : X × Y, μ.p xy * π.acceptProb f xy.1 xy.2) :
    IsDef32Feasible f μ ε (η₀ / (Fintype.card Z : ℝ)) (zeroCommToRectDist π) := by
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine {
    η_pos := div_pos hη₀ hZpos
    nonneg := fun R z => div_nonneg
      (Finset.sum_nonneg fun r _ => by split_ifs <;> [exact π.coinDist.nonneg r; exact le_rfl])
      hZpos.le
    correct := ?_
    pointwise_le := ?_
    sum_one := ?_
  }
  · simp_rw [sum_zeroCommToRectDist_mem]
    have hsplit : (∑ xy : X × Y, μ.p xy * π.acceptProb f xy.1 xy.2) / (Fintype.card Z : ℝ) =
        (∑ xy ∈ f.promise, μ.p xy * (π.outProb xy.1 xy.2 (f.val xy.1 xy.2) /
          (Fintype.card Z : ℝ))) +
        (∑ xy ∈ Finset.univ \ f.promise,
          μ.p xy * ∑ z : Z, π.outProb xy.1 xy.2 z / (Fintype.card Z : ℝ)) := by
      have hpart := (Finset.sum_sdiff (Finset.subset_univ f.promise)
        (f := fun xy : X × Y => μ.p xy * π.acceptProb f xy.1 xy.2)).symm
      rw [hpart, add_div, add_comm, Finset.sum_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun xy hxy => ?_
        rw [π.acceptProb_eq f xy.1 xy.2]
        simp only [hxy, ↓reduceIte, mul_div_assoc]
      · refine Finset.sum_congr rfl fun xy hxy => ?_
        have hnot : xy ∉ f.promise := (Finset.mem_sdiff.mp hxy).2
        rw [π.acceptProb_eq f xy.1 xy.2]
        simp only [hnot, ↓reduceIte, π.nonAbortProb_eq_sum_outProb, ← Finset.sum_div,
          mul_div_assoc]
    rw [← hsplit, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcorr hZpos.le
  · intro xy
    simp_rw [sum_zeroCommToRectDist_mem, ← Finset.sum_div, ← π.nonAbortProb_eq_sum_outProb]
    exact div_le_div_of_nonneg_right (hpt xy) hZpos.le
  · unfold zeroCommToRectDist
    rw [Finset.sum_comm]
    have hinner : ∀ z : Z,
        (∑ R : Rect X Y,
          (∑ r : π.Coin, if (π.run r).outRect z = R then π.coinDist.p r else 0) /
            (Fintype.card Z : ℝ)) = (Fintype.card Z : ℝ)⁻¹ := fun z => by
      rw [← Finset.sum_div, Finset.sum_comm]
      have h1 : (∑ r : π.Coin, ∑ R : Rect X Y,
          if (π.run r).outRect z = R then π.coinDist.p r else 0) = 1 := by
        have hpt' : ∀ r : π.Coin,
            (∑ R : Rect X Y, if (π.run r).outRect z = R then π.coinDist.p r else 0) =
              π.coinDist.p r := fun r => by
          rw [Finset.sum_ite_eq Finset.univ ((π.run r).outRect z) (fun _ => π.coinDist.p r)]
          simp
        simp_rw [hpt']
        exact π.coinDist.sum_one
      rw [h1, one_div]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hZpos.ne'

/-- **Claim A.2 Distributional Primal Feasibility (`IsPrimalDistFeasible`):**
Nonnegative rectangle weights `w_{R,z} ≥ 0` with `∀ (x,y), ∑_{z, R ∋ (x,y)} w_{R,z} ≤ 1` and
distributional correctness at least `1 - ε`. -/
structure IsPrimalDistFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (ε : ℝ) (w : Rect X Y → Z → ℝ) : Prop where
  -- Nonnegativity of rectangle weights.
  nonneg : ∀ R z, 0 ≤ w R z
  -- Distributional correctness constraint `≥ 1 - ε`.
  correct :
    1 - ε ≤
      (∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0) +
      (∑ xy ∈ Finset.univ \ f.promise,
        μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0)
  -- Pointwise total weight at most `1` on ALL `(x, y) ∈ X × Y`.
  pointwise_le : ∀ xy : X × Y, (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) ≤ 1

/-- Total LP primal objective `∑_{R, z} w_{R, z}`. -/
def primalObj {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (w : Rect X Y → Z → ℝ) : ℝ :=
  ∑ R : Rect X Y, ∑ z : Z, w R z

/-- **Claim A.2 (Direction 1 — `Def 3.2 → Primal`):**
Substituting `w_{R,z} = p_{R,z} / η` maps any `IsDef32Feasible` solution `(η, p)` to a
`IsPrimalDistFeasible` solution with exact objective `primalObj w = 1 / η`. -/
theorem claimA2_def32_to_primalDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {μ : ProbDist (X × Y)} {ε η : ℝ} {p : Rect X Y → Z → ℝ}
    (h : IsDef32Feasible f μ ε η p) :
    IsPrimalDistFeasible f μ ε (fun R z => p R z / η) ∧
      primalObj (fun R z => p R z / η) = 1 / η := by
  have hη : 0 < η := h.η_pos
  refine ⟨{
    nonneg := fun R z => div_nonneg (h.nonneg R z) hη.le
    correct := ?_
    pointwise_le := fun xy => ?_
  }, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right h.correct hη.le
    rw [mul_div_cancel_right₀ _ hη.ne', add_div, Finset.sum_div, Finset.sum_div] at hdiv
    refine hdiv.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun xy _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun xy _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
  · have hdiv := div_le_div_of_nonneg_right (h.pointwise_le xy) hη.le
    rw [div_self hη.ne', Finset.sum_div] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
  · unfold primalObj
    simp_rw [← Finset.sum_div]
    rw [h.sum_one]

/-- **Claim A.2 (Direction 2 — `Primal → Def 3.2`):**
For any `IsPrimalDistFeasible` `w` with positive total weight `W = primalObj w > 0`, setting
`η = 1 / W` and `p_{R,z} = w_{R,z} / W` yields an `IsDef32Feasible` solution with `1 / η = W`. -/
theorem claimA2_primalDist_to_def32 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {μ : ProbDist (X × Y)} {ε : ℝ} {w : Rect X Y → Z → ℝ}
    (h : IsPrimalDistFeasible f μ ε w) (hpos : 0 < primalObj w) :
    IsDef32Feasible f μ ε (1 / primalObj w) (fun R z => w R z / primalObj w) := by
  set W := primalObj w
  refine {
    η_pos := div_pos zero_lt_one hpos
    nonneg := fun R z => div_nonneg (h.nonneg R z) hpos.le
    correct := ?_
    pointwise_le := fun xy => ?_
    sum_one := ?_
  }
  · have hdiv := div_le_div_of_nonneg_right h.correct hpos.le
    rw [add_div, Finset.sum_div, Finset.sum_div] at hdiv
    rw [mul_one_div]
    refine hdiv.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun xy _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun xy _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
  · have hdiv := div_le_div_of_nonneg_right (h.pointwise_le xy) hpos.le
    rw [Finset.sum_div] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
  · simp_rw [← Finset.sum_div]
    exact div_self hpos.ne'

/-- **Claim A.2 Worst-Case Primal Feasibility (`IsPrimalFeasible`):**
Nonnegative weights `w_{R,z} ≥ 0` with `∀ (x,y) ∈ I, ∑_{R ∋ (x,y)} w_{R, f(x,y)} ≥ 1 - ε`,
`∀ (x,y) ∉ I, ∑_{z, R ∋ (x,y)} w_{R,z} ≥ 1 - ε`, and `∀ (x,y), ∑_{z, R ∋ (x,y)} w_{R,z} ≤ 1`. -/
structure IsPrimalFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) (w : Rect X Y → Z → ℝ) : Prop where
  -- Nonnegativity of rectangle weights.
  nonneg : ∀ R z, 0 ≤ w R z
  -- Correctness on promise inputs `(x, y) ∈ I`.
  correct_promise : ∀ xy ∈ f.promise,
    1 - ε ≤ ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0
  -- Completeness off the promise `(x, y) ∉ I`.
  correct_off : ∀ xy, xy ∉ f.promise →
    1 - ε ≤ ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0
  -- Pointwise total weight at most `1` on all inputs.
  pointwise_le : ∀ xy : X × Y, (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) ≤ 1

/-- Every worst-case primal feasible `w` is distributional primal feasible for every `μ`. -/
theorem IsPrimalFeasible.toDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {w : Rect X Y → Z → ℝ}
    (h : IsPrimalFeasible f ε w) (μ : ProbDist (X × Y)) :
    IsPrimalDistFeasible f μ ε w where
  nonneg := h.nonneg
  correct := by
    have h1 : ∑ xy ∈ f.promise, μ.p xy * (1 - ε) ≤
        ∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0 :=
      Finset.sum_le_sum fun xy hxy => mul_le_mul_of_nonneg_left (h.correct_promise xy hxy) (μ.nonneg xy)
    have h2 : ∑ xy ∈ Finset.univ \ f.promise, μ.p xy * (1 - ε) ≤
        ∑ xy ∈ Finset.univ \ f.promise,
          μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0 :=
      Finset.sum_le_sum fun xy hxy =>
        mul_le_mul_of_nonneg_left (h.correct_off xy (Finset.mem_sdiff.mp hxy).2) (μ.nonneg xy)
    have hsum : (∑ xy ∈ f.promise, μ.p xy * (1 - ε)) +
        (∑ xy ∈ Finset.univ \ f.promise, μ.p xy * (1 - ε)) = 1 - ε := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ f.promise), ← Finset.sum_mul,
        μ.sum_one, one_mul]
    linarith
  pointwise_le := h.pointwise_le

/-- **Definition A.1 (`[JK10]` Partition Bound Feasibility):**
Nonnegative `w_{R,z} ≥ 0` with `∀ (x,y) ∈ I, ∑_{R ∋ (x,y)} w_{R, f(x,y)} ≥ 1 - ε` and exact
completeness `∀ (x,y), ∑_{z, R ∋ (x,y)} w_{R,z} = 1`. -/
structure IsPartFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) (w : Rect X Y → Z → ℝ) : Prop where
  -- Nonnegativity of rectangle weights.
  nonneg : ∀ R z, 0 ≤ w R z
  -- Correctness on promise inputs `(x, y) ∈ I`.
  correct_promise : ∀ xy ∈ f.promise,
    1 - ε ≤ ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0
  -- Exact completeness `= 1` on ALL inputs `(x, y) ∈ X × Y`.
  pointwise_eq : ∀ xy : X × Y, (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) = 1

/-- Every `IsPartFeasible` solution is `IsPrimalFeasible` (provided `0 ≤ ε`). -/
theorem IsPartFeasible.toPrimalFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {w : Rect X Y → Z → ℝ}
    (hε : 0 ≤ ε) (h : IsPartFeasible f ε w) : IsPrimalFeasible f ε w where
  nonneg := h.nonneg
  correct_promise := h.correct_promise
  correct_off := fun xy _ => by rw [h.pointwise_eq xy]; linarith
  pointwise_le := fun xy => (h.pointwise_eq xy).le

/-- Singleton-rectangle partition shows `IsPartFeasible f ε` (and hence `IsPrimalFeasible f ε`)
is always inhabited for every partial function `f` and every `ε ≥ 0`. -/
theorem exists_partFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ w : Rect X Y → Z → ℝ, IsPartFeasible f ε w := by
  let w : Rect X Y → Z → ℝ := fun R z =>
    if ∃ xy : X × Y, R = ({xy.1}, {xy.2}) ∧ z = f.val xy.1 xy.2 then 1 else 0
  have hmem_eval : ∀ (xy : X × Y) (z : Z),
      (∑ R : Rect X Y, if rectMem R xy then w R z else 0) =
        if z = f.val xy.1 xy.2 then 1 else 0 := by
    intro xy z
    rw [Finset.sum_eq_single (({xy.1}, {xy.2}) : Rect X Y)]
    · have hself : rectMem (({xy.1}, {xy.2}) : Rect X Y) xy :=
        ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
      simp only [hself, ↓reduceIte, w]
      by_cases hz : z = f.val xy.1 xy.2
      · rw [hz]
        simp only [↓reduceIte]
        split_ifs with h
        · rfl
        · exact absurd ⟨xy, rfl, rfl⟩ h
      · have hnex : ¬ ∃ p : X × Y, (({xy.1}, {xy.2}) : Rect X Y) = ({p.1}, {p.2}) ∧
            z = f.val p.1 p.2 := by
          rintro ⟨p, hp, hzp⟩
          have hp1 : xy.1 = p.1 := Finset.singleton_injective (congrArg Prod.fst hp)
          have hp2 : xy.2 = p.2 := Finset.singleton_injective (congrArg Prod.snd hp)
          exact hz ((Prod.ext hp1 hp2 : xy = p) ▸ hzp)
        simp only [hz, ↓reduceIte, hnex]
    · intro R _ hne
      by_cases hrm : rectMem R xy
      · have hnex : ¬ ∃ p : X × Y, R = ({p.1}, {p.2}) ∧ z = f.val p.1 p.2 := by
          rintro ⟨p, rfl, _⟩
          have hp1 : xy.1 = p.1 := Finset.mem_singleton.mp hrm.1
          have hp2 : xy.2 = p.2 := Finset.mem_singleton.mp hrm.2
          exact hne (by rw [hp1, hp2])
        simp only [hrm, ↓reduceIte, w, hnex]
      · simp [hrm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  refine ⟨w, {
    nonneg := fun R z => by dsimp only [w]; split_ifs <;> norm_num
    correct_promise := fun xy _ => by rw [hmem_eval]; simp; linarith
    pointwise_eq := fun xy => by
      simp_rw [hmem_eval]
      rw [Finset.sum_ite_eq' Finset.univ (f.val xy.1 xy.2) (fun _ => (1 : ℝ))]
      simp
  }⟩

/-- `IsPrimalFeasible f ε` is always inhabited for every partial function `f` and `ε ≥ 0`. -/
theorem exists_primalFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ w : Rect X Y → Z → ℝ, IsPrimalFeasible f ε w :=
  let ⟨w, hw⟩ := exists_partFeasible f hε
  ⟨w, hw.toPrimalFeasible hε⟩

/-- **Claim A.2 Distributional Dual Feasibility (`IsDualDistFeasible`):**
`α ≥ 0`, `β_{x,y} ≥ 0`, and for every rectangle `R` and label `z`,
`∑_{(x,y) ∈ R ∩ f⁻¹(z)} α μ(x,y) + ∑_{(x,y) ∈ R \ I} α μ(x,y) - ∑_{(x,y) ∈ R} β(x,y) ≤ 1`. -/
structure IsDualDistFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (α : ℝ) (β : X × Y → ℝ) : Prop where
  -- Dual correctness multiplier `α ≥ 0`.
  α_nonneg : 0 ≤ α
  -- Dual completeness multipliers `β(x, y) ≥ 0`.
  β_nonneg : ∀ xy, 0 ≤ β xy
  -- Rectangle dual constraint `∀ R z`.
  rect_le : ∀ (R : Rect X Y) (z : Z),
    (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α * μ.p xy else 0) +
    (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α * μ.p xy else 0) -
    (∑ xy : X × Y, if rectMem R xy then β xy else 0) ≤ 1

/-- Distributional dual objective `(1 - ε) α - ∑_{x,y} β(x,y)`. -/
def dualDistObj {X Y : Type} [Fintype X] [Fintype Y] (ε α : ℝ) (β : X × Y → ℝ) : ℝ :=
  (1 - ε) * α - ∑ xy : X × Y, β xy

/-- **Claim A.2 Worst-Case Dual Feasibility (`IsDualFeasible`):**
`α_{x,y} ≥ 0`, `β_{x,y} ≥ 0`, and for every `(R, z)`,
`∑_{R ∩ f⁻¹(z)} α_{x,y} + ∑_{R \ I} α_{x,y} - ∑_R β_{x,y} ≤ 1`. -/
structure IsDualFeasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (α β : X × Y → ℝ) : Prop where
  -- Nonnegativity of dual multipliers `α(x, y)`.
  α_nonneg : ∀ xy, 0 ≤ α xy
  -- Nonnegativity of dual multipliers `β(x, y)`.
  β_nonneg : ∀ xy, 0 ≤ β xy
  -- Rectangle dual constraint `∀ R z`.
  rect_le : ∀ (R : Rect X Y) (z : Z),
    (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α xy else 0) +
    (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α xy else 0) -
    (∑ xy : X × Y, if rectMem R xy then β xy else 0) ≤ 1

/-- Worst-case dual objective `∑ (1 - ε) α(x,y) - ∑ β(x,y)`. -/
def dualObj {X Y : Type} [Fintype X] [Fintype Y] (ε : ℝ) (α β : X × Y → ℝ) : ℝ :=
  (1 - ε) * (∑ xy : X × Y, α xy) - ∑ xy : X × Y, β xy

/-- **Weak LP Duality for Distributional `prt̄_ε^μ(f)` (`claimA2_weak_duality_dist`):**
For every primal feasible `w` and dual feasible `(α, β)`, `dualDistObj ε α β ≤ primalObj w`. -/
theorem claimA2_weak_duality_dist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {μ : ProbDist (X × Y)} {ε α : ℝ} {β : X × Y → ℝ}
    {w : Rect X Y → Z → ℝ}
    (hp : IsPrimalDistFeasible f μ ε w) (hd : IsDualDistFeasible f μ α β) :
    dualDistObj ε α β ≤ primalObj w := by
  have h1 : (1 - ε) * α ≤
      α * ((∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0) +
           (∑ xy ∈ Finset.univ \ f.promise,
             μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hp.correct hd.α_nonneg
  have h2 : ∑ xy : X × Y, β xy * (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) ≤
      ∑ xy : X × Y, β xy := by
    refine Finset.sum_le_sum fun xy _ => ?_
    have := mul_le_mul_of_nonneg_left (hp.pointwise_le xy) (hd.β_nonneg xy)
    linarith
  have h3 : ∑ R : Rect X Y, ∑ z : Z, w R z *
      ((∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α * μ.p xy else 0) +
       (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α * μ.p xy else 0) -
       (∑ xy : X × Y, if rectMem R xy then β xy else 0)) ≤ primalObj w := by
    unfold primalObj
    refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (hd.rect_le R z) (hp.nonneg R z)
    linarith
  have hswap1 :
      α * (∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0) =
      ∑ R : Rect X Y, ∑ z : Z, w R z *
        (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α * μ.p xy else 0) := by
    rw [Finset.mul_sum]
    have hL : (∑ xy ∈ f.promise, α * (μ.p xy * ∑ R : Rect X Y,
        if rectMem R xy then w R (f.val xy.1 xy.2) else 0)) =
        ∑ xy ∈ f.promise, ∑ R : Rect X Y, ∑ z : Z,
          if rectMem R xy ∧ f.val xy.1 xy.2 = z then w R z * (α * μ.p xy) else 0 := by
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hrm : rectMem R xy
      · simp only [hrm, true_and, ↓reduceIte]
        rw [Finset.sum_ite_eq Finset.univ (f.val xy.1 xy.2) (fun z => w R z * (α * μ.p xy))]
        simp [mul_comm]
      · simp [hrm]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
  have hswap2 :
      α * (∑ xy ∈ Finset.univ \ f.promise,
        μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) =
      ∑ R : Rect X Y, ∑ z : Z, w R z *
        (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α * μ.p xy else 0) := by
    rw [Finset.mul_sum]
    have hL : (∑ xy ∈ Finset.univ \ f.promise, α * (μ.p xy * ∑ z : Z, ∑ R : Rect X Y,
        if rectMem R xy then w R z else 0)) =
        ∑ xy ∈ Finset.univ \ f.promise, ∑ R : Rect X Y, ∑ z : Z,
          if rectMem R xy then w R z * (α * μ.p xy) else 0 := by
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
  have hswap3 :
      (∑ xy : X × Y, β xy * (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0)) =
      ∑ R : Rect X Y, ∑ z : Z, w R z * (∑ xy : X × Y, if rectMem R xy then β xy else 0) := by
    have hL : (∑ xy : X × Y, β xy * (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0)) =
        ∑ xy : X × Y, ∑ R : Rect X Y, ∑ z : Z, if rectMem R xy then w R z * β xy else 0 := by
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
  have hcomb :
      ∑ R : Rect X Y, ∑ z : Z, w R z *
        ((∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α * μ.p xy else 0) +
         (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α * μ.p xy else 0) -
         (∑ xy : X × Y, if rectMem R xy then β xy else 0)) =
      α * ((∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0) +
           (∑ xy ∈ Finset.univ \ f.promise,
             μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0)) -
      ∑ xy : X × Y, β xy * (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← hswap1, ← hswap2, ← hswap3]
  unfold dualDistObj
  linarith

/-- **Weak LP Duality for Worst-Case `prt̄_ε(f)` (`claimA2_weak_duality`):**
For every worst-case primal feasible `w` and dual feasible `(α, β)`,
`dualObj ε α β ≤ primalObj w`. -/
theorem claimA2_weak_duality {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {α β : X × Y → ℝ} {w : Rect X Y → Z → ℝ}
    (hp : IsPrimalFeasible f ε w) (hd : IsDualFeasible f α β) :
    dualObj ε α β ≤ primalObj w := by
  by_cases hsum : 0 < ∑ xy : X × Y, α xy
  · let μ : ProbDist (X × Y) :=
      { p := fun xy => α xy / (∑ p : X × Y, α p)
        nonneg := fun xy => div_nonneg (hd.α_nonneg xy) hsum.le
        sum_one := by rw [← Finset.sum_div]; exact div_self hsum.ne' }
    have hd' : IsDualDistFeasible f μ (∑ p : X × Y, α p) β := {
      α_nonneg := hsum.le
      β_nonneg := hd.β_nonneg
      rect_le := fun R z => by
        have hmul : ∀ xy : X × Y, (∑ p : X × Y, α p) * μ.p xy = α xy := fun xy => by
          dsimp only [μ]; exact mul_div_cancel₀ _ hsum.ne'
        simpa only [hmul] using hd.rect_le R z
    }
    simpa [dualObj, dualDistObj] using claimA2_weak_duality_dist (hp.toDist μ) hd'
  · have hα0 : ∑ xy : X × Y, α xy = 0 :=
      le_antisymm (le_of_not_gt hsum) (Finset.sum_nonneg fun xy _ => hd.α_nonneg xy)
    have hβnn : 0 ≤ ∑ xy : X × Y, β xy := Finset.sum_nonneg fun xy _ => hd.β_nonneg xy
    have hwnn : 0 ≤ primalObj w :=
      Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun z _ => hp.nonneg R z
    unfold dualObj
    rw [hα0, mul_zero, zero_sub]
    linarith

/-- Distributional relaxed partition bound `prt̄_ε^μ(f)` (Definition 3.2 / Claim A.2):
the infimum of `∑_{R, z} w_{R, z}` over all `IsPrimalDistFeasible f μ ε w`. -/
noncomputable def relaxedPartDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (ε : ℝ) : ℝ :=
  sInf { t : ℝ | ∃ w : Rect X Y → Z → ℝ, IsPrimalDistFeasible f μ ε w ∧ t = primalObj w }

/-- Worst-case relaxed partition bound `prt̄_ε(f)` (Claim A.2):
the infimum of `∑_{R, z} w_{R, z}` over all `IsPrimalFeasible f ε w`. -/
noncomputable def relaxedPart {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) : ℝ :=
  sInf { t : ℝ | ∃ w : Rect X Y → Z → ℝ, IsPrimalFeasible f ε w ∧ t = primalObj w }

/-- Partition bound `prt_ε(f)` (Definition A.1). -/
noncomputable def partBound {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) : ℝ :=
  sInf { t : ℝ | ∃ w : Rect X Y → Z → ℝ, IsPartFeasible f ε w ∧ t = primalObj w }

/-- Any primal-feasible `w` upper-bounds `relaxedPartDist f μ ε`. -/
theorem relaxedPartDist_le_of_feasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {μ : ProbDist (X × Y)} {ε : ℝ} {w : Rect X Y → Z → ℝ}
    (hw : IsPrimalDistFeasible f μ ε w) :
    relaxedPartDist f μ ε ≤ primalObj w := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', hw', rfl⟩
  exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun z _ => hw'.nonneg R z

/-- Any Definition 3.2 feasible `(η, p)` yields `relaxedPartDist f μ ε ≤ 1 / η`. -/
theorem relaxedPartDist_le_of_def32 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {μ : ProbDist (X × Y)} {ε η : ℝ} {p : Rect X Y → Z → ℝ}
    (h : IsDef32Feasible f μ ε η p) :
    relaxedPartDist f μ ε ≤ 1 / η := by
  obtain ⟨hw, hobj⟩ := claimA2_def32_to_primalDist h
  rw [← hobj]
  exact relaxedPartDist_le_of_feasible hw

/-- Weak duality lower bound for `relaxedPartDist f μ ε` (`ε ≥ 0`). -/
theorem dualDistObj_le_relaxedPartDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {μ : ProbDist (X × Y)} {ε α : ℝ} {β : X × Y → ℝ}
    (hε : 0 ≤ ε) (hd : IsDualDistFeasible f μ α β) :
    dualDistObj ε α β ≤ relaxedPartDist f μ ε := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible f hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀.toDist μ, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact claimA2_weak_duality_dist hw hd

/-- `relaxedPartDist f μ ε` is nonnegative (`ε ≥ 0`). -/
theorem relaxedPartDist_nonneg {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ relaxedPartDist f μ ε := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible f hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀.toDist μ, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun z _ => hw.nonneg R z

/-- Any worst-case primal-feasible `w` upper-bounds `relaxedPart f ε`. -/
theorem relaxedPart_le_of_feasible {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {w : Rect X Y → Z → ℝ}
    (hw : IsPrimalFeasible f ε w) :
    relaxedPart f ε ≤ primalObj w := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', hw', rfl⟩
  exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun z _ => hw'.nonneg R z

/-- Weak duality lower bound for `relaxedPart f ε` (`ε ≥ 0`). -/
theorem dualObj_le_relaxedPart {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {α β : X × Y → ℝ}
    (hε : 0 ≤ ε) (hd : IsDualFeasible f α β) :
    dualObj ε α β ≤ relaxedPart f ε := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible f hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact claimA2_weak_duality hw hd

/-- For every distribution `μ`, `relaxedPartDist f μ ε ≤ relaxedPart f ε`. -/
theorem relaxedPartDist_le_relaxedPart {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) :
    relaxedPartDist f μ ε ≤ relaxedPart f ε := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible f hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact relaxedPartDist_le_of_feasible (hw.toDist μ)

/-- Extract the list of `(rectangle, output)` leaf pairs induced by a `DetCommProtocol X Y Z`. -/
def detCommLeaves {X Y Z : Type} [DecidableEq X] [DecidableEq Y] :
    DetCommProtocol X Y Z → Rect X Y → List (Rect X Y × Z)
  | .leaf z, R => [(R, z)]
  | .alice g l r, (A, B) =>
      detCommLeaves l (A.filter fun x => g x = false, B) ++
      detCommLeaves r (A.filter fun x => g x = true, B)
  | .bob g l r, (A, B) =>
      detCommLeaves l (A, B.filter fun y => g y = false) ++
      detCommLeaves r (A, B.filter fun y => g y = true)

/-- Length of `detCommLeaves π R` is at most `2 ^ π.ccCost`. -/
theorem detCommLeaves_length_le {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    (π : DetCommProtocol X Y Z) (R : Rect X Y) :
    (detCommLeaves π R).length ≤ 2 ^ π.ccCost := by
  induction π generalizing R with
  | leaf z => simp [detCommLeaves, DetCommProtocol.ccCost]
  | alice g l r ihl ihr =>
      rcases R with ⟨A, B⟩
      simp only [detCommLeaves, List.length_append, DetCommProtocol.ccCost, pow_succ]
      have h1 : (detCommLeaves l (A.filter fun x => g x = false, B)).length ≤
          2 ^ max l.ccCost r.ccCost :=
        (ihl _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have h2 : (detCommLeaves r (A.filter fun x => g x = true, B)).length ≤
          2 ^ max l.ccCost r.ccCost :=
        (ihr _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      omega
  | bob g l r ihl ihr =>
      rcases R with ⟨A, B⟩
      simp only [detCommLeaves, List.length_append, DetCommProtocol.ccCost, pow_succ]
      have h1 : (detCommLeaves l (A, B.filter fun y => g y = false)).length ≤
          2 ^ max l.ccCost r.ccCost :=
        (ihl _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have h2 : (detCommLeaves r (A, B.filter fun y => g y = true)).length ≤
          2 ^ max l.ccCost r.ccCost :=
        (ihr _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      omega

/-- Exact partition count of `detCommLeaves π R`: every `(x, y) ∈ R` hits exactly one leaf
(labeled `π.eval x y`), and every `(x, y) ∉ R` hits zero leaves. -/
theorem detCommLeaves_count {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : DetCommProtocol X Y Z) (R : Rect X Y) (xy : X × Y) (z : Z) :
    ((detCommLeaves π R).map fun p => if rectMem p.1 xy ∧ p.2 = z then (1 : ℝ) else 0).sum =
      if rectMem R xy ∧ π.eval xy.1 xy.2 = z then 1 else 0 := by
  induction π generalizing R with
  | leaf a =>
      simp only [detCommLeaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        DetCommProtocol.eval]
      rfl
  | alice g l r ihl ihr =>
      rcases R with ⟨A, B⟩
      dsimp only [detCommLeaves, DetCommProtocol.eval]
      rw [List.map_append, List.sum_append, ihl, ihr]
      simp only [rectMem, Finset.mem_filter]
      by_cases hg : g xy.1 = true
      · simp only [hg, Bool.true_eq_false, and_false, false_and, ↓reduceIte, zero_add, and_true]
      · have hgf : g xy.1 = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, and_false, false_and, ↓reduceIte, add_zero, and_true]
  | bob g l r ihl ihr =>
      rcases R with ⟨A, B⟩
      dsimp only [detCommLeaves, DetCommProtocol.eval]
      rw [List.map_append, List.sum_append, ihl, ihr]
      simp only [rectMem, Finset.mem_filter]
      by_cases hg : g xy.2 = true
      · simp only [hg, Bool.true_eq_false, and_false, false_and, ↓reduceIte, zero_add, and_true]
      · have hgf : g xy.2 = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, and_false, false_and, ↓reduceIte, add_zero, and_true]

/-- **Deterministic Communication Upper Bound on `prt̄_ε^μ(f)`:**
Any `DetCommProtocol X Y Z` with distributional error `≤ ε` under `μ` induces a feasible
primal solution to `prt̄_ε^μ(f)` of objective `≤ 2 ^ π.ccCost`, hence
`relaxedPartDist f μ ε ≤ 2 ^ π.ccCost`. -/
theorem relaxedPartDist_le_two_pow_detComm_cost {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (ε : ℝ) (π : DetCommProtocol X Y Z)
    (herr : (∑ xy ∈ f.promise, if π.eval xy.1 xy.2 ≠ f.val xy.1 xy.2 then μ.p xy else 0) ≤ ε) :
    relaxedPartDist f μ ε ≤ (2 : ℝ) ^ π.ccCost := by
  let L := detCommLeaves π (rectUniv X Y)
  let w : Rect X Y → Z → ℝ := fun R z =>
    (L.map fun p => if p.1 = R ∧ p.2 = z then (1 : ℝ) else 0).sum
  have hsum_mem : ∀ xy z, (∑ R : Rect X Y, if rectMem R xy then w R z else 0) =
      if π.eval xy.1 xy.2 = z then 1 else 0 := by
    intro xy z
    have haux : ∀ M : List (Rect X Y × Z),
        (∑ R : Rect X Y, if rectMem R xy then
          (M.map fun p => if p.1 = R ∧ p.2 = z then (1 : ℝ) else 0).sum else 0) =
        (M.map fun p => if rectMem p.1 xy ∧ p.2 = z then (1 : ℝ) else 0).sum := by
      intro M
      induction M with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, ← ih]
          have hsplit : (∑ R : Rect X Y, if rectMem R xy then
              (if a.1 = R ∧ a.2 = z then (1 : ℝ) else 0) +
                (rest.map fun p => if p.1 = R ∧ p.2 = z then (1 : ℝ) else 0).sum else 0) =
              (∑ R : Rect X Y, if rectMem R xy then
                (if a.1 = R ∧ a.2 = z then (1 : ℝ) else 0) else 0) +
              (∑ R : Rect X Y, if rectMem R xy then
                (rest.map fun p => if p.1 = R ∧ p.2 = z then (1 : ℝ) else 0).sum else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun R _ => by split_ifs <;> simp
          rw [hsplit]
          congr 1
          rw [Finset.sum_eq_single a.1]
          · by_cases hm : rectMem a.1 xy <;> by_cases hz : a.2 = z <;> simp [hm, hz]
          · intro R _ hne; by_cases hm : rectMem R xy <;> simp [hm, hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [haux L, detCommLeaves_count]
    simp [rectMem_rectUniv]
  have htot : primalObj w = (L.length : ℝ) := by
    unfold primalObj
    have haux : ∀ M : List (Rect X Y × Z),
        (∑ R : Rect X Y, ∑ z : Z,
          (M.map fun p => if p.1 = R ∧ p.2 = z then (1 : ℝ) else 0).sum) = (M.length : ℝ) := by
      intro M
      induction M with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
            Finset.sum_add_distrib, ih]
          rw [add_comm]
          congr 1
          rw [Finset.sum_eq_single a.1]
          · rw [Finset.sum_eq_single a.2]
            · simp
            · intro z _ hne; simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · intro R _ hne
            refine Finset.sum_eq_zero fun z _ => by simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact haux L
  have hw_feas : IsPrimalDistFeasible f μ ε w := {
    nonneg := fun R z => List.sum_nonneg fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> norm_num
    correct := by
      simp_rw [hsum_mem]
      have hoff : ∀ xy : X × Y,
          (∑ z : Z, if π.eval xy.1 xy.2 = z then (1 : ℝ) else 0) = 1 := fun xy => by
        rw [Finset.sum_ite_eq Finset.univ (π.eval xy.1 xy.2) (fun _ => (1 : ℝ))]
        simp
      simp_rw [hoff, mul_one]
      have hgood : (∑ xy ∈ f.promise, μ.p xy * if π.eval xy.1 xy.2 = f.val xy.1 xy.2 then 1 else 0) +
          (∑ xy ∈ f.promise, if π.eval xy.1 xy.2 ≠ f.val xy.1 xy.2 then μ.p xy else 0) =
          ∑ xy ∈ f.promise, μ.p xy := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun xy _ => by
          by_cases h : π.eval xy.1 xy.2 = f.val xy.1 xy.2 <;> simp [h]
      have htot_μ : (∑ xy ∈ f.promise, μ.p xy) + (∑ xy ∈ Finset.univ \ f.promise, μ.p xy) = 1 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ f.promise), μ.sum_one]
      linarith
    pointwise_le := fun xy => by
      simp_rw [hsum_mem]
      rw [Finset.sum_ite_eq Finset.univ (π.eval xy.1 xy.2) (fun _ => (1 : ℝ))]
      simp
  }
  have hle := relaxedPartDist_le_of_feasible hw_feas
  rw [htot] at hle
  have hlen : (L.length : ℝ) ≤ (2 : ℝ) ^ π.ccCost := by
    exact_mod_cast detCommLeaves_length_le π (rectUniv X Y)
  exact hle.trans hlen

end RelaxedPartitionLP

/-! ## Section 4: `Lemma 3.3`, `Theorem 5.4` (`[KLLRX12-E6]`), Discrepancy, & `γ₂` Bridges -/

section HierarchyAndWitnesses

/-- **Definition A.3 (`[JK10]` Smooth Rectangle Bound Feasibility `srec_ε^{z₀}(f)`):**
Nonnegative `w'_R ≥ 0` with `1 - ε ≤ ∑_{R ∋ (x,y)} w'_R ≤ 1` on `f⁻¹(z₀) ∩ I` and
`∑_{R ∋ (x,y)} w'_R ≤ ε` on `I \ f⁻¹(z₀)`. -/
structure IsSmoothRectFeasible {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) (z₀ : Z) (w' : Rect X Y → ℝ) : Prop where
  -- Nonnegativity of rectangle weights.
  nonneg : ∀ R, 0 ≤ w' R
  -- Lower bound `≥ 1 - ε` on `z₀`-labeled promise inputs.
  lower_z0 : ∀ xy ∈ f.promise, f.val xy.1 xy.2 = z₀ →
    1 - ε ≤ ∑ R : Rect X Y, if rectMem R xy then w' R else 0
  -- Upper bound `≤ 1` on `z₀`-labeled promise inputs.
  upper_z0 : ∀ xy ∈ f.promise, f.val xy.1 xy.2 = z₀ →
    (∑ R : Rect X Y, if rectMem R xy then w' R else 0) ≤ 1
  -- Error bound `≤ ε` on non-`z₀` promise inputs.
  upper_other : ∀ xy ∈ f.promise, f.val xy.1 xy.2 ≠ z₀ →
    (∑ R : Rect X Y, if rectMem R xy then w' R else 0) ≤ ε

/-- Smooth rectangle bound `srec_ε^{z₀}(f)` (Definition A.3). -/
noncomputable def smoothRectBound {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) (z₀ : Z) : ℝ :=
  sInf { t : ℝ | ∃ w' : Rect X Y → ℝ, IsSmoothRectFeasible f ε z₀ w' ∧ t = ∑ R : Rect X Y, w' R }

/-- Extracting label `z₀` (`w'_R := w_{R, z₀}`) turns any `IsPrimalFeasible` solution into an
`IsSmoothRectFeasible` solution with objective `∑ w'_R ≤ primalObj w` (Appendix A proof). -/
theorem IsPrimalFeasible.toSmoothRect {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {w : Rect X Y → Z → ℝ}
    (h : IsPrimalFeasible f ε w) (z₀ : Z) :
    IsSmoothRectFeasible f ε z₀ (fun R => w R z₀) ∧
      (∑ R : Rect X Y, w R z₀) ≤ primalObj w := by
  refine ⟨{
    nonneg := fun R => h.nonneg R z₀
    lower_z0 := fun xy hI hz => by
      simpa [hz] using h.correct_promise xy hI
    upper_z0 := fun xy _ _ => by
      have h1 : (∑ R : Rect X Y, if rectMem R xy then w R z₀ else 0) ≤
          ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0 :=
        Finset.single_le_sum (f := fun z : Z => ∑ R : Rect X Y, if rectMem R xy then w R z else 0)
          (fun z _ => Finset.sum_nonneg fun R _ => by
            split_ifs <;> [exact h.nonneg R z; exact le_rfl]) (Finset.mem_univ z₀)
      exact h1.trans (h.pointwise_le xy)
    upper_other := fun xy hI hne => by
      have hdisj : (∑ R : Rect X Y, if rectMem R xy then w R z₀ else 0) +
          (∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0) ≤
          ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0 := by
        have hsub : ({z₀, f.val xy.1 xy.2} : Finset Z) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun z : Z => ∑ R : Rect X Y, if rectMem R xy then w R z else 0)
          fun z _ _ => Finset.sum_nonneg fun R _ => by
            split_ifs <;> [exact h.nonneg R z; exact le_rfl]
        rw [Finset.sum_pair hne.symm] at hle
        exact hle
      have hcorr := h.correct_promise xy hI
      have hpt := h.pointwise_le xy
      linarith
  }, ?_⟩
  unfold primalObj
  refine Finset.sum_le_sum fun R _ =>
    Finset.single_le_sum (fun z _ => h.nonneg R z) (Finset.mem_univ z₀)

/-- **`Lemma 3.3` (`KLLRX12` Section 3.2 & Appendix A):**
For every partial function `f : PartialFn X Y Z`, `ε ≥ 0`, and `z₀ : Z`,
`srec_ε^{z₀}(f) ≤ prt̄_ε(f) ≤ prt_ε(f)`. -/
theorem lemma3_3_srec_le_relaxedPart_le_part {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) {ε : ℝ} (hε : 0 ≤ ε) (z₀ : Z) :
    smoothRectBound f ε z₀ ≤ relaxedPart f ε ∧
      relaxedPart f ε ≤ partBound f ε := by
  obtain ⟨wp, hwp⟩ := exists_partFeasible f hε
  constructor
  · refine le_csInf ⟨primalObj wp, wp, hwp.toPrimalFeasible hε, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hs, hobj⟩ := hw.toSmoothRect z₀
    have hbdd : BddBelow { t : ℝ | ∃ w' : Rect X Y → ℝ,
        IsSmoothRectFeasible f ε z₀ w' ∧ t = ∑ R : Rect X Y, w' R } :=
      ⟨0, by rintro _ ⟨w', hw', rfl⟩; exact Finset.sum_nonneg fun R _ => hw'.nonneg R⟩
    exact (csInf_le hbdd ⟨fun R => w R z₀, hs, rfl⟩).trans hobj
  · refine le_csInf ⟨primalObj wp, wp, hwp, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact relaxedPart_le_of_feasible (hw.toPrimalFeasible hε)

/-- **Dual Form of Rectangle Bound `rec_ε^{z₀}(f)` (`KLLRX12` Eqs. 10–11):**
Nonnegative weights `α_{x,y} ≥ 0` satisfying `∑_{R ∩ f⁻¹(z₀)} α - ∑_{R ∩ (I \ f⁻¹(z₀))} α ≤ 1`
for every rectangle `R`. -/
structure IsRecDualFeasible {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (z₀ : Z) (α : X × Y → ℝ) : Prop where
  -- Nonnegativity of dual variables `α(x, y)`.
  nonneg : ∀ xy, 0 ≤ α xy
  -- Constraint (11): `∀ R, ∑_{R ∩ f⁻¹(z₀)} α - ∑_{R ∩ (I \ f⁻¹(z₀))} α ≤ 1`.
  rect_le : ∀ R : Rect X Y,
    (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z₀ then α xy else 0) -
    (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 ≠ z₀ then α xy else 0) ≤ 1

/-- Objective (10) of the dual rectangle LP `rec_ε^{z₀}(f)`:
`(1 - ε) ∑_{f⁻¹(z₀)} α - ε ∑_{I \ f⁻¹(z₀)} α`. -/
def recDualObj {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) (z₀ : Z) (α : X × Y → ℝ) : ℝ :=
  (1 - ε) * (∑ xy ∈ f.promise, if f.val xy.1 xy.2 = z₀ then α xy else 0) -
  ε * (∑ xy ∈ f.promise, if f.val xy.1 xy.2 ≠ z₀ then α xy else 0)

/-- Weak LP duality: every `IsRecDualFeasible` witness lower-bounds `smoothRectBound f ε z₀`
and hence `relaxedPart f ε`. -/
theorem recDualObj_le_smoothRectBound {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : PartialFn X Y Z} {ε : ℝ} {z₀ : Z} {α : X × Y → ℝ}
    (hε : 0 ≤ ε) (hd : IsRecDualFeasible f z₀ α) :
    recDualObj f ε z₀ α ≤ smoothRectBound f ε z₀ := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible f hε
  obtain ⟨hs₀, _⟩ := hw₀.toSmoothRect z₀
  refine le_csInf ⟨∑ R : Rect X Y, w₀ R z₀, fun R => w₀ R z₀, hs₀, rfl⟩ ?_
  rintro _ ⟨w', hw', rfl⟩
  have h1 : (1 - ε) * (∑ xy ∈ f.promise, if f.val xy.1 xy.2 = z₀ then α xy else 0) ≤
      ∑ xy ∈ f.promise, if f.val xy.1 xy.2 = z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xy hxy => ?_
    split_ifs with hz
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hw'.lower_z0 xy hxy hz) (hd.nonneg xy)
    · simp
  have h2 : (∑ xy ∈ f.promise, if f.val xy.1 xy.2 ≠ z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) ≤
      ε * (∑ xy ∈ f.promise, if f.val xy.1 xy.2 ≠ z₀ then α xy else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xy hxy => ?_
    split_ifs with hne
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hw'.upper_other xy hxy hne) (hd.nonneg xy)
    · simp
  have h3 : ∑ R : Rect X Y, w' R *
      ((∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z₀ then α xy else 0) -
       (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 ≠ z₀ then α xy else 0)) ≤
      ∑ R : Rect X Y, w' R := by
    refine Finset.sum_le_sum fun R _ => ?_
    have := mul_le_mul_of_nonneg_left (hd.rect_le R) (hw'.nonneg R)
    linarith
  have hswapA :
      (∑ xy ∈ f.promise, if f.val xy.1 xy.2 = z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) =
      ∑ R : Rect X Y, w' R *
        (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z₀ then α xy else 0) := by
    have hL : (∑ xy ∈ f.promise, if f.val xy.1 xy.2 = z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) =
        ∑ xy ∈ f.promise, ∑ R : Rect X Y,
          if rectMem R xy ∧ f.val xy.1 xy.2 = z₀ then w' R * α xy else 0 := by
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hz : f.val xy.1 xy.2 = z₀
      · simp only [hz, and_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
      · simp [hz]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
  have hswapB :
      (∑ xy ∈ f.promise, if f.val xy.1 xy.2 ≠ z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) =
      ∑ R : Rect X Y, w' R *
        (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 ≠ z₀ then α xy else 0) := by
    have hL : (∑ xy ∈ f.promise, if f.val xy.1 xy.2 ≠ z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) =
        ∑ xy ∈ f.promise, ∑ R : Rect X Y,
          if rectMem R xy ∧ f.val xy.1 xy.2 ≠ z₀ then w' R * α xy else 0 := by
      refine Finset.sum_congr rfl fun xy _ => ?_
      split_ifs with hne
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => by
          by_cases hrm : rectMem R xy <;> simp [hrm, hne, mul_comm]
      · symm
        refine Finset.sum_eq_zero fun R _ => by simp [hne]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
  have hcomb :
      ∑ R : Rect X Y, w' R *
        ((∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z₀ then α xy else 0) -
         (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 ≠ z₀ then α xy else 0)) =
      (∑ xy ∈ f.promise, if f.val xy.1 xy.2 = z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) -
      (∑ xy ∈ f.promise, if f.val xy.1 xy.2 ≠ z₀ then
        α xy * (∑ R : Rect X Y, if rectMem R xy then w' R else 0) else 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswapA, hswapB]
  unfold recDualObj
  linarith

/-- **Exact Algebraic Gap Identity for `Theorem 5.4` (`[KLLRX12-E6]`):**
`(1 / β) ((1 - ε) m₀ - (ε / δ) (1 - m₀)) - (1 / β) (m₀ - ε / δ) = (1 / β) ε m₀ (1 / δ - 1)`,
which is nonnegative for all `ε, m₀ ≥ 0` if and only if `0 < δ ≤ 1`. -/
theorem theorem5_4_dual_gap_identity (β ε δ m₀ : ℝ) (hβ : β ≠ 0) (hδ : δ ≠ 0) :
    (1 / β) * ((1 - ε) * m₀ - (ε / δ) * (1 - m₀)) - (1 / β) * (m₀ - ε / δ) =
      (1 / β) * ε * m₀ * (1 / δ - 1) := by
  field_simp [hβ, hδ]
  ring

/-- **`[KLLRX12-E6]` Refutation Witness at `δ = 2` (`e6_thm5_4_delta_two_refutation`):**
At `δ = 2 > 1`, `ε = 1 / 4`, `β = 1 / 10`, and `μ(f⁻¹(false)) = 1 / 2` on a concrete total
Boolean function over `Fin 2 × Fin 1`, the dual objective of Theorem 5.4's assignment equals
`25 / 8`, strictly below the unguarded claimed lower bound `15 / 4` (deficit `-5 / 8 < 0`). -/
theorem e6_thm5_4_delta_two_refutation :
    let f : PartialFn (Fin 2) (Fin 1) Bool := totalPartialFn (fun x _ => decide (x.val = 1))
    let μ : ProbDist (Fin 2 × Fin 1) :=
      { p := fun _ => 1 / 2
        nonneg := fun _ => by norm_num
        sum_one := by rw [Fintype.sum_prod_type]; simp }
    let β : ℝ := 1 / 10
    let δ : ℝ := 2
    let ε : ℝ := 1 / 4
    let α : Fin 2 × Fin 1 → ℝ := fun xy =>
      if f.val xy.1 xy.2 = false then (1 / β) * μ.p xy else (1 / (δ * β)) * μ.p xy
    recDualObj f ε false α = 25 / 8 ∧
    (1 / β) * ((∑ xy : Fin 2 × Fin 1, if f.val xy.1 xy.2 = false then μ.p xy else 0) - ε / δ) =
      15 / 4 ∧
    recDualObj f ε false α <
      (1 / β) * ((∑ xy : Fin 2 × Fin 1, if f.val xy.1 xy.2 = false then μ.p xy else 0) - ε / δ) := by
  intro f μ β δ ε α
  have hobj : recDualObj f ε false α = 25 / 8 := by
    simp only [recDualObj, f, totalPartialFn, μ, β, δ, ε, α]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
    norm_num
  have hclm :
      (1 / β) * ((∑ xy : Fin 2 × Fin 1, if f.val xy.1 xy.2 = false then μ.p xy else 0) - ε / δ) =
        15 / 4 := by
    simp only [f, totalPartialFn, μ, β, δ, ε]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
    norm_num
  exact ⟨hobj, hclm, by linarith⟩

/-- **`Theorem 5.4` (Generalized Corruption Bound, Guarded `0 < δ ≤ 1` per `[KLLRX12-E6]`):**
For any total Boolean function `f : X → Y → Bool` (identifying `false ↔ -1`, `true ↔ +1`),
distribution `μ : ProbDist (X × Y)`, `0 ≤ ε`, `0 < β`, and **`0 < δ ≤ 1`**, if every rectangle `R`
with `μ(R) > β` satisfies `μ(R ∩ f⁻¹(true)) > δ · μ(R ∩ f⁻¹(false))`, then:
1. `(1 / β) (μ(f⁻¹(false)) - ε / δ) ≤ srec_ε^{false}(f) ≤ prt̄_ε(f)`;
2. There is an explicit reweighted distribution `ν` on `X × Y` with
   `(1 / β) (μ(f⁻¹(false)) - ε / δ) ≤ prt̄_ε^ν(f)`. -/
theorem theorem5_4_generalized_corruption {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (μ : ProbDist (X × Y)) {ε δ β : ℝ}
    (hε : 0 ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hβ : 0 < β)
    (hcorrupt : ∀ R : Rect X Y,
      β < (∑ xy : X × Y, if rectMem R xy then μ.p xy else 0) →
      δ * (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0) <
        (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = true then μ.p xy else 0)) :
    let m0 := ∑ xy : X × Y, if f xy.1 xy.2 = false then μ.p xy else 0
    (1 / β) * (m0 - ε / δ) ≤ smoothRectBound (totalPartialFn f) ε false ∧
    (1 / β) * (m0 - ε / δ) ≤ relaxedPart (totalPartialFn f) ε ∧
    ∃ ν : ProbDist (X × Y), (1 / β) * (m0 - ε / δ) ≤ relaxedPartDist (totalPartialFn f) ν ε := by
  intro m0
  let pf := totalPartialFn f
  let α : X × Y → ℝ := fun xy =>
    if f xy.1 xy.2 = false then (1 / β) * μ.p xy else (1 / (δ * β)) * μ.p xy
  have hα_nn : ∀ xy, 0 ≤ α xy := fun xy => by
    have hμ := μ.nonneg xy
    dsimp only [α]
    split_ifs <;> positivity
  have hrect : ∀ R : Rect X Y,
      (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 = false then α xy else 0) -
      (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 ≠ false then α xy else 0) ≤ 1 := by
    intro R
    have hL : (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 = false then α xy else 0) =
        (1 / β) * ∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp only [pf, totalPartialFn, α]
      by_cases h1 : rectMem R xy <;> by_cases h2 : f xy.1 xy.2 = false <;> simp [h1, h2]
    have hR : (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 ≠ false then α xy else 0) =
        (1 / (δ * β)) * ∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = true then μ.p xy else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp only [pf, totalPartialFn, α]
      rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;>
        by_cases h1 : rectMem R xy <;> simp [h1, hf]
    rw [hL, hR]
    by_cases hbig : β < ∑ xy : X × Y, if rectMem R xy then μ.p xy else 0
    · have hc := hcorrupt R hbig
      have hdiv : (1 / β) * (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0) <
          (1 / (δ * β)) * (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = true then μ.p xy else 0) := by
        have hpos : 0 < δ * β := mul_pos hδ_pos hβ
        have h1 : (1 / β) * (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0) =
            (1 / (δ * β)) * (δ * ∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0) := by
          field_simp [hδ_pos.ne', hβ.ne']
        rw [h1]
        exact mul_lt_mul_of_pos_left hc (div_pos zero_lt_one hpos)
      linarith
    · push Not at hbig
      have hsub : (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0) ≤
          ∑ xy : X × Y, if rectMem R xy then μ.p xy else 0 :=
        Finset.sum_le_sum fun xy _ => by
          by_cases h1 : rectMem R xy <;> by_cases h2 : f xy.1 xy.2 = false <;>
            simp [h1, h2, μ.nonneg xy]
      have h1 : (1 / β) * (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0) ≤ 1 := by
        calc (1 / β) * (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = false then μ.p xy else 0)
            ≤ (1 / β) * β := mul_le_mul_of_nonneg_left (hsub.trans hbig) (by positivity)
          _ = 1 := by field_simp [hβ.ne']
      have h2 : 0 ≤ (1 / (δ * β)) *
          (∑ xy : X × Y, if rectMem R xy ∧ f xy.1 xy.2 = true then μ.p xy else 0) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun xy _ => by
          split_ifs <;> [exact μ.nonneg xy; exact le_rfl])
      linarith
  have hd : IsRecDualFeasible pf false α := ⟨hα_nn, hrect⟩
  have hm1 : (∑ xy : X × Y, if f xy.1 xy.2 = true then μ.p xy else 0) = 1 - m0 := by
    have hsum : m0 + (∑ xy : X × Y, if f xy.1 xy.2 = true then μ.p xy else 0) = 1 := by
      dsimp only [m0]
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ xy : X × Y,
          (if f xy.1 xy.2 = false then μ.p xy else 0) +
          (if f xy.1 xy.2 = true then μ.p xy else 0) = μ.p xy := fun xy => by
        rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;> simp [hf]
      simp_rw [hpt]
      exact μ.sum_one
    linarith
  have hobj_eq : recDualObj pf ε false α =
      (1 / β) * ((1 - ε) * m0 - (ε / δ) * (1 - m0)) := by
    unfold recDualObj
    have hA : (∑ xy ∈ pf.promise, if pf.val xy.1 xy.2 = false then α xy else 0) = (1 / β) * m0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp only [pf, totalPartialFn, α]
      rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;> simp [hf]
    have hB : (∑ xy ∈ pf.promise, if pf.val xy.1 xy.2 ≠ false then α xy else 0) =
        (1 / (δ * β)) * (1 - m0) := by
      rw [← hm1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp only [pf, totalPartialFn, α]
      rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;> simp [hf]
    rw [hA, hB]
    field_simp [hβ.ne', hδ_pos.ne']
  have hlb_le_obj : (1 / β) * (m0 - ε / δ) ≤ recDualObj pf ε false α := by
    rw [hobj_eq]
    have hgap := theorem5_4_dual_gap_identity β ε δ m0 hβ.ne' hδ_pos.ne'
    have hm0_nn : 0 ≤ m0 := Finset.sum_nonneg fun xy _ => by
      split_ifs <;> [exact μ.nonneg xy; exact le_rfl]
    have hinv : 0 ≤ 1 / δ - 1 := by
      rw [sub_nonneg, le_div_iff₀ hδ_pos, one_mul]
      exact hδ_le
    have hnn : 0 ≤ (1 / β) * ε * m0 * (1 / δ - 1) := by positivity
    linarith
  have hsrec := hlb_le_obj.trans (recDualObj_le_smoothRectBound hε hd)
  have hprt := hsrec.trans (lemma3_3_srec_le_relaxedPart_le_part pf hε false).1
  have hA_pos : 0 < ∑ xy : X × Y, α xy := by
    have hlow : ∑ xy : X × Y, (1 / β) * μ.p xy ≤ ∑ xy : X × Y, α xy := by
      refine Finset.sum_le_sum fun xy _ => ?_
      dsimp only [α]
      split_ifs
      · exact le_rfl
      · have hle : 1 / β ≤ 1 / (δ * β) := by
          rw [div_le_div_iff₀ hβ (mul_pos hδ_pos hβ)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hle (μ.nonneg xy)
    rw [← Finset.mul_sum, μ.sum_one, mul_one] at hlow
    exact lt_of_lt_of_le (div_pos zero_lt_one hβ) hlow
  let A := ∑ xy : X × Y, α xy
  let ν : ProbDist (X × Y) :=
    { p := fun xy => α xy / A
      nonneg := fun xy => div_nonneg (hα_nn xy) hA_pos.le
      sum_one := by rw [← Finset.sum_div]; exact div_self hA_pos.ne' }
  let β_dual : X × Y → ℝ := fun xy => if f xy.1 xy.2 = true then α xy else 0
  have hd_dist : IsDualDistFeasible pf ν A β_dual := {
    α_nonneg := hA_pos.le
    β_nonneg := fun xy => by dsimp only [β_dual]; split_ifs <;> [exact hα_nn xy; exact le_rfl]
    rect_le := fun R z => by
      have hmul : ∀ xy, A * ν.p xy = α xy := fun xy => mul_div_cancel₀ _ hA_pos.ne'
      have hsdiff : (Finset.univ \ pf.promise : Finset (X × Y)) = ∅ := by
        simp [pf, totalPartialFn]
      rw [hsdiff, Finset.sum_empty, add_zero]
      simp_rw [hmul]
      cases z with
      | false =>
          have h1 : (∑ xy : X × Y, if rectMem R xy then β_dual xy else 0) =
              ∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 ≠ false then α xy else 0 := by
            refine Finset.sum_congr rfl fun xy _ => ?_
            dsimp only [pf, totalPartialFn, β_dual]
            rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;>
              by_cases hrm : rectMem R xy <;> simp [hf, hrm]
          rw [h1]
          exact hrect R
      | true =>
          have heq : (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 = true then α xy else 0) =
              ∑ xy : X × Y, if rectMem R xy then β_dual xy else 0 := by
            refine Finset.sum_congr rfl fun xy _ => ?_
            dsimp only [pf, totalPartialFn, β_dual]
            rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;>
              by_cases hrm : rectMem R xy <;> simp [hf, hrm]
          rw [heq, sub_self]
          exact zero_le_one
  }
  have hdist_obj : dualDistObj ε A β_dual = recDualObj pf ε false α := by
    unfold dualDistObj recDualObj
    have hsplitA : A = (∑ xy ∈ pf.promise, if pf.val xy.1 xy.2 = false then α xy else 0) +
        (∑ xy ∈ pf.promise, if pf.val xy.1 xy.2 ≠ false then α xy else 0) := by
      dsimp only [A, pf, totalPartialFn]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xy _ => by
        by_cases h : f xy.1 xy.2 = false <;> simp [h]
    have hβeq : (∑ xy : X × Y, β_dual xy) =
        ∑ xy ∈ pf.promise, if pf.val xy.1 xy.2 ≠ false then α xy else 0 := by
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp only [pf, totalPartialFn, β_dual]
      rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;> simp [hf]
    rw [hsplitA, hβeq]
    ring
  refine ⟨hsrec, hprt, ν, ?_⟩
  have hdl := dualDistObj_le_relaxedPartDist hε hd_dist
  rw [hdist_obj] at hdl
  exact hlb_le_obj.trans hdl

/-- **Standard Discrepancy Lower Bound on Distributional `prt̄_ε^μ(f)`:**
If `∀ R, |∑_{(x,y) ∈ R} μ(x,y) (-1)^{f(x,y)}| ≤ D` (`D > 0`), then
`(1 - 2 ε) / D ≤ prt̄_ε^μ(f)`. -/
theorem discrepancy_le_relaxedPartDist {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (μ : ProbDist (X × Y)) {D ε : ℝ}
    (hD_pos : 0 < D) (hε : 0 ≤ ε)
    (hD : ∀ R : Rect X Y, |∑ xy : X × Y, if rectMem R xy then μ.p xy * boolSgn (f xy.1 xy.2) else 0| ≤ D) :
    (1 - 2 * ε) / D ≤ relaxedPartDist (totalPartialFn f) μ ε := by
  let pf := totalPartialFn f
  let α : ℝ := 2 / D
  let β : X × Y → ℝ := fun xy => μ.p xy / D
  have hd : IsDualDistFeasible pf μ α β := {
    α_nonneg := by positivity
    β_nonneg := fun xy => div_nonneg (μ.nonneg xy) hD_pos.le
    rect_le := fun R z => by
      have hsdiff : (Finset.univ \ pf.promise : Finset (X × Y)) = ∅ := by
        simp [pf, totalPartialFn]
      rw [hsdiff, Finset.sum_empty, add_zero]
      cases z with
      | false =>
          have hrew :
              (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 = false then α * μ.p xy else 0) -
              (∑ xy : X × Y, if rectMem R xy then β xy else 0) =
              (∑ xy : X × Y, if rectMem R xy then μ.p xy * boolSgn (f xy.1 xy.2) else 0) / D := by
            dsimp only [pf, totalPartialFn, α, β]
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun xy _ => ?_
            by_cases hrm : rectMem R xy <;>
              rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;>
              simp [hrm, hf, boolSgn] <;> ring
          rw [hrew, div_le_one hD_pos]
          exact (le_abs_self _).trans (hD R)
      | true =>
          have hrew :
              (∑ xy ∈ pf.promise, if rectMem R xy ∧ pf.val xy.1 xy.2 = true then α * μ.p xy else 0) -
              (∑ xy : X × Y, if rectMem R xy then β xy else 0) =
              -(∑ xy : X × Y, if rectMem R xy then μ.p xy * boolSgn (f xy.1 xy.2) else 0) / D := by
            dsimp only [pf, totalPartialFn, α, β]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun xy _ => ?_
            by_cases hrm : rectMem R xy <;>
              rcases Bool.eq_false_or_eq_true (f xy.1 xy.2) with hf | hf <;>
              simp [hrm, hf, boolSgn] <;> ring
          rw [hrew, div_le_one hD_pos]
          exact (neg_le_abs _).trans (hD R)
  }
  have hobj : dualDistObj ε α β = (1 - 2 * ε) / D := by
    unfold dualDistObj
    dsimp only [α, β]
    rw [← Finset.sum_div, μ.sum_one]
    ring
  rw [← hobj]
  exact dualDistObj_le_relaxedPartDist hε hd

end HierarchyAndWitnesses

end PNP.KLLRX12ZeroCommRelaxedPartCore
