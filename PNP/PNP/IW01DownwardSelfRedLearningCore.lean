/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.IW01UniformAvgCaseDerandCore
import PNP.BFNWLowDegreeExtensionCore
import PNP.SelfReduciblePSPACE
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Impagliazzo–Wigderson (2001) Downward Self-Reducibility, Self-Correction, and Bottom-Up Learning

This module formalizes Sections 3–4 of Russell Impagliazzo and Avi Wigderson,
*Randomness vs. Time: Derandomization under a Uniform Assumption*
(JCSS 63(4):672–688, 2001; preliminary FOCS 1998): downward self-reducibility (`DSR`),
random self-reducibility via low-degree extensions (`RSR` / `IsLowDegLDE`), self-correction
and majority amplification from `1 / (3 (n + 1))` error to `2 ^ (-t)` error on every point,
probabilistic equivalence testing (`selfTest`), and the bottom-up iterative `BPP` circuit
learner (`iw01_bottom_up_dsr_rsr_learner`).

## Main Results

1. **Downward Self-Reducibility (`DSRFamily`, `FieldDSRFamily`) and `QBF` Bridges:**
   - Formalizes `DSRFamily` (level `k + 1` reduces via `queryCount k` local oracle queries to
     level `k`) and proves exact oracle-substitution soundness (`DSRFamily.reduce_eq_of_oracle_eq`).
   - Connects directly to `PNP.SelfReduciblePSPACE` (`evalQBF`, `evalQBFGen`, `qbfLocalTest`,
     `passesQBFLocalTests_iff_correct`) by constructing a concrete `DSRFamily` `qbfTruthTableDSR`
     whose `k`-th level agrees with `evalQBFGen`, plus a linear-dimension `DSRFamily`
     `iteratedGateDSR` (`len k = k`, `queryCount k = 2`).

2. **Random Self-Reducibility (`IsLowDegLDE`), `1 / (3 (n + 1))` Self-Correction, and `2 ^ (-t)`
   Amplification (`maj11Field`, `ampFieldCorrect`, `lde_selfCorrect_3d_amplified`):**
   - Bridges directly to `PNP.BFNWLowDegreeExtensionCore` (`lde`, `IsMultiaffine`, `lineCorrect`,
     `disagree`, `badDirs`, `card_lineCorrect_fail_le`, `card_tuples_many_bad`, `majCorrect`).
   - Proves that any field oracle `C : (Fin n → ZMod p) → ZMod p` disagreeing with `lde f` on
     at most a `1 / (3 (n + 1))` fraction of `(ZMod p)^n` has single-line error `≤ 1/3` on EVERY
     point `x ∈ (ZMod p)^n` (`lineCorrect_fail_le_one_third`).
   - Proves an exact two-stage majority amplification (11-way inner majority reducing error from
     `≤ 1/3` to `≤ 1/8`, followed by `2 * t`-way outer majority) achieving error `≤ 2 ^ (-t)` on
     EVERY point `x ∈ (ZMod p)^n` (`lde_selfCorrect_3d_amplified`), and fixes a single direction
     tuple working on every Boolean cube point (`lde_cube_exact_of_close_3d`).

3. **Probabilistic Equivalence Tester (`selfTest`, `selfTest_complete`, `selfTest_rejects_far`,
   `selfTest_dsr_sound`, `selectPassingCand_sound`):**
   - Given an exact level-`k` circuit `C_k` (yielding exact reference `F.reduce k (eval C_k)` for
     `F.fn (k + 1)`), testing `cand (xs i) = ref (xs i)` on `t * invEps` random points accepts
     an exact candidate with probability `1` and rejects every `1 / invEps`-far candidate with
     probability `≥ 1 - 2 ^ (-t)`.
   - Proves union-bound filtering over any finite candidate list (`selectPassingCand_sound`).

4. **Bottom-Up Iterative `BPP` Circuit Learner (`IW01LevelLearner`, `bottomUpLearn`,
   `iw01_bottom_up_dsr_rsr_learner`):**
   - Formalizes single-level randomized learning steps (packaging uniform NW predictor learning
     + local list-decoding + self-correction + `selfTest` filtering) and proves by induction on
     the number of levels `d` (via an exact finite-counting union bound over level coin tuples)
     that if every level `k₀ + 1, ..., k₀ + d` admits a failing NW-PRG simulation, the bottom-up
     learner starting from exact `C_base` at level `k₀` learns an exact small circuit for
     `F.fn (k₀ + d)` with total error at most `d / invDelta` (hence `≤ 1/3` when `invDelta ≥ 3 * d`,
     or `≤ 2 ^ (-sec)` when `invDelta ≥ d * 2 ^ sec`).

**Scope.** All downward self-reduction, LDE self-correction, amplification, equivalence-testing,
and bottom-up multi-level union bounds are proved unconditionally over finite spaces.
Subroutine local list-decoding from `1/2 + γ` predictors to `1 - 1/(3(n+1))`-close field oracles
is interfaced cleanly via `LocalListDecoderSpec` alongside a concrete high-agreement instance.
-/

namespace PNP.IW01DownwardSelfRedLearningCore

open PNP.HardnessVsRandomnessNW
open PNP.IW01UniformAvgCaseDerandCore
open PNP.BFNWLowDegreeExtensionCore
open PNP.SelfReduciblePSPACE
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open Finset

/-! ## Section 1: Downward Self-Reducibility (`DSRFamily`) and `QBF` Bridges -/

section DownwardSelfReducibility

/-- A downward self-reducible (`DSR`) Boolean function family: evaluating level `k + 1` on `x`
reduces deterministically via `reduce k` to `queryCount k` oracle queries to level `k`. -/
structure DSRFamily where
  len : Nat → Nat
  fn : (k : Nat) → (Fin (len k) → Bool) → Bool
  queryCount : Nat → Nat
  reduce : (k : Nat) → ((Fin (len k) → Bool) → Bool) → (Fin (len (k + 1)) → Bool) → Bool
  queries : (k : Nat) → (Fin (len (k + 1)) → Bool) → Fin (queryCount k) → (Fin (len k) → Bool)
  reduce_local : ∀ (k : Nat) (O₁ O₂ : (Fin (len k) → Bool) → Bool) (x : Fin (len (k + 1)) → Bool),
    (∀ j : Fin (queryCount k), O₁ (queries k x j) = O₂ (queries k x j)) →
      reduce k O₁ x = reduce k O₂ x
  reduce_correct : ∀ (k : Nat) (x : Fin (len (k + 1)) → Bool),
    reduce k (fn k) x = fn (k + 1) x

/-- Evaluating a `DSRFamily` reduction with any exact oracle `O` for level `k` recovers
level `k + 1` everywhere. -/
theorem DSRFamily.reduce_eq_of_oracle_eq (F : DSRFamily) (k : Nat)
    {O : (Fin (F.len k) → Bool) → Bool} (hO : ∀ y, O y = F.fn k y)
    (x : Fin (F.len (k + 1)) → Bool) :
    F.reduce k O x = F.fn (k + 1) x := by
  rw [F.reduce_local k O (F.fn k) x (fun j => hO (F.queries k x j)), F.reduce_correct]

/-- Field-valued downward self-reducible family over `ZMod p` (used for arithmetized `QBF` /
low-degree extension families). -/
structure FieldDSRFamily (p : Nat) where
  dim : Nat → Nat
  fn : (k : Nat) → (Fin (dim k) → ZMod p) → ZMod p
  queryCount : Nat → Nat
  reduce : (k : Nat) → ((Fin (dim k) → ZMod p) → ZMod p) →
    (Fin (dim (k + 1)) → ZMod p) → ZMod p
  queries : (k : Nat) → (Fin (dim (k + 1)) → ZMod p) →
    Fin (queryCount k) → (Fin (dim k) → ZMod p)
  reduce_local : ∀ (k : Nat) (O₁ O₂ : (Fin (dim k) → ZMod p) → ZMod p)
    (x : Fin (dim (k + 1)) → ZMod p),
    (∀ j : Fin (queryCount k), O₁ (queries k x j) = O₂ (queries k x j)) →
      reduce k O₁ x = reduce k O₂ x
  reduce_correct : ∀ (k : Nat) (x : Fin (dim (k + 1)) → ZMod p),
    reduce k (fn k) x = fn (k + 1) x

/-- Evaluating a `FieldDSRFamily` reduction with any exact oracle `O` for level `k` recovers
level `k + 1` everywhere. -/
theorem FieldDSRFamily.reduce_eq_of_oracle_eq {p : Nat} (F : FieldDSRFamily p) (k : Nat)
    {O : (Fin (F.dim k) → ZMod p) → ZMod p} (hO : ∀ y, O y = F.fn k y)
    (x : Fin (F.dim (k + 1)) → ZMod p) :
    F.reduce k O x = F.fn (k + 1) x := by
  rw [F.reduce_local k O (F.fn k) x (fun j => hO (F.queries k x j)), F.reduce_correct]

/-- Even-indexed half of a `2 ^ (k + 1)`-bit truth table (`a ↦ x (2 * a)`). -/
def qbfEvenHalf {k : Nat} (x : Fin (2 ^ (k + 1)) → Bool) : Fin (2 ^ k) → Bool :=
  fun a => x ⟨2 * a.val, by rw [Nat.pow_succ, Nat.mul_comm]; omega⟩

/-- Odd-indexed half of a `2 ^ (k + 1)`-bit truth table (`a ↦ x (2 * a + 1)`). -/
def qbfOddHalf {k : Nat} (x : Fin (2 ^ (k + 1)) → Bool) : Fin (2 ^ k) → Bool :=
  fun a => x ⟨2 * a.val + 1, by rw [Nat.pow_succ, Nat.mul_comm]; omega⟩

/-- Quantifier prefix of length `k` reversed so that index `k` is outermost (`q k :: ...`). -/
def qbfPrefixList (q : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => q k :: qbfPrefixList q k

/-- Truth-table `QBF` evaluator on `Fin (2 ^ k) → Bool` bridged directly to
`PNP.SelfReduciblePSPACE.evalQBFGen`. -/
def qbfTruthTableFn (q : Nat → Bool) (k : Nat) (x : Fin (2 ^ k) → Bool) : Bool :=
  evalQBFGen (qbfPrefixList q k) (fun a => if ha : a < 2 ^ k then x ⟨a, ha⟩ else false)

/-- Exact downward self-reduction recurrence for `qbfTruthTableFn`. -/
theorem qbfTruthTableFn_succ (q : Nat → Bool) (k : Nat) (x : Fin (2 ^ (k + 1)) → Bool) :
    qbfTruthTableFn q (k + 1) x =
      let b₀ := qbfTruthTableFn q k (qbfEvenHalf x)
      let b₁ := qbfTruthTableFn q k (qbfOddHalf x)
      if q k then b₀ || b₁ else b₀ && b₁ := by
  have h0 : (fun a => if ha : 2 * a < 2 ^ (k + 1) then x ⟨2 * a, ha⟩ else false) =
      (fun a => if ha : a < 2 ^ k then qbfEvenHalf x ⟨a, ha⟩ else false) := by
    funext a
    by_cases ha : a < 2 ^ k
    · have h2 : 2 * a < 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      simp only [ha, h2, ↓reduceDIte, qbfEvenHalf]
    · have h2 : ¬ 2 * a < 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      simp only [ha, h2, ↓reduceDIte]
  have h1 : (fun a => if ha : 2 * a + 1 < 2 ^ (k + 1) then x ⟨2 * a + 1, ha⟩ else false) =
      (fun a => if ha : a < 2 ^ k then qbfOddHalf x ⟨a, ha⟩ else false) := by
    funext a
    by_cases ha : a < 2 ^ k
    · have h2 : 2 * a + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      simp only [ha, h2, ↓reduceDIte, qbfOddHalf]
    · have h2 : ¬ 2 * a + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      simp only [ha, h2, ↓reduceDIte]
  change evalQBFGen (q k :: qbfPrefixList q k)
      (fun a => if ha : a < 2 ^ (k + 1) then x ⟨a, ha⟩ else false) = _
  simp only [evalQBFGen, h0, h1, qbfTruthTableFn]

/-- **Concrete `QBF` Downward Self-Reducible Family (`qbfTruthTableDSR`):**
For any quantifier schedule `q : Nat → Bool`, `qbfTruthTableFn q` is a 2-query `DSRFamily`
grounded directly in `PNP.SelfReduciblePSPACE.evalQBFGen`. -/
def qbfTruthTableDSR (q : Nat → Bool) : DSRFamily where
  len := fun k => 2 ^ k
  fn := qbfTruthTableFn q
  queryCount := fun _ => 2
  reduce := fun k O x =>
    let b₀ := O (qbfEvenHalf x)
    let b₁ := O (qbfOddHalf x)
    if q k then b₀ || b₁ else b₀ && b₁
  queries := fun _ x j => if j.val = 0 then qbfEvenHalf x else qbfOddHalf x
  reduce_local := fun k O₁ O₂ x hq => by
    have h0 : O₁ (qbfEvenHalf x) = O₂ (qbfEvenHalf x) := by
      simpa using hq ⟨0, by omega⟩
    have h1 : O₁ (qbfOddHalf x) = O₂ (qbfOddHalf x) := by
      simpa using hq ⟨1, by omega⟩
    simp only [h0, h1]
  reduce_correct := fun k x => (qbfTruthTableFn_succ q k x).symm

/-- Bridge to `SelfReduciblePSPACE.qbfLocalTest`: a total `BoundedQBFCandidate` passes all
3-call local Bellman downward self-reduction tests iff it equals `some (evalQBF qs f)`
everywhere. -/
theorem qbf_bellman_dsr_bridge (run : BoundedQBFCandidate) :
    (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f)) :=
  passesQBFLocalTests_iff_correct run

/-- A linear-dimension (`len k = k`) 2-query downward self-reducible Boolean family whose `k`-th
level combines two `(k - 1)`-bit queries (`tail` and head-masked `tail`) via quantifier bit
`q k`. -/
def linearDimQBFStep (q : Nat → Bool) : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, x =>
      let b₀ := linearDimQBFStep q k (tailFinVec x)
      let b₁ := linearDimQBFStep q k (fun i => xor (tailFinVec x i) (x ⟨0, Nat.zero_lt_succ k⟩))
      if q k then b₀ || b₁ else b₀ && b₁

/-- **Concrete Linear-Dimension `DSRFamily` (`linearDimDSR`):**
Has exact input length `len k = k` and `queryCount k = 2`, making its multilinear extension
`lde (linearDimQBFStep q k)` a degree-`≤ k` polynomial over every prime `p > k + 1`. -/
def linearDimDSR (q : Nat → Bool) : DSRFamily where
  len := fun k => k
  fn := linearDimQBFStep q
  queryCount := fun _ => 2
  reduce := fun k O x =>
    let b₀ := O (tailFinVec x)
    let b₁ := O (fun i => xor (tailFinVec x i) (x ⟨0, Nat.zero_lt_succ k⟩))
    if q k then b₀ || b₁ else b₀ && b₁
  queries := fun k x j =>
    if j.val = 0 then tailFinVec x
    else fun i => xor (tailFinVec x i) (x ⟨0, Nat.zero_lt_succ k⟩)
  reduce_local := fun k O₁ O₂ x hq => by
    have h0 : O₁ (tailFinVec x) = O₂ (tailFinVec x) := by
      simpa using hq ⟨0, by omega⟩
    have h1 : O₁ (fun i => xor (tailFinVec x i) (x ⟨0, Nat.zero_lt_succ k⟩)) =
        O₂ (fun i => xor (tailFinVec x i) (x ⟨0, Nat.zero_lt_succ k⟩)) := by
      simpa using hq ⟨1, by omega⟩
    simp only [h0, h1]
  reduce_correct := fun _ _ => rfl

end DownwardSelfReducibility

/-! ## Section 2: Low-Degree Extension Random Self-Reducibility & `1/(3(n+1))` Self-Correction -/

section LDESelfCorrection

/-- `g : (Fin n → ZMod p) → ZMod p` is the low-degree (multilinear) extension of
`f : (Fin n → Bool) → Bool` iff it is multiaffine and agrees with `f` on the Boolean cube. -/
def IsLowDegLDE {p n : Nat} (f : (Fin n → Bool) → Bool)
    (g : (Fin n → ZMod p) → ZMod p) : Prop :=
  IsMultiaffine g ∧ ∀ b : Fin n → Bool, g (cubePoint p b) = boolToZMod p (f b)

/-- Characterization of `IsLowDegLDE`: a function satisfies `IsLowDegLDE f g` iff `g = lde f`. -/
theorem isLowDegLDE_iff_eq_lde {p n : Nat} [Fact p.Prime] (f : (Fin n → Bool) → Bool)
    (g : (Fin n → ZMod p) → ZMod p) :
    IsLowDegLDE f g ↔ g = lde (p := p) f := by
  constructor
  · rintro ⟨hma, hcube⟩
    exact eq_lde_of_isMultiaffine f hma hcube
  · rintro rfl
    exact ⟨lde_isMultiaffine f, lde_cubePoint f⟩

/-- **Single-Line `1 / (3 (n + 1))` Self-Correction (`lineCorrect_fail_le_one_third`):**
If `n + 1 < p` and oracle `C` disagrees with `lde f` on at most a `1 / (3 (n + 1))` fraction of
`(ZMod p)^n`, then for EVERY point `x ∈ (ZMod p)^n` the single-line Lagrange corrector
`lineCorrect C x y` errs on at most `1/3` of all directions `y ∈ (ZMod p)^n`. -/
theorem lineCorrect_fail_le_one_third {p n : Nat} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p)
    (hClose : 3 * ((n + 1) * (disagree f C).card) ≤ p ^ n) (x : Fin n → ZMod p) :
    3 * (Finset.univ.filter (fun y => lineCorrect C x y ≠ lde f x)).card ≤ p ^ n := by
  have h1 := card_lineCorrect_fail_le hp f C x
  exact Nat.le_trans (Nat.mul_le_mul_left 3 h1) hClose

/-- Exact plurality/majority selector on `k` field values `vs : Fin k → ZMod p`: returns the
unique value attaining count strictly greater than `k / 2` (or `0` if none exists). -/
noncomputable def fieldMajority {p k : Nat} (vs : Fin k → ZMod p) : ZMod p := by
  classical
  exact
    match (Finset.univ.image vs).toList.find?
      (fun v => decide (k < 2 * (Finset.univ.filter (fun i : Fin k => vs i = v)).card)) with
    | some v => v
    | none => 0

/-- If strictly more than half of the entries of `vs` equal `target`, then `fieldMajority vs`
returns `target`. -/
theorem fieldMajority_eq_of_strict_maj {p k : Nat} (vs : Fin k → ZMod p) (target : ZMod p)
    (hMaj : k < 2 * (Finset.univ.filter (fun i : Fin k => vs i = target)).card) :
    fieldMajority vs = target := by
  classical
  unfold fieldMajority
  have hne : (Finset.univ.filter (fun i : Fin k => vs i = target)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty] at hMaj
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have htarget_mem : target ∈ (Finset.univ.image vs).toList := by
    rw [Finset.mem_toList, Finset.mem_image]
    exact ⟨i₀, Finset.mem_univ i₀, (Finset.mem_filter.mp hi₀).2⟩
  have huniq : ∀ v : ZMod p,
      k < 2 * (Finset.univ.filter (fun i : Fin k => vs i = v)).card → v = target := by
    intro v hv
    by_contra hne_vt
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin k => vs i = v))
        (Finset.univ.filter (fun i : Fin k => vs i = target)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact hne_vt (h1.symm.trans h2)
    have hcard_union :
        (Finset.univ.filter (fun i : Fin k => vs i = v)).card +
        (Finset.univ.filter (fun i : Fin k => vs i = target)).card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc ((Finset.univ.filter (fun i : Fin k => vs i = v)) ∪
            (Finset.univ.filter (fun i : Fin k => vs i = target))).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    omega
  cases hfind : (Finset.univ.image vs).toList.find?
      (fun v => decide (k < 2 * (Finset.univ.filter (fun i : Fin k => vs i = v)).card)) with
  | none =>
      have hnone := List.find?_eq_none.mp hfind target htarget_mem
      have htrue : decide (k < 2 * (Finset.univ.filter (fun i : Fin k => vs i = target)).card) =
          true := decide_eq_true hMaj
      rw [htrue] at hnone
      exact absurd rfl hnone
  | some v =>
      have hv_ok := List.find?_some hfind
      exact huniq v (of_decide_eq_true hv_ok)

/-- Exact count of `k`-tuples over `Y` having EXACTLY `j` coordinates in `B`. -/
theorem card_tuples_exact_bad {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : Finset Y) (k j : Nat) :
    (Finset.univ.filter
        (fun ys : Fin k → Y => (Finset.univ.filter (fun i => ys i ∈ B)).card = j)).card =
      k.choose j * B.card ^ j * (Fintype.card Y - B.card) ^ (k - j) := by
  classical
  let T : Finset (Fin k) → Finset (Fin k → Y) :=
    fun S => Fintype.piFinset (fun i => if i ∈ S then B else Finset.univ \ B)
  have heq : Finset.univ.filter
        (fun ys : Fin k → Y => (Finset.univ.filter (fun i => ys i ∈ B)).card = j) =
      (Finset.univ.powersetCard j).biUnion T := by
    ext ys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, T, Fintype.mem_piFinset]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun i => ys i ∈ B), ⟨Finset.subset_univ _, hcard⟩, ?_⟩
      intro i
      by_cases hi : ys i ∈ B
      · simp [hi]
      · simp [hi]
    · rintro ⟨S, ⟨_, hS⟩, hys⟩
      have hset : Finset.univ.filter (fun i => ys i ∈ B) = S := by
        ext i
        have hi := hys i
        by_cases hmem : i ∈ S
        · simp only [hmem, ↓reduceIte] at hi
          simp [hmem, hi]
        · simp only [hmem, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
          simp [hmem, hi]
      rw [hset, hS]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin k)).powersetCard j : Set (Finset (Fin k))) T := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ys h1 h2
    simp only [T, Fintype.mem_piFinset] at h1 h2
    apply hne
    ext i
    constructor
    · intro hi1
      have hm1 : ys i ∈ B := by simpa [hi1] using h1 i
      by_contra hi2
      have hm2 : ys i ∉ B := by
        have := h2 i
        simp only [hi2, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        exact this
      exact hm2 hm1
    · intro hi2
      have hm2 : ys i ∈ B := by simpa [hi2] using h2 i
      by_contra hi1
      have hm1 : ys i ∉ B := by
        have := h1 i
        simp only [hi1, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        exact this
      exact hm1 hm2
  have hT : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      (T S).card = B.card ^ j * (Fintype.card Y - B.card) ^ (k - j) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    simp only [T, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl (fun i _ =>
      (apply_ite Finset.card (i ∈ S) B (Finset.univ \ B))),
      Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin k => i ∈ S)).card = j := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hS.2]
    have h2 : (Finset.univ.filter (fun i : Fin k => ¬ i ∈ S)).card = k - j := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun i => i ∈ S)
      rw [h1, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have hcomp : (Finset.univ \ B).card = Fintype.card Y - B.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [h1, h2, hcomp]
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]

private theorem nine_mul_b_mul_sub_le (b N : Nat) (h3 : 3 * b ≤ N) :
    9 * b * (N - b) ≤ 2 * N ^ 2 := by
  have hbN : b ≤ N := by omega
  have hsub : 9 * b * (N - b) + 9 * b ^ 2 = 9 * b * N := by
    have : 9 * b * (N - b) = 9 * b * N - 9 * b * b := Nat.mul_sub_left_distrib (9 * b) N b
    have hle : 9 * b * b ≤ 9 * b * N := Nat.mul_le_mul_left (9 * b) hbN
    have hsq : 9 * b ^ 2 = 9 * b * b := by ring
    omega
  have hprod : (N - 3 * b) * (2 * N - 3 * b) + 9 * b * N = 2 * N ^ 2 + 9 * b ^ 2 := by
    zify [hbN, h3, show 3 * b ≤ 2 * N by omega]
    ring
  omega

private theorem term_11_bound (b N j : Nat) (h3 : 3 * b ≤ N) (hj6 : 6 ≤ j) (hj11 : j ≤ 11) :
    3 ^ 11 * (b ^ j * (N - b) ^ (11 - j)) ≤ 2 ^ (11 - j) * N ^ 11 := by
  have hpair := nine_mul_b_mul_sub_le b N h3
  have hexp_j : j = (2 * j - 11) + (11 - j) := by omega
  have hexp_11 : 11 = (2 * j - 11) + 2 * (11 - j) := by omega
  have h3pow : 3 ^ 11 = 3 ^ (2 * j - 11) * 9 ^ (11 - j) := by
    have : 9 ^ (11 - j) = 3 ^ (2 * (11 - j)) := by
      rw [pow_mul]; norm_num
    rw [this, ← pow_add, ← hexp_11]
  have hbj : b ^ j = b ^ (2 * j - 11) * b ^ (11 - j) := by
    rw [← pow_add, ← hexp_j]
  have hsplit : 3 ^ 11 * (b ^ j * (N - b) ^ (11 - j)) =
      (3 * b) ^ (2 * j - 11) * (9 * b * (N - b)) ^ (11 - j) := by
    rw [h3pow, hbj, mul_pow, mul_pow, mul_pow]
    ring
  have h1 : (3 * b) ^ (2 * j - 11) ≤ N ^ (2 * j - 11) := Nat.pow_le_pow_left h3 _
  have h2 : (9 * b * (N - b)) ^ (11 - j) ≤ (2 * N ^ 2) ^ (11 - j) := Nat.pow_le_pow_left hpair _
  have hrhs : N ^ (2 * j - 11) * (2 * N ^ 2) ^ (11 - j) = 2 ^ (11 - j) * N ^ 11 := by
    rw [mul_pow, ← pow_mul]
    have hN : N ^ (2 * j - 11) * N ^ (2 * (11 - j)) = N ^ 11 := by
      rw [← pow_add, ← hexp_11]
    calc N ^ (2 * j - 11) * (2 ^ (11 - j) * N ^ (2 * (11 - j)))
        = 2 ^ (11 - j) * (N ^ (2 * j - 11) * N ^ (2 * (11 - j))) := by ring
      _ = 2 ^ (11 - j) * N ^ 11 := by rw [hN]
  rw [hsplit, ← hrhs]
  exact Nat.mul_le_mul h1 h2

/-- **Stage-1 Majority Amplification (11-Way, `card_maj11_bad_le`):**
Whenever `3 * |B| ≤ |Y|`, strictly less than `1/8` of all 11-tuples `ys : Fin 11 → Y` have
`≥ 6` coordinates in `B` (specifically `8 * |Bad11| ≤ |Y| ^ 11`). -/
theorem card_maj11_bad_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : Finset Y) (h3 : 3 * B.card ≤ Fintype.card Y) :
    8 * (Finset.univ.filter
        (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card ≤
      Fintype.card Y ^ 11 := by
  classical
  let N := Fintype.card Y
  let b := B.card
  let slice : Nat → Finset (Fin 11 → Y) := fun j =>
    Finset.univ.filter (fun ys : Fin 11 → Y => (Finset.univ.filter (fun i => ys i ∈ B)).card = j)
  have hsub : Finset.univ.filter
        (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card) ⊆
      (Finset.Icc 6 11).biUnion slice := by
    intro ys hys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys
    have hle11 : (Finset.univ.filter (fun i : Fin 11 => ys i ∈ B)).card ≤ 11 := by
      calc (Finset.univ.filter (fun i : Fin 11 => ys i ∈ B)).card
          ≤ (Finset.univ : Finset (Fin 11)).card := Finset.card_le_univ _
        _ = 11 := by simp
    exact Finset.mem_biUnion.mpr ⟨(Finset.univ.filter (fun i => ys i ∈ B)).card,
      Finset.mem_Icc.mpr ⟨hys, hle11⟩, by simp [slice]⟩
  have hcard_le : (Finset.univ.filter
        (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card ≤
      ∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * (b ^ j * (N - b) ^ (11 - j)) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun j _ => ?_
    have h := card_tuples_exact_bad B 11 j
    simp only [slice, b, N, Nat.mul_assoc] at h ⊢
    exact Nat.le_of_eq h
  have hmul : 3 ^ 11 * (Finset.univ.filter
        (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card ≤
      (∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * 2 ^ (11 - j)) * N ^ 11 := by
    calc 3 ^ 11 * (Finset.univ.filter
            (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card
        ≤ 3 ^ 11 * ∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * (b ^ j * (N - b) ^ (11 - j)) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * (3 ^ 11 * (b ^ j * (N - b) ^ (11 - j))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * (2 ^ (11 - j) * N ^ 11) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          exact Nat.mul_le_mul_left _ (term_11_bound b N j h3 hj.1 hj.2)
      _ = (∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * 2 ^ (11 - j)) * N ^ 11 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hnum : 8 * (∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * 2 ^ (11 - j)) ≤ 3 ^ 11 := by decide
  have hcomb : 3 ^ 11 * (8 * (Finset.univ.filter
        (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card) ≤
      3 ^ 11 * N ^ 11 := by
    calc 3 ^ 11 * (8 * (Finset.univ.filter
            (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card)
        = 8 * (3 ^ 11 * (Finset.univ.filter
            (fun ys : Fin 11 → Y => 6 ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card) := by
          ring
      _ ≤ 8 * ((∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * 2 ^ (11 - j)) * N ^ 11) :=
          Nat.mul_le_mul_left 8 hmul
      _ = (8 * ∑ j ∈ Finset.Icc 6 11, Nat.choose 11 j * 2 ^ (11 - j)) * N ^ 11 := by ring
      _ ≤ 3 ^ 11 * N ^ 11 := Nat.mul_le_mul_right _ hnum
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

/-- Stage-1 11-line majority field self-corrector reducing error from `≤ 1/3` to `≤ 1/8`. -/
noncomputable def maj11Field {p n : Nat} [Fact p.Prime] (C : (Fin n → ZMod p) → ZMod p)
    (ys : Fin 11 → Fin n → ZMod p) (x : Fin n → ZMod p) : ZMod p :=
  fieldMajority (fun i : Fin 11 => lineCorrect C x (ys i))

/-- Stage-2 amplified field self-corrector taking `2 * t` independent 11-tuples of directions
(`22 * t` lines total, `22 * t * (n + 1)` queries to `C`). -/
noncomputable def ampFieldCorrect {p n t : Nat} [Fact p.Prime] (C : (Fin n → ZMod p) → ZMod p)
    (yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p) (x : Fin n → ZMod p) : ZMod p :=
  fieldMajority (fun j : Fin (2 * t) => maj11Field C (yss j) x)

/-- Query locality of `ampFieldCorrect`: depends on `C` solely at the `2 * t * 11 * (n + 1)`
line-interpolation points `x + node p n s • yss j i`. -/
theorem ampFieldCorrect_congr {p n t : Nat} [Fact p.Prime]
    {C C' : (Fin n → ZMod p) → ZMod p}
    (yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p) (x : Fin n → ZMod p)
    (h : ∀ (j : Fin (2 * t)) (i : Fin 11) (s : Fin (n + 1)),
      C (x + node p n s • yss j i) = C' (x + node p n s • yss j i)) :
    ampFieldCorrect C yss x = ampFieldCorrect C' yss x := by
  have hlc : ∀ (j : Fin (2 * t)) (i : Fin 11),
      lineCorrect C x (yss j i) = lineCorrect C' x (yss j i) := fun j i =>
    Finset.sum_congr rfl fun s _ => by rw [h j i s]
  simp only [ampFieldCorrect, maj11Field, hlc]

/-- **Amplified `1 / (3 (n + 1))` LDE Self-Correction (`lde_selfCorrect_3d_amplified`):**
Let `p` be prime with `n + 1 < p`, and suppose oracle `C : (Fin n → ZMod p) → ZMod p` disagrees
with `lde f` on at most a `1 / (3 (n + 1))` fraction of `(ZMod p)^n`. Then for EVERY point
`x ∈ (ZMod p)^n` and EVERY `t : Nat`, `ampFieldCorrect C yss x = lde f x` with failure
probability at most `2 ^ (-t)` over uniformly random direction batches
`yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p`. -/
theorem lde_selfCorrect_3d_amplified {p n : Nat} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p)
    (hClose : 3 * ((n + 1) * (disagree f C).card) ≤ p ^ n)
    (x : Fin n → ZMod p) (t : Nat) :
    2 ^ t * (Finset.univ.filter
        (fun yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p =>
          ampFieldCorrect C yss x ≠ lde f x)).card ≤
      Fintype.card (Fin (2 * t) → Fin 11 → Fin n → ZMod p) := by
  classical
  let B₁ : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun y => lineCorrect C x y ≠ lde f x)
  have hB₁ : 3 * B₁.card ≤ Fintype.card (Fin n → ZMod p) := by
    rw [card_points]
    exact lineCorrect_fail_le_one_third hp f C hClose x
  let B₁₁ : Finset (Fin 11 → Fin n → ZMod p) :=
    Finset.univ.filter (fun ys => maj11Field C ys x ≠ lde f x)
  have hB₁₁_sub : B₁₁ ⊆ Finset.univ.filter
      (fun ys : Fin 11 → Fin n → ZMod p =>
        6 ≤ (Finset.univ.filter (fun i => ys i ∈ B₁)).card) := by
    intro ys hys
    simp only [B₁₁, Finset.mem_filter, Finset.mem_univ, true_and] at hys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 11))) (fun i => ys i ∈ B₁)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hgood_eq : (Finset.univ.filter (fun i : Fin 11 => ys i ∉ B₁)) =
        (Finset.univ.filter (fun i : Fin 11 => lineCorrect C x (ys i) = lde f x)) := by
      ext i; simp [B₁]
    rw [hgood_eq] at hsplit
    exact hys (fieldMajority_eq_of_strict_maj (fun i => lineCorrect C x (ys i)) (lde f x) (by omega))
  have hB₁₁ : 8 * B₁₁.card ≤ Fintype.card (Fin 11 → Fin n → ZMod p) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (Finset.card_le_card hB₁₁_sub))
      (card_maj11_bad_le B₁ hB₁)
  have hFail_sub : Finset.univ.filter
        (fun yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p =>
          ampFieldCorrect C yss x ≠ lde f x) ⊆
      Finset.univ.filter
        (fun yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p =>
          t ≤ (Finset.univ.filter (fun j => yss j ∈ B₁₁)).card) := by
    intro yss hyss
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyss ⊢
    by_contra hlt
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * t)))) (fun j => yss j ∈ B₁₁)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hgood_eq : (Finset.univ.filter (fun j : Fin (2 * t) => yss j ∉ B₁₁)) =
        (Finset.univ.filter (fun j : Fin (2 * t) => maj11Field C (yss j) x = lde f x)) := by
      ext j; simp [B₁₁]
    rw [hgood_eq] at hsplit
    exact hyss (fieldMajority_eq_of_strict_maj (fun j => maj11Field C (yss j) x) (lde f x)
      (by omega))
  set M := Fintype.card (Fin 11 → Fin n → ZMod p) with hMdef
  have hcard_many := card_tuples_many_bad B₁₁ (2 * t) t
  rw [show 2 * t - t = t by omega, ← hMdef] at hcard_many
  have hchoose : (2 * t).choose t ≤ 4 ^ t := by
    have := Nat.choose_le_two_pow (2 * t) t
    rwa [pow_mul, show (2 : Nat) ^ 2 = 4 by norm_num] at this
  have hstep1 : (Finset.univ.filter
        (fun yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p =>
          ampFieldCorrect C yss x ≠ lde f x)).card ≤ 4 ^ t * B₁₁.card ^ t * M ^ t := by
    refine (Finset.card_le_card hFail_sub).trans (hcard_many.trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
  have h8pow : (8 * B₁₁.card) ^ t ≤ M ^ t := Nat.pow_le_pow_left hB₁₁ t
  rw [mul_pow, show (8 : Nat) ^ t = 2 ^ t * 4 ^ t by rw [← mul_pow]; norm_num] at h8pow
  have hM2t : M ^ (2 * t) = M ^ t * M ^ t := by rw [two_mul, pow_add]
  rw [Fintype.card_fun, Fintype.card_fin, ← hMdef, hM2t]
  calc 2 ^ t * (Finset.univ.filter
          (fun yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p =>
            ampFieldCorrect C yss x ≠ lde f x)).card
      ≤ 2 ^ t * (4 ^ t * B₁₁.card ^ t * M ^ t) := Nat.mul_le_mul_left _ hstep1
    _ = (2 ^ t * 4 ^ t * B₁₁.card ^ t) * M ^ t := by ring
    _ ≤ M ^ t * M ^ t := Nat.mul_le_mul_right _ h8pow

/-- **Exact Full-Domain Existence from `1 / (3 (n + 1))`-Close Oracle (`lde_exact_everywhere_of_close_3d`):**
If `3 * (n + 1) * |disagree f C| ≤ p ^ n` and `p ^ n < 2 ^ t`, then there exists a fixed
direction batch `yss` making `ampFieldCorrect C yss x = lde f x` for EVERY `x ∈ (ZMod p)^n`. -/
theorem lde_exact_everywhere_of_close_3d {p n t : Nat} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p)
    (hClose : 3 * ((n + 1) * (disagree f C).card) ≤ p ^ n)
    (ht : p ^ n < 2 ^ t) :
    ∃ yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p,
      ∀ x : Fin n → ZMod p, ampFieldCorrect C yss x = lde f x := by
  classical
  let Bad : (Fin n → ZMod p) → Finset (Fin (2 * t) → Fin 11 → Fin n → ZMod p) := fun x =>
    Finset.univ.filter (fun yss => ampFieldCorrect C yss x ≠ lde f x)
  let N := Fintype.card (Fin (2 * t) → Fin 11 → Fin n → ZMod p)
  have hNpos : 0 < N := by
    dsimp only [N]
    rw [Fintype.card_fun, Fintype.card_fun, card_points]
    exact pow_pos (pow_pos (pow_pos (Fact.out : p.Prime).pos _) _) _
  have hUnion : 2 ^ t * (Finset.univ.biUnion Bad).card ≤ p ^ n * N := by
    calc 2 ^ t * (Finset.univ.biUnion Bad).card
        ≤ 2 ^ t * ∑ x : Fin n → ZMod p, (Bad x).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ x : Fin n → ZMod p, 2 ^ t * (Bad x).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _x : Fin n → ZMod p, N :=
          Finset.sum_le_sum fun x _ => lde_selfCorrect_3d_amplified hp f C hClose x t
      _ = p ^ n * N := by rw [Finset.sum_const, Finset.card_univ, card_points, smul_eq_mul]
  have hStrict : (Finset.univ.biUnion Bad).card < N := by
    have h1 : 2 ^ t * (Finset.univ.biUnion Bad).card < 2 ^ t * N :=
      Nat.lt_of_le_of_lt hUnion (Nat.mul_lt_mul_of_pos_right ht hNpos)
    exact Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨yss, hyss⟩ : ∃ yss, yss ∉ Finset.univ.biUnion Bad := by
    by_contra hall
    have hall' : ∀ yss, yss ∈ Finset.univ.biUnion Bad := fun yss =>
      not_not.mp (not_exists.mp hall yss)
    have hle := Finset.card_le_card (fun yss (_ : yss ∈ Finset.univ) => hall' yss)
    rw [Finset.card_univ] at hle
    omega
  refine ⟨yss, fun x => ?_⟩
  by_contra hne
  exact hyss (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, by simp [Bad, hne]⟩)

end LDESelfCorrection

/-! ## Section 3: Probabilistic Equivalence Tester (`selfTest`) and Candidate Filtering -/

section SelfTester

/-- Probabilistic equivalence test checking `cand (xs i) = ref (xs i)` on `s` sample points. -/
def selfTest {X V : Type*} [DecidableEq V] (ref cand : X → V) {s : Nat}
    (xs : Fin s → X) : Bool :=
  decide (∀ i : Fin s, cand (xs i) = ref (xs i))

/-- **Completeness of `selfTest` (`selfTest_complete`):**
If `cand` agrees with `ref` everywhere, then `selfTest ref cand xs = true` for every sample
tuple `xs` (acceptance probability `1`). -/
theorem selfTest_complete {X V : Type*} [DecidableEq V] {ref cand : X → V}
    (hEq : ∀ x, cand x = ref x) {s : Nat} (xs : Fin s → X) :
    selfTest ref cand xs = true :=
  decide_eq_true (fun i => hEq (xs i))

/-- Exact cardinality of sample tuples accepted by `selfTest`: equals `(#agree)^s`. -/
theorem selfTest_accept_card {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]
    (ref cand : X → V) (s : Nat) :
    (Finset.univ.filter (fun xs : Fin s → X => selfTest ref cand xs = true)).card =
      (Finset.univ.filter (fun x : X => cand x = ref x)).card ^ s := by
  let A : Finset X := Finset.univ.filter (fun x : X => cand x = ref x)
  have heq : Finset.univ.filter (fun xs : Fin s → X => selfTest ref cand xs = true) =
      Finset.univ.filter (fun xs : Fin s → X => ∀ i : Fin s, xs i ∈ A) := by
    ext xs
    simp [selfTest, A]
  rw [heq, card_all_bad_tuples]

/-- **Soundness of `selfTest` (`selfTest_rejects_far`):**
If `cand` disagrees with `ref` on at least a `1 / invEps` fraction of `X` (`invEps ≥ 1`), then
testing `s = t * invEps` random points accepts `cand` with probability at most `2 ^ (-t)`. -/
theorem selfTest_rejects_far {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]
    (ref cand : X → V) (invEps t : Nat) (hInv : 1 ≤ invEps)
    (hFar : Fintype.card X ≤ invEps * (Finset.univ.filter (fun x : X => cand x ≠ ref x)).card) :
    2 ^ t * (Finset.univ.filter
        (fun xs : Fin (t * invEps) → X => selfTest ref cand xs = true)).card ≤
      Fintype.card (Fin (t * invEps) → X) := by
  let A : Finset X := Finset.univ.filter (fun x : X => cand x = ref x)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset X)) (fun x : X => cand x = ref x)
  rw [Finset.card_univ] at hsplit
  have hdiff : Fintype.card X - A.card =
      (Finset.univ.filter (fun x : X => cand x ≠ ref x)).card := by
    have : (Finset.univ.filter (fun x : X => ¬ cand x = ref x)) =
        (Finset.univ.filter (fun x : X => cand x ≠ ref x)) := rfl
    rw [this] at hsplit
    dsimp only [A]
    omega
  have hSucc : Fintype.card X ≤ invEps * (Fintype.card X - A.card) := by
    rw [hdiff]; exact hFar
  have heq : Finset.univ.filter (fun xs : Fin (t * invEps) → X => selfTest ref cand xs = true) =
      Finset.univ.filter (fun xs : Fin (t * invEps) → X => ∀ i, xs i ∈ A) := by
    ext xs; simp [selfTest, A]
  rw [heq]
  exact prob_fail_trials_exp_decay A invEps t hInv hSucc

/-- **Downward Self-Reduction `SelfTest` Soundness (`selfTest_dsr_sound`):**
Given an exact circuit `C_prev` for level `k` of a `DSRFamily` `F`, testing any candidate
`cand` against `F.reduce k C_prev` accepts exact `cand = F.fn (k + 1)` with probability `1`
and rejects any `1 / invEps`-far candidate with error at most `2 ^ (-t)` using `t * invEps`
random test points. -/
theorem selfTest_dsr_sound (F : DSRFamily) (k : Nat)
    {O_prev : (Fin (F.len k) → Bool) → Bool} (hExact : ∀ y, O_prev y = F.fn k y)
    (invEps t : Nat) (hInv : 1 ≤ invEps) :
    (∀ cand : (Fin (F.len (k + 1)) → Bool) → Bool,
      (∀ x, cand x = F.fn (k + 1) x) →
        ∀ xs : Fin (t * invEps) → Fin (F.len (k + 1)) → Bool,
          selfTest (F.reduce k O_prev) cand xs = true) ∧
    (∀ cand : (Fin (F.len (k + 1)) → Bool) → Bool,
      2 ^ F.len (k + 1) ≤ invEps *
          (Finset.univ.filter (fun x => cand x ≠ F.fn (k + 1) x)).card →
        2 ^ t * (Finset.univ.filter
            (fun xs : Fin (t * invEps) → Fin (F.len (k + 1)) → Bool =>
              selfTest (F.reduce k O_prev) cand xs = true)).card ≤
          Fintype.card (Fin (t * invEps) → Fin (F.len (k + 1)) → Bool)) := by
  have href : F.reduce k O_prev = F.fn (k + 1) :=
    funext fun x => F.reduce_eq_of_oracle_eq k hExact x
  rw [href]
  refine ⟨fun cand hEq xs => selfTest_complete hEq xs, fun cand hFar => ?_⟩
  refine selfTest_rejects_far (F.fn (k + 1)) cand invEps t hInv ?_
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hFar

/-- Select the first candidate in `cands` passing `selfTest ref · xs`. -/
def selectPassingCand {X V : Type*} [DecidableEq V] (ref : X → V)
    (cands : List (X → V)) {s : Nat} (xs : Fin s → X) : Option (X → V) :=
  cands.find? (fun cand => selfTest ref cand xs)

/-- **Candidate-List Filtering Soundness (`selectPassingCand_sound`):**
Suppose `cands` contains an exact oracle `ref`. Then:
1. `selectPassingCand ref cands xs` always returns `some c` for every sample tuple `xs`.
2. The fraction of sample tuples `xs : Fin (t * invEps) → X` for which the returned candidate
   `c` is `≥ 1 / invEps`-far from `ref` is at most `cands.length * 2 ^ (-t)`. -/
theorem selectPassingCand_sound {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]
    (ref : X → V) (cands : List (X → V)) (invEps t : Nat) (hInv : 1 ≤ invEps)
    (hHasExact : ∃ c ∈ cands, ∀ x, c x = ref x) :
    (∀ xs : Fin (t * invEps) → X, (selectPassingCand ref cands xs).isSome = true) ∧
    2 ^ t * (Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
        (match selectPassingCand ref cands xs with
        | none => true
        | some c =>
            decide (Fintype.card X ≤
              invEps * (Finset.univ.filter (fun x : X => c x ≠ ref x)).card)) = true)).card ≤
      cands.length * Fintype.card (Fin (t * invEps) → X) := by
  classical
  have hSome : ∀ xs : Fin (t * invEps) → X, (selectPassingCand ref cands xs).isSome = true := by
    intro xs
    obtain ⟨c, hc_mem, hc_eq⟩ := hHasExact
    cases hfind : selectPassingCand ref cands xs with
    | some _ => rfl
    | none =>
        have hnone := List.find?_eq_none.mp hfind c hc_mem
        rw [selfTest_complete hc_eq xs] at hnone
        exact absurd rfl hnone
  refine ⟨hSome, ?_⟩
  let BadCand : (X → V) → Finset (Fin (t * invEps) → X) := fun c =>
    if Fintype.card X ≤ invEps * (Finset.univ.filter (fun x : X => c x ≠ ref x)).card then
      Finset.univ.filter (fun xs => selfTest ref c xs = true)
    else ∅
  have hListBound : ∀ (cs : List (X → V)),
      2 ^ t * (Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
          ∃ c ∈ cs, Fintype.card X ≤
              invEps * (Finset.univ.filter (fun x : X => c x ≠ ref x)).card ∧
            selfTest ref c xs = true)).card ≤
        cs.length * Fintype.card (Fin (t * invEps) → X) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
        let S_head := BadCand c
        let S_tail := Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
          ∃ c' ∈ cs, Fintype.card X ≤
              invEps * (Finset.univ.filter (fun x : X => c' x ≠ ref x)).card ∧
            selfTest ref c' xs = true)
        have hsub : Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
            ∃ c' ∈ c :: cs, Fintype.card X ≤
                invEps * (Finset.univ.filter (fun x : X => c' x ≠ ref x)).card ∧
              selfTest ref c' xs = true) ⊆ S_head ∪ S_tail := by
          intro xs hxs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs
          obtain ⟨c', hc', hfar, hpass⟩ := hxs
          rw [Finset.mem_union]
          rcases List.mem_cons.mp hc' with rfl | htail
          · left
            simp only [S_head, BadCand, hfar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, hpass]
          · right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ xs, ⟨c', htail, hfar, hpass⟩⟩
        have hhead : 2 ^ t * S_head.card ≤ Fintype.card (Fin (t * invEps) → X) := by
          dsimp only [S_head, BadCand]
          split_ifs with hfar
          · exact selfTest_rejects_far ref c invEps t hInv hfar
          · simp
        calc 2 ^ t * (Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
                ∃ c' ∈ c :: cs, Fintype.card X ≤
                    invEps * (Finset.univ.filter (fun x : X => c' x ≠ ref x)).card ∧
                  selfTest ref c' xs = true)).card
            ≤ 2 ^ t * (S_head ∪ S_tail).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
          _ ≤ 2 ^ t * (S_head.card + S_tail.card) :=
              Nat.mul_le_mul_left _ (Finset.card_union_le S_head S_tail)
          _ = 2 ^ t * S_head.card + 2 ^ t * S_tail.card := Nat.mul_add _ _ _
          _ ≤ Fintype.card (Fin (t * invEps) → X) +
              cs.length * Fintype.card (Fin (t * invEps) → X) := Nat.add_le_add hhead ih
          _ = (c :: cs).length * Fintype.card (Fin (t * invEps) → X) := by
              rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
  have hsub_all : Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
        (match selectPassingCand ref cands xs with
        | none => true
        | some c =>
            decide (Fintype.card X ≤
              invEps * (Finset.univ.filter (fun x : X => c x ≠ ref x)).card)) = true) ⊆
      Finset.univ.filter (fun xs : Fin (t * invEps) → X =>
        ∃ c ∈ cands, Fintype.card X ≤
            invEps * (Finset.univ.filter (fun x : X => c x ≠ ref x)).card ∧
          selfTest ref c xs = true) := by
    intro xs hxs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
    cases hfind : selectPassingCand ref cands xs with
    | none =>
        have hs := hSome xs
        rw [hfind] at hs
        cases hs
    | some c =>
        rw [hfind] at hxs
        have hfind' : cands.find? (fun cand => selfTest ref cand xs) = some c := hfind
        exact ⟨c, List.mem_of_find?_eq_some hfind', of_decide_eq_true hxs,
          List.find?_some (p := fun cand => selfTest ref cand xs) hfind'⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub_all)) (hListBound cands)

end SelfTester

/-! ## Section 4: Local List-Decoding Interface and Bottom-Up Iterative `BPP` Learner -/

section BottomUpLearner

open scoped Classical

/-- Explicit interface for the local list-decoding + field-to-Boolean circuit extraction step
(Sudan / Goldreich–Levin / STV) converting a `1/2 + 1/invBias` Boolean predictor circuit into
a small candidate list of circuits containing an exact circuit for `f` (after LDE self-correction
and `SelfTest` filtering). -/
structure LocalListDecoderSpec (ℓ invBias outSize : Nat) (f : (Fin ℓ → Bool) → Bool) where
  Coin : Type
  [fintypeCoin : Fintype Coin]
  [decEqCoin : DecidableEq Coin]
  listBound : Nat
  decode : B2Circuit → ((Fin ℓ → Bool) → Bool) → Coin → List B2Circuit
  decode_len : ∀ P O r, (decode P O r).length ≤ listBound
  decode_wf : ∀ P O r C', C' ∈ decode P O r →
    C'.WellFormed ∧ C'.varCount = ℓ ∧ C'.size ≤ outSize
  failInvDen : Nat
  decode_success : ∀ (P : B2Circuit) (O : (Fin ℓ → Bool) → Bool),
    (∀ x, O x = f x) →
    isGoodApproxBool ℓ invBias P f = true →
    failInvDen * (Finset.univ.filter (fun r : Coin =>
      ¬ ∃ C' ∈ decode P O r, ∀ x, evalB2Fin C' x = f x)).card ≤
      Fintype.card Coin

attribute [instance] LocalListDecoderSpec.fintypeCoin LocalListDecoderSpec.decEqCoin

/-- **Trivial Exact-Oracle Instantiation (`trivialListDecoder_of_exact`):**
Non-vacuity witness for `LocalListDecoderSpec`: when a candidate circuit already computes `f`
everywhere (e.g. after exact LDE self-correction), the 1-element list `[P]` succeeds with
zero failure probability (`failInvDen` arbitrary). -/
def trivialListDecoder_of_exact {ℓ invBias outSize : Nat} {f : (Fin ℓ → Bool) → Bool}
    (Cexact : B2Circuit) (hWf : Cexact.WellFormed) (hVc : Cexact.varCount = ℓ)
    (hSz : Cexact.size ≤ outSize) (hEq : ∀ x, evalB2Fin Cexact x = f x)
    (failInvDen : Nat) :
    LocalListDecoderSpec ℓ invBias outSize f where
  Coin := Unit
  listBound := 1
  decode := fun _ _ _ => [Cexact]
  decode_len := fun _ _ _ => le_rfl
  decode_wf := fun _ _ _ C' hmem => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact ⟨hWf, hVc, hSz⟩
  failInvDen := failInvDen
  decode_success := fun _ _ _ _ => by
    have hcard : (Finset.univ.filter (fun _ : Unit =>
        ¬ ∃ C' ∈ ([Cexact] : List B2Circuit), ∀ x, evalB2Fin C' x = f x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _
      exact not_not.mpr ⟨Cexact, List.mem_singleton_self _, hEq⟩
    rw [hcard, Nat.mul_zero]
    exact Nat.zero_le _

/-- Predicate that a `B2Circuit` `C` is well-formed on `len` inputs, has size `≤ sz`, and
computes `f` identically on `{0,1}^len`. -/
def IsExactSmallCircuit (len sz : Nat) (f : (Fin len → Bool) → Bool) (C : B2Circuit) : Prop :=
  C.WellFormed ∧ C.varCount = len ∧ C.size ≤ sz ∧ ∀ x : Fin len → Bool, evalB2Fin C x = f x

/-- **Single-Level Randomized Circuit Learner (`IW01LevelLearner`):**
For a downward self-reducible family `F`, specifies at each level `k` a randomized step
`stepLearn k C_prev r` that uses an exact circuit `C_prev` for `F.fn k` and coins `r : Coin k`
to synthesize a candidate circuit for `F.fn (k + 1)` of size `≤ sizeBound (k + 1)`. -/
structure IW01LevelLearner (F : DSRFamily) where
  sizeBound : Nat → Nat
  Coin : Nat → Type
  [fintypeCoin : ∀ k, Fintype (Coin k)]
  [decEqCoin : ∀ k, DecidableEq (Coin k)]
  stepLearn : (k : Nat) → B2Circuit → Coin k → B2Circuit
  step_wf : ∀ k C_prev r,
    (stepLearn k C_prev r).WellFormed ∧
    (stepLearn k C_prev r).varCount = F.len (k + 1) ∧
    (stepLearn k C_prev r).size ≤ sizeBound (k + 1)

attribute [instance] IW01LevelLearner.fintypeCoin IW01LevelLearner.decEqCoin

/-- Per-level randomized learning success condition at level `k` with failure probability at
most `1 / invDelta`: given ANY exact small circuit `C_prev` for `F.fn k`, `stepLearn k C_prev r`
outputs an exact small circuit for `F.fn (k + 1)` on all but at most a `1 / invDelta` fraction
of coins `r : Coin k`. -/
def LevelStepSucceeds {F : DSRFamily} (L : IW01LevelLearner F) (k invDelta : Nat) : Prop :=
  ∀ C_prev : B2Circuit, IsExactSmallCircuit (F.len k) (L.sizeBound k) (F.fn k) C_prev →
    invDelta * (Finset.univ.filter (fun r : L.Coin k =>
      ¬ IsExactSmallCircuit (F.len (k + 1)) (L.sizeBound (k + 1)) (F.fn (k + 1))
          (L.stepLearn k C_prev r))).card ≤
      Fintype.card (L.Coin k)

/-- **Bottom-Up Iterative `BPP` Circuit Learner (`bottomUpLearn`):**
Starting from an exact base circuit `C_base` at level `k₀`, iteratively applies `L.stepLearn`
for `d` levels `k₀, k₀ + 1, ..., k₀ + d - 1` using independent level coins `coins`. -/
def bottomUpLearn {F : DSRFamily} (L : IW01LevelLearner F) (k₀ : Nat) :
    (d : Nat) → B2Circuit → ((i : Fin d) → L.Coin (k₀ + i.val)) → B2Circuit
  | 0, C_base, _ => C_base
  | d + 1, C_base, coins =>
      let C_prev := bottomUpLearn L k₀ d C_base (fun i => coins ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      L.stepLearn (k₀ + d) C_prev (coins ⟨d, Nat.lt_succ_self d⟩)

private theorem card_pi_split_last {k₀ d : Nat} (C : Nat → Type)
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (P : ((i : Fin (d + 1)) → C (k₀ + i.val)) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ cs : (i : Fin d) → C (k₀ + i.val),
        (Finset.univ.filter (fun r : C (k₀ + d) =>
          P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
            else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card := by
  classical
  let e : ((i : Fin (d + 1)) → C (k₀ + i.val)) ≃
      (((i : Fin d) → C (k₀ + i.val)) × C (k₀ + d)) :=
    { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨d, Nat.lt_succ_self d⟩)
      invFun := fun p i =>
        if hi : i.val < d then p.1 ⟨i.val, hi⟩
        else (show k₀ + d = k₀ + i.val by omega) ▸ p.2
      left_inv := fun f => by
        funext i
        dsimp only
        by_cases hi : i.val < d
        · simp [hi]
        · have hEq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (show i.val = d by have := i.isLt; omega)
          subst hEq
          simp
      right_inv := fun ⟨cs, r⟩ => by
        refine Prod.ext ?_ ?_
        · funext i
          simp [i.isLt]
        · dsimp only
          simp }
  have h1 : (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : ((i : Fin d) → C (k₀ + i.val)) × C (k₀ + d) =>
        P (e.symm p))).card := by
    refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      simpa using hf
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact hp
    · intro f _; exact e.left_inv f
    · intro p _; exact e.right_inv p
  rw [h1]
  have h2 : (Finset.univ.filter (fun p : ((i : Fin d) → C (k₀ + i.val)) × C (k₀ + d) =>
        P (e.symm p))).card =
      ∑ cs : (i : Fin d) → C (k₀ + i.val),
        (Finset.univ.filter (fun r : C (k₀ + d) => P (e.symm (cs, r)))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun cs _ => ?_
    rw [Finset.card_filter]
  rw [h2]
  rfl

/-- **Bottom-Up Iterative `BPP` Circuit-Learning Theorem (`iw01_bottom_up_dsr_rsr_learner`):**
Suppose `C_base` is an exact small circuit for `F.fn k₀`, and for every level `j < d` the
single-level learner `L` satisfies `LevelStepSucceeds L (k₀ + j) invDelta` (failure
probability `≤ 1 / invDelta`). Then the bottom-up iterative learner `bottomUpLearn L k₀ d C_base`
outputs an exact small circuit of size `≤ L.sizeBound (k₀ + d)` for `F.fn (k₀ + d)` with
total failure probability across all `d` levels at most `d / invDelta`:
`invDelta * |BadCoinTuples| ≤ d * |AllCoinTuples|`. -/
theorem iw01_bottom_up_dsr_rsr_learner {F : DSRFamily} (L : IW01LevelLearner F)
    (k₀ d invDelta : Nat) (C_base : B2Circuit)
    (hBase : IsExactSmallCircuit (F.len k₀) (L.sizeBound k₀) (F.fn k₀) C_base)
    (hSteps : ∀ j : Nat, j < d → LevelStepSucceeds L (k₀ + j) invDelta) :
    invDelta * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
      ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
          (bottomUpLearn L k₀ d C_base coins))).card ≤
      d * Fintype.card ((i : Fin d) → L.Coin (k₀ + i.val)) := by
  classical
  induction d with
  | zero =>
      have hcard : (Finset.univ.filter (fun coins : (i : Fin 0) → L.Coin (k₀ + i.val) =>
          ¬ IsExactSmallCircuit (F.len (k₀ + 0)) (L.sizeBound (k₀ + 0)) (F.fn (k₀ + 0))
              (bottomUpLearn L k₀ 0 C_base coins))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro coins _
        exact not_not.mpr hBase
      rw [hcard, Nat.mul_zero]
      exact Nat.zero_le _
  | succ d ih =>
      have ih' := ih (fun j hj => hSteps j (Nat.lt_succ_of_lt hj))
      let PrevType := (i : Fin d) → L.Coin (k₀ + i.val)
      let BadPrev : Finset PrevType := Finset.univ.filter (fun cs : PrevType =>
        ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
            (bottomUpLearn L k₀ d C_base cs))
      let GoodPrev : Finset PrevType := Finset.univ.filter (fun cs : PrevType =>
        IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
            (bottomUpLearn L k₀ d C_base cs))
      let P : ((i : Fin (d + 1)) → L.Coin (k₀ + i.val)) → Prop := fun coins =>
        ¬ IsExactSmallCircuit (F.len (k₀ + (d + 1))) (L.sizeBound (k₀ + (d + 1)))
            (F.fn (k₀ + (d + 1))) (bottomUpLearn L k₀ (d + 1) C_base coins)
      rw [card_pi_split_last L.Coin P]
      have hcard_prod : Fintype.card ((i : Fin (d + 1)) → L.Coin (k₀ + i.val)) =
          Fintype.card PrevType * Fintype.card (L.Coin (k₀ + d)) := by
        rw [Fintype.card_pi, Fintype.card_pi, Fin.prod_univ_castSucc]
        rfl
      have hinner_eq : ∀ (cs : PrevType) (r : L.Coin (k₀ + d)),
          P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
            else (show k₀ + d = k₀ + i.val by omega) ▸ r) ↔
          ¬ IsExactSmallCircuit (F.len (k₀ + (d + 1))) (L.sizeBound (k₀ + (d + 1)))
              (F.fn (k₀ + (d + 1))) (L.stepLearn (k₀ + d) (bottomUpLearn L k₀ d C_base cs) r) := by
        intro cs r
        dsimp only [P, bottomUpLearn]
        have h1 : (fun i : Fin d =>
            if hi : i.val < d then cs ⟨i.val, hi⟩
            else (show k₀ + d = k₀ + i.val by omega) ▸ r) = cs := by
          funext i; simp [i.isLt]
        have h2 : (if hi : d < d then cs ⟨d, hi⟩
            else (show k₀ + d = k₀ + d by rfl) ▸ r) = r := by
          simp
        rw [h1, h2]
      have hsplit_sum :
          ∑ cs : PrevType,
            (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
              P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card =
          (∑ cs ∈ BadPrev,
            (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
              P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card) +
          (∑ cs ∈ GoodPrev,
            (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
              P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card) := by
        have hdisj : Disjoint BadPrev GoodPrev := by
          rw [Finset.disjoint_filter]; intro cs _ h1 h2; exact h1 h2
        have hunion : BadPrev ∪ GoodPrev = Finset.univ := by
          ext cs; simp only [BadPrev, GoodPrev, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]; exact (Classical.em _).symm
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsplit_sum, Nat.mul_add]
      have hBadTerm : invDelta * ∑ cs ∈ BadPrev,
            (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
              P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card ≤
          d * (Fintype.card PrevType * Fintype.card (L.Coin (k₀ + d))) := by
        have h1 : ∑ cs ∈ BadPrev,
              (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
                P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                  else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card ≤
            BadPrev.card * Fintype.card (L.Coin (k₀ + d)) := by
          calc _ ≤ ∑ _cs ∈ BadPrev, Fintype.card (L.Coin (k₀ + d)) :=
                Finset.sum_le_sum fun cs _ => Finset.card_le_univ _
            _ = BadPrev.card * Fintype.card (L.Coin (k₀ + d)) := by
                rw [Finset.sum_const, smul_eq_mul]
        calc invDelta * ∑ cs ∈ BadPrev, _ ≤ invDelta * (BadPrev.card * Fintype.card (L.Coin (k₀ + d))) :=
              Nat.mul_le_mul_left invDelta h1
          _ = (invDelta * BadPrev.card) * Fintype.card (L.Coin (k₀ + d)) := by ring
          _ ≤ (d * Fintype.card PrevType) * Fintype.card (L.Coin (k₀ + d)) :=
              Nat.mul_le_mul_right _ ih'
          _ = d * (Fintype.card PrevType * Fintype.card (L.Coin (k₀ + d))) := by ring
      have hGoodTerm : invDelta * ∑ cs ∈ GoodPrev,
            (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
              P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card ≤
          Fintype.card PrevType * Fintype.card (L.Coin (k₀ + d)) := by
        rw [Finset.mul_sum]
        calc ∑ cs ∈ GoodPrev, invDelta *
              (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
                P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                  else (show k₀ + d = k₀ + i.val by omega) ▸ r))).card
            ≤ ∑ _cs ∈ GoodPrev, Fintype.card (L.Coin (k₀ + d)) := by
              refine Finset.sum_le_sum fun cs hcs => ?_
              have hExact : IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d))
                  (F.fn (k₀ + d)) (bottomUpLearn L k₀ d C_base cs) :=
                (Finset.mem_filter.mp hcs).2
              have hstep := hSteps d (Nat.lt_succ_self d) (bottomUpLearn L k₀ d C_base cs) hExact
              have hfilt : (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
                  P (fun i => if hi : i.val < d then cs ⟨i.val, hi⟩
                    else (show k₀ + d = k₀ + i.val by omega) ▸ r))) =
                (Finset.univ.filter (fun r : L.Coin (k₀ + d) =>
                  ¬ IsExactSmallCircuit (F.len (k₀ + d + 1)) (L.sizeBound (k₀ + d + 1))
                      (F.fn (k₀ + d + 1))
                      (L.stepLearn (k₀ + d) (bottomUpLearn L k₀ d C_base cs) r))) := by
                ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hinner_eq cs r
              rw [hfilt]
              exact hstep
          _ = GoodPrev.card * Fintype.card (L.Coin (k₀ + d)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Fintype.card PrevType * Fintype.card (L.Coin (k₀ + d)) :=
              Nat.mul_le_mul_right _ (Finset.card_le_univ GoodPrev)
      rw [hcard_prod, Nat.succ_mul]
      exact Nat.add_le_add hBadTerm hGoodTerm

/-- **BPP Error-Bound Corollary (`iw01_bottom_up_bpp_error`):**
When `invDelta ≥ 3 * d`, `bottomUpLearn L k₀ d C_base` learns an exact small circuit for
`F.fn (k₀ + d)` with error probability at most `1/3` (`3 * |Bad| ≤ |All|`). -/
theorem iw01_bottom_up_bpp_error {F : DSRFamily} (L : IW01LevelLearner F)
    (k₀ d invDelta : Nat) (h3d : 3 * d ≤ invDelta) (hd : 1 ≤ d) (C_base : B2Circuit)
    (hBase : IsExactSmallCircuit (F.len k₀) (L.sizeBound k₀) (F.fn k₀) C_base)
    (hSteps : ∀ j : Nat, j < d → LevelStepSucceeds L (k₀ + j) invDelta) :
    3 * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
      ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
          (bottomUpLearn L k₀ d C_base coins))).card ≤
      Fintype.card ((i : Fin d) → L.Coin (k₀ + i.val)) := by
  have hmain := iw01_bottom_up_dsr_rsr_learner L k₀ d invDelta C_base hBase hSteps
  have h1 : d * (3 * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
      ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
          (bottomUpLearn L k₀ d C_base coins))).card) ≤
      invDelta * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
        ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
            (bottomUpLearn L k₀ d C_base coins))).card := by
    have hmul : d * 3 ≤ invDelta := by omega
    calc d * (3 * _) = (d * 3) * _ := by ring
      _ ≤ invDelta * _ := Nat.mul_le_mul_right _ hmul
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hmain) (by omega)

/-- **Exponentially-Small Error Corollary (`iw01_bottom_up_exp_error`):**
When `invDelta ≥ d * 2 ^ sec` (`d ≥ 1`), `bottomUpLearn L k₀ d C_base` learns an exact small
circuit for `F.fn (k₀ + d)` with error probability at most `2 ^ (-sec)`. -/
theorem iw01_bottom_up_exp_error {F : DSRFamily} (L : IW01LevelLearner F)
    (k₀ d sec invDelta : Nat) (hDel : d * 2 ^ sec ≤ invDelta) (hd : 1 ≤ d) (C_base : B2Circuit)
    (hBase : IsExactSmallCircuit (F.len k₀) (L.sizeBound k₀) (F.fn k₀) C_base)
    (hSteps : ∀ j : Nat, j < d → LevelStepSucceeds L (k₀ + j) invDelta) :
    2 ^ sec * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
      ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
          (bottomUpLearn L k₀ d C_base coins))).card ≤
      Fintype.card ((i : Fin d) → L.Coin (k₀ + i.val)) := by
  have hmain := iw01_bottom_up_dsr_rsr_learner L k₀ d invDelta C_base hBase hSteps
  have h1 : d * (2 ^ sec * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
      ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
          (bottomUpLearn L k₀ d C_base coins))).card) ≤
      invDelta * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
        ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
            (bottomUpLearn L k₀ d C_base coins))).card := by
    calc d * (2 ^ sec * _) = (d * 2 ^ sec) * _ := by ring
      _ ≤ invDelta * _ := Nat.mul_le_mul_right _ hDel
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hmain) (by omega)

end BottomUpLearner

end PNP.IW01DownwardSelfRedLearningCore
