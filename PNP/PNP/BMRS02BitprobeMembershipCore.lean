/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Static Membership Bitprobe Model & Deterministic Optimality (`BMRS02BitprobeMembershipCore`)

This module formalizes the static `(m, n, s, t)` bitprobe membership data-structure model and the
deterministic lower bounds from H. Buhrman, P. B. Miltersen, J. Radhakrishnan, and S. Venkatesh
(*Are Bitvectors Optimal?*, *SIAM J. Comput.* 31(6):1723–1744, 2002,
`doi:10.1137/s0097539702405292`; preliminary *STOC 2000*, `doi:10.1145/335305.335357`):

1. **Adaptive & Non-Adaptive Bitprobe Decision Trees (`Section 1`):**
   - `BoundedSubset m n` for subsets `S ⊆ Fin m` of cardinality `≤ n`, adaptive `BitprobeTree s`
     with exact depth, support (`support`), path-agreement invariance, and support cardinality bound
     `tr.support.card ≤ 2 ^ tr.depth - 1`.
   - Exact characterization of depth-`≤ 1` trees via `OneProbeQuery s` (constant or single-bit read
     with optional negation) and non-adaptive `t`-probe queries (`NonAdaptiveQuery s t`) embedded
     into `BitprobeTree s`.
2. **Deterministic & Randomized Static Bitprobe Schemes (`Section 2`):**
   - `DetBitprobeScheme m n s t`, `DetNonAdaptiveBitprobeScheme m n s t`, and finite rational-weight
     `RandBitprobeScheme m n s t` with explicit two-sided error (`HasTwoSidedError`) and one-sided
     error (`HasOneSidedError`, zero false negatives; `HasZeroFalsePosError`, zero false positives).
   - Distributional deterministic-storage reduction showing deterministic storage incurs no loss in
     expected error over randomized storage.
3. **Bitvector Baseline & Information-Theoretic Lower Bound (`Section 3`):**
   - `bitvectorScheme m n : DetBitprobeScheme m n m 1` (`s = m`, `t = 1`, exact).
   - Injectivity of `store` and exact counting lower bound
     `∑ k ∈ Finset.range (n + 1), Nat.choose m k ≤ 2 ^ s` (`Nat.log 2 (Nat.choose m n) ≤ s`).
4. **Deterministic `1`-Bitprobe Bitvector Optimality (`Section 4`):**
   - `det_1probe_space_ge_m`: Every `DetBitprobeScheme m n s 1` with `1 ≤ n` satisfies `m ≤ s`.
   - `det_1probe_exact_size_space_ge_m`: Even when restricted solely to subsets of exact size `n`
     (`1 ≤ n`, `n + 2 ≤ m`), every deterministic `1`-bitprobe scheme satisfies `m ≤ s`.
5. **Deterministic `t`-Bitprobe Lower Bounds (`Section 5`):**
   - Hall-type support lower bound `detScheme_card_le_card_biUnion_support`: every subset `A ⊆ Fin m`
     of size `≤ n` satisfies `A.card ≤ (A.biUnion (fun x => (D.query x).support)).card`.
   - Exact double-counting `n`-dependent lower bound `detScheme_support_bound_lb`:
     `m * (n - K) ^ K ≤ (n - 1) * s ^ K` whenever every query tree mentions `≤ K < n` bit positions
     and `n ≤ m`, yielding `s = Ω(n * (m / n)^{1/t})` for non-adaptive `t`-probe (`K = t`) and
     `s = Ω(n * (m / n)^{1/(2^t - 1)})` for adaptive `t`-probe (`K = 2 ^ t - 1`).
   - Exact tree-counting lower bounds for all `n ≥ 1`: `m ≤ s ^ t * 2 ^ (2 ^ t)` (non-adaptive) and
     `m ≤ (s + 1) ^ (2 ^ t - 1) * 2 ^ (2 ^ t)` (adaptive).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BMRS02BitprobeMembershipCore

open scoped BigOperators

/-! ## Section 1: Bounded Subsets & Bitprobe Decision Trees -/

section BitprobeTrees

/-- Subsets `S ⊆ Fin m` of cardinality at most `n`. -/
abbrev BoundedSubset (m n : Nat) : Type :=
  { S : Finset (Fin m) // S.card ≤ n }

/-- The empty subset `∅` as a `BoundedSubset m n`. -/
def emptyBoundedSubset (m n : Nat) : BoundedSubset m n :=
  ⟨∅, by simp⟩

/-- A singleton subset `{x}` as a `BoundedSubset m n` when `1 ≤ n`. -/
def singletonBoundedSubset {m n : Nat} (hn : 1 ≤ n) (x : Fin m) : BoundedSubset m n :=
  ⟨{x}, by simpa using hn⟩

/-- Adaptive Boolean decision tree probing bits of a length-`s` bitstring `T : Fin s → Bool`. -/
inductive BitprobeTree (s : Nat) : Type where
  | leaf (ans : Bool) : BitprobeTree s
  | probe (idx : Fin s) (onFalse onTrue : BitprobeTree s) : BitprobeTree s
  deriving DecidableEq

/-- Worst-case number of bit probes (tree depth) of a `BitprobeTree s`. -/
def BitprobeTree.depth {s : Nat} : BitprobeTree s → Nat
  | .leaf _ => 0
  | .probe _ l r => 1 + max l.depth r.depth

/-- Evaluate a `BitprobeTree s` against a stored table `T : Fin s → Bool`. -/
def BitprobeTree.eval {s : Nat} (T : Fin s → Bool) : BitprobeTree s → Bool
  | .leaf b => b
  | .probe idx l r => if T idx then r.eval T else l.eval T

/-- Set of all bit indices in `Fin s` appearing anywhere in a `BitprobeTree s`. -/
def BitprobeTree.support {s : Nat} : BitprobeTree s → Finset (Fin s)
  | .leaf _ => ∅
  | .probe idx l r => insert idx (l.support ∪ r.support)

/-- If two tables `T₁, T₂` agree on `tr.support`, then `tr` evaluates identically on them. -/
theorem BitprobeTree.eval_eq_of_agree_on_support {s : Nat} (tr : BitprobeTree s)
    {T₁ T₂ : Fin s → Bool} (h : ∀ i ∈ tr.support, T₁ i = T₂ i) :
    tr.eval T₁ = tr.eval T₂ := by
  induction tr with
  | leaf b => rfl
  | probe idx l r ihl ihr =>
      simp only [BitprobeTree.eval]
      have hidx : T₁ idx = T₂ idx := h idx (by simp [BitprobeTree.support])
      have hl : l.eval T₁ = l.eval T₂ :=
        ihl (fun i hi => h i (by simp [BitprobeTree.support, hi]))
      have hr : r.eval T₁ = r.eval T₂ :=
        ihr (fun i hi => h i (by simp [BitprobeTree.support, hi]))
      rw [hidx, hl, hr]

/-- A `BitprobeTree s` of depth `d` mentions at most `2 ^ d - 1` bit positions. -/
theorem BitprobeTree.card_support_le_pow_depth {s : Nat} (tr : BitprobeTree s) :
    tr.support.card ≤ 2 ^ tr.depth - 1 := by
  induction tr with
  | leaf _ => simp [BitprobeTree.support, BitprobeTree.depth]
  | probe idx l r ihl ihr =>
      simp only [BitprobeTree.support, BitprobeTree.depth]
      have h1 : (insert idx (l.support ∪ r.support)).card ≤ 1 + (l.support ∪ r.support).card := by
        have := Finset.card_insert_le idx (l.support ∪ r.support)
        omega
      have h2 : (l.support ∪ r.support).card ≤ l.support.card + r.support.card :=
        Finset.card_union_le l.support r.support
      have hpowL : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hpowR : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpos : 1 ≤ 2 ^ max l.depth r.depth := Nat.one_le_pow _ _ (by omega)
      have hexp : 2 ^ (1 + max l.depth r.depth) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
        rw [Nat.pow_add, Nat.pow_one]
        omega
      omega

/-- Normal form for a depth-`≤ 1` bitprobe query: either a constant Boolean or a single bit read
with optional negation (`neg = true` means return `! T idx`). -/
inductive OneProbeQuery (s : Nat) : Type where
  | const (b : Bool) : OneProbeQuery s
  | read (idx : Fin s) (neg : Bool) : OneProbeQuery s
  deriving DecidableEq

/-- Evaluate a `OneProbeQuery s` on a table `T : Fin s → Bool`. -/
def OneProbeQuery.eval {s : Nat} (T : Fin s → Bool) : OneProbeQuery s → Bool
  | .const b => b
  | .read idx neg => xor (T idx) neg

/-- Convert a `OneProbeQuery s` to a `BitprobeTree s` of depth `≤ 1`. -/
def OneProbeQuery.toTree {s : Nat} : OneProbeQuery s → BitprobeTree s
  | .const b => .leaf b
  | .read idx false => .probe idx (.leaf false) (.leaf true)
  | .read idx true => .probe idx (.leaf true) (.leaf false)

/-- `OneProbeQuery.toTree` always has depth at most `1`. -/
theorem OneProbeQuery.toTree_depth_le_one {s : Nat} (q : OneProbeQuery s) :
    q.toTree.depth ≤ 1 := by
  cases q with
  | const _ => simp [OneProbeQuery.toTree, BitprobeTree.depth]
  | read idx neg =>
      cases neg <;> simp [OneProbeQuery.toTree, BitprobeTree.depth]

/-- `OneProbeQuery.toTree` preserves evaluation semantics. -/
theorem OneProbeQuery.toTree_eval {s : Nat} (q : OneProbeQuery s) (T : Fin s → Bool) :
    q.toTree.eval T = q.eval T := by
  cases q with
  | const b => rfl
  | read idx neg =>
      cases neg <;> cases h : T idx <;> simp [OneProbeQuery.toTree, OneProbeQuery.eval, BitprobeTree.eval, h]

/-- Extract the exact `OneProbeQuery s` equivalent to any `BitprobeTree s` of depth `≤ 1`. -/
def BitprobeTree.toOneProbe {s : Nat} : (tr : BitprobeTree s) → tr.depth ≤ 1 → OneProbeQuery s
  | .leaf b, _ => .const b
  | .probe idx (.leaf b0) (.leaf b1), _ =>
      if b0 = b1 then .const b0 else .read idx b0
  | .probe _ (.probe _ _ _) _, h => by
      simp [BitprobeTree.depth] at h
  | .probe _ (.leaf _) (.probe _ _ _), h => by
      simp [BitprobeTree.depth] at h

/-- `BitprobeTree.toOneProbe` agrees with `BitprobeTree.eval` on every table `T`. -/
theorem BitprobeTree.toOneProbe_eval {s : Nat} (tr : BitprobeTree s) (h : tr.depth ≤ 1)
    (T : Fin s → Bool) :
    (tr.toOneProbe h).eval T = tr.eval T := by
  cases tr with
  | leaf b => rfl
  | probe idx l r =>
      cases l with
      | probe _ _ _ => simp [BitprobeTree.depth] at h
      | leaf b0 =>
          cases r with
          | probe _ _ _ => simp [BitprobeTree.depth] at h
          | leaf b1 =>
              simp only [BitprobeTree.toOneProbe, BitprobeTree.eval]
              cases b0 <;> cases b1 <;> cases hT : T idx <;> simp [OneProbeQuery.eval, hT]

/-- A non-adaptive `t`-bitprobe query fixes `t` indices `probes : Fin t → Fin s` in advance and
applies a Boolean truth table `truthTable : (Fin t → Bool) → Bool` to the read bits. -/
structure NonAdaptiveQuery (s t : Nat) : Type where
  -- The `t` fixed bit positions probed in parallel.
  probes : Fin t → Fin s
  -- Post-processing Boolean function applied to the `t` probed bits.
  truthTable : (Fin t → Bool) → Bool

/-- Evaluate a `NonAdaptiveQuery s t` on a table `T : Fin s → Bool`. -/
def NonAdaptiveQuery.eval {s t : Nat} (q : NonAdaptiveQuery s t) (T : Fin s → Bool) : Bool :=
  q.truthTable (fun i => T (q.probes i))

/-- The set of bit positions probed by a `NonAdaptiveQuery s t`. -/
def NonAdaptiveQuery.support {s t : Nat} (q : NonAdaptiveQuery s t) : Finset (Fin s) :=
  Finset.univ.image q.probes

/-- A `NonAdaptiveQuery s t` probes at most `t` distinct bit positions. -/
theorem NonAdaptiveQuery.card_support_le {s t : Nat} (q : NonAdaptiveQuery s t) :
    q.support.card ≤ t := by
  calc
    q.support.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

private def buildNonAdaptiveTree {s : Nat} :
    (t : Nat) → (Fin t → Fin s) → ((Fin t → Bool) → Bool) → BitprobeTree s
  | 0, _, f => .leaf (f Fin.elim0)
  | t + 1, p, f =>
      .probe (p 0)
        (buildNonAdaptiveTree t (fun i => p i.succ) (fun v => f (Fin.cons false v)))
        (buildNonAdaptiveTree t (fun i => p i.succ) (fun v => f (Fin.cons true v)))

private theorem buildNonAdaptiveTree_depth {s : Nat} :
    ∀ (t : Nat) (p : Fin t → Fin s) (f : (Fin t → Bool) → Bool),
      (buildNonAdaptiveTree t p f).depth = t
  | 0, _, _ => rfl
  | t + 1, p, f => by
      simp only [buildNonAdaptiveTree, BitprobeTree.depth,
        buildNonAdaptiveTree_depth t, max_self]
      omega

private theorem buildNonAdaptiveTree_eval {s : Nat} :
    ∀ (t : Nat) (p : Fin t → Fin s) (f : (Fin t → Bool) → Bool) (T : Fin s → Bool),
      (buildNonAdaptiveTree t p f).eval T = f (fun i => T (p i))
  | 0, p, f, T => by
      simp only [buildNonAdaptiveTree, BitprobeTree.eval]
      congr 1
      funext i
      exact Fin.elim0 i
  | t + 1, p, f, T => by
      simp only [buildNonAdaptiveTree, BitprobeTree.eval]
      cases h0 : T (p 0)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, buildNonAdaptiveTree_eval]
        congr 1
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; simp
      · simp only [h0, ↓reduceIte, buildNonAdaptiveTree_eval]
        congr 1
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; simp

private theorem buildNonAdaptiveTree_support_subset {s : Nat} :
    ∀ (t : Nat) (p : Fin t → Fin s) (f : (Fin t → Bool) → Bool),
      (buildNonAdaptiveTree t p f).support ⊆ Finset.univ.image p
  | 0, _, _ => by simp [buildNonAdaptiveTree, BitprobeTree.support]
  | t + 1, p, f => by
      intro idx hidx
      simp only [buildNonAdaptiveTree, BitprobeTree.support, Finset.mem_insert,
        Finset.mem_union] at hidx
      rcases hidx with rfl | hL | hR
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      · have hsub := buildNonAdaptiveTree_support_subset t (fun i => p i.succ)
          (fun v => f (Fin.cons false v)) hL
        rcases Finset.mem_image.mp hsub with ⟨j, _, rfl⟩
        exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩
      · have hsub := buildNonAdaptiveTree_support_subset t (fun i => p i.succ)
          (fun v => f (Fin.cons true v)) hR
        rcases Finset.mem_image.mp hsub with ⟨j, _, rfl⟩
        exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩

/-- Compile a `NonAdaptiveQuery s t` into an adaptive `BitprobeTree s` of exact depth `t`. -/
def NonAdaptiveQuery.toTree {s t : Nat} (q : NonAdaptiveQuery s t) : BitprobeTree s :=
  buildNonAdaptiveTree t q.probes q.truthTable

/-- `NonAdaptiveQuery.toTree` has exact depth `t`. -/
theorem NonAdaptiveQuery.toTree_depth {s t : Nat} (q : NonAdaptiveQuery s t) :
    q.toTree.depth = t :=
  buildNonAdaptiveTree_depth t q.probes q.truthTable

/-- `NonAdaptiveQuery.toTree` preserves evaluation on every table `T`. -/
theorem NonAdaptiveQuery.toTree_eval {s t : Nat} (q : NonAdaptiveQuery s t) (T : Fin s → Bool) :
    q.toTree.eval T = q.eval T :=
  buildNonAdaptiveTree_eval t q.probes q.truthTable T

/-- The support of `q.toTree` is contained in `q.support` (size `≤ t`). -/
theorem NonAdaptiveQuery.toTree_support_subset {s t : Nat} (q : NonAdaptiveQuery s t) :
    q.toTree.support ⊆ q.support :=
  buildNonAdaptiveTree_support_subset t q.probes q.truthTable

end BitprobeTrees

/-! ## Section 2: Deterministic & Randomized Static Bitprobe Schemes -/

section Schemes

/-- Deterministic adaptive `(m, n, s, t)` static membership bitprobe scheme: stores any subset
`S ⊆ Fin m` of size `≤ n` in `s` bits and answers every membership query `x : Fin m` exactly using
a decision tree of depth `≤ t`. -/
structure DetBitprobeScheme (m n s t : Nat) : Type where
  -- Storage encoder mapping each subset of size `≤ n` to an `s`-bit string.
  store : BoundedSubset m n → (Fin s → Bool)
  -- Adaptive bitprobe decision tree for each universe element `x : Fin m`.
  query : Fin m → BitprobeTree s
  -- Every query makes at most `t` bit probes.
  depth_le : ∀ x : Fin m, (query x).depth ≤ t
  -- Exact membership correctness for every valid subset `S` and query `x`.
  correct : ∀ (S : BoundedSubset m n) (x : Fin m),
    (query x).eval (store S) = decide (x ∈ S.val)

/-- Deterministic non-adaptive `(m, n, s, t)` static membership bitprobe scheme. -/
structure DetNonAdaptiveBitprobeScheme (m n s t : Nat) : Type where
  -- Storage encoder mapping each subset of size `≤ n` to an `s`-bit string.
  store : BoundedSubset m n → (Fin s → Bool)
  -- Non-adaptive `t`-probe query for each universe element `x : Fin m`.
  query : Fin m → NonAdaptiveQuery s t
  -- Exact membership correctness for every valid subset `S` and query `x`.
  correct : ∀ (S : BoundedSubset m n) (x : Fin m),
    (query x).eval (store S) = decide (x ∈ S.val)

/-- Embed a deterministic non-adaptive scheme into `DetBitprobeScheme m n s t`. -/
def DetNonAdaptiveBitprobeScheme.toDetBitprobeScheme {m n s t : Nat}
    (D : DetNonAdaptiveBitprobeScheme m n s t) : DetBitprobeScheme m n s t where
  store := D.store
  query x := (D.query x).toTree
  depth_le x := le_of_eq (D.query x).toTree_depth
  correct S x := by
    rw [NonAdaptiveQuery.toTree_eval]
    exact D.correct S x

/-- Randomized `(m, n, s, t)` static membership bitprobe scheme with finite `ℚ`-weighted random
query coins (`Fin numCoins`) and deterministic `s`-bit storage table `store`. -/
structure RandBitprobeScheme (m n s t : Nat) : Type where
  -- Number of random query coins (finite support).
  numCoins : Nat
  -- Support of random coins is nonempty.
  numCoins_pos : 0 < numCoins
  -- Exact `ℚ` probability mass function over `Fin numCoins`.
  weight : Fin numCoins → ℚ
  -- Nonnegativity of coin probabilities.
  weight_nonneg : ∀ r : Fin numCoins, 0 ≤ weight r
  -- Coin probabilities sum to `1`.
  weight_sum_one : ∑ r : Fin numCoins, weight r = 1
  -- Deterministic storage encoder mapping each subset of size `≤ n` to an `s`-bit string.
  store : BoundedSubset m n → (Fin s → Bool)
  -- Query decision tree indexed by coin outcome `r` and query element `x`.
  query : Fin numCoins → Fin m → BitprobeTree s
  -- Every query tree uses at most `t` bit probes.
  depth_le : ∀ (r : Fin numCoins) (x : Fin m), (query r x).depth ≤ t

/-- Probability that `R` outputs `true` on query `x` against table `T`. -/
def RandBitprobeScheme.acceptProbTable {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (T : Fin s → Bool) (x : Fin m) : ℚ :=
  ∑ r : Fin R.numCoins, if (R.query r x).eval T = true then R.weight r else 0

/-- Probability that `R` answers `x ∈ S` incorrectly on stored subset `S`. -/
def RandBitprobeScheme.errorProb {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (S : BoundedSubset m n) (x : Fin m) : ℚ :=
  ∑ r : Fin R.numCoins,
    if (R.query r x).eval (R.store S) = decide (x ∈ S.val) then 0 else R.weight r

/-- `errorProb` is always nonnegative. -/
theorem RandBitprobeScheme.errorProb_nonneg {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (S : BoundedSubset m n) (x : Fin m) : 0 ≤ R.errorProb S x := by
  unfold RandBitprobeScheme.errorProb
  refine Finset.sum_nonneg ?_
  intro r _
  split_ifs
  · exact le_rfl
  · exact R.weight_nonneg r

/-- `acceptProbTable` is always nonnegative and at most `1`. -/
theorem RandBitprobeScheme.acceptProbTable_bounds {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (T : Fin s → Bool) (x : Fin m) :
    0 ≤ R.acceptProbTable T x ∧ R.acceptProbTable T x ≤ 1 := by
  unfold RandBitprobeScheme.acceptProbTable
  constructor
  · refine Finset.sum_nonneg ?_
    intro r _
    split_ifs
    · exact R.weight_nonneg r
    · exact le_rfl
  · calc
      ∑ r : Fin R.numCoins, (if (R.query r x).eval T = true then R.weight r else 0)
        ≤ ∑ r : Fin R.numCoins, R.weight r := by
          refine Finset.sum_le_sum ?_
          intro r _
          split_ifs
          · exact le_rfl
          · exact R.weight_nonneg r
      _ = 1 := R.weight_sum_one

/-- On `x ∈ S`, `acceptProbTable (store S) x = 1 - errorProb S x`. -/
theorem RandBitprobeScheme.acceptProbTable_mem {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (S : BoundedSubset m n) {x : Fin m} (hx : x ∈ S.val) :
    R.acceptProbTable (R.store S) x = 1 - R.errorProb S x := by
  unfold RandBitprobeScheme.acceptProbTable RandBitprobeScheme.errorProb
  have hsum :
      (∑ r : Fin R.numCoins, if (R.query r x).eval (R.store S) = true then R.weight r else 0) +
      (∑ r : Fin R.numCoins,
        if (R.query r x).eval (R.store S) = decide (x ∈ S.val) then 0 else R.weight r) = 1 := by
    rw [← Finset.sum_add_distrib, ← R.weight_sum_one]
    refine Finset.sum_congr rfl ?_
    intro r _
    have hdec : decide (x ∈ S.val) = true := decide_eq_true hx
    rw [hdec]
    split_ifs <;> ring
  linarith

/-- On `x ∉ S`, `acceptProbTable (store S) x = errorProb S x`. -/
theorem RandBitprobeScheme.acceptProbTable_notMem {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (S : BoundedSubset m n) {x : Fin m} (hx : x ∉ S.val) :
    R.acceptProbTable (R.store S) x = R.errorProb S x := by
  unfold RandBitprobeScheme.acceptProbTable RandBitprobeScheme.errorProb
  refine Finset.sum_congr rfl ?_
  intro r _
  have hdec : decide (x ∈ S.val) = false := decide_eq_false hx
  rw [hdec]
  cases (R.query r x).eval (R.store S) <;> simp

/-- Two-sided worst-case error bound `≤ ε` for a `RandBitprobeScheme`. -/
def RandBitprobeScheme.HasTwoSidedError {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (ε : ℚ) : Prop :=
  ∀ (S : BoundedSubset m n) (x : Fin m), R.errorProb S x ≤ ε

/-- One-sided worst-case error bound `≤ ε` with zero false negatives (`x ∈ S ⇒ error = 0`) and
false-positive probability `≤ ε` (`x ∉ S ⇒ error ≤ ε`). -/
def RandBitprobeScheme.HasOneSidedError {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (ε : ℚ) : Prop :=
  (∀ (S : BoundedSubset m n) (x : Fin m), x ∈ S.val → R.errorProb S x = 0) ∧
  (∀ (S : BoundedSubset m n) (x : Fin m), x ∉ S.val → R.errorProb S x ≤ ε)

/-- Symmetric one-sided error bound `≤ ε` with zero false positives (`x ∉ S ⇒ error = 0`) and
false-negative probability `≤ ε`. -/
def RandBitprobeScheme.HasZeroFalsePosError {m n s t : Nat} (R : RandBitprobeScheme m n s t)
    (ε : ℚ) : Prop :=
  (∀ (S : BoundedSubset m n) (x : Fin m), x ∉ S.val → R.errorProb S x = 0) ∧
  (∀ (S : BoundedSubset m n) (x : Fin m), x ∈ S.val → R.errorProb S x ≤ ε)

/-- One-sided error `≤ ε` (with `0 ≤ ε`) implies two-sided error `≤ ε`. -/
theorem RandBitprobeScheme.hasOneSidedError_imp_twoSided {m n s t : Nat}
    (R : RandBitprobeScheme m n s t) {ε : ℚ} (hε : 0 ≤ ε)
    (h : R.HasOneSidedError ε) : R.HasTwoSidedError ε := by
  intro S x
  by_cases hx : x ∈ S.val
  · rw [h.1 S x hx]
    exact hε
  · exact h.2 S x hx

/-- Every `DetBitprobeScheme m n s t` embeds as a `RandBitprobeScheme m n s t` with `1` coin and
zero error. -/
def detToRandScheme {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    RandBitprobeScheme m n s t where
  numCoins := 1
  numCoins_pos := Nat.one_pos
  weight _ := 1
  weight_nonneg _ := by norm_num
  weight_sum_one := by simp
  store := D.store
  query _ x := D.query x
  depth_le _ x := D.depth_le x

/-- `detToRandScheme D` has one-sided (and two-sided) error `0`. -/
theorem detToRandScheme_zero_error {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    (detToRandScheme D).HasOneSidedError 0 ∧ (detToRandScheme D).HasTwoSidedError 0 := by
  have herr : ∀ S x, (detToRandScheme D).errorProb S x = 0 := by
    intro S x
    simp [detToRandScheme, RandBitprobeScheme.errorProb, D.correct]
  exact ⟨⟨fun S x _ => herr S x, fun S x _ => le_of_eq (herr S x)⟩,
    fun S x => le_of_eq (herr S x)⟩

/-- Averaging reduction from randomized storage to deterministic storage: for any finite probability
distribution `p` over tables `Fin s → Bool` and any per-table error functional `err`, there exists
a single deterministic table `T*` whose error is at most the expected error under `p`. -/
theorem exists_det_table_le_expected_error {s K : Nat}
    (tables : Fin K → (Fin s → Bool)) (p : Fin K → ℚ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin K, p i = 1)
    (err : (Fin s → Bool) → ℚ) :
    ∃ i : Fin K, err (tables i) ≤ ∑ j : Fin K, p j * err (tables j) := by
  by_contra h
  push Not at h
  have hlt : (∑ j : Fin K, p j * (∑ k : Fin K, p k * err (tables k))) <
      ∑ j : Fin K, p j * err (tables j) := by
    have hsum_pos : ∃ j : Fin K, 0 < p j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin K, p j = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        exact le_antisymm (hall j) (hp_nonneg j)
      linarith
    rcases hsum_pos with ⟨j0, hj0⟩
    refine Finset.sum_lt_sum ?_ ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (h j0) hj0⟩
    intro j _
    exact mul_le_mul_of_nonneg_left (le_of_lt (h j)) (hp_nonneg j)
  rw [← Finset.sum_mul, hp_sum, one_mul] at hlt
  exact lt_irrefl _ hlt

end Schemes

/-! ## Section 3: Standard Bitvector Baseline & Information-Theoretic Lower Bound -/

section BitvectorAndInfoLB

/-- The standard bitvector data structure (`s = m`, `t = 1`, exact deterministic). -/
def bitvectorScheme (m n : Nat) : DetBitprobeScheme m n m 1 where
  store S := fun i => decide (i ∈ S.val)
  query x := .probe x (.leaf false) (.leaf true)
  depth_le _ := by simp [BitprobeTree.depth]
  correct S x := by
    simp only [BitprobeTree.eval]
    by_cases hx : x ∈ S.val <;> simp [hx]

/-- For any `DetBitprobeScheme m n s t`, `store` is injective on `BoundedSubset m n`. -/
theorem detScheme_store_injective {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    Function.Injective D.store := by
  intro S₁ S₂ hEq
  apply Subtype.ext
  ext x
  have h1 := D.correct S₁ x
  have h2 := D.correct S₂ x
  rw [hEq] at h1
  have hdec : decide (x ∈ S₁.val) = decide (x ∈ S₂.val) := by rw [← h1, h2]
  exact decide_eq_decide.mp hdec

/-- Exact cardinality of `BoundedSubset m n`: `∑ k ∈ range (n + 1), Nat.choose m k`. -/
theorem card_boundedSubset (m n : Nat) :
    Fintype.card (BoundedSubset m n) = ∑ k ∈ Finset.range (n + 1), Nat.choose m k := by
  classical
  have hcard :
      Fintype.card (BoundedSubset m n) =
        ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ n)).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hpart :
      (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ n) =
        (Finset.range (n + 1)).biUnion
          (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin m))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact Nat.le_of_lt_succ hk
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.card_powersetCard, Finset.card_fin]
  · intro k₁ _ k₂ _ hne
    change Disjoint (Finset.powersetCard k₁ Finset.univ) (Finset.powersetCard k₂ Finset.univ)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have h1 := (Finset.mem_powersetCard.mp hS₁).2
    have h2 := (Finset.mem_powersetCard.mp hS₂).2
    exact hne (h1.symm.trans h2)

/-- Information-theoretic counting lower bound for any `DetBitprobeScheme m n s t`:
`∑_{k ≤ n} C(m, k) ≤ 2 ^ s`. -/
theorem detScheme_sum_choose_le_two_pow_s {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose m k ≤ 2 ^ s := by
  have hinj := Fintype.card_le_of_injective D.store (detScheme_store_injective D)
  rw [card_boundedSubset] at hinj
  simpa [Fintype.card_pi, Fintype.card_bool] using hinj

/-- Corollary: `Nat.choose m n ≤ 2 ^ s` for every `DetBitprobeScheme m n s t`. -/
theorem detScheme_choose_le_two_pow_s {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    Nat.choose m n ≤ 2 ^ s := by
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  calc
    Nat.choose m n ≤ ∑ k ∈ Finset.range (n + 1), Nat.choose m k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ 2 ^ s := detScheme_sum_choose_le_two_pow_s D

/-- Logarithmic information-theoretic lower bound: `Nat.log 2 (Nat.choose m n) ≤ s`. -/
theorem detScheme_log_choose_le_s {m n s t : Nat} (D : DetBitprobeScheme m n s t) :
    Nat.log 2 (Nat.choose m n) ≤ s := by
  have h := detScheme_choose_le_two_pow_s D
  by_cases hc : Nat.choose m n = 0
  · simp [hc]
  · by_contra hgt
    have hlt : s + 1 ≤ Nat.log 2 (Nat.choose m n) := by omega
    have hpow := Nat.pow_log_le_self 2 hc
    have h2 : 2 ^ (s + 1) ≤ 2 ^ Nat.log 2 (Nat.choose m n) :=
      Nat.pow_le_pow_right (by omega) hlt
    have h3 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    omega

end BitvectorAndInfoLB

/-! ## Section 4: BMRS Theorem 1 — Deterministic `1`-Bitprobe Bitvector Optimality -/

section DeterministicOneProbeOptimality

/-- **BMRS (2002) Theorem 1 (`det_1probe_space_ge_m`):**
Every deterministic `1`-bitprobe static membership scheme storing subsets of `Fin m` of size `≤ n`
(for any `n ≥ 1`) requires at least `m` bits of storage (`m ≤ s`), proving that the trivial
`m`-bit bitvector is strictly optimal among deterministic `1`-bitprobe schemes. -/
theorem det_1probe_space_ge_m {m n s : Nat} (D : DetBitprobeScheme m n s 1) (hn : 1 ≤ n) :
    m ≤ s := by
  let q : Fin m → OneProbeQuery s := fun x => (D.query x).toOneProbe (D.depth_le x)
  have hq_eval : ∀ (S : BoundedSubset m n) (x : Fin m),
      (q x).eval (D.store S) = decide (x ∈ S.val) := by
    intro S x
    rw [BitprobeTree.toOneProbe_eval, D.correct]
  have hnonconst : ∀ x : Fin m, ∃ (idx : Fin s) (neg : Bool), q x = .read idx neg := by
    intro x
    cases hqx : q x with
    | const b =>
        cases b with
        | false =>
            have h := hq_eval (singletonBoundedSubset hn x) x
            rw [hqx] at h
            simp [OneProbeQuery.eval, singletonBoundedSubset] at h
        | true =>
            have h := hq_eval (emptyBoundedSubset m n) x
            rw [hqx] at h
            simp [OneProbeQuery.eval, emptyBoundedSubset] at h
    | read idx neg => exact ⟨idx, neg, rfl⟩
  let idxOf : Fin m → Fin s := fun x => (hnonconst x).choose
  have hspec : ∀ x : Fin m, ∃ neg : Bool, q x = .read (idxOf x) neg :=
    fun x => (hnonconst x).choose_spec
  have hinj : Function.Injective idxOf := by
    intro x y hxy
    by_contra hne
    rcases hspec x with ⟨nx, hqx⟩
    rcases hspec y with ⟨ny, hqy⟩
    have hx0 := hq_eval (emptyBoundedSubset m n) x
    have hy0 := hq_eval (emptyBoundedSubset m n) y
    rw [hqx] at hx0
    rw [hqy, ← hxy] at hy0
    simp only [OneProbeQuery.eval, emptyBoundedSubset, Finset.notMem_empty,
      decide_false] at hx0 hy0
    have hneg : nx = ny := by
      cases hT : D.store (emptyBoundedSubset m n) (idxOf x) <;>
        cases nx <;> cases ny <;> simp_all
    have hx1 := hq_eval (singletonBoundedSubset hn x) x
    have hy1 := hq_eval (singletonBoundedSubset hn x) y
    rw [hqx] at hx1
    rw [hqy, ← hxy, ← hneg] at hy1
    simp only [OneProbeQuery.eval, singletonBoundedSubset, Finset.mem_singleton,
      decide_true, decide_eq_false_iff_not] at hx1 hy1
    have hxy_eq : y ≠ x := fun h => hne h.symm
    rw [hx1] at hy1
    exact absurd (Eq.symm hy1) (by simp [hxy_eq])
  have hcard := Fintype.card_le_of_injective idxOf hinj
  simpa using hcard

/-- Deterministic `(m, n, s, t)` static membership scheme restricted to subsets of exact size `n`. -/
structure ExactSizeDetBitprobeScheme (m n s t : Nat) : Type where
  -- Storage encoder on exact-size-`n` subsets of `Fin m`.
  store : { S : Finset (Fin m) // S.card = n } → (Fin s → Bool)
  -- Adaptive bitprobe query tree for each universe element.
  query : Fin m → BitprobeTree s
  -- Depth bound `≤ t`.
  depth_le : ∀ x : Fin m, (query x).depth ≤ t
  -- Exact correctness on all exact-size-`n` subsets.
  correct : ∀ (S : { S : Finset (Fin m) // S.card = n }) (x : Fin m),
    (query x).eval (store S) = decide (x ∈ S.val)

/-- Sharp exact-size variant of BMRS Theorem 1: even when restricted to subsets of exact size `n`
(with `1 ≤ n` and `n + 2 ≤ m`), every deterministic `1`-bitprobe scheme still requires `m ≤ s`. -/
theorem det_1probe_exact_size_space_ge_m {m n s : Nat}
    (D : ExactSizeDetBitprobeScheme m n s 1) (hn : 1 ≤ n) (hm : n + 2 ≤ m) :
    m ≤ s := by
  classical
  let q : Fin m → OneProbeQuery s := fun x => (D.query x).toOneProbe (D.depth_le x)
  have hq_eval : ∀ (S : { S : Finset (Fin m) // S.card = n }) (x : Fin m),
      (q x).eval (D.store S) = decide (x ∈ S.val) := by
    intro S x
    rw [BitprobeTree.toOneProbe_eval, D.correct]
  have exists_avoid_pair : ∀ x y : Fin m,
      ∃ S : { S : Finset (Fin m) // S.card = n }, x ∉ S.val ∧ y ∉ S.val := by
    intro x y
    let U : Finset (Fin m) := (Finset.univ.erase x).erase y
    have hcardU : n ≤ U.card := by
      have h1 : (Finset.univ.erase x : Finset (Fin m)).card = m - 1 := by
        simp [Finset.card_erase_of_mem]
      by_cases hyx : y = x
      · subst hyx
        have h2 : U = Finset.univ.erase y := by
          ext z; simp [U]
        rw [h2, h1]; omega
      · have hymem : y ∈ (Finset.univ.erase x : Finset (Fin m)) :=
          Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
        have h2 : U.card = m - 2 := by
          rw [Finset.card_erase_of_mem hymem, h1]; omega
        omega
    rcases Finset.exists_subset_card_eq hcardU with ⟨S, hSU, hScard⟩
    refine ⟨⟨S, hScard⟩, ?_, ?_⟩
    · intro hx
      have := hSU hx
      simp [U] at this
    · intro hy
      have := hSU hy
      simp [U] at this
  have exists_sep_pair : ∀ {x y : Fin m}, x ≠ y →
      ∃ S : { S : Finset (Fin m) // S.card = n }, x ∈ S.val ∧ y ∉ S.val := by
    intro x y hne
    let U : Finset (Fin m) := (Finset.univ.erase x).erase y
    have hcardU : n - 1 ≤ U.card := by
      have h1 : (Finset.univ.erase x : Finset (Fin m)).card = m - 1 := by
        simp [Finset.card_erase_of_mem]
      have hymem : y ∈ (Finset.univ.erase x : Finset (Fin m)) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩
      have h2 : U.card = m - 2 := by
        rw [Finset.card_erase_of_mem hymem, h1]; omega
      omega
    rcases Finset.exists_subset_card_eq hcardU with ⟨S0, hS0U, hS0card⟩
    have hxnot : x ∉ S0 := fun hx => by have := hS0U hx; simp [U] at this
    have hynot : y ∉ S0 := fun hy => by have := hS0U hy; simp [U] at this
    refine ⟨⟨insert x S0, by rw [Finset.card_insert_of_notMem hxnot, hS0card]; omega⟩,
      Finset.mem_insert_self x S0, ?_⟩
    intro hy
    rcases Finset.mem_insert.mp hy with h | h
    · exact hne h.symm
    · exact hynot h
  have hnonconst : ∀ x : Fin m, ∃ (idx : Fin s) (neg : Bool), q x = .read idx neg := by
    intro x
    cases hqx : q x with
    | const b =>
        cases b with
        | false =>
            have hy : ∃ y : Fin m, x ≠ y := by
              have hm2 : 2 ≤ m := by omega
              by_cases hx0 : x.1 = 0
              · exact ⟨⟨1, by omega⟩, fun h => by
                  have hv : x.1 = 1 := congrArg Fin.val h; omega⟩
              · exact ⟨⟨0, by omega⟩, fun h => by
                  have hv : x.1 = 0 := congrArg Fin.val h; omega⟩
            rcases hy with ⟨y, hne⟩
            rcases exists_sep_pair hne with ⟨S, hxS, _⟩
            have h := hq_eval S x
            rw [hqx] at h
            simp [OneProbeQuery.eval, hxS] at h
        | true =>
            rcases exists_avoid_pair x x with ⟨S, hxS, _⟩
            have h := hq_eval S x
            rw [hqx] at h
            simp [OneProbeQuery.eval, hxS] at h
    | read idx neg => exact ⟨idx, neg, rfl⟩
  let idxOf : Fin m → Fin s := fun x => (hnonconst x).choose
  have hspec : ∀ x : Fin m, ∃ neg : Bool, q x = .read (idxOf x) neg :=
    fun x => (hnonconst x).choose_spec
  have hinj : Function.Injective idxOf := by
    intro x y hxy
    by_contra hne
    rcases hspec x with ⟨nx, hqx⟩
    rcases hspec y with ⟨ny, hqy⟩
    rcases exists_avoid_pair x y with ⟨S0, hx0, hy0⟩
    have he0x := hq_eval S0 x
    have he0y := hq_eval S0 y
    rw [hqx] at he0x
    rw [hqy, ← hxy] at he0y
    simp only [OneProbeQuery.eval, decide_eq_false hx0, decide_eq_false hy0] at he0x he0y
    have hneg : nx = ny := by
      cases hT : D.store S0 (idxOf x) <;> cases nx <;> cases ny <;> simp_all
    rcases exists_sep_pair hne with ⟨S1, hx1, hy1⟩
    have he1x := hq_eval S1 x
    have he1y := hq_eval S1 y
    rw [hqx] at he1x
    rw [hqy, ← hxy, ← hneg] at he1y
    simp only [OneProbeQuery.eval, decide_eq_true hx1, decide_eq_false hy1] at he1x he1y
    rw [he1x] at he1y
    cases he1y
  have hcard := Fintype.card_le_of_injective idxOf hinj
  simpa using hcard

end DeterministicOneProbeOptimality

/-! ## Section 5: Deterministic `t`-Bitprobe Lower Bounds -/

section DeterministicTProbeLowerBounds

/-- **Hall-Type Support Lower Bound (`detScheme_card_le_card_biUnion_support`):**
In any `DetBitprobeScheme m n s t`, every subset `A ⊆ Fin m` of cardinality `≤ n` must collectively
probe at least `|A|` distinct table bits (`A.card ≤ |⋃_{x ∈ A} support(query x)|`). -/
theorem detScheme_card_le_card_biUnion_support {m n s t : Nat}
    (D : DetBitprobeScheme m n s t) (A : Finset (Fin m)) (hA : A.card ≤ n) :
    A.card ≤ (A.biUnion (fun x => (D.query x).support)).card := by
  classical
  let U : Finset (Fin s) := A.biUnion (fun x => (D.query x).support)
  let φ : { S : Finset (Fin m) // S ⊆ A } → (U → Bool) := fun S i =>
    D.store ⟨S.val, le_trans (Finset.card_le_card S.property) hA⟩ i.val
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    ext x
    by_cases hxA : x ∈ A
    · have hagree : ∀ i ∈ (D.query x).support,
          D.store ⟨S₁.val, le_trans (Finset.card_le_card S₁.property) hA⟩ i =
          D.store ⟨S₂.val, le_trans (Finset.card_le_card S₂.property) hA⟩ i := by
        intro i hi
        have hiU : i ∈ U := Finset.mem_biUnion.mpr ⟨x, hxA, hi⟩
        exact congrFun hEq ⟨i, hiU⟩
      have heval := BitprobeTree.eval_eq_of_agree_on_support (D.query x) hagree
      have h1 := D.correct ⟨S₁.val, le_trans (Finset.card_le_card S₁.property) hA⟩ x
      have h2 := D.correct ⟨S₂.val, le_trans (Finset.card_le_card S₂.property) hA⟩ x
      have hdec : decide (x ∈ S₁.val) = decide (x ∈ S₂.val) := by
        rw [← h1, heval, h2]
      exact decide_eq_decide.mp hdec
    · have h1 : x ∉ S₁.val := fun hx => hxA (S₁.property hx)
      have h2 : x ∉ S₂.val := fun hx => hxA (S₂.property hx)
      exact iff_of_false h1 h2
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  have hdom : Fintype.card { S : Finset (Fin m) // S ⊆ A } = 2 ^ A.card := by
    have heq : Fintype.card { S : Finset (Fin m) // S ⊆ A } = (Finset.powerset A).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun S => ⟨S.val, Finset.mem_powerset.mpr S.property⟩
          invFun := fun S => ⟨S.val, Finset.mem_powerset.mp S.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powerset]
  have hcod : Fintype.card (U → Bool) = 2 ^ U.card := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hdom, hcod] at hcard_le
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le

/-- Exact absorption identity for binomial coefficients and falling factorials when `K ≤ u`. -/
theorem choose_mul_descFactorial_of_le {s u K : Nat} (hKu : K ≤ u) :
    Nat.choose s u * u.descFactorial K = s.descFactorial K * Nat.choose (s - K) (u - K) := by
  induction K generalizing s u with
  | zero => simp
  | succ k ih =>
      cases u with
      | zero => omega
      | succ u' =>
          cases s with
          | zero =>
              have h0 : (0 : Nat).descFactorial (k + 1) = 0 :=
                Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos k)
              simp [Nat.choose_zero_succ, h0]
          | succ s' =>
              have habs : Nat.choose (s' + 1) (u' + 1) * (u' + 1) =
                  (s' + 1) * Nat.choose s' u' := by
                have h := Nat.add_one_mul_choose_eq s' u'
                linarith
              have hstep := ih (s := s') (u := u') (by omega)
              calc
                Nat.choose (s' + 1) (u' + 1) * (u' + 1).descFactorial (k + 1)
                  = Nat.choose (s' + 1) (u' + 1) * ((u' + 1) * u'.descFactorial k) := by
                      rw [Nat.succ_descFactorial_succ]
                _ = (Nat.choose (s' + 1) (u' + 1) * (u' + 1)) * u'.descFactorial k := by ring
                _ = (s' + 1) * (Nat.choose s' u' * u'.descFactorial k) := by rw [habs]; ring
                _ = (s' + 1) * (s'.descFactorial k * Nat.choose (s' - k) (u' - k)) := by rw [hstep]
                _ = ((s' + 1) * s'.descFactorial k) * Nat.choose (s' - k) (u' - k) := by ring
                _ = (s' + 1).descFactorial (k + 1) *
                      Nat.choose (s' + 1 - (k + 1)) (u' + 1 - (k + 1)) := by
                      rw [Nat.succ_descFactorial_succ]
                      have h1 : s' + 1 - (k + 1) = s' - k := by omega
                      have h2 : u' + 1 - (k + 1) = u' - k := by omega
                      rw [h1, h2]

private theorem pow_le_descFactorial {u K : Nat} (hKu : K ≤ u) :
    (u - K + 1) ^ K ≤ u.descFactorial K := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.descFactorial_succ]
      have h1 : u - (k + 1) + 1 ≤ u - k := by omega
      have h2 : (u - (k + 1) + 1) ^ k ≤ (u - k + 1) ^ k :=
        Nat.pow_le_pow_left (by omega) k
      have h3 : (u - (k + 1) + 1) ^ k ≤ u.descFactorial k := le_trans h2 (ih (by omega))
      calc
        (u - (k + 1) + 1) ^ k * (u - (k + 1) + 1)
          ≤ u.descFactorial k * (u - k) := Nat.mul_le_mul h3 h1
        _ = (u - k) * u.descFactorial k := mul_comm _ _

private theorem descFactorial_le_pow (s K : Nat) : s.descFactorial K ≤ s ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.pow_succ]
      calc
        (s - k) * s.descFactorial k ≤ s * s ^ k := Nat.mul_le_mul (Nat.sub_le s k) ih
        _ = s ^ k * s := mul_comm _ _

/-- **Exact Combinatorial `n`-Dependent `t`-Probe Lower Bound (`detScheme_support_bound_lb`):**
If every query tree in a `DetBitprobeScheme m n s t` mentions at most `K` bit positions (`K < n`)
and `n ≤ m`, then `m * (n - K) ^ K ≤ (n - 1) * s ^ K`. -/
theorem detScheme_support_bound_lb {m n s t K : Nat}
    (D : DetBitprobeScheme m n s t)
    (hK_supp : ∀ x : Fin m, (D.query x).support.card ≤ K)
    (hKn : K < n) (hnm : n ≤ m) :
    m * (n - K) ^ K ≤ (n - 1) * s ^ K := by
  classical
  let u : Nat := n - 1
  have hKu : K ≤ u := by omega
  have hus : u ≤ s := by
    have hm_card : n ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hnm
    rcases Finset.exists_subset_card_eq hm_card with ⟨A, _, hAcard⟩
    have hhall := detScheme_card_le_card_biUnion_support D A (le_of_eq hAcard)
    have hsub : (A.biUnion (fun x => (D.query x).support)).card ≤ s := by
      calc
        (A.biUnion (fun x => (D.query x).support)).card ≤ (Finset.univ : Finset (Fin s)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = s := by simp
    omega
  let Uset : Finset (Finset (Fin s)) := Finset.powersetCard u (Finset.univ : Finset (Fin s))
  -- Upper bound on pairs `(x, U)` with `support(query x) ⊆ U` by summing over `U ∈ Uset`.
  have hperU : ∀ U ∈ Uset,
      ((Finset.univ : Finset (Fin m)).filter (fun x => (D.query x).support ⊆ U)).card ≤ u := by
    intro U hU
    have hUcard : U.card = u := (Finset.mem_powersetCard.mp hU).2
    by_contra hgt
    push Not at hgt
    have hle : u + 1 ≤
        ((Finset.univ : Finset (Fin m)).filter (fun x => (D.query x).support ⊆ U)).card := hgt
    rcases Finset.exists_subset_card_eq hle with ⟨A, hAsub, hAcard⟩
    have hAn : A.card ≤ n := by omega
    have hhall := detScheme_card_le_card_biUnion_support D A hAn
    have hbiU : A.biUnion (fun x => (D.query x).support) ⊆ U := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨x, hxA, hix⟩
      have hxfilt := hAsub hxA
      exact (Finset.mem_filter.mp hxfilt).2 hix
    have hbiCard : (A.biUnion (fun x => (D.query x).support)).card ≤ u := by
      rw [← hUcard]
      exact Finset.card_le_card hbiU
    omega
  -- Lower bound on pairs `(x, U)` for each `x : Fin m` by extending `support(query x)` to size `K`.
  have hperX : ∀ x : Fin m,
      Nat.choose (s - K) (u - K) ≤
        (Uset.filter (fun U => (D.query x).support ⊆ U)).card := by
    intro x
    have hKs : K ≤ (Finset.univ : Finset (Fin s)).card := by
      simp only [Finset.card_fin]; omega
    -- Extend `support(query x)` to a superset `E` of exact size `K`.
    have hex_ext : ∃ E : Finset (Fin s), (D.query x).support ⊆ E ∧ E.card = K := by
      have hdiff_le : K - (D.query x).support.card ≤
          ((Finset.univ : Finset (Fin s)) \ (D.query x).support).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
        have := hK_supp x
        omega
      rcases Finset.exists_subset_card_eq hdiff_le with ⟨F, hFsub, hFcard⟩
      refine ⟨(D.query x).support ∪ F, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint (D.query x).support F := by
        rw [Finset.disjoint_right]
        intro i hiF hiS
        exact (Finset.mem_sdiff.mp (hFsub hiF)).2 hiS
      rw [Finset.card_union_of_disjoint hdisj, hFcard]
      have := hK_supp x
      omega
    rcases hex_ext with ⟨E, hsubE, hEcard⟩
    let compE : Finset (Fin s) := Finset.univ \ E
    have hcompCard : compE.card = s - K := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hEcard]
    let emb : Finset (Fin s) → Finset (Fin s) := fun W => E ∪ W
    have himg : (Finset.powersetCard (u - K) compE).image emb ⊆
        Uset.filter (fun U => (D.query x).support ⊆ U) := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨W, hW, rfl⟩
      rcases Finset.mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
      have hdisj : Disjoint E W := by
        rw [Finset.disjoint_right]
        intro i hiW hiE
        exact (Finset.mem_sdiff.mp (hWsub hiW)).2 hiE
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hEcard, hWcard]; omega
      · exact Finset.Subset.trans hsubE Finset.subset_union_left
    have hinjOn : Set.InjOn emb (Finset.powersetCard (u - K) compE : Set (Finset (Fin s))) := by
      intro W₁ hW₁ W₂ hW₂ hEq
      have hsub₁ := (Finset.mem_powersetCard.mp hW₁).1
      have hsub₂ := (Finset.mem_powersetCard.mp hW₂).1
      have hEq' : E ∪ W₁ = E ∪ W₂ := hEq
      ext i
      constructor
      · intro hi
        have hiNotE : i ∉ E := (Finset.mem_sdiff.mp (hsub₁ hi)).2
        have hiU : i ∈ E ∪ W₂ := by
          rw [← hEq']; exact Finset.mem_union_right E hi
        exact (Finset.mem_union.mp hiU).resolve_left hiNotE
      · intro hi
        have hiNotE : i ∉ E := (Finset.mem_sdiff.mp (hsub₂ hi)).2
        have hiU : i ∈ E ∪ W₁ := by
          rw [hEq']; exact Finset.mem_union_right E hi
        exact (Finset.mem_union.mp hiU).resolve_left hiNotE
    calc
      Nat.choose (s - K) (u - K)
        = (Finset.powersetCard (u - K) compE).card := by
            rw [Finset.card_powersetCard, hcompCard]
      _ = ((Finset.powersetCard (u - K) compE).image emb).card :=
            (Finset.card_image_of_injOn hinjOn).symm
      _ ≤ (Uset.filter (fun U => (D.query x).support ⊆ U)).card :=
            Finset.card_le_card himg
  -- Double-count pairs `(x, U)`.
  have hdouble :
      m * Nat.choose (s - K) (u - K) ≤ u * Nat.choose s u := by
    have hL : m * Nat.choose (s - K) (u - K) ≤
        ∑ x : Fin m, (Uset.filter (fun U => (D.query x).support ⊆ U)).card := by
      calc
        m * Nat.choose (s - K) (u - K) = ∑ _x : Fin m, Nat.choose (s - K) (u - K) := by
          simp
        _ ≤ ∑ x : Fin m, (Uset.filter (fun U => (D.query x).support ⊆ U)).card :=
          Finset.sum_le_sum (fun x _ => hperX x)
    have hswap :
        (∑ x : Fin m, (Uset.filter (fun U => (D.query x).support ⊆ U)).card) =
        ∑ U ∈ Uset, ((Finset.univ : Finset (Fin m)).filter (fun x => (D.query x).support ⊆ U)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hR : (∑ U ∈ Uset,
        ((Finset.univ : Finset (Fin m)).filter (fun x => (D.query x).support ⊆ U)).card) ≤
        u * Nat.choose s u := by
      calc
        (∑ U ∈ Uset,
            ((Finset.univ : Finset (Fin m)).filter (fun x => (D.query x).support ⊆ U)).card)
          ≤ ∑ _U ∈ Uset, u := Finset.sum_le_sum hperU
        _ = Uset.card * u := by simp
        _ = u * Nat.choose s u := by
            rw [Finset.card_powersetCard, Finset.card_fin, mul_comm]
    omega
  -- Cancel the positive factor `Nat.choose (s - K) (u - K)`.
  have hpos : 0 < Nat.choose (s - K) (u - K) := Nat.choose_pos (by omega)
  have hmul : (m * u.descFactorial K) * Nat.choose (s - K) (u - K) ≤
      (u * s.descFactorial K) * Nat.choose (s - K) (u - K) := by
    calc
      (m * u.descFactorial K) * Nat.choose (s - K) (u - K)
        = (m * Nat.choose (s - K) (u - K)) * u.descFactorial K := by ring
      _ ≤ (u * Nat.choose s u) * u.descFactorial K :=
          Nat.mul_le_mul_right _ hdouble
      _ = u * (Nat.choose s u * u.descFactorial K) := by ring
      _ = u * (s.descFactorial K * Nat.choose (s - K) (u - K)) := by
          rw [choose_mul_descFactorial_of_le hKu]
      _ = (u * s.descFactorial K) * Nat.choose (s - K) (u - K) := by ring
  have hdesc : m * u.descFactorial K ≤ u * s.descFactorial K :=
    Nat.le_of_mul_le_mul_right hmul hpos
  have huK : u - K + 1 = n - K := by omega
  calc
    m * (n - K) ^ K = m * (u - K + 1) ^ K := by rw [huK]
    _ ≤ m * u.descFactorial K := Nat.mul_le_mul_left m (pow_le_descFactorial hKu)
    _ ≤ u * s.descFactorial K := hdesc
    _ ≤ (n - 1) * s ^ K := Nat.mul_le_mul_left (n - 1) (descFactorial_le_pow s K)

/-- **Deterministic Adaptive `t`-Probe `n`-Dependent Lower Bound (`det_adaptive_tprobe_n_lb`):**
For any `DetBitprobeScheme m n s t` with `2 ^ t - 1 < n ≤ m`,
`m * (n - (2 ^ t - 1)) ^ (2 ^ t - 1) ≤ (n - 1) * s ^ (2 ^ t - 1)`
(hence `s = Ω(n * (m / n)^{1 / (2^t - 1)})`). -/
theorem det_adaptive_tprobe_n_lb {m n s t : Nat}
    (D : DetBitprobeScheme m n s t) (hK : 2 ^ t - 1 < n) (hnm : n ≤ m) :
    m * (n - (2 ^ t - 1)) ^ (2 ^ t - 1) ≤ (n - 1) * s ^ (2 ^ t - 1) := by
  refine detScheme_support_bound_lb D ?_ hK hnm
  intro x
  have h1 := (D.query x).card_support_le_pow_depth
  have h2 : 2 ^ (D.query x).depth ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (D.depth_le x)
  omega

/-- **Deterministic Non-Adaptive `t`-Probe `n`-Dependent Lower Bound
(`det_nonadaptive_tprobe_n_lb`):**
For any `DetNonAdaptiveBitprobeScheme m n s t` with `t < n ≤ m`,
`m * (n - t) ^ t ≤ (n - 1) * s ^ t` (hence `s = Ω(n * (m / n)^{1 / t})`). -/
theorem det_nonadaptive_tprobe_n_lb {m n s t : Nat}
    (D : DetNonAdaptiveBitprobeScheme m n s t) (ht : t < n) (hnm : n ≤ m) :
    m * (n - t) ^ t ≤ (n - 1) * s ^ t := by
  refine detScheme_support_bound_lb D.toDetBitprobeScheme ?_ ht hnm
  intro x
  calc
    (D.toDetBitprobeScheme.query x).support.card
      ≤ (D.query x).support.card := Finset.card_le_card (D.query x).toTree_support_subset
    _ ≤ t := (D.query x).card_support_le

/-- Fixed-depth full binary bitprobe tree of exact depth `d` over `Option (Fin s)` (`none` pads
short branches), used to count all adaptive depth-`≤ t` decision trees. -/
inductive FullBitprobeTree (s : Nat) : Nat → Type where
  | leaf (ans : Bool) : FullBitprobeTree s 0
  | node {d : Nat} (idx : Option (Fin s))
      (onFalse onTrue : FullBitprobeTree s d) : FullBitprobeTree s (d + 1)
  deriving DecidableEq

/-- Evaluate a `FullBitprobeTree s d` on table `T : Fin s → Bool` (`none` branches right/left
identically when padding a leaf). -/
def FullBitprobeTree.eval {s : Nat} (T : Fin s → Bool) :
    ∀ {d : Nat}, FullBitprobeTree s d → Bool
  | 0, .leaf b => b
  | _ + 1, .node none l _ => l.eval T
  | _ + 1, .node (some idx) l r => if T idx then r.eval T else l.eval T

/-- Pad any `BitprobeTree s` of depth `≤ d` into a `FullBitprobeTree s d`. -/
def BitprobeTree.padToFull {s : Nat} :
    ∀ (d : Nat) (tr : BitprobeTree s), tr.depth ≤ d → FullBitprobeTree s d
  | 0, .leaf b, _ => .leaf b
  | 0, .probe _ _ _, h => by simp [BitprobeTree.depth] at h
  | d + 1, .leaf b, _ =>
      let sub := BitprobeTree.padToFull d (.leaf b) (by simp [BitprobeTree.depth])
      .node none sub sub
  | d + 1, .probe idx l r, h =>
      have hl : l.depth ≤ d := by
        simp [BitprobeTree.depth] at h; omega
      have hr : r.depth ≤ d := by
        simp [BitprobeTree.depth] at h; omega
      .node (some idx) (BitprobeTree.padToFull d l hl) (BitprobeTree.padToFull d r hr)

/-- Padding a `BitprobeTree s` preserves its evaluation on every table `T`. -/
theorem BitprobeTree.padToFull_eval {s : Nat} :
    ∀ (d : Nat) (tr : BitprobeTree s) (h : tr.depth ≤ d) (T : Fin s → Bool),
      (tr.padToFull d h).eval T = tr.eval T
  | 0, .leaf b, _, _ => rfl
  | 0, .probe _ _ _, h, _ => by simp [BitprobeTree.depth] at h
  | d + 1, .leaf b, _, T => by
      simp only [BitprobeTree.padToFull, FullBitprobeTree.eval]
      exact BitprobeTree.padToFull_eval d (.leaf b) (by simp [BitprobeTree.depth]) T
  | d + 1, .probe idx l r, h, T => by
      have hl : l.depth ≤ d := by simp [BitprobeTree.depth] at h; omega
      have hr : r.depth ≤ d := by simp [BitprobeTree.depth] at h; omega
      simp only [BitprobeTree.padToFull, FullBitprobeTree.eval, BitprobeTree.eval]
      rw [BitprobeTree.padToFull_eval d l hl T, BitprobeTree.padToFull_eval d r hr T]

-- Finite type instance on `FullBitprobeTree s d` by structural induction on depth `d`.
noncomputable instance instFintypeFullBitprobeTree (s : Nat) :
    ∀ d : Nat, Fintype (FullBitprobeTree s d)
  | 0 => Fintype.ofEquiv Bool
      { toFun := .leaf
        invFun := fun t => match t with | .leaf b => b
        left_inv := fun _ => rfl
        right_inv := fun t => by cases t; rfl }
  | d + 1 =>
      letI := instFintypeFullBitprobeTree s d
      Fintype.ofEquiv (Option (Fin s) × FullBitprobeTree s d × FullBitprobeTree s d)
        { toFun := fun p => .node p.1 p.2.1 p.2.2
          invFun := fun t => match t with | .node i l r => (i, l, r)
          left_inv := fun _ => rfl
          right_inv := fun t => by cases t; rfl }

/-- Exact cardinality of `FullBitprobeTree s d`: `(s + 1) ^ (2 ^ d - 1) * 2 ^ (2 ^ d)`. -/
theorem card_fullBitprobeTree (s d : Nat) :
    Fintype.card (FullBitprobeTree s d) = (s + 1) ^ (2 ^ d - 1) * 2 ^ (2 ^ d) := by
  induction d with
  | zero =>
      have e : FullBitprobeTree s 0 ≃ Bool :=
        { toFun := fun t => match t with | .leaf b => b
          invFun := .leaf
          left_inv := fun t => by cases t; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
      simp
  | succ d ih =>
      have e : FullBitprobeTree s (d + 1) ≃
          Option (Fin s) × FullBitprobeTree s d × FullBitprobeTree s d :=
        { toFun := fun t => match t with | .node i l r => (i, l, r)
          invFun := fun p => .node p.1 p.2.1 p.2.2
          left_inv := fun t => by cases t; rfl
          right_inv := fun _ => rfl }
      have hcard : Fintype.card (FullBitprobeTree s (d + 1)) =
          (s + 1) * (Fintype.card (FullBitprobeTree s d) * Fintype.card (FullBitprobeTree s d)) := by
        rw [Fintype.card_congr e]
        simp [Fintype.card_prod, Fintype.card_option]
      rw [hcard, ih]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hexp1 : 1 + (2 ^ d - 1) + (2 ^ d - 1) = 2 ^ (d + 1) - 1 := by
        rw [Nat.pow_succ]; omega
      have hexp2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by
        rw [Nat.pow_succ]; omega
      calc
        (s + 1) * (((s + 1) ^ (2 ^ d - 1) * 2 ^ (2 ^ d)) *
            ((s + 1) ^ (2 ^ d - 1) * 2 ^ (2 ^ d)))
          = ((s + 1) ^ 1 * (s + 1) ^ (2 ^ d - 1) * (s + 1) ^ (2 ^ d - 1)) *
              (2 ^ (2 ^ d) * 2 ^ (2 ^ d)) := by ring
        _ = (s + 1) ^ (1 + (2 ^ d - 1) + (2 ^ d - 1)) * 2 ^ (2 ^ d + 2 ^ d) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        _ = (s + 1) ^ (2 ^ (d + 1) - 1) * 2 ^ (2 ^ (d + 1)) := by
              rw [hexp1, hexp2]

/-- **Deterministic Adaptive `t`-Probe Tree-Counting Lower Bound (`det_adaptive_tprobe_tree_lb`):**
For EVERY `DetBitprobeScheme m n s t` with `1 ≤ n` (even `n = 1`),
`m ≤ (s + 1) ^ (2 ^ t - 1) * 2 ^ (2 ^ t)` (hence `s = Ω_t(m^{1 / (2 ^ t - 1)})`). -/
theorem det_adaptive_tprobe_tree_lb {m n s t : Nat}
    (D : DetBitprobeScheme m n s t) (hn : 1 ≤ n) :
    m ≤ (s + 1) ^ (2 ^ t - 1) * 2 ^ (2 ^ t) := by
  let enc : Fin m → FullBitprobeTree s t :=
    fun x => (D.query x).padToFull t (D.depth_le x)
  have hinj : Function.Injective enc := by
    intro x y hEq
    by_contra hne
    have h1 := BitprobeTree.padToFull_eval t (D.query x) (D.depth_le x)
      (D.store (singletonBoundedSubset hn x))
    have h2 := BitprobeTree.padToFull_eval t (D.query y) (D.depth_le y)
      (D.store (singletonBoundedSubset hn x))
    have htree : (D.query x).padToFull t (D.depth_le x) =
        (D.query y).padToFull t (D.depth_le y) := hEq
    rw [htree] at h1
    have h3 : (D.query x).eval (D.store (singletonBoundedSubset hn x)) =
        (D.query y).eval (D.store (singletonBoundedSubset hn x)) := by
      rw [← h1, h2]
    rw [D.correct, D.correct] at h3
    simp [singletonBoundedSubset, Ne.symm hne] at h3
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fin, card_fullBitprobeTree] at hcard
  exact hcard

/-- **Deterministic Non-Adaptive `t`-Probe Tree-Counting Lower Bound
(`det_nonadaptive_tprobe_tree_lb`):**
For EVERY `DetNonAdaptiveBitprobeScheme m n s t` with `1 ≤ n` (even `n = 1`),
`m ≤ s ^ t * 2 ^ (2 ^ t)` (hence `s = Ω_t(m^{1 / t})`). -/
theorem det_nonadaptive_tprobe_tree_lb {m n s t : Nat}
    (D : DetNonAdaptiveBitprobeScheme m n s t) (hn : 1 ≤ n) :
    m ≤ s ^ t * 2 ^ (2 ^ t) := by
  let enc : Fin m → (Fin t → Fin s) × ((Fin t → Bool) → Bool) :=
    fun x => ((D.query x).probes, (D.query x).truthTable)
  have hinj : Function.Injective enc := by
    intro x y hEq
    by_contra hne
    have hp : (D.query x).probes = (D.query y).probes := congrArg Prod.fst hEq
    have hf : (D.query x).truthTable = (D.query y).truthTable := congrArg Prod.snd hEq
    have h1 := D.correct (singletonBoundedSubset hn x) x
    have h2 := D.correct (singletonBoundedSubset hn x) y
    have h3 : (D.query x).eval (D.store (singletonBoundedSubset hn x)) =
        (D.query y).eval (D.store (singletonBoundedSubset hn x)) := by
      simp only [NonAdaptiveQuery.eval, hp, hf]
    rw [h1, h2] at h3
    simp [singletonBoundedSubset, Ne.symm hne] at h3
  have hcard := Fintype.card_le_of_injective enc hinj
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool] using hcard

end DeterministicTProbeLowerBounds

end PNP.BMRS02BitprobeMembershipCore
