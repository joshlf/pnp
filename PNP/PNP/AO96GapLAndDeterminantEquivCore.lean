/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allender–Ogihara (1996): Counting Logspace (`#L`, `GapL`), Ring Closures, and `GapL = {det}`

Formalizes the foundational algebraic and structural framework of Eric Allender & Mitsunori
Ogihara, *Relationships among `PL`, `#L`, and the Determinant*, *RAIRO - Theoretical Informatics
and Applications* 30(1):1–21 (1996, `doi:10.1051/ita/1996300100011`; conference version: *9th IEEE
Structure in Complexity Theory Conference (SCT '94)*, pp. 267–278,
`doi:10.1109/sct.1994.315797`):

1. **Concrete Layered Counting and Signed DAGs (`Section 1`):**
   Defines strictly forward-ordered `CountingDAG` (nonnegative edge multiplicities) and `SignedDAG`
   (`ℤ`-weighted edges) with memoized topological-order DP semantics `pathSum` (evaluating in
   quadratic time rather than exponential path enumeration) and uniqueness characterization
   `dp_eq_unique`.

2. **Polynomial-Size DAG Templates and Logspace Counting Classes (`Section 2`):**
   Defines local input-bit edge templates (`CountingDAGTemplate`, `SignedDAGTemplate`), polynomial
   growth bounds (`PolyBound`), and concrete complexity classes `InSharpL` (`#L`), `InGapL`
   (`GapL`), `InNL`, `InCoNL`, `InCeqL`, `InCoCeqL`, `InModkL`, and `InPL`.

3. **Double-Cover Equivalence (`Section 3`):**
   Proves `inGapL_iff_signedDAGTemplate` via double-cover sign tracking (`(v, +)` / `(v, -)`),
   parallel addition (`addTemplate`), negation (`negTemplate`), and subtraction (`subTemplate`).
   Full ring, polynomial-sum/product, and exponential magnitude closures of `GapL` are built on top
   of this module in `PNP.AO96PLBooleanClosureAndHierarchyCore`.

4. **`GapL ≤ det` Acyclic `(I - A)` Minor Identity (`Section 4`):**
   Proves that for every strictly forward `SignedDAG` `G` on `V` vertices,
   `G.pathSum = (-1) ^ (V - 1) * (G.pathDetMatrix).det`, where `G.pathDetMatrix` deletes row
   `V - 1` and column `0` of `I - A_G`.

5. **Mahajan–Vinay Clow-Sequence Signed DAG & Involution (`Section 5`):**
   Constructs the `O(n^3)`-vertex layered `SignedDAG` `clowDAG M` for every `n × n` integer matrix
   `M`, proves exact correspondence between DAG paths and clow sequences
   (`clowDAG_pathSum_eq_sum_clowSeq`), and proves the sign-reversing involution cancelling all
   non-permutation clow sequences (`clow_involution_cancels_non_cycle_covers`). The cycle-cover
   determinant bijection (`clowDAG_pathSum_eq_det`) and bit-level `det ∈ GapL` theorem
   (`det_in_gapL`) are completed in `PNP.AO96PLBooleanClosureAndHierarchyCore`.
-/

namespace PNP.AO96GapLAndDeterminantEquiv

open scoped BigOperators
open Matrix

/-! ## Section 1: Concrete Layered Counting and Signed DAGs -/

/-- A strictly forward-ordered counting DAG on `numVerts` vertices (`0` = source,
`numVerts - 1` = sink) with nonnegative integer edge multiplicities `weight u v : ℕ`
satisfying `weight u v ≠ 0 → u.val < v.val`. -/
structure CountingDAG where
  -- Number of vertices (at least `1`).
  numVerts : ℕ
  -- Proof that the vertex set is nonempty.
  hPos : 1 ≤ numVerts
  -- Nonnegative integer multiplicity of directed edge `(u, v)`.
  weight : Fin numVerts → Fin numVerts → ℕ
  -- Strict topological ordering: nonzero edges strictly increase vertex index.
  hForward : ∀ u v, weight u v ≠ 0 → u.val < v.val

/-- Unit-weight predicate for a `CountingDAG`: every edge multiplicity is in `{0, 1}`. -/
def CountingDAG.IsUnit (G : CountingDAG) : Prop :=
  ∀ u v, G.weight u v ≤ 1

/-- Accumulates `∑_{u < k} dp(u) * G.weight u v` from the reversed DP table
`[dp (k - 1), ..., dp 0]` in a single linear pass over `ℕ`. -/
def CountingDAG.dpRevFold (G : CountingDAG) (v : Fin G.numVerts) : List ℕ → ℕ
  | [] => 0
  | val :: rest =>
      let u := rest.length
      (if hu : u < G.numVerts then val * G.weight ⟨u, hu⟩ v else 0) +
        G.dpRevFold v rest

/-- Builds the reversed memoized DP table `[dp (k - 1), ..., dp 0]` of length `k`
in forward topological order. -/
def CountingDAG.dpRevTable (G : CountingDAG) : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | k + 2 =>
      let prev := G.dpRevTable (k + 1)
      let nextVal :=
        if hk : k + 1 < G.numVerts then G.dpRevFold ⟨k + 1, hk⟩ prev else 0
      nextVal :: prev

/-- Dynamic-programming path count from source `0` to vertex index `k`. -/
def CountingDAG.dp (G : CountingDAG) (k : ℕ) : ℕ :=
  (G.dpRevTable (k + 1)).headD 0

/-- Exact path count of `G` from source `0` to sink `numVerts - 1`, evaluated via
the memoized table `dpRevTable`. -/
def CountingDAG.pathSum (G : CountingDAG) : ℕ :=
  (G.dpRevTable G.numVerts).headD 0

/-- The reversed DP table `dpRevTable G k` has length exactly `k`. -/
@[simp] theorem CountingDAG.dpRevTable_length (G : CountingDAG) :
    ∀ k : ℕ, (G.dpRevTable k).length = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      simp only [CountingDAG.dpRevTable, List.length_cons]
      exact congrArg Nat.succ (G.dpRevTable_length (k + 1))

/-- Base case: the DP path count at the source vertex `0` is `1`. -/
@[simp] theorem CountingDAG.dp_zero (G : CountingDAG) : G.dp 0 = 1 := rfl

/-- `pathSum G` equals `G.dp (G.numVerts - 1)`. -/
theorem CountingDAG.pathSum_eq_dp (G : CountingDAG) :
    G.pathSum = G.dp (G.numVerts - 1) := by
  dsimp only [CountingDAG.pathSum, CountingDAG.dp]
  have h : G.numVerts - 1 + 1 = G.numVerts := Nat.sub_add_cancel G.hPos
  rw [h]

/-- `dpRevTable G (k + 1)` splits as `G.dp k :: G.dpRevTable k`. -/
theorem CountingDAG.dpRevTable_succ (G : CountingDAG) :
    ∀ k : ℕ, G.dpRevTable (k + 1) = G.dp k :: G.dpRevTable k
  | 0 => rfl
  | _ + 1 => rfl

/-- The linear fold `dpRevFold` over `dpRevTable G k` equals the `Fin k` sum of `G.dp u * G.weight u v`. -/
theorem CountingDAG.dpRevFold_dpRevTable (G : CountingDAG) (v : Fin G.numVerts) :
    ∀ k : ℕ,
      G.dpRevFold v (G.dpRevTable k) =
        ∑ u : Fin k, if hu : u.val < G.numVerts then G.dp u.val * G.weight ⟨u.val, hu⟩ v else 0
  | 0 => by simp [CountingDAG.dpRevTable, CountingDAG.dpRevFold]
  | k + 1 => by
      rw [G.dpRevTable_succ k, CountingDAG.dpRevFold, G.dpRevTable_length k,
        G.dpRevFold_dpRevTable v k, Fin.sum_univ_castSucc, add_comm]
      rfl

/-- Recurrence for `CountingDAG.dp` at any nonzero vertex `v`: sums over all `u : Fin G.numVerts`. -/
theorem CountingDAG.dp_eq_sum_univ (G : CountingDAG) (v : Fin G.numVerts) (hv : 0 < v.val) :
    G.dp v.val = ∑ u : Fin G.numVerts, G.dp u.val * G.weight u v := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hkv : k + 1 < G.numVerts := by have := v.isLt; omega
  have hv_eq : (⟨k + 1, hkv⟩ : Fin G.numVerts) = v := Fin.ext hk.symm
  have hstep : G.dp (k + 1) = G.dpRevFold ⟨k + 1, hkv⟩ (G.dpRevTable (k + 1)) := by
    simp [CountingDAG.dp, CountingDAG.dpRevTable, hkv]
  rw [hk, hstep, hv_eq, G.dpRevFold_dpRevTable v (k + 1)]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun u : Fin G.numVerts => u.val < k + 1))
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ _ u₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _
      refine ⟨⟨b.val, lt_trans b.isLt hkv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, ?_⟩
      exact Fin.ext rfl
    · intro u hu
      have hlt : u.val < G.numVerts := u.isLt
      simp only [hlt, ↓reduceDIte]
  · intro u _ hu
    have hge : v.val ≤ u.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      omega
    have hw : G.weight u v = 0 := by
      by_contra hne
      have := G.hForward u v hne
      omega
    simp [hw]

/-- Uniqueness principle for `CountingDAG.dp`: any vertex valuation satisfying the source base case
`f 0 = 1` and topological recurrence agrees identically with `G.dp`. -/
theorem CountingDAG.dp_eq_unique (G : CountingDAG) (f : Fin G.numVerts → ℕ)
    (h0 : f ⟨0, G.hPos⟩ = 1)
    (hstep : ∀ v : Fin G.numVerts, 0 < v.val →
      f v = ∑ u : Fin G.numVerts, f u * G.weight u v) :
    ∀ v : Fin G.numVerts, G.dp v.val = f v := by
  intro v
  suffices h : ∀ k (hk : k < G.numVerts), G.dp k = f ⟨k, hk⟩ from h v.val v.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      cases k with
      | zero => exact h0.symm
      | succ m =>
          rw [G.dp_eq_sum_univ ⟨m + 1, hk⟩ (Nat.succ_pos m), hstep ⟨m + 1, hk⟩ (Nat.succ_pos m)]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hlt : u.val < m + 1
          · rw [ih u.val hlt u.isLt]
          · have hw : G.weight u ⟨m + 1, hk⟩ = 0 := by
              by_contra hne
              have := G.hForward u ⟨m + 1, hk⟩ hne
              dsimp only at this; omega
            simp [hw]

/-- A strictly forward-ordered signed DAG (algebraic branching program) on `numVerts`
vertices (`0` = source, `numVerts - 1` = sink) with integer edge weights `weight u v : ℤ`
satisfying `weight u v ≠ 0 → u.val < v.val`. -/
structure SignedDAG where
  -- Number of vertices (at least `1`).
  numVerts : ℕ
  -- Proof that the vertex set is nonempty.
  hPos : 1 ≤ numVerts
  -- Integer weight of directed edge `(u, v)`.
  weight : Fin numVerts → Fin numVerts → ℤ
  -- Strict topological ordering: nonzero edges strictly increase vertex index.
  hForward : ∀ u v, weight u v ≠ 0 → u.val < v.val

/-- Unit-weight predicate for a `SignedDAG`: every edge weight lies in `{-1, 0, 1}`. -/
def SignedDAG.IsUnit (G : SignedDAG) : Prop :=
  ∀ u v, |G.weight u v| ≤ 1

/-- Accumulates `∑_{u < k} dp(u) * G.weight u v` from the reversed DP table
`[dp (k - 1), ..., dp 0]` in a single linear pass over `ℤ`. -/
def SignedDAG.dpRevFold (G : SignedDAG) (v : Fin G.numVerts) : List ℤ → ℤ
  | [] => 0
  | val :: rest =>
      let u := rest.length
      (if hu : u < G.numVerts then val * G.weight ⟨u, hu⟩ v else 0) +
        G.dpRevFold v rest

/-- Builds the reversed memoized DP table `[dp (k - 1), ..., dp 0]` of length `k`
in forward topological order. -/
def SignedDAG.dpRevTable (G : SignedDAG) : ℕ → List ℤ
  | 0 => []
  | 1 => [1]
  | k + 2 =>
      let prev := G.dpRevTable (k + 1)
      let nextVal :=
        if hk : k + 1 < G.numVerts then G.dpRevFold ⟨k + 1, hk⟩ prev else 0
      nextVal :: prev

/-- Dynamic-programming weighted path sum from source `0` to vertex index `k`. -/
def SignedDAG.dp (G : SignedDAG) (k : ℕ) : ℤ :=
  (G.dpRevTable (k + 1)).headD 0

/-- Exact weighted path sum of `G` from source `0` to sink `numVerts - 1`, evaluated via
the memoized table `dpRevTable`. -/
def SignedDAG.pathSum (G : SignedDAG) : ℤ :=
  (G.dpRevTable G.numVerts).headD 0

/-- The reversed DP table `dpRevTable G k` has length exactly `k`. -/
@[simp] theorem SignedDAG.dpRevTable_length (G : SignedDAG) :
    ∀ k : ℕ, (G.dpRevTable k).length = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      simp only [SignedDAG.dpRevTable, List.length_cons]
      exact congrArg Nat.succ (G.dpRevTable_length (k + 1))

/-- Base case: the weighted DP path sum at the source vertex `0` is `1`. -/
@[simp] theorem SignedDAG.dp_zero (G : SignedDAG) : G.dp 0 = 1 := rfl

/-- `pathSum G` equals `G.dp (G.numVerts - 1)`. -/
theorem SignedDAG.pathSum_eq_dp (G : SignedDAG) :
    G.pathSum = G.dp (G.numVerts - 1) := by
  dsimp only [SignedDAG.pathSum, SignedDAG.dp]
  have h : G.numVerts - 1 + 1 = G.numVerts := Nat.sub_add_cancel G.hPos
  rw [h]

/-- `dpRevTable G (k + 1)` splits as `G.dp k :: G.dpRevTable k`. -/
theorem SignedDAG.dpRevTable_succ (G : SignedDAG) :
    ∀ k : ℕ, G.dpRevTable (k + 1) = G.dp k :: G.dpRevTable k
  | 0 => rfl
  | _ + 1 => rfl

/-- The linear fold `dpRevFold` over `dpRevTable G k` equals the `Fin k` sum of `G.dp u * G.weight u v`. -/
theorem SignedDAG.dpRevFold_dpRevTable (G : SignedDAG) (v : Fin G.numVerts) :
    ∀ k : ℕ,
      G.dpRevFold v (G.dpRevTable k) =
        ∑ u : Fin k, if hu : u.val < G.numVerts then G.dp u.val * G.weight ⟨u.val, hu⟩ v else 0
  | 0 => by simp [SignedDAG.dpRevTable, SignedDAG.dpRevFold]
  | k + 1 => by
      rw [G.dpRevTable_succ k, SignedDAG.dpRevFold, G.dpRevTable_length k,
        G.dpRevFold_dpRevTable v k, Fin.sum_univ_castSucc, add_comm]
      rfl

/-- Recurrence for `SignedDAG.dp` at any nonzero vertex `v`: sums over all `u : Fin G.numVerts`. -/
theorem SignedDAG.dp_eq_sum_univ (G : SignedDAG) (v : Fin G.numVerts) (hv : 0 < v.val) :
    G.dp v.val = ∑ u : Fin G.numVerts, G.dp u.val * G.weight u v := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hkv : k + 1 < G.numVerts := by have := v.isLt; omega
  have hv_eq : (⟨k + 1, hkv⟩ : Fin G.numVerts) = v := Fin.ext hk.symm
  have hstep : G.dp (k + 1) = G.dpRevFold ⟨k + 1, hkv⟩ (G.dpRevTable (k + 1)) := by
    simp [SignedDAG.dp, SignedDAG.dpRevTable, hkv]
  rw [hk, hstep, hv_eq, G.dpRevFold_dpRevTable v (k + 1)]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun u : Fin G.numVerts => u.val < k + 1))
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ _ u₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _
      refine ⟨⟨b.val, lt_trans b.isLt hkv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, ?_⟩
      exact Fin.ext rfl
    · intro u hu
      have hlt : u.val < G.numVerts := u.isLt
      simp only [hlt, ↓reduceDIte]
  · intro u _ hu
    have hge : v.val ≤ u.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      omega
    have hw : G.weight u v = 0 := by
      by_contra hne
      have := G.hForward u v hne
      omega
    simp [hw]

/-- Uniqueness principle for `SignedDAG.dp`: any `ℤ`-valued vertex function satisfying `f 0 = 1`
and the topological recurrence agrees identically with `G.dp`. -/
theorem SignedDAG.dp_eq_unique (G : SignedDAG) (f : Fin G.numVerts → ℤ)
    (h0 : f ⟨0, G.hPos⟩ = 1)
    (hstep : ∀ v : Fin G.numVerts, 0 < v.val →
      f v = ∑ u : Fin G.numVerts, f u * G.weight u v) :
    ∀ v : Fin G.numVerts, G.dp v.val = f v := by
  intro v
  suffices h : ∀ k (hk : k < G.numVerts), G.dp k = f ⟨k, hk⟩ from h v.val v.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      cases k with
      | zero => exact h0.symm
      | succ m =>
          rw [G.dp_eq_sum_univ ⟨m + 1, hk⟩ (Nat.succ_pos m), hstep ⟨m + 1, hk⟩ (Nat.succ_pos m)]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hlt : u.val < m + 1
          · rw [ih u.val hlt u.isLt]
          · have hw : G.weight u ⟨m + 1, hk⟩ = 0 := by
              by_contra hne
              have := G.hForward u ⟨m + 1, hk⟩ hne
              dsimp only at this; omega
            simp [hw]

/-- Embeds a `CountingDAG` as a `SignedDAG` by casting edge multiplicities from `ℕ` to `ℤ`. -/
def CountingDAG.toSigned (G : CountingDAG) : SignedDAG where
  numVerts := G.numVerts
  hPos := G.hPos
  weight := fun u v => (G.weight u v : ℤ)
  hForward := fun u v h => G.hForward u v (Int.ofNat_ne_zero.mp h)

/-- Embedding a `CountingDAG` into `SignedDAG` preserves the exact path count. -/
theorem CountingDAG.pathSum_toSigned (G : CountingDAG) :
    G.toSigned.pathSum = (G.pathSum : ℤ) := by
  rw [SignedDAG.pathSum_eq_dp, CountingDAG.pathSum_eq_dp]
  have huniq : ∀ v : Fin G.numVerts, G.toSigned.dp v.val = (G.dp v.val : ℤ) := by
    refine G.toSigned.dp_eq_unique (fun v => (G.dp v.val : ℤ)) ?_ ?_
    · simp
    · intro v hv
      rw [G.dp_eq_sum_univ v hv]
      simp only [CountingDAG.toSigned]
      push_cast
      rfl
  exact huniq ⟨G.numVerts - 1, by have := G.hPos; omega⟩

/-! ## Section 2: Polynomial-Size DAG Templates and Logspace Counting Classes -/

/-- Local Boolean edge condition in a counting DAG template on `inN` input bits. -/
inductive DAGEdgeCond (inN : ℕ) : Type where
  -- Edge is never present (`0`).
  | constFalse
  -- Edge is unconditionally present (`1`).
  | constTrue
  -- Edge is present iff input bit `i` is `true`.
  | posBit (i : Fin inN)
  -- Edge is present iff input bit `i` is `false`.
  | negBit (i : Fin inN)
  deriving DecidableEq

/-- Evaluates a `DAGEdgeCond` on input bit-vector `x : Fin inN → Bool`. -/
def DAGEdgeCond.eval {inN : ℕ} (x : Fin inN → Bool) : DAGEdgeCond inN → Bool
  | .constFalse => false
  | .constTrue => true
  | .posBit i => x i
  | .negBit i => !(x i)

/-- `constFalse` always evaluates to `false`. -/
@[simp] theorem DAGEdgeCond.eval_constFalse {inN : ℕ} (x : Fin inN → Bool) :
    DAGEdgeCond.eval x .constFalse = false := rfl

/-- `constTrue` always evaluates to `true`. -/
@[simp] theorem DAGEdgeCond.eval_constTrue {inN : ℕ} (x : Fin inN → Bool) :
    DAGEdgeCond.eval x .constTrue = true := rfl

/-- Local `{-1, 0, 1}` edge condition in a signed DAG template on `inN` input bits. -/
structure SignedEdgeCond (inN : ℕ) : Type where
  -- Underlying Boolean edge-presence condition.
  cond : DAGEdgeCond inN
  -- Sign polarity: `false` evaluates to `+1`, `true` to `-1` whenever `cond` holds.
  negate : Bool := false
  deriving DecidableEq

/-- Evaluates a `SignedEdgeCond` on input bit-vector `x : Fin inN → Bool` into `{-1, 0, 1}`. -/
def SignedEdgeCond.eval {inN : ℕ} (x : Fin inN → Bool) (e : SignedEdgeCond inN) : ℤ :=
  if e.cond.eval x then (if e.negate then -1 else 1) else 0

/-- A `SignedEdgeCond` with `constFalse` condition evaluates to `0`. -/
@[simp] theorem SignedEdgeCond.eval_constFalse {inN : ℕ} (x : Fin inN → Bool) (b : Bool) :
    SignedEdgeCond.eval x ⟨.constFalse, b⟩ = 0 := rfl

/-- A `SignedEdgeCond` with `constTrue` and `negate = false` evaluates to `1`. -/
@[simp] theorem SignedEdgeCond.eval_constTrue_pos {inN : ℕ} (x : Fin inN → Bool) :
    SignedEdgeCond.eval x ⟨.constTrue, false⟩ = 1 := rfl

/-- A `SignedEdgeCond` with `constTrue` and `negate = true` evaluates to `-1`. -/
@[simp] theorem SignedEdgeCond.eval_constTrue_neg {inN : ℕ} (x : Fin inN → Bool) :
    SignedEdgeCond.eval x ⟨.constTrue, true⟩ = -1 := rfl

/-- Every `SignedEdgeCond` evaluates to an integer of absolute value at most `1`. -/
theorem SignedEdgeCond.abs_eval_le_one {inN : ℕ} (x : Fin inN → Bool) (e : SignedEdgeCond inN) :
    |e.eval x| ≤ 1 := by
  dsimp only [SignedEdgeCond.eval]
  split_ifs <;> norm_num

/-- A strictly forward-ordered counting DAG template parameterized by `inN` input bits. -/
structure CountingDAGTemplate (inN : ℕ) where
  -- Number of vertices (at least `1`).
  numVerts : ℕ
  -- Proof that the vertex set is nonempty.
  hPos : 1 ≤ numVerts
  -- Local input-bit edge condition for each pair `(u, v)`.
  edge : Fin numVerts → Fin numVerts → DAGEdgeCond inN
  -- Strict topological ordering: non-`constFalse` edges strictly increase vertex index.
  hForward : ∀ u v, edge u v ≠ .constFalse → u.val < v.val

/-- Instantiates a `CountingDAGTemplate` on input `x` as a unit-weight `CountingDAG`. -/
def CountingDAGTemplate.evalDAG {inN : ℕ} (T : CountingDAGTemplate inN)
    (x : Fin inN → Bool) : CountingDAG where
  numVerts := T.numVerts
  hPos := T.hPos
  weight := fun u v => if (T.edge u v).eval x then 1 else 0
  hForward := fun u v hw => by
    apply T.hForward u v
    intro hc
    rw [hc] at hw
    simp [DAGEdgeCond.eval] at hw

/-- Evaluates the exact path count of `CountingDAGTemplate` `T` on input `x`. -/
def CountingDAGTemplate.evalPathSum {inN : ℕ} (T : CountingDAGTemplate inN)
    (x : Fin inN → Bool) : ℕ :=
  (T.evalDAG x).pathSum

/-- Every instantiated `CountingDAGTemplate` is unit-weight. -/
theorem CountingDAGTemplate.evalDAG_isUnit {inN : ℕ} (T : CountingDAGTemplate inN)
    (x : Fin inN → Bool) : (T.evalDAG x).IsUnit := by
  intro u v
  dsimp only [CountingDAGTemplate.evalDAG]
  split_ifs <;> omega

/-- A strictly forward-ordered signed DAG template parameterized by `inN` input bits. -/
structure SignedDAGTemplate (inN : ℕ) where
  -- Number of vertices (at least `1`).
  numVerts : ℕ
  -- Proof that the vertex set is nonempty.
  hPos : 1 ≤ numVerts
  -- Local signed `{-1, 0, 1}` edge condition for each pair `(u, v)`.
  edge : Fin numVerts → Fin numVerts → SignedEdgeCond inN
  -- Strict topological ordering: edges with non-`constFalse` condition strictly increase index.
  hForward : ∀ u v, (edge u v).cond ≠ .constFalse → u.val < v.val

/-- Instantiates a `SignedDAGTemplate` on input `x` as a unit-weight `SignedDAG`. -/
def SignedDAGTemplate.evalDAG {inN : ℕ} (T : SignedDAGTemplate inN)
    (x : Fin inN → Bool) : SignedDAG where
  numVerts := T.numVerts
  hPos := T.hPos
  weight := fun u v => (T.edge u v).eval x
  hForward := fun u v hw => by
    apply T.hForward u v
    intro hc
    dsimp only [SignedEdgeCond.eval] at hw
    rw [hc] at hw
    simp [DAGEdgeCond.eval] at hw

/-- Evaluates the exact weighted path sum of `SignedDAGTemplate` `T` on input `x`. -/
def SignedDAGTemplate.evalPathSum {inN : ℕ} (T : SignedDAGTemplate inN)
    (x : Fin inN → Bool) : ℤ :=
  (T.evalDAG x).pathSum

/-- Every instantiated `SignedDAGTemplate` has unit weights `∈ {-1, 0, 1}`. -/
theorem SignedDAGTemplate.evalDAG_isUnit {inN : ℕ} (T : SignedDAGTemplate inN)
    (x : Fin inN → Bool) : (T.evalDAG x).IsUnit :=
  fun u v => SignedEdgeCond.abs_eval_le_one x (T.edge u v)

/-- Embeds a `CountingDAGTemplate` as a nonnegative `SignedDAGTemplate`. -/
def CountingDAGTemplate.toSigned {inN : ℕ} (T : CountingDAGTemplate inN) :
    SignedDAGTemplate inN where
  numVerts := T.numVerts
  hPos := T.hPos
  edge := fun u v => ⟨T.edge u v, false⟩
  hForward := T.hForward

/-- Embedding a `CountingDAGTemplate` into `SignedDAGTemplate` preserves path sums identically. -/
theorem CountingDAGTemplate.evalPathSum_toSigned {inN : ℕ} (T : CountingDAGTemplate inN)
    (x : Fin inN → Bool) :
    T.toSigned.evalPathSum x = (T.evalPathSum x : ℤ) := by
  have heq : T.toSigned.evalDAG x = (T.evalDAG x).toSigned := by
    cases T with
    | mk nV hP ed hF =>
      dsimp only [CountingDAGTemplate.toSigned, SignedDAGTemplate.evalDAG,
        CountingDAGTemplate.evalDAG, CountingDAG.toSigned]
      congr 1
      funext u v
      dsimp only [SignedEdgeCond.eval]
      cases (ed u v).eval x <;> rfl
  rw [SignedDAGTemplate.evalPathSum, heq, CountingDAG.pathSum_toSigned,
    CountingDAGTemplate.evalPathSum]

/-- Polynomial upper-bound predicate relative to input bit-length `inLen`:
`g n ≤ c * (inLen n + 2) ^ d` for all `n`. -/
def PolyBound (inLen g : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, g n ≤ c * (inLen n + 2) ^ d

/-- Every constant function satisfies `PolyBound`. -/
theorem polyBound_const (inLen : ℕ → ℕ) (C : ℕ) : PolyBound inLen (fun _ => C) :=
  ⟨C, 0, fun _ => by simp⟩

/-- Monotonicity of `PolyBound`: pointwise smaller functions remain polynomially bounded. -/
theorem polyBound_mono {inLen g h : ℕ → ℕ} (hle : ∀ n, g n ≤ h n) (hh : PolyBound inLen h) :
    PolyBound inLen g := by
  obtain ⟨c, d, hc⟩ := hh
  exact ⟨c, d, fun n => le_trans (hle n) (hc n)⟩

/-- Pointwise sum of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {inLen g h : ℕ → ℕ} (hg : PolyBound inLen g) (hh : PolyBound inLen h) :
    PolyBound inLen (fun n => g n + h n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hg
  obtain ⟨c₂, d₂, h₂⟩ := hh
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hb : 1 ≤ inLen n + 2 := by omega
  have hp1 : (inLen n + 2) ^ d₁ ≤ (inLen n + 2) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right hb (le_max_left _ _)
  have hp2 : (inLen n + 2) ^ d₂ ≤ (inLen n + 2) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right hb (le_max_right _ _)
  have h1' : g n ≤ c₁ * (inLen n + 2) ^ max d₁ d₂ := le_trans (h₁ n) (Nat.mul_le_mul_left _ hp1)
  have h2' : h n ≤ c₂ * (inLen n + 2) ^ max d₁ d₂ := le_trans (h₂ n) (Nat.mul_le_mul_left _ hp2)
  rw [Nat.add_mul]
  exact Nat.add_le_add h1' h2'

/-- Pointwise product of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_mul {inLen g h : ℕ → ℕ} (hg : PolyBound inLen g) (hh : PolyBound inLen h) :
    PolyBound inLen (fun n => g n * h n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hg
  obtain ⟨c₂, d₂, h₂⟩ := hh
  refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  calc g n * h n ≤ (c₁ * (inLen n + 2) ^ d₁) * (c₂ * (inLen n + 2) ^ d₂) :=
        Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * ((inLen n + 2) ^ d₁ * (inLen n + 2) ^ d₂) := by ring
    _ = (c₁ * c₂) * (inLen n + 2) ^ (d₁ + d₂) := by rw [pow_add]

/-- Concrete counting logspace class **`#L` (`InSharpL`)**: nonnegative integer functions realized
as path counts of a polynomial-size family of `CountingDAGTemplate`s. -/
def InSharpL (inLen : ℕ → ℕ) (f : (n : ℕ) → (Fin (inLen n) → Bool) → ℕ) : Prop :=
  ∃ T : (n : ℕ) → CountingDAGTemplate (inLen n),
    PolyBound inLen (fun n => (T n).numVerts) ∧
    ∀ n x, (T n).evalPathSum x = f n x

/-- Concrete **`GapL` (`InGapL`)**: integer functions representable as differences `g - h` of two
`#L` functions `g, h ∈ InSharpL`. -/
def InGapL (inLen : ℕ → ℕ) (f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ) : Prop :=
  ∃ g h : (n : ℕ) → (Fin (inLen n) → Bool) → ℕ,
    InSharpL inLen g ∧ InSharpL inLen h ∧
    ∀ n x, f n x = (g n x : ℤ) - (h n x : ℤ)

/-- Concrete **`NL` (`InNL`)**: languages decided by positivity `f n x > 0` of a `#L` function. -/
def InNL (inLen : ℕ → ℕ) (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) : Prop :=
  ∃ f, InSharpL inLen f ∧ ∀ n x, L n x ↔ 0 < f n x

/-- Concrete **`co-NL` (`InCoNL`)**: languages decided by vanishing `f n x = 0` of a `#L` function. -/
def InCoNL (inLen : ℕ → ℕ) (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) : Prop :=
  ∃ f, InSharpL inLen f ∧ ∀ n x, L n x ↔ f n x = 0

/-- Concrete **`C=L` (`InCeqL`)**: languages decided by exact zero `f n x = 0` of a `GapL` function. -/
def InCeqL (inLen : ℕ → ℕ) (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) : Prop :=
  ∃ f, InGapL inLen f ∧ ∀ n x, L n x ↔ f n x = 0

/-- Concrete **`co-C=L` (`InCoCeqL`)**: languages decided by non-vanishing `f n x ≠ 0` of a `GapL`
function. -/
def InCoCeqL (inLen : ℕ → ℕ) (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) : Prop :=
  ∃ f, InGapL inLen f ∧ ∀ n x, L n x ↔ f n x ≠ 0

/-- Concrete **`Mod_k L` (`InModkL`)**: languages decided by divisibility `(k : ℤ) ∣ f n x`
(equivalently `f n x ≡ 0 (mod k)`) of a `GapL` function. -/
def InModkL (k : ℕ) (inLen : ℕ → ℕ) (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) : Prop :=
  ∃ f, InGapL inLen f ∧ ∀ n x, L n x ↔ (k : ℤ) ∣ f n x

/-- Concrete **`PL` (`InPL`)**: probabilistic logspace languages decided by strict positivity
`f n x > 0` of a `GapL` function. -/
def InPL (inLen : ℕ → ℕ) (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) : Prop :=
  ∃ f, InGapL inLen f ∧ ∀ n x, L n x ↔ 0 < f n x

/-! ## Section 3: Double-Cover Equivalence & Exact `GapL` Ring / Polynomial Closures -/

/-- Double-cover positive or negative track counting DAG template for a `SignedDAGTemplate` `T`.
Each original vertex `v` splits into even track `(v, +) = 2 * v` and odd track `(v, -) = 2 * v + 1`;
when `wantNeg = false` the sink `2 * V` connects from `(V - 1, +)`, and when `wantNeg = true` it
connects from `(V - 1, -)`. -/
def SignedDAGTemplate.doubleCover {inN : ℕ} (T : SignedDAGTemplate inN) (wantNeg : Bool) :
    CountingDAGTemplate inN where
  numVerts := 2 * T.numVerts + 1
  hPos := by omega
  edge := fun u v =>
    if hv : v.val < 2 * T.numVerts then
      if hu : u.val < 2 * T.numVerts then
        let uOrig : Fin T.numVerts := ⟨u.val / 2, by omega⟩
        let vOrig : Fin T.numVerts := ⟨v.val / 2, by omega⟩
        let e := T.edge uOrig vOrig
        let flipTrack : Bool := decide (u.val % 2 ≠ v.val % 2)
        if flipTrack = e.negate then e.cond else .constFalse
      else .constFalse
    else
      let targetIdx := 2 * (T.numVerts - 1) + if wantNeg then 1 else 0
      if u.val = targetIdx then .constTrue else .constFalse
  hForward := fun u v hne => by
    by_cases hv : v.val < 2 * T.numVerts
    · simp only [hv, ↓reduceDIte] at hne
      by_cases hu : u.val < 2 * T.numVerts
      · simp only [hu, ↓reduceDIte] at hne
        split_ifs at hne with hfl
        · have hlt := T.hForward ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩ hne
          dsimp only at hlt
          omega
        · exact absurd rfl hne
      · simp only [hu, ↓reduceDIte] at hne
        exact absurd rfl hne
    · simp only [hv, ↓reduceDIte] at hne
      have := T.hPos
      cases wantNeg <;>
      · simp only [Bool.false_eq_true, ↓reduceIte] at hne
        split_ifs at hne with heq
        · omega
        · exact absurd rfl hne

/-- The double-cover counting DAG pair `(doubleCover false, doubleCover true)` reproduces the exact
signed path sum of `T` as a difference of two `#L` path counts. -/
theorem SignedDAGTemplate.doubleCover_pathSum_sub {inN : ℕ} (T : SignedDAGTemplate inN)
    (x : Fin inN → Bool) :
    ((T.doubleCover false).evalPathSum x : ℤ) - ((T.doubleCover true).evalPathSum x : ℤ) =
      T.evalPathSum x := by
  let Gp := (T.doubleCover false).evalDAG x
  let Gm := (T.doubleCover true).evalDAG x
  let G := T.evalDAG x
  have hGpNum : Gp.numVerts = 2 * T.numVerts + 1 := rfl
  have hGmNum : Gm.numVerts = 2 * T.numVerts + 1 := rfl
  have hGNum : G.numVerts = T.numVerts := rfl
  -- Both covers share identical edges on all vertices `< 2 * T.numVerts`.
  have hSameEdge : ∀ (u v : Fin Gp.numVerts), v.val < 2 * T.numVerts →
      Gp.weight u v = Gm.weight u v := by
    intro u v hv
    simp [Gp, Gm, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover, hv]
  have hSameDp : ∀ k (hk : k < 2 * T.numVerts), Gp.dp k = Gm.dp k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        cases k with
        | zero => rfl
        | succ m =>
            have hk' : m + 1 < Gp.numVerts := by omega
            rw [Gp.dp_eq_sum_univ ⟨m + 1, hk'⟩ (Nat.succ_pos m),
              Gm.dp_eq_sum_univ ⟨m + 1, hk'⟩ (Nat.succ_pos m)]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hlt : u.val < m + 1
            · rw [ih u.val hlt (lt_trans hlt hk), hSameEdge u ⟨m + 1, hk'⟩ hk]
              rfl
            · have hw1 : Gp.weight u ⟨m + 1, hk'⟩ = 0 := by
                by_contra hne; have := Gp.hForward u ⟨m + 1, hk'⟩ hne; dsimp at this; omega
              have hw2 : Gm.weight u ⟨m + 1, hk'⟩ = 0 := by
                by_contra hne; have := Gm.hForward u ⟨m + 1, hk'⟩ hne; dsimp at this; omega
              simp [hw1, hw2]
  -- Track invariant: `Gp.dp (2 * v) - Gp.dp (2 * v + 1) = G.dp v`.
  have hTrack : ∀ v : Fin T.numVerts,
      (Gp.dp (2 * v.val) : ℤ) - (Gp.dp (2 * v.val + 1) : ℤ) = G.dp v.val := by
    intro v
    symm
    refine G.dp_eq_unique
      (fun w => (Gp.dp (2 * w.val) : ℤ) - (Gp.dp (2 * w.val + 1) : ℤ)) ?_ ?_ v
    · have h1 : Gp.dp 1 = 0 := by
        have hlt1 : 1 < Gp.numVerts := by have := T.hPos; omega
        rw [Gp.dp_eq_sum_univ ⟨1, hlt1⟩ (Nat.succ_pos 0)]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu0 : u.val = 0
        · have hw : Gp.weight u ⟨1, hlt1⟩ = 0 := by
            have hu' : u.val < 2 * T.numVerts := by have := T.hPos; omega
            have hv' : (1 : ℕ) < 2 * T.numVerts := by have := T.hPos; omega
            have hcf : (T.edge ⟨u.val / 2, by omega⟩ ⟨0, T.hPos⟩).cond = .constFalse := by
              by_contra hne
              have hlt := T.hForward ⟨u.val / 2, by omega⟩ ⟨0, T.hPos⟩ hne
              dsimp only at hlt; omega
            have he : (T.doubleCover false).edge u ⟨1, hlt1⟩ = .constFalse := by
              dsimp only [SignedDAGTemplate.doubleCover]
              simp only [hv', hu', ↓reduceDIte]
              split_ifs
              · exact hcf
              · rfl
            change (if ((T.doubleCover false).edge u ⟨1, hlt1⟩).eval x then 1 else 0) = 0
            rw [he]; rfl
          simp [hw]
        · have hw : Gp.weight u ⟨1, hlt1⟩ = 0 := by
            by_contra hne; have := Gp.hForward u ⟨1, hlt1⟩ hne; dsimp at this; omega
          simp [hw]
      simp [h1]
    · intro w hw
      have hwlt : w.val < T.numVerts := w.isLt
      have hw0 : 2 * w.val < Gp.numVerts := by omega
      have hw1 : 2 * w.val + 1 < Gp.numVerts := by omega
      rw [Gp.dp_eq_sum_univ ⟨2 * w.val, hw0⟩ (by dsimp; omega),
        Gp.dp_eq_sum_univ ⟨2 * w.val + 1, hw1⟩ (by dsimp; omega)]
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hlast : ∀ (t : Fin Gp.numVerts), t.val < 2 * T.numVerts →
          Gp.weight ⟨2 * T.numVerts, by omega⟩ t = 0 := by
        intro t ht
        by_contra hne
        have := Gp.hForward _ t hne
        dsimp only at this; omega
      have hsum_split :
          ∀ F : Fin Gp.numVerts → ℤ,
            F ⟨2 * T.numVerts, by omega⟩ = 0 →
            (∑ u : Fin Gp.numVerts, F u) =
              ∑ u : Fin T.numVerts,
                (F ⟨2 * u.val, by have := u.isLt; omega⟩ +
                 F ⟨2 * u.val + 1, by have := u.isLt; omega⟩) := by
        intro F hF0
        let F' : Fin (2 * T.numVerts + 1) → ℤ := fun i => F ⟨i.val, by omega⟩
        have hF_eq : (∑ u : Fin Gp.numVerts, F u) = ∑ i : Fin (2 * T.numVerts + 1), F' i :=
          Fintype.sum_equiv (finCongr hGpNum) _ _ (fun _ => rfl)
        rw [hF_eq, Fin.sum_univ_castSucc]
        have hlast0 : F' (Fin.last (2 * T.numVerts)) = 0 := hF0
        rw [hlast0, add_zero]
        have hmul : ∀ m (g : Fin (2 * m) → ℤ),
            (∑ i : Fin (2 * m), g i) =
              ∑ u : Fin m, (g ⟨2 * u.val, by have := u.isLt; omega⟩ +
                g ⟨2 * u.val + 1, by have := u.isLt; omega⟩) := by
          intro m
          induction m with
          | zero => intro g; simp
          | succ m ih =>
              intro g
              rw [Fin.sum_univ_castSucc]
              have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              let g' : Fin ((2 * m + 1) + 1) → ℤ := fun i => g ⟨i.val, by omega⟩
              have h1 : (∑ i : Fin (2 * (m + 1)), g i) = ∑ i : Fin ((2 * m + 1) + 1), g' i :=
                Fintype.sum_equiv (finCongr heq) _ _ fun _ => rfl
              rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have h2 := ih (fun j => g ⟨j.val, by have := j.isLt; omega⟩)
              have hleft : (∑ x : Fin (2 * m), g' x.castSucc.castSucc) =
                  ∑ j : Fin (2 * m), g ⟨j.val, by have := j.isLt; omega⟩ := rfl
              rw [hleft, h2]
              dsimp only [g', Fin.castSucc, Fin.last]
              simp only [Fin.val_castAdd]
              rw [add_assoc]
        exact hmul T.numVerts (fun i => F' i.castSucc)
      rw [hsum_split
        (fun u => (Gp.dp u.val : ℤ) * (Gp.weight u ⟨2 * w.val, hw0⟩ : ℤ) -
          (Gp.dp u.val : ℤ) * (Gp.weight u ⟨2 * w.val + 1, hw1⟩ : ℤ))
        (by
          have h0' := hlast ⟨2 * w.val, hw0⟩ (by dsimp; omega)
          have h1' := hlast ⟨2 * w.val + 1, hw1⟩ (by dsimp; omega)
          simp [h0', h1'])]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hult : u.val < T.numVerts := u.isLt
      have hdiv_even : (2 * u.val) / 2 = u.val := by omega
      have hdiv_odd : (2 * u.val + 1) / 2 = u.val := by omega
      have hdiv_we : (2 * w.val) / 2 = w.val := by omega
      have hdiv_wo : (2 * w.val + 1) / 2 = w.val := by omega
      have hmod_even : (2 * u.val) % 2 = 0 := by omega
      have hmod_odd : (2 * u.val + 1) % 2 = 1 := by omega
      have hmod_we : (2 * w.val) % 2 = 0 := by omega
      have hmod_wo : (2 * w.val + 1) % 2 = 1 := by omega
      have hlt_ue : 2 * u.val < 2 * T.numVerts := by omega
      have hlt_uo : 2 * u.val + 1 < 2 * T.numVerts := by omega
      have hlt_we : 2 * w.val < 2 * T.numVerts := by omega
      have hlt_wo : 2 * w.val + 1 < 2 * T.numVerts := by omega
      have hu_eq : (⟨u.val, hult⟩ : Fin T.numVerts) = u := Fin.ext rfl
      have hw_eq : (⟨w.val, hwlt⟩ : Fin T.numVerts) = w := Fin.ext rfl
      have hwEE : Gp.weight ⟨2 * u.val, by omega⟩ ⟨2 * w.val, hw0⟩ =
          if (T.edge u w).negate = false ∧ (T.edge u w).cond.eval x = true then 1 else 0 := by
        dsimp only [Gp, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover]
        simp only [hlt_ue, hlt_we, ↓reduceDIte, hdiv_even, hdiv_we, hmod_even, hmod_we,
          hu_eq, hw_eq]
        cases hneg : (T.edge u w).negate <;> cases hcond : (T.edge u w).cond.eval x <;>
          simp [hcond]
      have hwEO : Gp.weight ⟨2 * u.val, by omega⟩ ⟨2 * w.val + 1, hw1⟩ =
          if (T.edge u w).negate = true ∧ (T.edge u w).cond.eval x = true then 1 else 0 := by
        dsimp only [Gp, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover]
        simp only [hlt_ue, hlt_wo, ↓reduceDIte, hdiv_even, hdiv_wo, hmod_even, hmod_wo,
          hu_eq, hw_eq]
        cases hneg : (T.edge u w).negate <;> cases hcond : (T.edge u w).cond.eval x <;>
          simp [hcond]
      have hwOE : Gp.weight ⟨2 * u.val + 1, by omega⟩ ⟨2 * w.val, hw0⟩ =
          if (T.edge u w).negate = true ∧ (T.edge u w).cond.eval x = true then 1 else 0 := by
        dsimp only [Gp, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover]
        simp only [hlt_uo, hlt_we, ↓reduceDIte, hdiv_odd, hdiv_we, hmod_odd, hmod_we,
          hu_eq, hw_eq]
        cases hneg : (T.edge u w).negate <;> cases hcond : (T.edge u w).cond.eval x <;>
          simp [hcond]
      have hwOO : Gp.weight ⟨2 * u.val + 1, by omega⟩ ⟨2 * w.val + 1, hw1⟩ =
          if (T.edge u w).negate = false ∧ (T.edge u w).cond.eval x = true then 1 else 0 := by
        dsimp only [Gp, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover]
        simp only [hlt_uo, hlt_wo, ↓reduceDIte, hdiv_odd, hdiv_wo, hmod_odd, hmod_wo,
          hu_eq, hw_eq]
        cases hneg : (T.edge u w).negate <;> cases hcond : (T.edge u w).cond.eval x <;>
          simp [hcond]
      have hwG : G.weight u w =
          if (T.edge u w).cond.eval x then (if (T.edge u w).negate then -1 else 1) else 0 := rfl
      rw [hwEE, hwEO, hwOE, hwOO, hwG]
      cases (T.edge u w).negate <;> cases (T.edge u w).cond.eval x <;> simp <;> ring
  -- Evaluate the sinks of `Gp` and `Gm`.
  have hSink : ∀ b : Bool,
      ((T.doubleCover b).evalDAG x).pathSum =
        ((T.doubleCover b).evalDAG x).dp (2 * (T.numVerts - 1) + if b then 1 else 0) := by
    intro b
    let Gb := (T.doubleCover b).evalDAG x
    have hnum : Gb.numVerts = 2 * T.numVerts + 1 := rfl
    rw [Gb.pathSum_eq_dp]
    have hidx : Gb.numVerts - 1 = 2 * T.numVerts := by omega
    have hlt : 2 * T.numVerts < Gb.numVerts := by omega
    rw [hidx, Gb.dp_eq_sum_univ ⟨2 * T.numVerts, hlt⟩ (by dsimp; have := T.hPos; omega)]
    let tgt : Fin Gb.numVerts := ⟨2 * (T.numVerts - 1) + if b then 1 else 0, by
      have := T.hPos; cases b <;> simp <;> omega⟩
    rw [Finset.sum_eq_single tgt]
    · dsimp only [Gb, tgt, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover]
      simp [DAGEdgeCond.eval]
    · intro u _ hne
      have hval_ne : u.val ≠ 2 * (T.numVerts - 1) + if b then 1 else 0 := fun h =>
        hne (Fin.ext h)
      dsimp only [Gb, CountingDAGTemplate.evalDAG, SignedDAGTemplate.doubleCover]
      simp [hval_ne, DAGEdgeCond.eval]
    · intro h; exact absurd (Finset.mem_univ tgt) h
  rw [CountingDAGTemplate.evalPathSum, CountingDAGTemplate.evalPathSum]
  change (Gp.pathSum : ℤ) - (Gm.pathSum : ℤ) = G.pathSum
  rw [hSink false, hSink true]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hlt_m : 2 * (T.numVerts - 1) + 1 < 2 * T.numVerts := by have := T.hPos; omega
  rw [← hSameDp (2 * (T.numVerts - 1) + 1) hlt_m, G.pathSum_eq_dp]
  exact hTrack ⟨T.numVerts - 1, by have := T.hPos; omega⟩

/-- Negates a `SignedDAGTemplate` by appending one sink vertex connected by a `-1` edge
(`T.numVerts + 1` vertices). -/
def negTemplate {inN : ℕ} (T : SignedDAGTemplate inN) : SignedDAGTemplate inN where
  numVerts := T.numVerts + 1
  hPos := by omega
  edge := fun u v =>
    if hv : v.val < T.numVerts then
      if hu : u.val < T.numVerts then T.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ⟨.constFalse, false⟩
    else if u.val = T.numVerts - 1 then ⟨.constTrue, true⟩
    else ⟨.constFalse, false⟩
  hForward := fun u v hne => by
    by_cases hv : v.val < T.numVerts
    · simp only [hv, ↓reduceDIte] at hne
      by_cases hu : u.val < T.numVerts
      · simp only [hu, ↓reduceDIte] at hne
        exact T.hForward ⟨u.val, hu⟩ ⟨v.val, hv⟩ hne
      · simp only [hu, ↓reduceDIte] at hne; exact absurd rfl hne
    · simp only [hv, ↓reduceDIte] at hne
      split_ifs at hne with heq
      · have := T.hPos; omega
      · exact absurd rfl hne

/-- `negTemplate T` computes `- T.evalPathSum x` on every input `x`. -/
theorem negTemplate_evalPathSum {inN : ℕ} (T : SignedDAGTemplate inN) (x : Fin inN → Bool) :
    (negTemplate T).evalPathSum x = - T.evalPathSum x := by
  let G := (negTemplate T).evalDAG x
  have hGnum : G.numVerts = T.numVerts + 1 := rfl
  let G0 := T.evalDAG x
  let valFn : Fin G.numVerts → ℤ := fun v =>
    if hv : v.val < T.numVerts then G0.dp v.val else - G0.pathSum
  have huniq : ∀ v : Fin G.numVerts, G.dp v.val = valFn v := by
    refine G.dp_eq_unique valFn (by
      dsimp only [valFn]
      have h0 : 0 < T.numVerts := by have := T.hPos; omega
      simp only [h0, ↓reduceDIte]; rfl) ?_
    intro v hv
    by_cases hlt : v.val < T.numVerts
    · simp only [valFn, hlt, ↓reduceDIte]
      rw [G0.dp_eq_sum_univ ⟨v.val, hlt⟩ hv]
      symm
      rw [← Finset.sum_subset
        (s₁ := Finset.univ.filter (fun u : Fin G.numVerts => u.val < T.numVerts))
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro u₁ _ u₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b _
          have hb : b.val < T.numVerts := b.isLt
          refine ⟨⟨b.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Fin.ext rfl⟩
        · intro u hu
          have hu' := (Finset.mem_filter.mp hu).2
          have hwu : G.weight u v = G0.weight ⟨u.val, hu'⟩ ⟨v.val, hlt⟩ := by
            have he : (negTemplate T).edge u v = T.edge ⟨u.val, hu'⟩ ⟨v.val, hlt⟩ := by
              dsimp only [negTemplate]; simp only [hlt, hu', ↓reduceDIte]
            exact congrArg (SignedEdgeCond.eval x) he
          simp only [hu', ↓reduceDIte, hwu]
      · intro u _ hu
        have hge : T.numVerts ≤ u.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu; exact hu
        have hw : G.weight u v = 0 := by
          by_contra hne; have := G.hForward u v hne; omega
        simp [hw]
    · have hvsnk : v.val = T.numVerts := by have := v.isLt; omega
      simp only [valFn, hlt, ↓reduceDIte, G0.pathSum_eq_dp]
      let u0 : Fin G.numVerts := ⟨T.numVerts - 1, by omega⟩
      rw [Finset.sum_eq_single u0]
      · have hlt0 : u0.val < T.numVerts := by dsimp [u0]; have := T.hPos; omega
        have hw0 : G.weight u0 v = -1 := by
          have he : (negTemplate T).edge u0 v = ⟨.constTrue, true⟩ := by
            dsimp only [negTemplate, u0]; split_ifs <;> first | rfl | omega
          exact congrArg (SignedEdgeCond.eval x) he
        have hG0num : G0.numVerts = T.numVerts := rfl
        simp only [hlt0, ↓reduceDIte, hw0, u0, hG0num]; ring
      · intro u _ hne
        have hne' : u.val ≠ T.numVerts - 1 := fun h => hne (Fin.ext h)
        have hw : G.weight u v = 0 := by
          have he : (negTemplate T).edge u v = ⟨.constFalse, false⟩ := by
            dsimp only [negTemplate]; split_ifs <;> first | rfl | omega
          exact congrArg (SignedEdgeCond.eval x) he
        simp [hw]
      · intro h; exact absurd (Finset.mem_univ u0) h
  rw [SignedDAGTemplate.evalPathSum, G.pathSum_eq_dp]
  have hsnk := huniq ⟨G.numVerts - 1, by have := G.hPos; omega⟩
  rw [hsnk]
  have hidx : G.numVerts - 1 = T.numVerts := by omega
  have hnot : ¬ (G.numVerts - 1 < T.numVerts) := by omega
  dsimp only [valFn]
  simp only [hnot, ↓reduceDIte]
  rfl

/-- Parallel composition of two `SignedDAGTemplate`s computing the sum of their path sums on
`T₁.numVerts + T₂.numVerts + 2` vertices. -/
def addTemplate {inN : ℕ} (T₁ T₂ : SignedDAGTemplate inN) : SignedDAGTemplate inN where
  numVerts := T₁.numVerts + T₂.numVerts + 2
  hPos := by omega
  edge := fun u v =>
    let V1 := T₁.numVerts
    let V2 := T₂.numVerts
    if u.val = 0 ∧ (v.val = 1 ∨ v.val = V1 + 1) then ⟨.constTrue, false⟩
    else if hu : 1 ≤ u.val ∧ u.val ≤ V1 then
      if hv : 1 ≤ v.val ∧ v.val ≤ V1 then
        T₁.edge ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩
      else if u.val = V1 ∧ v.val = V1 + V2 + 1 then ⟨.constTrue, false⟩
      else ⟨.constFalse, false⟩
    else if hu2 : V1 + 1 ≤ u.val ∧ u.val ≤ V1 + V2 then
      if hv2 : V1 + 1 ≤ v.val ∧ v.val ≤ V1 + V2 then
        T₂.edge ⟨u.val - (V1 + 1), by omega⟩ ⟨v.val - (V1 + 1), by omega⟩
      else if u.val = V1 + V2 ∧ v.val = V1 + V2 + 1 then ⟨.constTrue, false⟩
      else ⟨.constFalse, false⟩
    else ⟨.constFalse, false⟩
  hForward := fun u v hne => by
    have h1 := T₁.hPos; have h2 := T₂.hPos
    dsimp only at hne
    split_ifs at hne with h0 hu hv huv1 hu2 hv2 huv2
    · omega
    · have hlt := T₁.hForward ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ hne
      dsimp only at hlt; omega
    · omega
    · exact absurd rfl hne
    · have hlt := T₂.hForward ⟨u.val - (T₁.numVerts + 1), by omega⟩
        ⟨v.val - (T₁.numVerts + 1), by omega⟩ hne
      dsimp only at hlt; omega
    · omega
    · exact absurd rfl hne
    · exact absurd rfl hne

/-- Reindexing helper: if `f : Fin N → ℤ` vanishes outside `[lo, lo + M)`, its sum equals the
shifted sum over `Fin M`. -/
theorem fin_sum_shift {N M : ℕ} (lo : ℕ) (hhi : lo + M ≤ N) (f : Fin N → ℤ)
    (h0 : ∀ u : Fin N, ¬ (lo ≤ u.val ∧ u.val < lo + M) → f u = 0) :
    (∑ u : Fin N, f u) = ∑ j : Fin M, f ⟨j.val + lo, by omega⟩ := by
  let S := Finset.univ.filter fun u : Fin N => lo ≤ u.val ∧ u.val < lo + M
  rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun u hu => ⟨u.val - lo, by have := (Finset.mem_filter.mp hu).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h => by
        have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
        have hv : u₁.val - lo = u₂.val - lo := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.val + lo, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun u hu => by
        have h1 := (Finset.mem_filter.mp hu).2
        congr 1; exact Fin.ext (by dsimp; omega))
  · intro u _ hnot
    exact h0 u (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- `addTemplate T₁ T₂` computes `T₁.evalPathSum x + T₂.evalPathSum x` on every input `x`. -/
theorem addTemplate_evalPathSum {inN : ℕ} (T₁ T₂ : SignedDAGTemplate inN) (x : Fin inN → Bool) :
    (addTemplate T₁ T₂).evalPathSum x = T₁.evalPathSum x + T₂.evalPathSum x := by
  set V1 := T₁.numVerts with hV1
  set V2 := T₂.numVerts with hV2
  have h1 : 1 ≤ V1 := T₁.hPos
  have h2 : 1 ≤ V2 := T₂.hPos
  let G := (addTemplate T₁ T₂).evalDAG x
  have hGnum : G.numVerts = V1 + V2 + 2 := rfl
  let G1 := T₁.evalDAG x
  let G2 := T₂.evalDAG x
  have hG1num : G1.numVerts = V1 := rfl
  have hG2num : G2.numVerts = V2 := rfl
  let valFn : Fin G.numVerts → ℤ := fun v =>
    if v.val = 0 then 1
    else if v.val ≤ V1 then G1.dp (v.val - 1)
    else if v.val ≤ V1 + V2 then G2.dp (v.val - (V1 + 1))
    else G1.pathSum + G2.pathSum
  have huniq : ∀ v : Fin G.numVerts, G.dp v.val = valFn v := by
    refine G.dp_eq_unique valFn (by simp [valFn]) ?_
    intro v hv
    by_cases hv1 : v.val ≤ V1
    · by_cases hveq : v.val = 1
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have hfv : valFn v = 1 := by
            dsimp only [valFn]; split_ifs <;> first | omega | (rw [hveq]; rfl)
          have hw0 : G.weight ⟨0, by omega⟩ v = 1 := by
            have he : (addTemplate T₁ T₂).edge ⟨0, (addTemplate T₁ T₂).hPos⟩ v =
                ⟨.constTrue, false⟩ := by dsimp only [addTemplate]; simp [hveq]
            exact congrArg (SignedEdgeCond.eval x) he
          rw [hfv, hw0]; rfl
        · intro u _ hne
          have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
          have hw : G.weight u v = 0 := by by_contra hnw; have := G.hForward u v hnw; omega
          simp [hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hv_in : v.val - 1 < V1 := by omega
        have hval : valFn v = G1.dp (v.val - 1) := by
          dsimp only [valFn]; split_ifs <;> first | rfl | omega
        rw [hval, G1.dp_eq_sum_univ ⟨v.val - 1, hv_in⟩ (by dsimp; omega)]
        symm
        rw [fin_sum_shift (M := V1) 1 (by omega) _ (fun u hnot => by
          have hw : G.weight u v = 0 := by
            by_cases hu0 : u.val = 0
            · have he : (addTemplate T₁ T₂).edge u v = ⟨.constFalse, false⟩ := by
                dsimp only [addTemplate]; split_ifs <;> first | rfl | omega
              exact congrArg (SignedEdgeCond.eval x) he
            · by_contra hnw; have := G.hForward u v hnw; omega
          simp [hw])]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjlt : j.val < V1 := j.isLt
        have hj1 : j.val + 1 ≠ 0 := by omega
        have hjle : j.val + 1 ≤ V1 := by omega
        have hfj : valFn ⟨j.val + 1, by omega⟩ = G1.dp j.val := by
          dsimp only [valFn]; simp only [hj1, hjle, ↓reduceIte, Nat.add_sub_cancel]
        have hwj : G.weight ⟨j.val + 1, by omega⟩ v = G1.weight j ⟨v.val - 1, hv_in⟩ := by
          have he : (addTemplate T₁ T₂).edge ⟨j.val + 1, by dsimp [addTemplate]; omega⟩ v =
              T₁.edge j ⟨v.val - 1, hv_in⟩ := by
            dsimp only [addTemplate]
            split_ifs
            all_goals first | omega | congr 1
          exact congrArg (SignedEdgeCond.eval x) he
        rw [hfj, hwj]
    · by_cases hv2 : v.val ≤ V1 + V2
      · by_cases hveq : v.val = V1 + 1
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · have hfv : valFn v = 1 := by
              dsimp only [valFn]; split_ifs <;> first | omega | (rw [hveq, Nat.sub_self]; rfl)
            have hw0 : G.weight ⟨0, by omega⟩ v = 1 := by
              have he : (addTemplate T₁ T₂).edge ⟨0, (addTemplate T₁ T₂).hPos⟩ v =
                  ⟨.constTrue, false⟩ := by dsimp only [addTemplate]; simp [hveq, V1]
              exact congrArg (SignedEdgeCond.eval x) he
            rw [hfv, hw0]; rfl
          · intro u _ hne
            have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
            have hw : G.weight u v = 0 := by
              have he : ((addTemplate T₁ T₂).edge u v).cond = .constFalse := by
                dsimp only [addTemplate]
                split_ifs with h0 hru hvv1 hvsnk hru2 hvv2 hvsnk2
                · omega
                · omega
                · omega
                · rfl
                · by_contra hne2; have hlt := T₂.hForward _ _ hne2; dsimp only at hlt; omega
                · omega
                · rfl
                · rfl
              change SignedEdgeCond.eval x ((addTemplate T₁ T₂).edge u v) = 0
              dsimp only [SignedEdgeCond.eval]; rw [he]; rfl
            simp [hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hv_in : v.val - (V1 + 1) < V2 := by omega
          have hval : valFn v = G2.dp (v.val - (V1 + 1)) := by
            dsimp only [valFn]; split_ifs <;> first | rfl | omega
          rw [hval, G2.dp_eq_sum_univ ⟨v.val - (V1 + 1), hv_in⟩ (by dsimp; omega)]
          symm
          rw [fin_sum_shift (M := V2) (V1 + 1) (by omega) _ (fun u hnot => by
            have hw : G.weight u v = 0 := by
              have he : (addTemplate T₁ T₂).edge u v = ⟨.constFalse, false⟩ := by
                dsimp only [addTemplate]; split_ifs <;> first | rfl | omega
              exact congrArg (SignedEdgeCond.eval x) he
            simp [hw])]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hjlt : j.val < V2 := j.isLt
          have hj0 : j.val + (V1 + 1) ≠ 0 := by omega
          have hjn1 : ¬ (j.val + (V1 + 1) ≤ V1) := by omega
          have hjle2 : j.val + (V1 + 1) ≤ V1 + V2 := by omega
          have hfj : valFn ⟨j.val + (V1 + 1), by omega⟩ = G2.dp j.val := by
            dsimp only [valFn]; simp only [hj0, hjn1, hjle2, ↓reduceIte, Nat.add_sub_cancel]
          have hwj : G.weight ⟨j.val + (V1 + 1), by omega⟩ v =
              G2.weight j ⟨v.val - (V1 + 1), hv_in⟩ := by
            have he : (addTemplate T₁ T₂).edge ⟨j.val + (V1 + 1), by dsimp [addTemplate]; omega⟩ v =
                T₂.edge j ⟨v.val - (V1 + 1), hv_in⟩ := by
              dsimp only [addTemplate]
              split_ifs
              all_goals first | omega | (congr 1; exact Fin.ext (by dsimp only [V1]; omega))
            exact congrArg (SignedEdgeCond.eval x) he
          rw [hfj, hwj]
      · have hvsnk : v.val = V1 + V2 + 1 := by have := v.isLt; omega
        have hval : valFn v = G1.pathSum + G2.pathSum := by
          dsimp only [valFn]; split_ifs <;> first | rfl | omega
        rw [hval, G1.pathSum_eq_dp, G2.pathSum_eq_dp]
        let u1 : Fin G.numVerts := ⟨V1, by omega⟩
        let u2 : Fin G.numVerts := ⟨V1 + V2, by omega⟩
        have hu12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
        symm
        rw [← Finset.sum_subset (s₁ := {u1, u2}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hu12]
          have hw1 : G.weight u1 v = 1 := by
            have he : (addTemplate T₁ T₂).edge u1 v = ⟨.constTrue, false⟩ := by
              dsimp only [addTemplate, u1]; split_ifs <;> first | rfl | omega
            exact congrArg (SignedEdgeCond.eval x) he
          have hw2 : G.weight u2 v = 1 := by
            have he : (addTemplate T₁ T₂).edge u2 v = ⟨.constTrue, false⟩ := by
              dsimp only [addTemplate, u2]; split_ifs <;> first | rfl | omega
            exact congrArg (SignedEdgeCond.eval x) he
          have hf1 : valFn u1 = G1.dp (V1 - 1) := by
            dsimp only [valFn, u1]; split_ifs <;> first | rfl | omega
          have hf2 : valFn u2 = G2.dp (V2 - 1) := by
            dsimp only [valFn, u2]
            have hsub : V1 + V2 - (V1 + 1) = V2 - 1 := by omega
            split_ifs <;> first | (rw [hsub]) | omega
          rw [hw1, hw2, hf1, hf2, hG1num, hG2num]; ring
        · intro u _ hu
          have hu_ne1 : u.val ≠ V1 := fun h => hu (Finset.mem_insert.mpr (.inl (Fin.ext h)))
          have hu_ne2 : u.val ≠ V1 + V2 := fun h =>
            hu (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          have hw : G.weight u v = 0 := by
            have he : (addTemplate T₁ T₂).edge u v = ⟨.constFalse, false⟩ := by
              dsimp only [addTemplate]; split_ifs <;> first | rfl | omega
            exact congrArg (SignedEdgeCond.eval x) he
          simp [hw]
  rw [SignedDAGTemplate.evalPathSum, G.pathSum_eq_dp, huniq ⟨G.numVerts - 1, by omega⟩]
  dsimp only [valFn]; split_ifs <;> first | rfl | omega

/-- Subtraction template `T₁ - T₂ := addTemplate T₁ (negTemplate T₂)`. -/
def subTemplate {inN : ℕ} (T₁ T₂ : SignedDAGTemplate inN) : SignedDAGTemplate inN :=
  addTemplate T₁ (negTemplate T₂)

/-- `subTemplate T₁ T₂` computes `T₁.evalPathSum x - T₂.evalPathSum x`. -/
theorem subTemplate_evalPathSum {inN : ℕ} (T₁ T₂ : SignedDAGTemplate inN) (x : Fin inN → Bool) :
    (subTemplate T₁ T₂).evalPathSum x = T₁.evalPathSum x - T₂.evalPathSum x := by
  rw [subTemplate, addTemplate_evalPathSum, negTemplate_evalPathSum, sub_eq_add_neg]

/-- **Exact `GapL` Characterization (`inGapL_iff_signedDAGTemplate`):**
A function `f` belongs to `GapL` (difference of two `#L` functions) if and only if it is computed
by a polynomial-size family of unit-weight `SignedDAGTemplate`s. -/
theorem inGapL_iff_signedDAGTemplate (inLen : ℕ → ℕ)
    (f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ) :
    InGapL inLen f ↔
      ∃ T : (n : ℕ) → SignedDAGTemplate (inLen n),
        PolyBound inLen (fun n => (T n).numVerts) ∧
        ∀ n x, (T n).evalPathSum x = f n x := by
  constructor
  · rintro ⟨g, h, ⟨Tg, hpg, hfg⟩, ⟨Th, hph, hfh⟩, hdiff⟩
    refine ⟨fun n => subTemplate (Tg n).toSigned (Th n).toSigned, ?_, ?_⟩
    · exact polyBound_add
        (polyBound_add hpg (polyBound_add hph (polyBound_const inLen 1)))
        (polyBound_const inLen 2)
    · intro n x
      rw [subTemplate_evalPathSum, CountingDAGTemplate.evalPathSum_toSigned,
        CountingDAGTemplate.evalPathSum_toSigned, hfg n x, hfh n x, hdiff n x]
  · rintro ⟨T, hpT, hfT⟩
    refine ⟨fun n x => ((T n).doubleCover false).evalPathSum x,
      fun n x => ((T n).doubleCover true).evalPathSum x, ?_, ?_, ?_⟩
    · refine ⟨fun n => (T n).doubleCover false, ?_, fun _ _ => rfl⟩
      exact polyBound_add (polyBound_mul (polyBound_const inLen 2) hpT) (polyBound_const inLen 1)
    · refine ⟨fun n => (T n).doubleCover true, ?_, fun _ _ => rfl⟩
      exact polyBound_add (polyBound_mul (polyBound_const inLen 2) hpT) (polyBound_const inLen 1)
    · intro n x
      rw [← hfT n x, (T n).doubleCover_pathSum_sub x]

/-! ## Section 4: `GapL ≤ det` Acyclic `(I - A)` Minor Identity -/

/-- Weighted adjacency matrix `A_G ∈ M_V(ℤ)` of a `SignedDAG` `G`. -/
def SignedDAG.adjMatrix (G : SignedDAG) : Matrix (Fin G.numVerts) (Fin G.numVerts) ℤ :=
  Matrix.of fun u v => G.weight u v

/-- Powers of the strictly upper-triangular adjacency matrix advance vertex indices by at least `k`. -/
theorem SignedDAG.adjMatrix_pow_support (G : SignedDAG) :
    ∀ (k : ℕ) (u v : Fin G.numVerts),
      (G.adjMatrix ^ k) u v ≠ 0 → u.val + k ≤ v.val
  | 0, u, v, h => by
      rw [pow_zero, Matrix.one_apply] at h
      split_ifs at h with heq
      · subst heq; omega
      · exact absurd rfl h
  | k + 1, u, v, h => by
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨w, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 : (G.adjMatrix ^ k) u w ≠ 0 := left_ne_zero_of_mul hne
      have h2 : G.weight w v ≠ 0 := right_ne_zero_of_mul hne
      have ih := G.adjMatrix_pow_support k u w h1
      have hfw := G.hForward w v h2
      omega

/-- Nilpotency of the adjacency matrix: `(G.adjMatrix) ^ k = 0` for all `k ≥ G.numVerts`. -/
theorem SignedDAG.adjMatrix_pow_eq_zero (G : SignedDAG) {k : ℕ} (hk : G.numVerts ≤ k) :
    G.adjMatrix ^ k = 0 := by
  ext u v
  by_contra hne
  have hle := G.adjMatrix_pow_support k u v hne
  have hv := v.isLt
  omega

/-- The finite Neumann series `S_G = ∑_{j < V} A_G^j` serving as the exact inverse of `I - A_G`. -/
def SignedDAG.neumannSum (G : SignedDAG) : Matrix (Fin G.numVerts) (Fin G.numVerts) ℤ :=
  ∑ j ∈ Finset.range G.numVerts, G.adjMatrix ^ j

/-- Exact inverse identity `neumannSum G * (1 - adjMatrix G) = 1`. -/
theorem SignedDAG.neumannSum_mul_one_sub (G : SignedDAG) :
    G.neumannSum * (1 - G.adjMatrix) = 1 := by
  rw [mul_sub, mul_one, SignedDAG.neumannSum, Finset.sum_mul]
  have hshift :
      (∑ j ∈ Finset.range G.numVerts, G.adjMatrix ^ j * G.adjMatrix) =
        ∑ j ∈ Finset.range G.numVerts, G.adjMatrix ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => (pow_succ G.adjMatrix j).symm
  rw [hshift]
  have htel :
      ∀ m : ℕ, (∑ j ∈ Finset.range m, G.adjMatrix ^ j) -
          (∑ j ∈ Finset.range m, G.adjMatrix ^ (j + 1)) = 1 - G.adjMatrix ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        calc (∑ j ∈ Finset.range m, G.adjMatrix ^ j) + G.adjMatrix ^ m -
              ((∑ j ∈ Finset.range m, G.adjMatrix ^ (j + 1)) + G.adjMatrix ^ (m + 1))
            = ((∑ j ∈ Finset.range m, G.adjMatrix ^ j) -
                (∑ j ∈ Finset.range m, G.adjMatrix ^ (j + 1))) +
                G.adjMatrix ^ m - G.adjMatrix ^ (m + 1) := by abel
          _ = (1 - G.adjMatrix ^ m) + G.adjMatrix ^ m - G.adjMatrix ^ (m + 1) := by rw [ih]
          _ = 1 - G.adjMatrix ^ (m + 1) := by abel
  rw [htel G.numVerts, G.adjMatrix_pow_eq_zero (le_refl _), sub_zero]

/-- `1 - adjMatrix G` is unit upper-triangular, so its determinant is `1`. -/
theorem SignedDAG.one_sub_adjMatrix_det (G : SignedDAG) :
    (1 - G.adjMatrix).det = 1 := by
  have hut : (1 - G.adjMatrix).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hw : G.weight i j = 0 := by
      by_contra hnw; have := G.hForward i j hnw; exact not_lt.mpr (le_of_lt hij) this
    simp [hne, SignedDAG.adjMatrix, hw]
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun i _ => ?_
  have hw : G.weight i i = 0 := by
    by_contra hnw; have := G.hForward i i hnw; omega
  simp [SignedDAG.adjMatrix, hw]

/-- Because `(1 - A_G).det = 1`, the Neumann series `neumannSum G` equals `(1 - A_G).adjugate`. -/
theorem SignedDAG.neumannSum_eq_adjugate (G : SignedDAG) :
    G.neumannSum = (1 - G.adjMatrix).adjugate := by
  have hadj : (1 - G.adjMatrix) * (1 - G.adjMatrix).adjugate = 1 := by
    rw [Matrix.mul_adjugate, G.one_sub_adjMatrix_det, one_smul]
  calc G.neumannSum = G.neumannSum * 1 := (mul_one _).symm
    _ = G.neumannSum * ((1 - G.adjMatrix) * (1 - G.adjMatrix).adjugate) := by rw [hadj]
    _ = (G.neumannSum * (1 - G.adjMatrix)) * (1 - G.adjMatrix).adjugate := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * (1 - G.adjMatrix).adjugate := by rw [G.neumannSum_mul_one_sub]
    _ = (1 - G.adjMatrix).adjugate := one_mul _

/-- Row `0` of `neumannSum G` coincides identically with `G.dp`. -/
theorem SignedDAG.neumannSum_zero_eq_dp (G : SignedDAG) (v : Fin G.numVerts) :
    G.neumannSum ⟨0, G.hPos⟩ v = G.dp v.val := by
  have hrec : G.neumannSum = 1 + G.neumannSum * G.adjMatrix := by
    have h := G.neumannSum_mul_one_sub
    rw [mul_sub, mul_one] at h
    exact eq_add_of_sub_eq h
  symm
  refine G.dp_eq_unique (fun w => G.neumannSum ⟨0, G.hPos⟩ w) ?_ ?_ v
  · conv_lhs => rw [hrec]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    have h0 : ∑ u : Fin G.numVerts, G.neumannSum ⟨0, G.hPos⟩ u * G.adjMatrix u ⟨0, G.hPos⟩ = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hw : G.weight u ⟨0, G.hPos⟩ = 0 := by
        by_contra hnw; have := G.hForward u ⟨0, G.hPos⟩ hnw; dsimp at this; omega
      simp [SignedDAG.adjMatrix, hw]
    rw [h0, add_zero]
  · intro w hw
    conv_lhs => rw [hrec]
    have hne : (⟨0, G.hPos⟩ : Fin G.numVerts) ≠ w := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne, Matrix.mul_apply, SignedDAG.adjMatrix]

/-- The `(V - 1) × (V - 1)` cofactor submatrix of `I - A_G` obtained by deleting row `V - 1`
and column `0`. -/
def SignedDAG.pathDetMatrix (G : SignedDAG) :
    Matrix (Fin (G.numVerts - 1)) (Fin (G.numVerts - 1)) ℤ :=
  Matrix.of fun i j =>
    (1 - G.adjMatrix) ⟨i.val, by have := G.hPos; omega⟩ ⟨j.val + 1, by have := G.hPos; omega⟩

/-- **Exact `GapL ≤ det` Acyclic `(I - A)` Minor Reduction (`gapL_reduces_to_det`):**
For every strictly forward `SignedDAG` `G` on `V` vertices,
`G.pathSum = (-1) ^ (V - 1) * (G.pathDetMatrix).det`. -/
theorem gapL_reduces_to_det (G : SignedDAG) :
    G.pathSum = (-1 : ℤ) ^ (G.numVerts - 1) * (G.pathDetMatrix).det := by
  set m := G.numVerts - 1 with hm_def
  have hV : m + 1 = G.numVerts := Nat.sub_add_cancel G.hPos
  let e : Fin (m + 1) ≃ Fin G.numVerts := finCongr hV
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := (1 - G.adjMatrix).submatrix e e
  have hpath : G.pathSum = (1 - G.adjMatrix).adjugate ⟨0, G.hPos⟩ ⟨m, by omega⟩ := by
    rw [G.pathSum_eq_dp, ← G.neumannSum_zero_eq_dp ⟨m, by omega⟩, G.neumannSum_eq_adjugate]
  rw [hpath, Matrix.adjugate_apply]
  -- Reindex from `Fin G.numVerts` to `Fin (m + 1)` and apply Laplace expansion on `Fin.last m`.
  have hreidx :
      ((1 - G.adjMatrix).updateRow ⟨m, by omega⟩ (Pi.single ⟨0, G.hPos⟩ 1)).det =
        (M.updateRow (Fin.last m) (Pi.single 0 1)).det := by
    have hsub :
        ((1 - G.adjMatrix).updateRow ⟨m, by omega⟩ (Pi.single ⟨0, G.hPos⟩ 1)).submatrix e e =
          M.updateRow (Fin.last m) (Pi.single 0 1) := by
      ext i j
      by_cases hi : i = Fin.last m
      · subst hi
        have he : e (Fin.last m) = ⟨m, by omega⟩ := Fin.ext rfl
        simp only [Matrix.submatrix_apply, he, Matrix.updateRow_self]
        by_cases hj : j = 0
        · subst hj
          have he0 : e 0 = ⟨0, G.hPos⟩ := Fin.ext rfl
          simp [he0]
        · have hene : e j ≠ ⟨0, G.hPos⟩ := fun h =>
            hj (Fin.ext (by simpa [e] using congrArg Fin.val h))
          simp [hj, hene]
      · have hene : e i ≠ ⟨m, by omega⟩ := fun h =>
          hi (Fin.ext (by simpa [e] using congrArg Fin.val h))
        simp [Matrix.submatrix_apply, Matrix.updateRow_ne, hi, hene, M]
    rw [← hsub]
    exact (Matrix.det_reindex_self e.symm _).symm
  rw [hreidx, Matrix.det_succ_row _ (Fin.last m)]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp only [Fin.val_last, Fin.val_zero, add_zero, Matrix.updateRow_self, Pi.single_eq_same,
      mul_one]
    congr 1
    have hsubeq : (M.updateRow (Fin.last m) (Pi.single 0 1)).submatrix
        (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove = G.pathDetMatrix := by
      ext i j
      have hne : (Fin.last m).succAbove i ≠ Fin.last m := Fin.succAbove_ne _ _
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne hne]
      simp [M, SignedDAG.pathDetMatrix, e, Fin.succAbove_last]
      rfl
    rw [hsubeq]
  · intro j _ hj0
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-!
## Section 5: `det ∈ GapL` via the Mahajan–Vinay Clow-Sequence Signed DAG

We formalize the `O(n^3)`-vertex layered clow-sequence `SignedDAG` `clowDAG M` of Mahajan–Vinay
(1997) / Allender–Ogihara (1996, *RAIRO Theor. Inform. Appl.* 30(1):1–21,
`doi:10.1051/ita/1996300100011`), prove the exact sign-reversing involution cancelling all
non-permutation clow sequences (`clow_involution_cancels_non_cycle_covers`), deduce
`(clowDAG M).pathSum = M.det`, and lift the construction via bit-doubling gadgets to prove
`det_in_gapL`.
-/

/-- Final vertex reached after following the vertex list `l` starting at `u`. -/
def walkEnd {n : ℕ} : Fin n → List (Fin n) → Fin n
  | u, [] => u
  | _, v :: vs => walkEnd v vs

/-- `walkEnd` composes across list concatenation. -/
theorem walkEnd_append {n : ℕ} (u : Fin n) (l₁ l₂ : List (Fin n)) :
    walkEnd u (l₁ ++ l₂) = walkEnd (walkEnd u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons v vs ih => exact ih v

/-- `walkEnd` of a list ending with `[v]` is `v`. -/
theorem walkEnd_append_singleton {n : ℕ} (u : Fin n) (l : List (Fin n)) (v : Fin n) :
    walkEnd u (l ++ [v]) = v := by
  rw [walkEnd_append]; rfl

/-- The endpoint `walkEnd u l` always belongs to `u :: l`. -/
theorem walkEnd_mem {n : ℕ} (u : Fin n) (l : List (Fin n)) : walkEnd u l ∈ u :: l := by
  induction l generalizing u with
  | nil => simp [walkEnd]
  | cons v vs ih => exact List.mem_cons_of_mem u (ih v)

/-- Product of matrix entries along the directed walk starting at `u` and visiting `l`. -/
def walkProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Fin n → List (Fin n) → ℤ
  | _, [] => 1
  | u, v :: vs => M u v * walkProd M v vs

/-- `walkProd` splits multiplicatively across list concatenation. -/
theorem walkProd_append {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (u : Fin n)
    (l₁ l₂ : List (Fin n)) :
    walkProd M u (l₁ ++ l₂) = walkProd M u l₁ * walkProd M (walkEnd u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => simp [walkProd, walkEnd]
  | cons v vs ih => simp only [List.cons_append, walkProd, walkEnd, ih, mul_assoc]

/-- Product of matrix entries around the closed walk defined by a vertex list. -/
def cycleProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (Fin n) → ℤ
  | [] => 1
  | h :: t => walkProd M h (t ++ [h])

/-- Rotating a closed walk by one vertex leaves `cycleProd` invariant. -/
theorem cycleProd_rotate_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : Fin n)
    (t : List (Fin n)) :
    cycleProd M (t ++ [h]) = cycleProd M (h :: t) := by
  cases t with
  | nil => rfl
  | cons v vs =>
      simp only [List.cons_append, cycleProd, List.append_assoc]
      rw [walkProd_append, walkProd, walkProd, walkProd_append M v vs [h]]
      simp only [List.nil_append, walkProd, mul_one]
      ring

/-- Cyclic permutation of a closed walk (`a ++ b` vs `b ++ a`) preserves `cycleProd`. -/
theorem cycleProd_append_comm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a b : List (Fin n)) :
    cycleProd M (a ++ b) = cycleProd M (b ++ a) := by
  induction a generalizing b with
  | nil => simp
  | cons h t ih =>
      calc cycleProd M ((h :: t) ++ b)
          = cycleProd M (h :: (t ++ b)) := rfl
        _ = cycleProd M ((t ++ b) ++ [h]) := (cycleProd_rotate_one M h (t ++ b)).symm
        _ = cycleProd M (t ++ (b ++ [h])) := by rw [List.append_assoc]
        _ = cycleProd M ((b ++ [h]) ++ t) := ih (b ++ [h])
        _ = cycleProd M (b ++ (h :: t)) := by simp [List.append_assoc]

/-- Splicing a closed walk `v :: q` into a closed walk `h :: (p₁ ++ v :: p₂)` at `v` multiplies
their `cycleProd` weights. -/
theorem cycleProd_splice {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h v : Fin n)
    (p₁ p₂ q : List (Fin n)) :
    cycleProd M (h :: (p₁ ++ v :: (q ++ v :: p₂))) =
      cycleProd M (h :: (p₁ ++ v :: p₂)) * cycleProd M (v :: q) := by
  simp only [cycleProd]
  have h1 : p₁ ++ v :: (q ++ v :: p₂) ++ [h] =
      (p₁ ++ [v]) ++ ((q ++ [v]) ++ (p₂ ++ [h])) := by simp [List.append_assoc]
  have h2 : p₁ ++ v :: p₂ ++ [h] = (p₁ ++ [v]) ++ (p₂ ++ [h]) := by simp [List.append_assoc]
  rw [h1, h2]
  rw [walkProd_append M h (p₁ ++ [v]), walkEnd_append_singleton,
    walkProd_append M v (q ++ [v]), walkEnd_append_singleton,
    walkProd_append M h (p₁ ++ [v]), walkEnd_append_singleton]
  ring

/-- Split a list at the first occurrence of `x`, returning `(prefix, suffix)`. -/
def splitAtFirst {α : Type*} [DecidableEq α] (x : α) : List α → List α × List α
  | [] => ([], [])
  | a :: as =>
      if a = x then ([], as)
      else let r := splitAtFirst x as; (a :: r.1, r.2)

/-- Specification of `splitAtFirst` when `x ∈ l`: `l = p ++ x :: q` and `x ∉ p`. -/
theorem splitAtFirst_spec {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    l = (splitAtFirst x l).1 ++ x :: (splitAtFirst x l).2 ∧ x ∉ (splitAtFirst x l).1 := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
      unfold splitAtFirst
      by_cases hax : a = x
      · subst hax; simp
      · simp only [hax, ↓reduceIte]
        have hx' : x ∈ as := by
          rcases List.mem_cons.mp hx with rfl | h
          · exact absurd rfl hax
          · exact h
        obtain ⟨heq, hnot⟩ := ih hx'
        refine ⟨?_, ?_⟩
        · simpa using congrArg (a :: ·) heq
        · simp only [List.mem_cons, not_or]; exact ⟨fun h => hax h.symm, hnot⟩

/-- Uniqueness of `splitAtFirst`: if `x ∉ p`, then `splitAtFirst x (p ++ x :: q) = (p, q)`. -/
theorem splitAtFirst_eq_of_append {α : Type*} [DecidableEq α] {x : α} {p q : List α}
    (hnp : x ∉ p) :
    splitAtFirst x (p ++ x :: q) = (p, q) := by
  induction p with
  | nil => simp [splitAtFirst]
  | cons a as ih =>
      have hne : a ≠ x := fun h => hnp (h ▸ List.mem_cons_self)
      have hnas : x ∉ as := fun h => hnp (List.mem_cons_of_mem a h)
      simp only [List.cons_append, splitAtFirst, hne, ↓reduceIte, ih hnas]

/-- Cyclically rotate a list so that the first occurrence of `x` moves to the head. -/
def rotateTo {α : Type*} [DecidableEq α] (x : α) (l : List α) : List α :=
  let r := splitAtFirst x l
  x :: (r.2 ++ r.1)

/-- `rotateTo x l` is a permutation of `l` whenever `x ∈ l`. -/
theorem rotateTo_perm {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    (rotateTo x l).Perm l := by
  obtain ⟨heq, _⟩ := splitAtFirst_spec hx
  unfold rotateTo
  have hp : ((x :: (splitAtFirst x l).2) ++ (splitAtFirst x l).1).Perm
      ((splitAtFirst x l).1 ++ (x :: (splitAtFirst x l).2)) := List.perm_append_comm
  rwa [← heq] at hp

/-- `rotateTo x l` preserves `cycleProd` whenever `x ∈ l`. -/
theorem cycleProd_rotateTo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {x : Fin n}
    {l : List (Fin n)} (hx : x ∈ l) :
    cycleProd M (rotateTo x l) = cycleProd M l := by
  obtain ⟨heq, _⟩ := splitAtFirst_spec hx
  unfold rotateTo
  calc cycleProd M (x :: ((splitAtFirst x l).2 ++ (splitAtFirst x l).1))
      = cycleProd M ((x :: (splitAtFirst x l).2) ++ (splitAtFirst x l).1) := rfl
    _ = cycleProd M ((splitAtFirst x l).1 ++ (x :: (splitAtFirst x l).2)) :=
        cycleProd_append_comm M _ _
    _ = cycleProd M l := by rw [← heq]

/-- Rotating a nodup list `x :: r` to any element `y ∈ x :: r` and then back to `x` is the
identity. -/
theorem rotateTo_rotateTo {α : Type*} [DecidableEq α] {x y : α} {r : List α}
    (hnd : (x :: r).Nodup) (hy : y ∈ x :: r) :
    rotateTo x (rotateTo y (x :: r)) = x :: r := by
  obtain ⟨heq, _⟩ := splitAtFirst_spec hy
  cases hsp : splitAtFirst y (x :: r) with
  | mk p q =>
      rw [hsp] at heq
      have hrot : rotateTo y (x :: r) = y :: (q ++ p) := by simp [rotateTo, hsp]
      rw [hrot]
      cases p with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simp [rotateTo, splitAtFirst]
      | cons a p' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, hr⟩ := heq
          have hxr : x ∉ r := (List.nodup_cons.mp hnd).1
          have hnx : x ∉ y :: q := by
            intro hmem; apply hxr; rw [hr]; exact List.mem_append_right p' hmem
          have hsp2 : splitAtFirst x ((y :: q) ++ x :: p') = (y :: q, p') :=
            splitAtFirst_eq_of_append hnx
          change rotateTo x ((y :: q) ++ x :: p') = x :: r
          dsimp only [rotateTo]
          rw [hsp2, hr]

/-- A clow (closed ordered walk) on `Fin n`: a head vertex `head` followed by a tail of vertices
strictly larger than `head`. -/
structure Clow (n : ℕ) where
  -- Minimum (head) vertex of the clow.
  head : Fin n
  -- Remaining vertices visited before returning to `head`.
  tail : List (Fin n)
  -- Every vertex in `tail` is strictly larger than `head`.
  hTail : ∀ v ∈ tail, head < v
  deriving DecidableEq

/-- Extensionality for `Clow`: equal heads and equal tails imply equal clows. -/
@[ext]
theorem Clow.ext {n : ℕ} {c₁ c₂ : Clow n} (h₁ : c₁.head = c₂.head) (h₂ : c₁.tail = c₂.tail) :
    c₁ = c₂ := by
  cases c₁; cases c₂; simp only at h₁ h₂; subst h₁; subst h₂; rfl

/-- Full vertex list `c.head :: c.tail` of a clow. -/
def Clow.verts {n : ℕ} (c : Clow n) : List (Fin n) := c.head :: c.tail

/-- Edge length `c.tail.length + 1` of a clow. -/
def Clow.len {n : ℕ} (c : Clow n) : ℕ := c.tail.length + 1

/-- Closed-walk matrix weight of a clow. -/
def Clow.weight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (c : Clow n) : ℤ :=
  cycleProd M c.verts

/-- Every vertex of a clow is `≥ c.head`. -/
theorem Clow.head_le_of_mem {n : ℕ} {c : Clow n} {v : Fin n} (hv : v ∈ c.verts) :
    c.head ≤ v := by
  rcases List.mem_cons.mp hv with rfl | ht
  · exact le_rfl
  · exact le_of_lt (c.hTail v ht)

/-- Every vertex of a clow distinct from `c.head` is strictly larger than `c.head`. -/
theorem Clow.head_lt_of_mem_ne {n : ℕ} {c : Clow n} {v : Fin n} (hv : v ∈ c.verts)
    (hne : v ≠ c.head) : c.head < v := by
  rcases List.mem_cons.mp hv with rfl | ht
  · exact absurd rfl hne
  · exact c.hTail v ht

/-- The head of a clow never appears in its tail. -/
theorem Clow.head_not_mem_tail {n : ℕ} (c : Clow n) : c.head ∉ c.tail :=
  fun h => lt_irrefl c.head (c.hTail c.head h)

/-- A clow sequence of total length `n`: a list of clows with strictly increasing heads whose
lengths sum to `n`. -/
structure ClowSeq (n : ℕ) where
  -- Ordered list of clows.
  clows : List (Clow n)
  -- Clow heads are strictly increasing.
  hHeads : (clows.map Clow.head).Pairwise (· < ·)
  -- Sum of clow lengths equals `n`.
  hLen : (clows.map Clow.len).sum = n
  deriving DecidableEq

/-- Extensionality for `ClowSeq`: equal clow lists imply equal clow sequences. -/
@[ext]
theorem ClowSeq.ext {n : ℕ} {cs₁ cs₂ : ClowSeq n} (h : cs₁.clows = cs₂.clows) : cs₁ = cs₂ := by
  cases cs₁; cases cs₂; simp only at h; subst h; rfl

/-- Total number of clows is at most `n` (since each clow has length `≥ 1`). -/
theorem ClowSeq.clows_length_le {n : ℕ} (cs : ClowSeq n) : cs.clows.length ≤ n := by
  have hle : ∀ L : List (Clow n), L.length ≤ (L.map Clow.len).sum := by
    intro L
    induction L with
    | nil => simp
    | cons c rest ih => simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.len]; omega
  calc cs.clows.length ≤ (cs.clows.map Clow.len).sum := hle cs.clows
    _ = n := cs.hLen

/-- Signed matrix weight `(-1)^(n - k) * ∏ c, c.weight M` of a clow sequence with `k` clows. -/
def ClowSeq.signedWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (cs : ClowSeq n) : ℤ :=
  (-1 : ℤ) ^ (n - cs.clows.length) * (cs.clows.map (Clow.weight M)).prod

/-- A clow sequence is a cycle cover iff all vertices across all its clows are pairwise distinct. -/
def ClowSeq.IsCycleCover {n : ℕ} (cs : ClowSeq n) : Prop :=
  (cs.clows.flatMap Clow.verts).Nodup

instance {n : ℕ} (cs : ClowSeq n) : Decidable cs.IsCycleCover := by
  unfold ClowSeq.IsCycleCover; infer_instance

/-- State vertex index `1 + (ℓ * n + h) * n + u` in `clowDAG M` (for `n ≥ 1`). -/
def clowStateIdx (n ℓ h u : ℕ) : ℕ := 1 + (ℓ * n + h) * n + u

/-- Single-step weight between clow-path states `(h, u)` and `(h', v)` in `clowDAG M`. -/
def clowStepWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n × Fin n) : ℤ :=
  if b.1 = a.1 then
    if a.1 < b.2 then -M a.2 b.2 else 0
  else
    if a.1 < b.1 ∧ b.2 = b.1 then M a.2 a.1 else 0

/-- Valid transition predicate between consecutive clow-path states `(h, u)` and `(h', v)`. -/
def IsValidClowStep {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  (b.1 = a.1 ∧ a.1 < b.2) ∨ (a.1 < b.1 ∧ b.2 = b.1)

instance {n : ℕ} (a b : Fin n × Fin n) : Decidable (IsValidClowStep a b) := by
  unfold IsValidClowStep; infer_instance

/-- Invalid transitions always have zero `clowStepWeight`. -/
theorem clowStepWeight_eq_zero_of_not_valid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {a b : Fin n × Fin n} (h : ¬ IsValidClowStep a b) :
    clowStepWeight M a b = 0 := by
  unfold clowStepWeight IsValidClowStep at *
  by_cases h1 : b.1 = a.1
  · simp only [h1, ↓reduceIte]
    have h2 : ¬ a.1 < b.2 := fun hlt => h (Or.inl ⟨h1, hlt⟩)
    simp [h2]
  · simp only [h1, ↓reduceIte]
    have h2 : ¬ (a.1 < b.1 ∧ b.2 = b.1) := fun hr => h (Or.inr hr)
    simp [h2]

/-- Raw index-level edge weight of `clowDAG M` for `n ≠ 0` on `u, v : ℕ`. -/
def clowDAGWeight {n : ℕ} (hn : n ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ) (u v : ℕ) : ℤ :=
  if u = 0 then
    if 1 ≤ v ∧ v ≤ n * n * n then
      let s := v - 1
      if s / (n * n) = 0 ∧ (s % (n * n)) % n = (s % (n * n)) / n then 1 else 0
    else 0
  else if 1 ≤ u ∧ u ≤ n * n * n then
    let su := u - 1
    let ℓu := su / (n * n)
    let remu := su % (n * n)
    have hnPos : 0 < n := by omega
    have hhu : remu / n < n :=
      Nat.div_lt_of_lt_mul (Nat.mod_lt su (Nat.mul_pos hnPos hnPos))
    have huu : remu % n < n := Nat.mod_lt remu hnPos
    if 1 ≤ v ∧ v ≤ n * n * n then
      let sv := v - 1
      let ℓv := sv / (n * n)
      let remv := sv % (n * n)
      have hhv : remv / n < n :=
        Nat.div_lt_of_lt_mul (Nat.mod_lt sv (Nat.mul_pos hnPos hnPos))
      have hvv : remv % n < n := Nat.mod_lt remv hnPos
      if ℓv = ℓu + 1 then
        clowStepWeight M (⟨remu / n, hhu⟩, ⟨remu % n, huu⟩) (⟨remv / n, hhv⟩, ⟨remv % n, hvv⟩)
      else 0
    else if v = n * n * n + 1 then
      if ℓu = n - 1 then M ⟨remu % n, huu⟩ ⟨remu / n, hhu⟩ else 0
    else 0
  else 0

/-- The `O(n^3)`-vertex Mahajan–Vinay clow-sequence `SignedDAG` for an `n × n` integer matrix `M`.
For `n = 0`, it has 1 vertex (`pathSum = 1 = M.det`); for `n ≥ 1`, it has `n^3 + 2` vertices:
source `0`, layered states `(ℓ, h, u)` at index `1 + (ℓ * n + h) * n + u`, and sink `n^3 + 1`. -/
def clowDAG {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : SignedDAG where
  numVerts := if n = 0 then 1 else n * n * n + 2
  hPos := by split_ifs <;> omega
  weight := fun u v => if hn : n = 0 then 0 else clowDAGWeight hn M u.val v.val
  hForward := fun u v hne => by
    by_cases hn : n = 0
    · simp [hn] at hne
    · simp only [hn, ↓reduceDIte] at hne
      unfold clowDAGWeight at hne
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceIte] at hne
        by_cases hv : 1 ≤ v.val ∧ v.val ≤ n * n * n
        · omega
        · simp [hv] at hne
      · simp only [hu0, ↓reduceIte] at hne
        by_cases hu : 1 ≤ u.val ∧ u.val ≤ n * n * n
        · simp only [hu, and_self, ↓reduceIte] at hne
          by_cases hv : 1 ≤ v.val ∧ v.val ≤ n * n * n
          · simp only [hv, and_self, ↓reduceIte] at hne
            by_cases hℓ : (v.val - 1) / (n * n) = (u.val - 1) / (n * n) + 1
            · have hn2 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
              have hdivu := Nat.div_add_mod (u.val - 1) (n * n)
              have hmodu := Nat.mod_lt (u.val - 1) hn2
              have hdivv := Nat.div_add_mod (v.val - 1) (n * n)
              rw [hℓ] at hdivv
              have hexp : n * n * ((u.val - 1) / (n * n) + 1) =
                  n * n * ((u.val - 1) / (n * n)) + n * n := by ring
              omega
            · simp [hℓ] at hne
          · simp only [hv, ↓reduceIte] at hne
            by_cases hvsnk : v.val = n * n * n + 1
            · omega
            · simp [hvsnk] at hne
        · simp [hu] at hne

/-- Edge-weight projection of `clowDAG M` for `n ≠ 0` reduces directly to `clowDAGWeight`. -/
theorem clowDAG_weight_eq {n : ℕ} (hn : n ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ)
    (u v : Fin (clowDAG M).numVerts) :
    (clowDAG M).weight u v = clowDAGWeight hn M u.val v.val := by
  dsimp only [clowDAG]; simp only [hn, ↓reduceDIte]

/-- Arithmetic decoding lemma for `clowStateIdx`: recovering `(ℓ, h, u)` from
`1 + (ℓ * n + h) * n + u - 1`. -/
theorem clowStateIdx_decode {n ℓ h u : ℕ} (hℓ : ℓ < n) (hh : h < n) (hu : u < n) :
    let s := clowStateIdx n ℓ h u - 1
    s < n * n * n ∧
      s / (n * n) = ℓ ∧
      (s % (n * n)) / n = h ∧
      (s % (n * n)) % n = u := by
  have hs : clowStateIdx n ℓ h u - 1 = ℓ * (n * n) + (h * n + u) := by
    unfold clowStateIdx; ring_nf; omega
  have hrem_lt : h * n + u < n * n := by
    have : (h + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  have hlt : ℓ * (n * n) + (h * n + u) < n * n * n := by
    have : (ℓ + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
    nlinarith
  have hdiv1 : (ℓ * (n * n) + (h * n + u)) / (n * n) = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos (by omega) (by omega)),
      Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hmod1 : (ℓ * (n * n) + (h * n + u)) % (n * n) = h * n + u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (h * n + u) / n = h := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]
  have hmod2 : (h * n + u) % n = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  refine ⟨by rw [hs]; exact hlt, by rw [hs, hdiv1], by rw [hs, hmod1, hdiv2],
    by rw [hs, hmod1, hmod2]⟩

/-- Total weight of a sequence of `(head, vertex)` pairs as traversed in `clowDAG M`. -/
def pathListWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (Fin n × Fin n) → ℤ
  | [] => 1
  | [(h, u)] => M u h
  | a :: b :: rest => clowStepWeight M a b * pathListWeight M (b :: rest)

/-- Prefix transition product `∏ i : Fin ℓ, clowStepWeight M (p i.castSucc) (p i.succ)` for a
length-`(ℓ + 1)` state sequence `p : Fin (ℓ + 1) → Fin n × Fin n`. -/
def clowPrefixWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ)
    (p : Fin (ℓ + 1) → Fin n × Fin n) : ℤ :=
  ∏ i : Fin ℓ, clowStepWeight M (p i.castSucc) (p i.succ)

/-- Bounds on `clowStateIdx n ℓ h u`: always between `1` and `n^3`. -/
theorem clowStateIdx_bounds {n ℓ h u : ℕ} (hℓ : ℓ < n) (hh : h < n) (hu : u < n) :
    1 ≤ clowStateIdx n ℓ h u ∧ clowStateIdx n ℓ h u ≤ n * n * n := by
  have hd := clowStateIdx_decode hℓ hh hu
  have h1 : 1 ≤ clowStateIdx n ℓ h u := by unfold clowStateIdx; omega
  have h2 := hd.1
  omega

/-- Reindexing helper: summing a function over all vertices in layer `ℓ < n` of `clowDAG M`
equals summing over `(h, u) : Fin n × Fin n` at `clowStateIdx n ℓ h.val u.val`. -/
theorem clowDAG_sum_layer {n : ℕ} (hn : n ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ)
    (ℓ : ℕ) (hℓ : ℓ < n) (f : Fin (clowDAG M).numVerts → ℤ)
    (hzero : ∀ w : Fin (clowDAG M).numVerts,
      ¬ (1 ≤ w.val ∧ w.val ≤ n * n * n ∧ (w.val - 1) / (n * n) = ℓ) → f w = 0) :
    (∑ w : Fin (clowDAG M).numVerts, f w) =
      ∑ hu : Fin n × Fin n,
        f ⟨clowStateIdx n ℓ hu.1.val hu.2.val, by
          have hV : (clowDAG M).numVerts = n * n * n + 2 := by simp [clowDAG, hn]
          have hb := clowStateIdx_bounds hℓ hu.1.isLt hu.2.isLt
          omega⟩ := by
  have hV : (clowDAG M).numVerts = n * n * n + 2 := by simp [clowDAG, hn]
  let S := Finset.univ.filter fun w : Fin (clowDAG M).numVerts =>
    1 ≤ w.val ∧ w.val ≤ n * n * n ∧ (w.val - 1) / (n * n) = ℓ
  rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun w _ =>
      let rem := (w.val - 1) % (n * n)
      (⟨rem / n, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩,
       ⟨rem % n, Nat.mod_lt _ (by omega)⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      have hp1 : ((w₁.val - 1) % (n * n)) / n = ((w₂.val - 1) % (n * n)) / n := by
        simpa using congrArg (fun p => p.1.val) heq
      have hp2 : ((w₁.val - 1) % (n * n)) % n = ((w₂.val - 1) % (n * n)) % n := by
        simpa using congrArg (fun p => p.2.val) heq
      have hrem : (w₁.val - 1) % (n * n) = (w₂.val - 1) % (n * n) := by
        have d1 := Nat.div_add_mod ((w₁.val - 1) % (n * n)) n
        have d2 := Nat.div_add_mod ((w₂.val - 1) % (n * n)) n
        rw [hp1, hp2] at d1; omega
      have hdiv1 := Nat.div_add_mod (w₁.val - 1) (n * n)
      have hdiv2 := Nat.div_add_mod (w₂.val - 1) (n * n)
      rw [h1.2.2, hrem] at hdiv1; rw [h2.2.2] at hdiv2
      exact Fin.ext (by omega)
    · intro hu _
      have hd := clowStateIdx_decode hℓ hu.1.isLt hu.2.isLt
      have hb := clowStateIdx_bounds hℓ hu.1.isLt hu.2.isLt
      refine ⟨⟨clowStateIdx n ℓ hu.1.val hu.2.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, hb.2, hd.2.1⟩, ?_⟩
      exact Prod.ext (Fin.ext hd.2.2.1) (Fin.ext hd.2.2.2)
    · intro w hw
      have hmem := (Finset.mem_filter.mp hw).2
      congr 1
      apply Fin.ext
      have d1 := Nat.div_add_mod (w.val - 1) (n * n)
      have d2 := Nat.div_add_mod ((w.val - 1) % (n * n)) n
      rw [hmem.2.2] at d1
      have hre : 1 + (ℓ * n + (w.val - 1) % (n * n) / n) * n + (w.val - 1) % (n * n) % n =
          1 + (n * n * ℓ + (n * ((w.val - 1) % (n * n) / n) + (w.val - 1) % (n * n) % n)) := by
        ring
      change w.val = 1 + (ℓ * n + (w.val - 1) % (n * n) / n) * n + (w.val - 1) % (n * n) % n
      rw [hre, d2, d1]; omega
  · intro w _ hnot
    exact hzero w (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- DP invariant for `clowDAG M`: at layer `ℓ < n` and state `(h, u)`, `dp (clowStateIdx n ℓ h u)`
equals the sum of `clowPrefixWeight M ℓ p` over all sequences `p : Fin (ℓ + 1) → Fin n × Fin n`
starting with `(p 0).2 = (p 0).1` and ending at `p (Fin.last ℓ) = (h, u)`. -/
theorem clowDAG_dp_state {n : ℕ} (hn : n ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ) :
    ∀ (ℓ : ℕ), ℓ < n → ∀ (h u : Fin n),
      (clowDAG M).dp (clowStateIdx n ℓ h.val u.val) =
        ∑ p : Fin (ℓ + 1) → Fin n × Fin n,
          if (p 0).2 = (p 0).1 ∧ p (Fin.last ℓ) = (h, u) then
            clowPrefixWeight M ℓ p
          else 0 := by
  have hV : (clowDAG M).numVerts = n * n * n + 2 := by simp [clowDAG, hn]
  intro ℓ
  induction ℓ with
  | zero =>
      intro hℓ h u
      have hdec := clowStateIdx_decode hℓ h.isLt u.isLt
      have hbd := clowStateIdx_bounds hℓ h.isLt u.isLt
      let vFin : Fin (clowDAG M).numVerts := ⟨clowStateIdx n 0 h.val u.val, by omega⟩
      have hvPos : 0 < vFin.val := by dsimp [vFin]; omega
      rw [show clowStateIdx n 0 h.val u.val = vFin.val from rfl,
        (clowDAG M).dp_eq_sum_univ vFin hvPos]
      have h0lt : 0 < (clowDAG M).numVerts := (clowDAG M).hPos
      rw [Finset.sum_eq_single ⟨0, h0lt⟩]
      · simp only [SignedDAG.dp_zero, one_mul, clowDAG_weight_eq hn M]
        have hw0 : clowDAGWeight hn M 0 vFin.val = if u = h then 1 else 0 := by
          dsimp only [vFin]
          unfold clowDAGWeight
          simp only [↓reduceIte, hbd.1, hbd.2, and_self, hdec.2.1, hdec.2.2.1, hdec.2.2.2]
          by_cases heq : u = h
          · subst heq; simp
          · have hne : u.val ≠ h.val := fun hv => heq (Fin.ext hv)
            simp [heq, hne]
        rw [hw0]
        let p0 : Fin 1 → Fin n × Fin n := fun _ => (h, u)
        symm
        rw [Finset.sum_eq_single p0]
        · simp [p0, clowPrefixWeight]
        · intro p _ hne
          have hp0 : p 0 ≠ (h, u) := fun heq =>
            hne (funext fun i => by rw [Fin.eq_zero i]; exact heq)
          simp [hp0]
        · intro hm; exact absurd (Finset.mem_univ p0) hm
      · intro w _ hne
        have hw0 : w.val ≠ 0 := fun hz => hne (Fin.ext hz)
        rw [clowDAG_weight_eq hn M]
        have hwt : clowDAGWeight hn M w.val vFin.val = 0 := by
          dsimp only [vFin]
          unfold clowDAGWeight
          simp only [hw0, ↓reduceIte]
          by_cases hwin : 1 ≤ w.val ∧ w.val ≤ n * n * n
          · have hne1 : (clowStateIdx n 0 h.val u.val - 1) / (n * n) ≠
                (w.val - 1) / (n * n) + 1 := by
              rw [hdec.2.1]; exact (Nat.succ_ne_zero _).symm
            simp [hwin, hbd, hne1]
          · simp [hwin]
        simp [hwt]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | succ ℓ ih =>
      intro hℓ h' v
      have hdec := clowStateIdx_decode hℓ h'.isLt v.isLt
      have hbd := clowStateIdx_bounds hℓ h'.isLt v.isLt
      let vFin : Fin (clowDAG M).numVerts := ⟨clowStateIdx n (ℓ + 1) h'.val v.val, by omega⟩
      have hvPos : 0 < vFin.val := by dsimp [vFin]; omega
      rw [show clowStateIdx n (ℓ + 1) h'.val v.val = vFin.val from rfl,
        (clowDAG M).dp_eq_sum_univ vFin hvPos]
      rw [clowDAG_sum_layer hn M ℓ (by omega) _ (fun w hnot => by
        rw [clowDAG_weight_eq hn M]
        have hwt : clowDAGWeight hn M w.val vFin.val = 0 := by
          dsimp only [vFin]
          unfold clowDAGWeight
          by_cases hw0 : w.val = 0
          · have hnz : (clowStateIdx n (ℓ + 1) h'.val v.val - 1) / (n * n) ≠ 0 := by
              have := hdec.2.1; omega
            simp [hw0, hbd, hnz]
          · simp only [hw0, ↓reduceIte]
            by_cases hwin : 1 ≤ w.val ∧ w.val ≤ n * n * n
            · have hℓne : (clowStateIdx n (ℓ + 1) h'.val v.val - 1) / (n * n) ≠
                  (w.val - 1) / (n * n) + 1 := by
                intro heq; apply hnot; refine ⟨hwin.1, hwin.2, ?_⟩; have := hdec.2.1; omega
              simp [hwin, hbd, hℓne]
            · simp [hwin]
        simp [hwt])]
      have hterm : ∀ hu : Fin n × Fin n,
          (clowDAG M).weight
            ⟨clowStateIdx n ℓ hu.1.val hu.2.val, by
              have hb := clowStateIdx_bounds (by omega : ℓ < n) hu.1.isLt hu.2.isLt; omega⟩
            vFin = clowStepWeight M hu (h', v) := by
        intro hu
        rw [clowDAG_weight_eq hn M]
        have hd := clowStateIdx_decode (by omega : ℓ < n) hu.1.isLt hu.2.isLt
        have hb := clowStateIdx_bounds (by omega : ℓ < n) hu.1.isLt hu.2.isLt
        have hw0 : clowStateIdx n ℓ hu.1.val hu.2.val ≠ 0 := by omega
        have hℓeq : (clowStateIdx n (ℓ + 1) h'.val v.val - 1) / (n * n) =
            (clowStateIdx n ℓ hu.1.val hu.2.val - 1) / (n * n) + 1 := by
          rw [hdec.2.1, hd.2.1]
        dsimp only [vFin]
        unfold clowDAGWeight
        simp only [hw0, ↓reduceIte, hb.1, hb.2, hbd.1, hbd.2, and_self, hℓeq]
        exact congr (congrArg (clowStepWeight M)
          (Prod.ext (Fin.ext hd.2.2.1) (Fin.ext hd.2.2.2)))
          (Prod.ext (Fin.ext hdec.2.2.1) (Fin.ext hdec.2.2.2))
      simp_rw [hterm, ih (by omega), Finset.sum_mul]
      rw [Finset.sum_comm]
      have hfactor : ∀ q : Fin (ℓ + 1) → Fin n × Fin n,
          (∑ hu : Fin n × Fin n,
            (if (q 0).2 = (q 0).1 ∧ q (Fin.last ℓ) = hu then clowPrefixWeight M ℓ q else 0) *
              clowStepWeight M hu (h', v)) =
          if (q 0).2 = (q 0).1 then
            clowPrefixWeight M ℓ q * clowStepWeight M (q (Fin.last ℓ)) (h', v)
          else 0 := by
        intro q
        rw [Finset.sum_eq_single (q (Fin.last ℓ))]
        · by_cases h0 : (q 0).2 = (q 0).1 <;> simp [h0]
        · intro hu _ hne
          have hne' : q (Fin.last ℓ) ≠ hu := hne.symm
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hfactor]
      symm
      let T := Finset.univ.filter fun p : Fin (ℓ + 2) → Fin n × Fin n =>
        p (Fin.last (ℓ + 1)) = (h', v)
      rw [← Finset.sum_subset (s₁ := T) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun p _ => fun i : Fin (ℓ + 1) => p i.castSucc)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          funext i
          refine Fin.lastCases (h1.trans h2.symm) (fun j => congrFun heq j) i
        · intro q _
          refine ⟨Fin.snoc q (h', v),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.snoc_last]⟩,
            funext fun j => by simp [Fin.snoc_castSucc]⟩
        · intro p hp
          have hlast := (Finset.mem_filter.mp hp).2
          have h0 : p 0 = p (0 : Fin (ℓ + 1)).castSucc := rfl
          simp only [hlast, and_true]
          rw [h0]
          split_ifs with hcond
          · unfold clowPrefixWeight
            rw [Fin.prod_univ_castSucc]
            have hlast2 : (Fin.last ℓ : Fin (ℓ + 1)).succ = Fin.last (ℓ + 1) := rfl
            rw [hlast2, hlast]; rfl
          · rfl
      · intro p _ hnot
        have hne : p (Fin.last (ℓ + 1)) ≠ (h', v) := fun heq =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        simp [hne]

/-- `clowDAG M` pathSum as a sum over all length-`n` state sequences `p : Fin n → Fin n × Fin n`
(for `n ≥ 1`). -/
theorem clowDAG_pathSum_eq_sum_paths {n : ℕ} (hn : n ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ) :
    (clowDAG M).pathSum =
      ∑ p : Fin n → Fin n × Fin n,
        if (p ⟨0, by omega⟩).2 = (p ⟨0, by omega⟩).1 then
          pathListWeight M (List.ofFn p)
        else 0 := by
  have hV : (clowDAG M).numVerts = n * n * n + 2 := by simp [clowDAG, hn]
  have hsnkPos : 0 < (clowDAG M).numVerts - 1 := by omega
  let snk : Fin (clowDAG M).numVerts := ⟨(clowDAG M).numVerts - 1, by omega⟩
  rw [(clowDAG M).pathSum_eq_dp, show (clowDAG M).numVerts - 1 = snk.val from rfl,
    (clowDAG M).dp_eq_sum_univ snk hsnkPos]
  rw [clowDAG_sum_layer hn M (n - 1) (by omega) _ (fun w hnot => by
    rw [clowDAG_weight_eq hn M]
    have hwt : clowDAGWeight hn M w.val snk.val = 0 := by
      have hsnkval : snk.val = n * n * n + 1 := by dsimp [snk]; omega
      have hsnk_not : ¬ (1 ≤ snk.val ∧ snk.val ≤ n * n * n) := by omega
      unfold clowDAGWeight
      by_cases hw0 : w.val = 0
      · simp [hw0, hsnk_not]
      · simp only [hw0, ↓reduceIte]
        by_cases hwin : 1 ≤ w.val ∧ w.val ≤ n * n * n
        · have hne : (w.val - 1) / (n * n) ≠ n - 1 := fun heq => hnot ⟨hwin.1, hwin.2, heq⟩
          simp [hwin, hsnkval, hne]
        · simp [hwin]
    simp [hwt])]
  have hterm : ∀ hu : Fin n × Fin n,
      (clowDAG M).weight
        ⟨clowStateIdx n (n - 1) hu.1.val hu.2.val, by
          have hb := clowStateIdx_bounds (by omega : n - 1 < n) hu.1.isLt hu.2.isLt; omega⟩
        snk = M hu.2 hu.1 := by
    intro hu
    rw [clowDAG_weight_eq hn M]
    have hd := clowStateIdx_decode (by omega : n - 1 < n) hu.1.isLt hu.2.isLt
    have hb := clowStateIdx_bounds (by omega : n - 1 < n) hu.1.isLt hu.2.isLt
    have hw0 : clowStateIdx n (n - 1) hu.1.val hu.2.val ≠ 0 := by omega
    have hsnkval : snk.val = n * n * n + 1 := by dsimp [snk]; omega
    have hsnk_not : ¬ (1 ≤ n * n * n + 1 ∧ n * n * n + 1 ≤ n * n * n) := by omega
    unfold clowDAGWeight
    simp only [hw0, ↓reduceIte, hb.1, hb.2, and_self, hsnkval, hsnk_not, hd.2.1]
    exact congr (congrArg M (Fin.ext hd.2.2.2)) (Fin.ext hd.2.2.1)
  simp_rw [hterm]
  have hcast : ∀ (m : ℕ) (hm : m + 1 = n),
      (∑ hu : Fin n × Fin n,
        (clowDAG M).dp (clowStateIdx n m hu.1.val hu.2.val) * M hu.2 hu.1) =
      ∑ p : Fin (m + 1) → Fin n × Fin n,
        if (p 0).2 = (p 0).1 then
          clowPrefixWeight M m p * M (p (Fin.last m)).2 (p (Fin.last m)).1
        else 0 := by
    intro m hm
    simp_rw [clowDAG_dp_state hn M m (by omega), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p (Fin.last m))]
    · by_cases h0 : (p 0).2 = (p 0).1 <;> simp [h0]
    · intro hu _ hne
      have hne' : p (Fin.last m) ≠ hu := hne.symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpw : ∀ (m : ℕ) (p : Fin (m + 1) → Fin n × Fin n),
      clowPrefixWeight M m p * M (p (Fin.last m)).2 (p (Fin.last m)).1 =
        pathListWeight M (List.ofFn p) := by
    intro m
    induction m with
    | zero => intro p; simp [clowPrefixWeight, pathListWeight]
    | succ m ih =>
        intro p
        have hof : List.ofFn p = p 0 :: p (1 : Fin (m + 2)) ::
            List.ofFn (fun i : Fin m => p i.succ.succ) := by
          rw [List.ofFn_succ, List.ofFn_succ]; rfl
        have hof' : List.ofFn (fun i : Fin (m + 1) => p i.succ) =
            p (1 : Fin (m + 2)) :: List.ofFn (fun i : Fin m => p i.succ.succ) := by
          rw [List.ofFn_succ]; rfl
        rw [hof, pathListWeight, ← hof', ← ih (fun i => p i.succ)]
        unfold clowPrefixWeight
        rw [Fin.prod_univ_succ, mul_assoc]; rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, hcast m rfl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hpw m p]; rfl

/-- Valid length-`n` clow path as a decidable subtype of `Fin n → Fin n × Fin n`. -/
abbrev ValidClowPath (n : ℕ) :=
  { p : Fin n → Fin n × Fin n //
    (∀ h0 : 0 < n, (p ⟨0, h0⟩).2 = (p ⟨0, h0⟩).1) ∧
    ∀ i : Fin (n - 1),
      IsValidClowStep (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) }

/-- Flatten a list of clows into its `(head, vertex)` path list. -/
def clowListToPath {n : ℕ} (L : List (Clow n)) : List (Fin n × Fin n) :=
  L.flatMap fun c => c.verts.map (c.head, ·)

/-- Length of `clowListToPath L` equals `(L.map Clow.len).sum`. -/
theorem clowListToPath_length {n : ℕ} (L : List (Clow n)) :
    (clowListToPath L).length = (L.map Clow.len).sum := by
  induction L with
  | nil => rfl
  | cons c rest ih =>
      change (c.verts.map (c.head, ·) ++ clowListToPath rest).length =
        c.len + (rest.map Clow.len).sum
      rw [List.length_append, List.length_map, ih]
      simp [Clow.verts, Clow.len]

/-- Auxiliary parser grouping consecutive `(h, v)` pairs with identical head into `(h, tail)` pairs. -/
def groupClowAux {n : ℕ} (h : Fin n) (acc : List (Fin n)) :
    List (Fin n × Fin n) → List (Fin n × List (Fin n))
  | [] => [(h, acc)]
  | (h', v) :: rest =>
      if h' = h then groupClowAux h (acc ++ [v]) rest
      else (h, acc) :: groupClowAux h' [] rest

/-- Parsing `clowListToPath L` with strictly increasing heads recovers `(c.head, c.tail)`. -/
theorem groupClowAux_clowListToPath {n : ℕ} :
    ∀ (L : List (Clow n)) (h : Fin n) (acc : List (Fin n)),
      (L.map Clow.head).Pairwise (· < ·) →
      (∀ c ∈ L, h < c.head) →
      groupClowAux h acc (clowListToPath L) =
        (h, acc) :: L.map (fun c => (c.head, c.tail)) := by
  intro L
  induction L with
  | nil => intro h acc _ _; simp [clowListToPath, groupClowAux]
  | cons c rest ih =>
      intro h acc hpw hgt
      have hlt : h < c.head := hgt c List.mem_cons_self
      have hne : c.head ≠ h := ne_of_gt hlt
      have hsub : ∀ (t a : List (Fin n)) (ps : List (Fin n × Fin n)),
          groupClowAux c.head a (t.map (c.head, ·) ++ ps) =
            groupClowAux c.head (a ++ t) ps := by
        intro t
        induction t with
        | nil => intro a ps; simp
        | cons x xs iht =>
            intro a ps
            simp only [List.map_cons, List.cons_append, groupClowAux, ↓reduceIte, iht,
              List.append_assoc]; rfl
      have hunfold : clowListToPath (c :: rest) =
          (c.head, c.head) :: (c.tail.map (c.head, ·) ++ clowListToPath rest) := rfl
      rw [hunfold, groupClowAux]
      simp only [hne, ↓reduceIte]
      rw [hsub c.tail [] (clowListToPath rest), List.nil_append]
      have hpw' := List.pairwise_cons.mp hpw
      have hgt' : ∀ c' ∈ rest, c.head < c'.head := fun c' hc' =>
        hpw'.1 c'.head (List.mem_map.mpr ⟨c', hc', rfl⟩)
      rw [ih c.head c.tail hpw'.2 hgt']
      rfl

/-- `clowListToPath` is injective on head-strictly-increasing clow lists. -/
theorem clowListToPath_injective {n : ℕ} {L₁ L₂ : List (Clow n)}
    (hp₁ : (L₁.map Clow.head).Pairwise (· < ·))
    (hp₂ : (L₂.map Clow.head).Pairwise (· < ·))
    (heq : clowListToPath L₁ = clowListToPath L₂) : L₁ = L₂ := by
  cases L₁ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons c₂ r₂ => simp [clowListToPath, Clow.verts] at heq
  | cons c₁ r₁ =>
      cases L₂ with
      | nil => simp [clowListToPath, Clow.verts] at heq
      | cons c₂ r₂ =>
          have hhead : c₁.head = c₂.head := by
            have := congrArg List.head? heq
            simp [clowListToPath, Clow.verts] at this
            exact this
          have hsub : ∀ (h : Fin n) (t a : List (Fin n)) (ps : List (Fin n × Fin n)),
              groupClowAux h a (t.map (h, ·) ++ ps) = groupClowAux h (a ++ t) ps := by
            intro h t
            induction t with
            | nil => intro a ps; simp
            | cons x xs iht =>
                intro a ps
                simp only [List.map_cons, List.cons_append, groupClowAux, ↓reduceIte, iht,
                  List.append_assoc]; rfl
          have hparse : ∀ (c : Clow n) (r : List (Clow n)),
              ((c :: r).map Clow.head).Pairwise (· < ·) →
              groupClowAux c.head [] (clowListToPath (c :: r)).tail =
                (c :: r).map (fun x => (x.head, x.tail)) := by
            intro c r hpw
            have hpw' := List.pairwise_cons.mp hpw
            have hunfold : (clowListToPath (c :: r)).tail =
                c.tail.map (c.head, ·) ++ clowListToPath r := rfl
            rw [hunfold, hsub c.head c.tail [] (clowListToPath r), List.nil_append]
            exact groupClowAux_clowListToPath r c.head c.tail hpw'.2
              (fun c' hc' => hpw'.1 c'.head (List.mem_map.mpr ⟨c', hc', rfl⟩))
          have hm : (c₁ :: r₁).map (fun x => (x.head, x.tail)) =
              (c₂ :: r₂).map (fun x => (x.head, x.tail)) := by
            rw [← hparse c₁ r₁ hp₁, ← hparse c₂ r₂ hp₂, hhead, heq]
          exact List.map_injective_iff.mpr (fun a b h => by
            simp only [Prod.mk.injEq] at h; exact Clow.ext h.1 h.2) hm

/-- Validity predicate on a tail of `(head, vertex)` pairs following a current state with head `h`. -/
def IsValidPathTail {n : ℕ} : Fin n → List (Fin n × Fin n) → Prop
  | _, [] => True
  | h, (h', v) :: rest => ((h' = h ∧ h < v) ∨ (h < h' ∧ v = h')) ∧ IsValidPathTail h' rest

/-- Parse a valid `(head, vertex)` tail into a strictly head-ordered list of clows. -/
def buildClows {n : ℕ} (h : Fin n) (acc : List (Fin n)) (hacc : ∀ v ∈ acc, h < v) :
    (rest : List (Fin n × Fin n)) → IsValidPathTail h rest →
    { L : List (Clow n) //
      (L.map Clow.head).Pairwise (· < ·) ∧
      clowListToPath L = (h, h) :: acc.map (h, ·) ++ rest ∧
      ∀ c ∈ L, h ≤ c.head }
  | [], _ =>
      ⟨[⟨h, acc, hacc⟩], by simp, by simp [clowListToPath, Clow.verts], by simp⟩
  | (h', v) :: rest, ⟨hstep, htail⟩ =>
      if heq : h' = h then
        have hlt : h < v := by rcases hstep with ⟨_, hv⟩ | ⟨hl, _⟩; exact hv; exact absurd heq (ne_of_gt hl)
        have hacc' : ∀ w ∈ acc ++ [v], h < w := by
          intro w hw
          rcases List.mem_append.mp hw with ha | hb
          · exact hacc w ha
          · simp only [List.mem_singleton] at hb; subst hb; exact hlt
        let ⟨L, hpw, hpath, hle⟩ := buildClows h (acc ++ [v]) hacc' rest (heq ▸ htail)
        ⟨L, hpw, by rw [hpath, heq]; simp [List.append_assoc], hle⟩
      else
        have hstep' : h < h' ∧ v = h' := by
          rcases hstep with ⟨he, _⟩ | hr; exact absurd he heq; exact hr
        let ⟨L', hpw', hpath', hle'⟩ := buildClows h' [] (by simp) rest htail
        ⟨⟨h, acc, hacc⟩ :: L',
          List.pairwise_cons.mpr ⟨fun x hx => by
            obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
            exact lt_of_lt_of_le hstep'.1 (hle' c' hc'), hpw'⟩,
          by
            change (h, h) :: acc.map (h, ·) ++ clowListToPath L' = _
            rw [hpath']
            simp [hstep'.2],
          fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact le_rfl
            · exact le_of_lt (lt_of_lt_of_le hstep'.1 (hle' c hc'))⟩

/-- Adjacent steps in `clowListToPath L` are always valid clow transitions. -/
theorem clowListToPath_valid_steps {n : ℕ} (L : List (Clow n))
    (hpw : (L.map Clow.head).Pairwise (· < ·)) :
    ∀ (i : ℕ) (hi : i + 1 < (clowListToPath L).length),
      IsValidClowStep ((clowListToPath L)[i]'(by omega)) ((clowListToPath L)[i + 1]'hi) := by
  have haux : ∀ (M : List (Clow n)), (M.map Clow.head).Pairwise (· < ·) →
      ∀ (i : ℕ) (hi : i + 1 < (clowListToPath M).length),
        IsValidClowStep ((clowListToPath M)[i]'(by omega)) ((clowListToPath M)[i + 1]'hi) := by
    intro M
    induction M with
    | nil => intro _ i hi; simp [clowListToPath] at hi
    | cons c rest ih =>
        intro hp i hi
        have hp' := List.pairwise_cons.mp hp
        have hsplit : clowListToPath (c :: rest) =
            c.verts.map (c.head, ·) ++ clowListToPath rest := rfl
        have hlen1 : (c.verts.map (c.head, ·)).length = c.len := by simp [Clow.verts, Clow.len]
        by_cases h1 : i + 1 < c.len
        · have hbi : ((clowListToPath (c :: rest))[i + 1]'hi) =
              (c.head, c.tail[i]'(by simp [Clow.len] at h1; omega)) := by
            have hl1 : i + 1 < (c.verts.map (c.head, ·)).length := by rw [hlen1]; exact h1
            change (c.verts.map (c.head, ·) ++ clowListToPath rest)[i + 1]'(by rwa [← hsplit]) = _
            rw [List.getElem_append_left hl1]
            simp [Clow.verts]
          have hai : ((clowListToPath (c :: rest))[i]'(by omega)).1 = c.head := by
            have hl0 : i < (c.verts.map (c.head, ·)).length := by rw [hlen1]; omega
            change ((c.verts.map (c.head, ·) ++ clowListToPath rest)[i]'(by
              rw [← hsplit]; omega)).1 = _
            rw [List.getElem_append_left hl0]
            simp
          rw [hbi]; left; refine ⟨hai.symm, ?_⟩
          rw [hai]; exact c.hTail _ (List.getElem_mem _)
        · by_cases h2 : i + 1 = c.len
          · cases rest with
            | nil =>
                have : (clowListToPath [c]).length = c.len := by
                  rw [clowListToPath_length]; simp
                omega
            | cons c₂ r₂ =>
                have hai : ((clowListToPath (c :: c₂ :: r₂))[i]'(by omega)).1 = c.head := by
                  have hl0 : i < (c.verts.map (c.head, ·)).length := by rw [hlen1]; omega
                  change ((c.verts.map (c.head, ·) ++ clowListToPath (c₂ :: r₂))[i]'(by
                    rw [← hsplit]; omega)).1 = _
                  rw [List.getElem_append_left hl0]
                  simp
                have hbi : ((clowListToPath (c :: c₂ :: r₂))[i + 1]'hi) = (c₂.head, c₂.head) := by
                  have hge : (c.verts.map (c.head, ·)).length ≤ i + 1 := by rw [hlen1]; omega
                  change (c.verts.map (c.head, ·) ++ clowListToPath (c₂ :: r₂))[i + 1]'(by
                    rwa [← hsplit]) = _
                  rw [List.getElem_append_right hge]
                  have hz : i + 1 - (c.verts.map (c.head, ·)).length = 0 := by rw [hlen1]; omega
                  simp only [hz]; rfl
                rw [hbi]; right; refine ⟨?_, rfl⟩
                rw [hai]; exact hp'.1 c₂.head (List.mem_map.mpr ⟨c₂, List.mem_cons_self, rfl⟩)
          · have hge : (c.verts.map (c.head, ·)).length ≤ i := by rw [hlen1]; omega
            have hge2 : (c.verts.map (c.head, ·)).length ≤ i + 1 := by rw [hlen1]; omega
            have hlt' : (i - c.len) + 1 < (clowListToPath rest).length := by
              rw [hsplit, List.length_append, hlen1] at hi; omega
            have hstep := ih hp'.2 (i - c.len) hlt'
            have heq1 : (clowListToPath (c :: rest))[i]'(by omega) =
                (clowListToPath rest)[i - c.len]'(by omega) := by
              change (c.verts.map (c.head, ·) ++ clowListToPath rest)[i]'(by
                rw [← hsplit]; omega) = _
              rw [List.getElem_append_right hge]
              simp only [hlen1]
            have heq2 : (clowListToPath (c :: rest))[i + 1]'hi =
                (clowListToPath rest)[(i - c.len) + 1]'hlt' := by
              change (c.verts.map (c.head, ·) ++ clowListToPath rest)[i + 1]'(by
                rwa [← hsplit]) = _
              rw [List.getElem_append_right hge2]
              have hsub : i + 1 - (c.verts.map (c.head, ·)).length = (i - c.len) + 1 := by
                rw [hlen1]; omega
              simp only [hsub]
            rw [heq1, heq2]; exact hstep
  exact haux L hpw

/-- First element of a non-empty `clowListToPath L` has equal components `(c.head, c.head)`. -/
theorem clowListToPath_first_eq {n : ℕ} (L : List (Clow n)) (hpos : 0 < (clowListToPath L).length) :
    ((clowListToPath L)[0]'hpos).2 = ((clowListToPath L)[0]'hpos).1 := by
  cases L with
  | nil => simp [clowListToPath] at hpos
  | cons c rest => simp [clowListToPath, Clow.verts]

/-- Bijection between `ClowSeq n` and `ValidClowPath n` (also equipping `ClowSeq n` with
`Fintype`). -/
noncomputable def clowSeqEquivValidPath (n : ℕ) : ClowSeq n ≃ ValidClowPath n :=
  Equiv.ofBijective
    (fun cs =>
      ⟨fun i => (clowListToPath cs.clows)[i.val]'(by
          rw [clowListToPath_length, cs.hLen]; exact i.isLt),
        ⟨fun h0 => clowListToPath_first_eq cs.clows (by rw [clowListToPath_length, cs.hLen]; exact h0),
         fun i => clowListToPath_valid_steps cs.clows cs.hHeads i.val
          (by rw [clowListToPath_length, cs.hLen]; omega)⟩⟩)
    ⟨fun cs₁ cs₂ heq => by
      have hfn : (fun i : Fin n => (clowListToPath cs₁.clows)[i.val]'(by
            rw [clowListToPath_length, cs₁.hLen]; exact i.isLt)) =
          (fun i : Fin n => (clowListToPath cs₂.clows)[i.val]'(by
            rw [clowListToPath_length, cs₂.hLen]; exact i.isLt)) := congrArg Subtype.val heq
      have hl : clowListToPath cs₁.clows = clowListToPath cs₂.clows := by
        apply List.ext_getElem (by rw [clowListToPath_length, clowListToPath_length,
          cs₁.hLen, cs₂.hLen])
        intro i hi₁ hi₂
        have hi : i < n := by rw [clowListToPath_length, cs₁.hLen] at hi₁; exact hi₁
        exact congrFun hfn ⟨i, hi⟩
      exact ClowSeq.ext (clowListToPath_injective cs₁.hHeads cs₂.hHeads hl),
     fun ⟨p, hp0, hpstep⟩ => by
      by_cases hn : n = 0
      · subst hn
        refine ⟨⟨[], by simp, by simp⟩, Subtype.ext (funext fun i => Fin.elim0 i)⟩
      · have h0 : 0 < n := by omega
        let l := List.ofFn p
        have hl_len : l.length = n := List.length_ofFn
        have htail_valid : ∀ (k : ℕ) (hk : k < n),
            IsValidPathTail (p ⟨k, hk⟩).1 (l.drop (k + 1)) := by
          intro k
          have : ∀ d : ℕ, ∀ (k : ℕ) (hk : k < n), n - k = d →
              IsValidPathTail (p ⟨k, hk⟩).1 (l.drop (k + 1)) := by
            intro d
            induction d with
            | zero => intro k hk hd; omega
            | succ d ih =>
                intro k hk hd
                by_cases hlast : k + 1 < n
                · have hdrop : l.drop (k + 1) = p ⟨k + 1, hlast⟩ :: l.drop (k + 2) := by
                    rw [List.drop_eq_getElem_cons (by rw [hl_len]; exact hlast)]
                    simp [l]
                  rw [hdrop]
                  exact ⟨hpstep ⟨k, by omega⟩, ih (k + 1) hlast (by omega)⟩
                · have : l.drop (k + 1) = [] := List.drop_eq_nil_of_le (by rw [hl_len]; omega)
                  rw [this]; trivial
          intro hk; exact this (n - k) k hk rfl
        have hcons : l = p ⟨0, h0⟩ :: l.drop 1 := by
          have := List.drop_eq_getElem_cons (l := l) (i := 0) (by rw [hl_len]; exact h0)
          simp only [List.drop_zero, zero_add] at this
          simpa [l] using this
        let ⟨L, hpw, hpath, _⟩ := buildClows (p ⟨0, h0⟩).1 [] (by simp) (l.drop 1) (htail_valid 0 h0)
        have hpath' : clowListToPath L = l := by
          rw [hpath]
          simp only [List.map_nil, List.cons_append, List.nil_append]
          have hpair : ((p ⟨0, h0⟩).1, (p ⟨0, h0⟩).1) = p ⟨0, h0⟩ :=
            Prod.ext rfl (hp0 h0).symm
          rw [hpair, ← hcons]
        have hlenL : (L.map Clow.len).sum = n := by
          rw [← clowListToPath_length, hpath', hl_len]
        refine ⟨⟨L, hpw, hlenL⟩, Subtype.ext (funext fun i => ?_)⟩
        simp [hpath', l]⟩

noncomputable instance {n : ℕ} : Fintype (ClowSeq n) :=
  Fintype.ofEquiv (ValidClowPath n) (clowSeqEquivValidPath n).symm

/-- Weight identity: `pathListWeight M (clowListToPath cs.clows) = cs.signedWeight M`. -/
theorem pathListWeight_clowListToPath {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (cs : ClowSeq n) :
    pathListWeight M (clowListToPath cs.clows) = cs.signedWeight M := by
  have hsingle : ∀ (h u : Fin n) (t : List (Fin n)) (ht : ∀ v ∈ t, h < v)
      (rest : List (Clow n)) (hgt : ∀ c' ∈ rest, h < c'.head),
      pathListWeight M ((h, u) :: (t.map (h, ·) ++ clowListToPath rest)) =
        (-1 : ℤ) ^ t.length * walkProd M u (t ++ [h]) *
          pathListWeight M (clowListToPath rest) := by
    intro h u t
    induction t generalizing u with
    | nil =>
        intro _ rest hgt
        cases rest with
        | nil => simp [clowListToPath, pathListWeight, walkProd]
        | cons c₂ r₂ =>
            have hlt : h < c₂.head := hgt c₂ List.mem_cons_self
            have hne : c₂.head ≠ h := ne_of_gt hlt
            simp only [List.map_nil, List.nil_append, List.length_nil, pow_zero, one_mul, walkProd,
              mul_one]
            conv_lhs => rw [clowListToPath, List.flatMap_cons, Clow.verts, List.map_cons,
              List.cons_append]
            rw [pathListWeight, clowStepWeight]
            simp only [hne, ↓reduceIte, hlt, and_self]
            rfl
    | cons v vs ih =>
        intro ht rest hgt
        have hlt : h < v := ht v List.mem_cons_self
        have ht' : ∀ w ∈ vs, h < w := fun w hw => ht w (List.mem_cons_of_mem v hw)
        simp only [List.map_cons, List.cons_append, pathListWeight, clowStepWeight, ↓reduceIte, hlt,
          List.length_cons, walkProd]
        rw [ih v ht' rest hgt, pow_succ]
        ring
  have hlist : ∀ (L : List (Clow n)), (L.map Clow.head).Pairwise (· < ·) →
      pathListWeight M (clowListToPath L) =
        (-1 : ℤ) ^ ((L.map Clow.len).sum - L.length) * (L.map (Clow.weight M)).prod := by
    intro L
    induction L with
    | nil => intro _; simp [clowListToPath, pathListWeight]
    | cons c rest ih =>
        intro hpw
        have hpw' := List.pairwise_cons.mp hpw
        have hgt : ∀ c' ∈ rest, c.head < c'.head := fun c' hc' =>
          hpw'.1 c'.head (List.mem_map.mpr ⟨c', hc', rfl⟩)
        have h1 := hsingle c.head c.head c.tail c.hTail rest hgt
        have hlen_le : rest.length ≤ (rest.map Clow.len).sum := by
          clear hpw hpw' hgt h1 ih
          induction rest with
          | nil => simp
          | cons d ds ihd => simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.len]; omega
        have hexp : ((c :: rest).map Clow.len).sum - (c :: rest).length =
            c.tail.length + ((rest.map Clow.len).sum - rest.length) := by
          simp only [List.map_cons, List.sum_cons, List.length_cons, Clow.len]; omega
        have hunfold : clowListToPath (c :: rest) =
            (c.head, c.head) :: (c.tail.map (c.head, ·) ++ clowListToPath rest) := rfl
        rw [hunfold, h1, ih hpw'.2, hexp, pow_add]
        simp only [List.map_cons, List.prod_cons, Clow.weight, Clow.verts, cycleProd]
        ring
  rw [hlist cs.clows cs.hHeads, cs.hLen]; rfl

/-- Any invalid clow path has zero `pathListWeight`. -/
theorem pathListWeight_eq_zero_of_invalid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : Fin n → Fin n × Fin n)
    (hi : ∃ i : Fin (n - 1),
      ¬ IsValidClowStep (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)) :
    pathListWeight M (List.ofFn p) = 0 := by
  have haux : ∀ (l : List (Fin n × Fin n)) (i : ℕ) (hlt : i + 1 < l.length),
      ¬ IsValidClowStep (l[i]'(by omega)) (l[i + 1]'hlt) →
      pathListWeight M l = 0 := by
    intro l
    induction l with
    | nil => intro i hlt; simp at hlt
    | cons a rest ih =>
        cases rest with
        | nil => intro i hlt; simp at hlt
        | cons b rest' =>
            intro i hlt hbad
            cases i with
            | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbad
                rw [pathListWeight, clowStepWeight_eq_zero_of_not_valid M hbad, zero_mul]
            | succ j =>
                simp only [List.getElem_cons_succ] at hbad
                rw [pathListWeight, ih j (by simpa using hlt) hbad, mul_zero]
  obtain ⟨i, hbad⟩ := hi
  exact haux (List.ofFn p) i.val (by simp; omega) (by simpa using hbad)

/-- Exact clow-sequence expansion of `(clowDAG M).pathSum` for all `n : ℕ`. -/
theorem clowDAG_pathSum_eq_sum_clowSeq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (clowDAG M).pathSum = ∑ cs : ClowSeq n, cs.signedWeight M := by
  by_cases hn : n = 0
  · subst hn
    have hlhs : (clowDAG M).pathSum = 1 := by
      simp [clowDAG, SignedDAG.pathSum, SignedDAG.dpRevTable]
    rw [hlhs]
    have huniq : ∀ cs : ClowSeq 0, cs = ⟨[], by simp, by simp⟩ := by
      intro cs
      apply ClowSeq.ext
      cases hc : cs.clows with
      | nil => rfl
      | cons c _ => exact Fin.elim0 c.head
    symm
    rw [Finset.sum_eq_single ⟨[], by simp, by simp⟩]
    · simp [ClowSeq.signedWeight]
    · intro cs _ hne; exact absurd (huniq cs) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [clowDAG_pathSum_eq_sum_paths hn M]
    rw [Fintype.sum_equiv (clowSeqEquivValidPath n) _
      (fun vp => pathListWeight M (List.ofFn vp.1)) (fun cs => by
        have hof : List.ofFn (clowSeqEquivValidPath n cs).1 = clowListToPath cs.clows := by
          apply List.ext_getElem (by rw [List.length_ofFn, clowListToPath_length, cs.hLen])
          intro i hi₁ hi₂
          have hi : i < n := by rw [List.length_ofFn] at hi₁; exact hi₁
          have h1 := List.getElem_ofFn (f := (clowSeqEquivValidPath n cs).1) (i := i) (h := hi₁)
          rw [h1]; rfl
        rw [hof, pathListWeight_clowListToPath])]
    let VSet := Finset.univ.filter fun p : Fin n → Fin n × Fin n =>
      (∀ h0 : 0 < n, (p ⟨0, h0⟩).2 = (p ⟨0, h0⟩).1) ∧
      ∀ i : Fin (n - 1), IsValidClowStep (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
    rw [← Finset.sum_subset (s₁ := VSet) (Finset.subset_univ _)]
    · symm
      refine Finset.sum_bij (fun (vp : ValidClowPath n) _ => vp.1)
        (fun vp _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, vp.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun vp _ => by
          have h0 := vp.2.1 (by omega)
          simp [h0])
    · intro p _ hnot
      by_cases h0 : (p ⟨0, by omega⟩).2 = (p ⟨0, by omega⟩).1
      · simp only [h0, ↓reduceIte]
        have hbad : ∃ i : Fin (n - 1),
            ¬ IsValidClowStep (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
          by_contra hall
          push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ => h0, hall⟩⟩)
        exact pathListWeight_eq_zero_of_invalid M p hbad
      · simp [h0]

/-- Minimum element of a non-empty list `x :: l` of `Fin n`. -/
def listMin {n : ℕ} (x : Fin n) : List (Fin n) → Fin n
  | [] => x
  | a :: as => min x (listMin a as)

/-- `listMin x l` belongs to `x :: l`. -/
theorem listMin_mem {n : ℕ} (x : Fin n) (l : List (Fin n)) : listMin x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [listMin]
  | cons a as ih =>
      unfold listMin
      rcases min_choice x (listMin a as) with h | h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih a)

/-- `listMin x l` is `≤ y` for every `y ∈ x :: l`. -/
theorem listMin_le {n : ℕ} (x : Fin n) (l : List (Fin n)) :
    ∀ y ∈ x :: l, listMin x l ≤ y := by
  induction l generalizing x with
  | nil => intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
  | cons a as ih =>
      intro y hy
      unfold listMin
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih a y hy')

/-- If `x ≤ y` for every `y ∈ l`, then `listMin x l = x`. -/
theorem listMin_eq_of_le {n : ℕ} {x : Fin n} {l : List (Fin n)} (hle : ∀ y ∈ l, x ≤ y) :
    listMin x l = x :=
  le_antisymm (listMin_le x l x List.mem_cons_self)
    (by
      have hm := listMin_mem x l
      rcases List.mem_cons.mp hm with h | h
      · exact le_of_eq h.symm
      · exact hle _ h)

/-- Insert a clow `c` into a head-ordered list `L` preserving increasing head order. -/
def clowInsert {n : ℕ} (c : Clow n) : List (Clow n) → List (Clow n)
  | [] => [c]
  | d :: ds => if c.head < d.head then c :: d :: ds else d :: clowInsert c ds

/-- `clowInsert c L` is a permutation of `c :: L`. -/
theorem clowInsert_perm {n : ℕ} (c : Clow n) (L : List (Clow n)) :
    (clowInsert c L).Perm (c :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons d ds ih =>
      unfold clowInsert
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons d ih).trans (List.Perm.swap c d ds)

/-- `clowInsert c L` preserves strict head ordering when `c.head` is distinct from all heads in `L`. -/
theorem clowInsert_pairwise {n : ℕ} {c : Clow n} {L : List (Clow n)}
    (hpw : (L.map Clow.head).Pairwise (· < ·)) (hne : ∀ d ∈ L, d.head ≠ c.head) :
    ((clowInsert c L).map Clow.head).Pairwise (· < ·) := by
  induction L with
  | nil => simp [clowInsert]
  | cons d ds ih =>
      unfold clowInsert
      have hpw' := List.pairwise_cons.mp hpw
      split_ifs with hlt
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact lt_trans hlt (hpw'.1 x hx')
      · have hgt : d.head < c.head :=
          lt_of_le_of_ne (not_lt.mp hlt) (hne d List.mem_cons_self)
        have ih' := ih hpw'.2 (fun e he => hne e (List.mem_cons_of_mem d he))
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih'⟩
        have hmem := ((clowInsert_perm c ds).map Clow.head).mem_iff.mp hx
        rcases List.mem_cons.mp hmem with rfl | hx'
        · exact hgt
        · exact hpw'.1 x hx'

/-- Inserting `c` back into `L.erase c` recovers `L` when `L` has strictly increasing heads. -/
theorem clowInsert_erase {n : ℕ} {c : Clow n} {L : List (Clow n)}
    (hpw : (L.map Clow.head).Pairwise (· < ·)) (hc : c ∈ L) :
    clowInsert c (L.erase c) = L := by
  induction L with
  | nil => simp at hc
  | cons d ds ih =>
      have hpw' := List.pairwise_cons.mp hpw
      by_cases hcd : d = c
      · subst hcd
        simp only [List.erase_cons_head]
        cases ds with
        | nil => rfl
        | cons e es =>
            have hlt : d.head < e.head := hpw'.1 e.head (List.mem_map.mpr ⟨e, List.mem_cons_self, rfl⟩)
            simp [clowInsert, hlt]
      · have hne_beq : (d == c) = false := beq_false_of_ne hcd
        have hc' : c ∈ ds := by
          rcases List.mem_cons.mp hc with rfl | h
          · exact absurd rfl hcd
          · exact h
        have hlt : d.head < c.head := hpw'.1 c.head (List.mem_map.mpr ⟨c, hc', rfl⟩)
        have hnot : ¬ (c.head < d.head) := not_lt.mpr (le_of_lt hlt)
        rw [List.erase_cons, hne_beq]
        simp only [Bool.false_eq_true, ↓reduceIte, clowInsert, hnot, ih hpw'.2 hc']

/-- Erasing `c` from `clowInsert c L` recovers `L` when `c.head` is fresh in `L`. -/
theorem clowErase_insert {n : ℕ} {c : Clow n} {L : List (Clow n)}
    (hne : ∀ d ∈ L, d.head ≠ c.head) :
    (clowInsert c L).erase c = L := by
  induction L with
  | nil => simp [clowInsert]
  | cons d ds ih =>
      unfold clowInsert
      split_ifs with hlt
      · simp
      · have hdc : d ≠ c := fun h => hne d List.mem_cons_self (congrArg Clow.head h)
        have hbeq : (d == c) = false := beq_false_of_ne hdc
        rw [List.erase_cons, hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, ih (fun e he => hne e (List.mem_cons_of_mem d he))]

/-- Splitting a clow list at the rightmost clow whose suffix violates `Nodup`. -/
def splitRightmostBad {n : ℕ} :
    List (Clow n) → Option (List (Clow n) × Clow n × List (Clow n))
  | [] => none
  | c :: rest =>
      match splitRightmostBad rest with
      | some (pre, b, suf) => some (c :: pre, b, suf)
      | none =>
          if ((c :: rest).flatMap Clow.verts).Nodup then none
          else some ([], c, rest)

/-- `splitRightmostBad L = none` iff `L.flatMap Clow.verts` is duplicate-free. -/
theorem splitRightmostBad_none_iff {n : ℕ} (L : List (Clow n)) :
    splitRightmostBad L = none ↔ (L.flatMap Clow.verts).Nodup := by
  induction L with
  | nil => simp [splitRightmostBad]
  | cons c rest ih =>
      unfold splitRightmostBad
      cases hs : splitRightmostBad rest with
      | some res =>
          rcases res with ⟨pre, b, suf⟩
          simp only [reduceCtorEq, false_iff]
          intro hnd
          have hsub : (rest.flatMap Clow.verts).Nodup :=
            (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).2.1
          have := ih.mpr hsub
          rw [this] at hs; exact absurd hs (by simp)
      | none =>
          by_cases hnd : ((c :: rest).flatMap Clow.verts).Nodup
          · simp only [hnd, ↓reduceIte]
          · simp only [hnd, ↓reduceIte, reduceCtorEq]

/-- Specification of `splitRightmostBad L = some (pre, c, suf)`. -/
theorem splitRightmostBad_spec {n : ℕ} {L pre suf : List (Clow n)} {c : Clow n}
    (h : splitRightmostBad L = some (pre, c, suf)) :
    L = pre ++ c :: suf ∧ (suf.flatMap Clow.verts).Nodup ∧
      ¬ ((c :: suf).flatMap Clow.verts).Nodup := by
  induction L generalizing pre with
  | nil => simp [splitRightmostBad] at h
  | cons a rest ih =>
      unfold splitRightmostBad at h
      cases hs : splitRightmostBad rest with
      | some res =>
          rcases res with ⟨p, b, s⟩
          rw [hs] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hL, hnd, hbad⟩ := ih hs
          exact ⟨by simp [hL], hnd, hbad⟩
      | none =>
          rw [hs] at h
          by_cases hnd : ((a :: rest).flatMap Clow.verts).Nodup
          · simp only [hnd, ↓reduceIte, reduceCtorEq] at h
          · simp only [hnd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨rfl, (splitRightmostBad_none_iff rest).mp hs, hnd⟩

/-- Uniqueness of `splitRightmostBad`: any split with nodup `suf` and non-nodup `c :: suf` is
returned verbatim. -/
theorem splitRightmostBad_eq_some {n : ℕ} (pre : List (Clow n)) (c : Clow n) (suf : List (Clow n))
    (hsuf : (suf.flatMap Clow.verts).Nodup) (hbad : ¬ ((c :: suf).flatMap Clow.verts).Nodup) :
    splitRightmostBad (pre ++ c :: suf) = some (pre, c, suf) := by
  induction pre with
  | nil =>
      change splitRightmostBad (c :: suf) = some ([], c, suf)
      unfold splitRightmostBad
      rw [(splitRightmostBad_none_iff suf).mpr hsuf]
      simp only [hbad, ↓reduceIte]
  | cons a rest ih =>
      simp only [List.cons_append, splitRightmostBad, ih]

/-- Result of scanning a clow's tail against the suffix vertex set `S` for the first conflict. -/
inductive ConflictResult (n : ℕ) where
  -- No vertex repeats or collides with `S`.
  | none
  -- First conflict hits `v ∈ S` after nodup prefix `before`.
  | hitLater (before : List (Fin n)) (v : Fin n) (after : List (Fin n))
  -- First conflict closes an internal loop `v :: mid` before hitting `S`.
  | hitLoop (before : List (Fin n)) (v : Fin n) (mid : List (Fin n)) (after : List (Fin n))

/-- Scan `tail` from left to right tracking already-seen vertices `seen` against suffix vertices `S`. -/
def findConflictAux {n : ℕ} (S : List (Fin n)) :
    List (Fin n) → List (Fin n) → ConflictResult n
  | _, [] => .none
  | seen, v :: rest =>
      if v ∈ S then .hitLater seen v rest
      else if v ∈ seen then
        let r := splitAtFirst v seen
        .hitLoop r.1 v r.2 rest
      else findConflictAux S (seen ++ [v]) rest

/-- Specification of `findConflictAux` in all three outcomes. -/
theorem findConflictAux_spec {n : ℕ} (S : List (Fin n)) :
    ∀ (tail seen : List (Fin n)), seen.Nodup → (∀ x ∈ seen, x ∉ S) →
      match findConflictAux S seen tail with
      | .none => (seen ++ tail).Nodup ∧ ∀ x ∈ seen ++ tail, x ∉ S
      | .hitLater b v a =>
          seen ++ tail = b ++ v :: a ∧ b.Nodup ∧ (∀ x ∈ b, x ∉ S) ∧ v ∈ S
      | .hitLoop b v m a =>
          seen ++ tail = b ++ v :: m ++ v :: a ∧ (b ++ v :: m).Nodup ∧
            ∀ x ∈ b ++ v :: m, x ∉ S := by
  intro tail
  induction tail with
  | nil =>
      intro seen hnd hdisj
      change (seen ++ []).Nodup ∧ ∀ x ∈ seen ++ [], x ∉ S
      simpa using And.intro hnd hdisj
  | cons v rest ih =>
      intro seen hnd hdisj
      by_cases hvS : v ∈ S
      · have hstep : findConflictAux S seen (v :: rest) = .hitLater seen v rest := by
          unfold findConflictAux; simp only [hvS, ↓reduceIte]
        rw [hstep]
        exact ⟨rfl, hnd, hdisj, hvS⟩
      · by_cases hvs : v ∈ seen
        · have hstep : findConflictAux S seen (v :: rest) =
              .hitLoop (splitAtFirst v seen).1 v (splitAtFirst v seen).2 rest := by
            unfold findConflictAux; simp only [hvS, hvs, ↓reduceIte]
          rw [hstep]
          obtain ⟨hsp, _⟩ := splitAtFirst_spec hvs
          refine ⟨?_, by rwa [← hsp], by rwa [← hsp]⟩
          calc seen ++ v :: rest
              = ((splitAtFirst v seen).1 ++ v :: (splitAtFirst v seen).2) ++ v :: rest := by
                rw [← hsp]
            _ = (splitAtFirst v seen).1 ++ v :: (splitAtFirst v seen).2 ++ v :: rest := by
                simp [List.append_assoc]
        · have hstep : findConflictAux S seen (v :: rest) =
              findConflictAux S (seen ++ [v]) rest := by
            rw [findConflictAux]; simp only [hvS, hvs, ↓reduceIte]
          rw [hstep]
          have hnd' : (seen ++ [v]).Nodup :=
            List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hvs (h ▸ hx)⟩
          have hdisj' : ∀ x ∈ seen ++ [v], x ∉ S := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hdisj x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hvS
          have hrec := ih (seen ++ [v]) hnd' hdisj'
          have hassoc : (seen ++ [v]) ++ rest = seen ++ v :: rest := by simp [List.append_assoc]
          rwa [hassoc] at hrec

/-- Uniqueness of `findConflictAux` returning `.hitLater`. -/
theorem findConflictAux_eq_hitLater {n : ℕ} (S b a : List (Fin n)) (v : Fin n)
    (hb : b.Nodup) (hdisj : ∀ x ∈ b, x ∉ S) (hvS : v ∈ S) :
    ∀ (tail seen : List (Fin n)),
      seen ++ tail = b ++ v :: a → seen.length ≤ b.length →
      findConflictAux S seen tail = .hitLater b v a := by
  intro tail
  induction tail with
  | nil =>
      intro seen heq hle
      have := congrArg List.length heq; simp at this; omega
  | cons u rest ih =>
      intro seen heq hle
      by_cases hlen : seen.length = b.length
      · have hsplit := List.append_inj heq hlen
        obtain ⟨rfl, htail⟩ := hsplit
        simp only [List.cons.injEq] at htail
        obtain ⟨rfl, rfl⟩ := htail
        simp [findConflictAux, hvS]
      · have hlt : seen.length < b.length := by omega
        have hpref : seen ++ [u] = b.take (seen.length + 1) := by
          have h1 := congrArg (List.take (seen.length + 1)) heq
          have hl : (seen ++ u :: rest).take (seen.length + 1) = seen ++ [u] := by
            rw [show seen ++ u :: rest = (seen ++ [u]) ++ rest by simp [List.append_assoc]]
            rw [List.take_left' (by simp)]
          have hr : (b ++ v :: a).take (seen.length + 1) = b.take (seen.length + 1) := by
            rw [List.take_append_of_le_length (by omega)]
          rw [hl, hr] at h1; exact h1
        have hu_mem : u ∈ b := by
          have : u ∈ b.take (seen.length + 1) := hpref ▸ List.mem_append_right seen List.mem_cons_self
          exact List.mem_of_mem_take this
        have huS : u ∉ S := hdisj u hu_mem
        have hnd_su : (seen ++ [u]).Nodup := hpref ▸ hb.sublist (List.take_sublist _ b)
        have hus : u ∉ seen := by
          have := (List.nodup_append.mp hnd_su).2.2
          intro hm; exact this u hm u List.mem_cons_self rfl
        unfold findConflictAux
        simp only [huS, hus, ↓reduceIte]
        exact ih (seen ++ [u]) (by simpa [List.append_assoc] using heq) (by simp; omega)

/-- Uniqueness of `findConflictAux` returning `.hitLoop`. -/
theorem findConflictAux_eq_hitLoop {n : ℕ} (S b m a : List (Fin n)) (v : Fin n)
    (hbm : (b ++ v :: m).Nodup) (hdisj : ∀ x ∈ b ++ v :: m, x ∉ S) :
    ∀ (tail seen : List (Fin n)),
      seen ++ tail = (b ++ v :: m) ++ v :: a → seen.length ≤ (b ++ v :: m).length →
      findConflictAux S seen tail = .hitLoop b v m a := by
  intro tail
  induction tail with
  | nil =>
      intro seen heq hle
      have hlen := congrArg List.length heq
      simp only [List.append_nil, List.length_append, List.length_cons] at hlen
      simp only [List.length_append, List.length_cons] at hle
      omega
  | cons u rest ih =>
      intro seen heq hle
      by_cases hlen : seen.length = (b ++ v :: m).length
      · have hsplit := List.append_inj heq hlen
        obtain ⟨rfl, htail⟩ := hsplit
        simp only [List.cons.injEq] at htail
        obtain ⟨huv, rfl⟩ := htail
        subst huv
        have hvS : u ∉ S := hdisj u (List.mem_append_right b List.mem_cons_self)
        have hvs : u ∈ b ++ u :: m := List.mem_append_right b List.mem_cons_self
        have hvb : u ∉ b := by
          intro hm
          exact (List.nodup_append.mp hbm).2.2 u hm u List.mem_cons_self rfl
        have hsp : splitAtFirst u (b ++ u :: m) = (b, m) := splitAtFirst_eq_of_append hvb
        unfold findConflictAux
        simp only [hvS, hvs, ↓reduceIte, hsp]
      · have hlt : seen.length < (b ++ v :: m).length := by omega
        have hpref : seen ++ [u] = (b ++ v :: m).take (seen.length + 1) := by
          have h1 := congrArg (List.take (seen.length + 1)) heq
          have hl : (seen ++ u :: rest).take (seen.length + 1) = seen ++ [u] := by
            rw [show seen ++ u :: rest = (seen ++ [u]) ++ rest by simp [List.append_assoc]]
            rw [List.take_left' (by simp)]
          have hr : ((b ++ v :: m) ++ v :: a).take (seen.length + 1) =
              (b ++ v :: m).take (seen.length + 1) := by
            rw [List.take_append_of_le_length (by omega)]
          rw [hl, hr] at h1; exact h1
        have hu_mem : u ∈ b ++ v :: m := by
          have : u ∈ (b ++ v :: m).take (seen.length + 1) :=
            hpref ▸ List.mem_append_right seen List.mem_cons_self
          exact List.mem_of_mem_take this
        have huS : u ∉ S := hdisj u hu_mem
        have hnd_su : (seen ++ [u]).Nodup := hpref ▸ hbm.sublist (List.take_sublist _ _)
        have hus : u ∉ seen := by
          have := (List.nodup_append.mp hnd_su).2.2
          intro hm; exact this u hm u List.mem_cons_self rfl
        unfold findConflictAux
        simp only [huS, hus, ↓reduceIte]
        have hle' : (seen ++ [u]).length ≤ (b ++ v :: m).length := by
          rw [List.length_append, List.length_singleton]; exact hlt
        exact ih (seen ++ [u]) (by simpa [List.append_assoc] using heq) hle'

/-- Unique clow lookup in a nodup clow suffix containing vertex `v`. -/
theorem find?_clow_unique {n : ℕ} {suf : List (Clow n)} {v : Fin n} {c : Clow n}
    (hsuf : (suf.flatMap Clow.verts).Nodup) (hc : c ∈ suf) (hv : v ∈ c.verts) :
    suf.find? (fun d => decide (v ∈ d.verts)) = some c := by
  induction suf with
  | nil => simp at hc
  | cons d ds ih =>
      have hnd := List.nodup_append.mp (by simpa [List.flatMap_cons] using hsuf)
      rcases List.mem_cons.mp hc with rfl | hcds
      · simp [hv]
      · have hv_ds : v ∈ ds.flatMap Clow.verts := List.mem_flatMap.mpr ⟨c, hcds, hv⟩
        have hnv : v ∉ d.verts := fun h => hnd.2.2 v h v hv_ds rfl
        simp [hnv, ih hnd.2.1 hcds]

/-- In a head-ordered non-nodup split `(pre, c, suf)`, `findConflictAux` never returns `.none`. -/
theorem findConflictAux_ne_none_of_bad {n : ℕ} {c : Clow n} {suf : List (Clow n)}
    (hgt : ∀ d ∈ suf, c.head < d.head)
    (hsuf : (suf.flatMap Clow.verts).Nodup)
    (hbad : ¬ ((c :: suf).flatMap Clow.verts).Nodup) :
    findConflictAux (suf.flatMap Clow.verts) [] c.tail ≠ .none := by
  intro hnone
  have hsp := findConflictAux_spec (suf.flatMap Clow.verts) c.tail [] List.nodup_nil (by simp)
  rw [hnone] at hsp
  simp only [List.nil_append] at hsp
  apply hbad
  rw [List.flatMap_cons, List.nodup_append]
  refine ⟨List.nodup_cons.mpr ⟨c.head_not_mem_tail, hsp.1⟩, hsuf, fun x hx y hy heq => ?_⟩
  subst heq
  rcases List.mem_cons.mp hx with rfl | hxt
  · obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hy
    exact absurd (lt_of_lt_of_le (hgt d hd) (Clow.head_le_of_mem hxd)) (lt_irrefl _)
  · exact hsp.2 x hxt hy

/-- **Mahajan–Vinay Sign-Reversing Involution (`clowInvolution`):**
Fixes cycle covers (`IsCycleCover`) and pairs every non-cycle-cover `ClowSeq n` with a distinct
partner of opposite sign and identical matrix weight by either merging the unique suffix clow
containing the first conflict vertex into the rightmost bad clow, or excising the first internal
loop from that clow and inserting it into the suffix. -/
def clowInvolution {n : ℕ} (cs : ClowSeq n) : ClowSeq n :=
  match hsp : splitRightmostBad cs.clows with
  | none => cs
  | some (pre, c, suf) =>
      let S := suf.flatMap Clow.verts
      have hspec := splitRightmostBad_spec hsp
      have hpw_all : ((pre ++ c :: suf).map Clow.head).Pairwise (· < ·) := hspec.1 ▸ cs.hHeads
      have hpw_csuf : ((c :: suf).map Clow.head).Pairwise (· < ·) := by
        rw [List.map_append, List.pairwise_append] at hpw_all; exact hpw_all.2.1
      have hgt_suf : ∀ d ∈ suf, c.head < d.head := fun d hd =>
        (List.pairwise_cons.mp hpw_csuf).1 d.head (List.mem_map.mpr ⟨d, hd, rfl⟩)
      have hpw_pre : (pre.map Clow.head).Pairwise (· < ·) := by
        rw [List.map_append, List.pairwise_append] at hpw_all; exact hpw_all.1
      have hpre_lt : ∀ a ∈ pre, ∀ b ∈ c :: suf, a.head < b.head := by
        rw [List.map_append, List.pairwise_append] at hpw_all
        intro a ha b hb
        exact hpw_all.2.2 a.head (List.mem_map.mpr ⟨a, ha, rfl⟩) b.head
          (List.mem_map.mpr ⟨b, hb, rfl⟩)
      match hconf : findConflictAux S [] c.tail with
      | .none => cs
      | .hitLater before v after =>
          have hcs := findConflictAux_spec S c.tail [] List.nodup_nil (by simp)
          have hcf : c.tail = before ++ v :: after ∧ before.Nodup ∧ (∀ x ∈ before, x ∉ S) ∧
              v ∈ S := by rw [hconf] at hcs; simpa using hcs
          have hex : ∃ cm ∈ suf, v ∈ cm.verts := List.mem_flatMap.mp hcf.2.2.2
          match hfind : suf.find? (fun d => decide (v ∈ d.verts)) with
          | none => cs
          | some cm =>
              have hcm_mem : cm ∈ suf := List.mem_of_find?_eq_some hfind
              have hv_cm : v ∈ cm.verts :=
                of_decide_eq_true (List.find?_some (p := fun d : Clow n => decide (v ∈ d.verts)) hfind)
              let rot := rotateTo v cm.verts
              have hrot_perm : rot.Perm cm.verts := rotateTo_perm hv_cm
              let q := rot.tail
              have hrot_eq : rot = v :: q := rfl
              let c' : Clow n := ⟨c.head, before ++ v :: (q ++ v :: after), fun w hw => by
                rcases List.mem_append.mp hw with h1 | h2
                · exact c.hTail w (hcf.1 ▸ List.mem_append_left _ h1)
                · rcases List.mem_cons.mp h2 with hweq | h3
                  · subst hweq; exact c.hTail w (hcf.1 ▸ List.mem_append_right _ List.mem_cons_self)
                  · rcases List.mem_append.mp h3 with hq | h4
                    · have hw_cm : w ∈ cm.verts := hrot_perm.subset (List.mem_cons_of_mem v hq)
                      exact lt_of_lt_of_le (hgt_suf cm hcm_mem) (Clow.head_le_of_mem hw_cm)
                    · exact c.hTail w (hcf.1 ▸ List.mem_append_right _ h4)⟩
              let suf' := suf.erase cm
              { clows := pre ++ c' :: suf'
                hHeads := by
                  rw [List.map_append, List.pairwise_append]
                  have hsub : suf'.Sublist suf := List.erase_sublist
                  refine ⟨hpw_pre, List.pairwise_cons.mpr ⟨fun x hx => ?_,
                    (List.pairwise_cons.mp hpw_csuf).2.sublist (hsub.map Clow.head)⟩,
                    fun x hx y hy => ?_⟩
                  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
                    exact hgt_suf d (hsub.subset hd)
                  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
                    rcases List.mem_cons.mp hb with rfl | hbs
                    · exact hpre_lt a ha c List.mem_cons_self
                    · exact hpre_lt a ha b (List.mem_cons_of_mem c (hsub.subset hbs))
                hLen := by
                  have hperm_suf : suf.Perm (cm :: suf') := List.perm_cons_erase hcm_mem
                  have hsum_suf : (suf.map Clow.len).sum = cm.len + (suf'.map Clow.len).sum := by
                    simpa using (hperm_suf.map Clow.len).sum_eq
                  have hq_len : q.length + 1 = cm.len := by
                    have := hrot_perm.length_eq
                    simp only [hrot_eq, List.length_cons, Clow.verts] at this
                    simpa [Clow.len] using this
                  have hc_len : c'.len = c.len + cm.len := by
                    have hct := congrArg List.length hcf.1
                    simp only [List.length_append, List.length_cons] at hct
                    dsimp only [Clow.len, c', q] at hq_len ⊢
                    simp only [List.length_append, List.length_cons]
                    omega
                  have htot := cs.hLen
                  rw [hspec.1, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                    hsum_suf] at htot
                  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hc_len]
                  omega }
      | .hitLoop before v mid after =>
          have hcs := findConflictAux_spec S c.tail [] List.nodup_nil (by simp)
          have hcf : c.tail = before ++ v :: mid ++ v :: after ∧ (before ++ v :: mid).Nodup ∧
              ∀ x ∈ before ++ v :: mid, x ∉ S := by rw [hconf] at hcs; simpa using hcs
          let m := listMin v mid
          have hm_mem : m ∈ v :: mid := listMin_mem v mid
          let rot := rotateTo m (v :: mid)
          have hrot_perm : rot.Perm (v :: mid) := rotateTo_perm hm_mem
          have hrot_nd : rot.Nodup :=
            hrot_perm.nodup_iff.mpr (List.nodup_append.mp hcf.2.1).2.1
          have hrot_eq : rot = m :: rot.tail := rfl
          let c_new : Clow n := ⟨m, rot.tail, fun w hw => by
            have hw_vm : w ∈ v :: mid := hrot_perm.subset (List.mem_cons_of_mem m hw)
            have hle : m ≤ w := listMin_le v mid w hw_vm
            have hne : m ≠ w := fun h => (List.nodup_cons.mp (hrot_eq ▸ hrot_nd)).1 (h ▸ hw)
            exact lt_of_le_of_ne hle hne⟩
          have hcnew_gt : c.head < c_new.head := by
            have : m ∈ c.tail := hcf.1 ▸ List.mem_append_left (v :: after)
              (List.mem_append_right before hm_mem)
            exact c.hTail m this
          have hcnew_ne : ∀ d ∈ suf, d.head ≠ c_new.head := by
            intro d hd heq
            have hmS : m ∈ S := List.mem_flatMap.mpr ⟨d, hd, by
              have : m = d.head := heq.symm; rw [this]; exact List.mem_cons_self⟩
            exact hcf.2.2 m (List.mem_append_right before hm_mem) hmS
          let c' : Clow n := ⟨c.head, before ++ v :: after, fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · exact c.hTail w (hcf.1 ▸ List.mem_append_left (v :: after)
                (List.mem_append_left (v :: mid) h1))
            · rcases List.mem_cons.mp h2 with hweq | h3
              · subst hweq
                exact c.hTail w (hcf.1 ▸ List.mem_append_left (w :: after)
                  (List.mem_append_right before List.mem_cons_self))
              · exact c.hTail w (hcf.1 ▸ List.mem_append_right (before ++ v :: mid)
                  (List.mem_cons_of_mem v h3))⟩
          let suf' := clowInsert c_new suf
          { clows := pre ++ c' :: suf'
            hHeads := by
              rw [List.map_append, List.pairwise_append]
              have hp_suf := (List.pairwise_cons.mp hpw_csuf).2
              refine ⟨hpw_pre, List.pairwise_cons.mpr ⟨fun x hx => ?_,
                clowInsert_pairwise hp_suf hcnew_ne⟩, fun x hx y hy => ?_⟩
              · have hmem := ((clowInsert_perm c_new suf).map Clow.head).mem_iff.mp hx
                rcases List.mem_cons.mp hmem with rfl | hx'
                · exact hcnew_gt
                · exact (List.pairwise_cons.mp hpw_csuf).1 x hx'
              · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
                rcases List.mem_cons.mp hb with rfl | hbs
                · exact hpre_lt a ha c List.mem_cons_self
                · rcases List.mem_cons.mp ((clowInsert_perm c_new suf).mem_iff.mp hbs) with rfl | hbd
                  · exact lt_trans (hpre_lt a ha c List.mem_cons_self) hcnew_gt
                  · exact hpre_lt a ha b (List.mem_cons_of_mem c hbd)
            hLen := by
              have hsum_suf' : (suf'.map Clow.len).sum = c_new.len + (suf.map Clow.len).sum := by
                simpa using ((clowInsert_perm c_new suf).map Clow.len).sum_eq
              have hcnew_len : c_new.len = mid.length + 1 := by
                have hlen := hrot_perm.length_eq
                change (m :: rot.tail).length = (v :: mid).length at hlen
                simp only [List.length_cons] at hlen
                change rot.tail.length + 1 = mid.length + 1
                omega
              have hc_len : c.len = c'.len + c_new.len := by
                have hct := congrArg List.length hcf.1
                simp only [List.length_append, List.length_cons] at hct
                rw [hcnew_len]
                dsimp only [Clow.len, c']
                simp only [List.length_append, List.length_cons]
                omega
              have htot := cs.hLen
              rw [hspec.1, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at htot
              rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hsum_suf']
              omega }

/-- Equation lemma for `clowInvolution` in the `.hitLater` (merge) branch. -/
theorem clowInvolution_hitLater {n : ℕ} (cs : ClowSeq n) {pre suf : List (Clow n)} {c cm : Clow n}
    {before after : List (Fin n)} {v : Fin n}
    (hsp : splitRightmostBad cs.clows = some (pre, c, suf))
    (hconf : findConflictAux (suf.flatMap Clow.verts) [] c.tail = .hitLater before v after)
    (hfind : suf.find? (fun d => decide (v ∈ d.verts)) = some cm)
    (hc' : ∀ w ∈ before ++ v :: ((rotateTo v cm.verts).tail ++ v :: after), c.head < w) :
    (clowInvolution cs).clows =
      pre ++ ⟨c.head, before ++ v :: ((rotateTo v cm.verts).tail ++ v :: after), hc'⟩ ::
        suf.erase cm := by
  unfold clowInvolution
  split
  · rename_i h; rw [hsp] at h; simp at h
  · rename_i pre1 c1 suf1 h1
    rw [hsp] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    dsimp only
    split
    · rename_i h; rw [hconf] at h; simp at h
    · rename_i b1 v1 a1 h2
      rw [hconf] at h2; injection h2 with hb hv ha; subst hb; subst hv; subst ha
      split
      · rename_i h; rw [hfind] at h; simp at h
      · rename_i cm1 h3
        rw [hfind] at h3; simp only [Option.some.injEq] at h3; subst h3
        rfl
    · rename_i h; rw [hconf] at h; simp at h

/-- Equation lemma for `clowInvolution` in the `.hitLoop` (excise) branch. -/
theorem clowInvolution_hitLoop {n : ℕ} (cs : ClowSeq n) {pre suf : List (Clow n)} {c : Clow n}
    {before mid after : List (Fin n)} {v : Fin n}
    (hsp : splitRightmostBad cs.clows = some (pre, c, suf))
    (hconf : findConflictAux (suf.flatMap Clow.verts) [] c.tail = .hitLoop before v mid after)
    (hc' : ∀ w ∈ before ++ v :: after, c.head < w)
    (hcnew : ∀ w ∈ (rotateTo (listMin v mid) (v :: mid)).tail, listMin v mid < w) :
    (clowInvolution cs).clows =
      pre ++ ⟨c.head, before ++ v :: after, hc'⟩ ::
        clowInsert ⟨listMin v mid, (rotateTo (listMin v mid) (v :: mid)).tail, hcnew⟩ suf := by
  unfold clowInvolution
  split
  · rename_i h; rw [hsp] at h; simp at h
  · rename_i pre1 c1 suf1 h1
    rw [hsp] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    dsimp only
    split
    · rename_i h; rw [hconf] at h; simp at h
    · rename_i h; rw [hconf] at h; simp at h
    · rename_i b1 v1 m1 a1 h2
      rw [hconf] at h2; injection h2 with hb hv hm ha; subst hb; subst hv; subst hm; subst ha
      rfl

/-- Properties of `clowInvolution` on every non-cycle-cover `cs`: fixed-point-free, sign-reversing
with identical matrix weight, and strictly involutive (`clowInvolution (clowInvolution cs) = cs`). -/
theorem clowInvolution_props {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (cs : ClowSeq n)
    (hcc : ¬ cs.IsCycleCover) :
    clowInvolution cs ≠ cs ∧
    ¬ (clowInvolution cs).IsCycleCover ∧
    (clowInvolution cs).signedWeight M = -cs.signedWeight M ∧
    clowInvolution (clowInvolution cs) = cs := by
  have hnot_none : splitRightmostBad cs.clows ≠ none := fun h =>
    hcc ((splitRightmostBad_none_iff cs.clows).mp h)
  cases hsp : splitRightmostBad cs.clows with
  | none => exact absurd hsp hnot_none
  | some res =>
      rcases res with ⟨pre, c, suf⟩
      have hspec := splitRightmostBad_spec hsp
      have hpw_all : ((pre ++ c :: suf).map Clow.head).Pairwise (· < ·) := hspec.1 ▸ cs.hHeads
      have hpw_csuf : ((c :: suf).map Clow.head).Pairwise (· < ·) := by
        rw [List.map_append, List.pairwise_append] at hpw_all; exact hpw_all.2.1
      have hpw_suf : (suf.map Clow.head).Pairwise (· < ·) := (List.pairwise_cons.mp hpw_csuf).2
      have hgt_suf : ∀ d ∈ suf, c.head < d.head := fun d hd =>
        (List.pairwise_cons.mp hpw_csuf).1 d.head (List.mem_map.mpr ⟨d, hd, rfl⟩)
      set S := suf.flatMap Clow.verts with hS_def
      have hne_none := findConflictAux_ne_none_of_bad hgt_suf hspec.2.1 hspec.2.2
      cases hconf : findConflictAux S [] c.tail with
      | none => exact absurd hconf hne_none
      | hitLater before v after =>
          have hcs := findConflictAux_spec S c.tail [] List.nodup_nil (by simp)
          have hcf : c.tail = before ++ v :: after ∧ before.Nodup ∧ (∀ x ∈ before, x ∉ S) ∧
              v ∈ S := by rw [hconf] at hcs; simpa using hcs
          obtain ⟨cm, hcm_mem, hv_cm⟩ := List.mem_flatMap.mp hcf.2.2.2
          have hfind : suf.find? (fun d => decide (v ∈ d.verts)) = some cm :=
            find?_clow_unique hspec.2.1 hcm_mem hv_cm
          set rot := rotateTo v cm.verts
          set q := rot.tail
          have hrot_eq : rot = v :: q := rfl
          have hrot_perm : rot.Perm cm.verts := rotateTo_perm hv_cm
          let c' : Clow n := ⟨c.head, before ++ v :: (q ++ v :: after), fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · exact c.hTail w (hcf.1 ▸ List.mem_append_left _ h1)
            · rcases List.mem_cons.mp h2 with hweq | h3
              · subst hweq; exact c.hTail w (hcf.1 ▸ List.mem_append_right _ List.mem_cons_self)
              · rcases List.mem_append.mp h3 with hq | h4
                · exact lt_of_lt_of_le (hgt_suf cm hcm_mem)
                    (Clow.head_le_of_mem (hrot_perm.subset (List.mem_cons_of_mem v hq)))
                · exact c.hTail w (hcf.1 ▸ List.mem_append_right _ h4)⟩
          let suf' := suf.erase cm
          have hclows : (clowInvolution cs).clows = pre ++ c' :: suf' :=
            clowInvolution_hitLater cs hsp hconf hfind c'.hTail
          have hperm_suf : suf.Perm (cm :: suf') := List.perm_cons_erase hcm_mem
          have hperm_S : S.Perm (cm.verts ++ suf'.flatMap Clow.verts) := by
            simpa [hS_def, List.flatMap_cons] using hperm_suf.flatMap (fun _ _ => List.Perm.refl _)
          have hS_nd_split := List.nodup_append.mp (hperm_S.nodup_iff.mp hspec.2.1)
          have hcm_nd : cm.verts.Nodup := hS_nd_split.1
          have hsuf'_nd : (suf'.flatMap Clow.verts).Nodup := hS_nd_split.2.1
          have hcm_disj_suf' : ∀ x ∈ cm.verts, x ∉ suf'.flatMap Clow.verts := fun x hx hy =>
            hS_nd_split.2.2 x hx x hy rfl
          have hbad' : ¬ ((c' :: suf').flatMap Clow.verts).Nodup := by
            intro hnd
            have hc'_nd : c'.verts.Nodup :=
              (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).1
            have ht_nd : (before ++ v :: (q ++ v :: after)).Nodup := (List.nodup_cons.mp hc'_nd).2
            have hvt_nd : (v :: (q ++ v :: after)).Nodup := (List.nodup_append.mp ht_nd).2.1
            exact (List.nodup_cons.mp hvt_nd).1 (List.mem_append_right q List.mem_cons_self)
          have hlen_lt : (clowInvolution cs).clows.length + 1 = cs.clows.length := by
            rw [hclows, hspec.1, List.length_append, List.length_append, List.length_cons,
              List.length_cons]
            have := hperm_suf.length_eq; simp at this; omega
          have hne_cs : clowInvolution cs ≠ cs := fun h => by
            have := congrArg (fun x => x.clows.length) h; omega
          have hnot_cc' : ¬ (clowInvolution cs).IsCycleCover := by
            intro hcc'
            apply hbad'
            have hnd_all : ((pre ++ c' :: suf').flatMap Clow.verts).Nodup := hclows ▸ hcc'
            rw [List.flatMap_append] at hnd_all
            exact (List.nodup_append.mp hnd_all).2.1
          have hwt_neg : (clowInvolution cs).signedWeight M = -cs.signedWeight M := by
            unfold ClowSeq.signedWeight
            have hle_cs := cs.clows_length_le
            have hexp : n - (clowInvolution cs).clows.length = (n - cs.clows.length) + 1 := by omega
            have hprod_suf : (suf.map (Clow.weight M)).prod =
                cm.weight M * (suf'.map (Clow.weight M)).prod := by
              simpa using (hperm_suf.map (Clow.weight M)).prod_eq
            have hprod_c' : c'.weight M = c.weight M * cm.weight M := by
              change cycleProd M (c.head :: (before ++ v :: (q ++ v :: after))) =
                cycleProd M (c.head :: c.tail) * cycleProd M cm.verts
              rw [hcf.1, ← cycleProd_rotateTo M hv_cm]
              exact cycleProd_splice M c.head v before after q
            rw [hexp, pow_succ, hclows, hspec.1]
            simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, hprod_suf,
              hprod_c']
            ring
          have hinv : clowInvolution (clowInvolution cs) = cs := by
            have hsp' : splitRightmostBad (clowInvolution cs).clows = some (pre, c', suf') := by
              rw [hclows]; exact splitRightmostBad_eq_some pre c' suf' hsuf'_nd hbad'
            have hbm_nd : (before ++ v :: q).Nodup := by
              refine List.nodup_append.mpr ⟨hcf.2.1, hrot_perm.nodup_iff.mpr hcm_nd, fun x hx y hy heq => ?_⟩
              subst heq
              exact hcf.2.2.1 x hx (hperm_S.mem_iff.mpr (List.mem_append_left _ (hrot_perm.subset hy)))
            have hbm_disj : ∀ x ∈ before ++ v :: q, x ∉ suf'.flatMap Clow.verts := by
              intro x hx hxs
              rcases List.mem_append.mp hx with hxb | hxq
              · exact hcf.2.2.1 x hxb (hperm_S.mem_iff.mpr (List.mem_append_right _ hxs))
              · exact hcm_disj_suf' x (hrot_perm.subset hxq) hxs
            have hconf' : findConflictAux (suf'.flatMap Clow.verts) [] c'.tail =
                .hitLoop before v q after :=
              findConflictAux_eq_hitLoop _ before q after v hbm_nd hbm_disj c'.tail []
                (by simp [c', List.append_assoc]) (by simp)
            apply ClowSeq.ext
            have hmin : listMin v q = cm.head := by
              have hm1 := listMin_mem v q
              have hm1' : listMin v q ∈ cm.verts := hrot_perm.subset hm1
              have hcm_in : cm.head ∈ v :: q := hrot_perm.mem_iff.mpr List.mem_cons_self
              exact le_antisymm (listMin_le v q cm.head hcm_in) (Clow.head_le_of_mem hm1')
            have hrot_back : rotateTo cm.head (v :: q) = cm.verts := by
              change rotateTo cm.head (rotateTo v (cm.head :: cm.tail)) = cm.head :: cm.tail
              exact rotateTo_rotateTo hcm_nd hv_cm
            have hcnew_ht : ∀ w ∈ (rotateTo (listMin v q) (v :: q)).tail, listMin v q < w := by
              intro w hw; rw [hmin, hrot_back] at hw; rw [hmin]; exact cm.hTail w hw
            have hc_ht : ∀ w ∈ before ++ v :: after, c'.head < w := fun w hw =>
              c.hTail w (hcf.1 ▸ hw)
            rw [clowInvolution_hitLoop (clowInvolution cs) hsp' hconf' hc_ht hcnew_ht]
            have hcnew_eq : (⟨listMin v q, (rotateTo (listMin v q) (v :: q)).tail, hcnew_ht⟩ : Clow n) = cm := by
              apply Clow.ext hmin
              simp only [hmin, hrot_back]; rfl
            have hc_back : (⟨c'.head, before ++ v :: after, hc_ht⟩ : Clow n) = c :=
              Clow.ext rfl hcf.1.symm
            rw [hcnew_eq, hc_back, clowInsert_erase hpw_suf hcm_mem, hspec.1]
          exact ⟨hne_cs, hnot_cc', hwt_neg, hinv⟩
      | hitLoop before v mid after =>
          have hcs := findConflictAux_spec S c.tail [] List.nodup_nil (by simp)
          have hcf : c.tail = before ++ v :: mid ++ v :: after ∧ (before ++ v :: mid).Nodup ∧
              ∀ x ∈ before ++ v :: mid, x ∉ S := by rw [hconf] at hcs; simpa using hcs
          set m := listMin v mid
          have hm_mem : m ∈ v :: mid := listMin_mem v mid
          set rot := rotateTo m (v :: mid)
          have hrot_perm : rot.Perm (v :: mid) := rotateTo_perm hm_mem
          have hbm_split := List.nodup_append.mp hcf.2.1
          have hvm_nd : (v :: mid).Nodup := hbm_split.2.1
          have hrot_nd : rot.Nodup := hrot_perm.nodup_iff.mpr hvm_nd
          have hrot_eq : rot = m :: rot.tail := rfl
          let c_new : Clow n := ⟨m, rot.tail, fun w hw => by
            have hw_vm : w ∈ v :: mid := hrot_perm.subset (List.mem_cons_of_mem m hw)
            have hne : m ≠ w := fun h => (List.nodup_cons.mp (hrot_eq ▸ hrot_nd)).1 (h ▸ hw)
            exact lt_of_le_of_ne (listMin_le v mid w hw_vm) hne⟩
          have hcnew_verts : c_new.verts = rot := rfl
          have hcnew_ne : ∀ d ∈ suf, d.head ≠ c_new.head := fun d hd heq =>
            hcf.2.2 m (List.mem_append_right before hm_mem)
              (List.mem_flatMap.mpr ⟨d, hd, by
                have : m = d.head := heq.symm; rw [this]; exact List.mem_cons_self⟩)
          let c' : Clow n := ⟨c.head, before ++ v :: after, fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · exact c.hTail w (hcf.1 ▸ List.mem_append_left (v :: after)
                (List.mem_append_left (v :: mid) h1))
            · rcases List.mem_cons.mp h2 with hweq | h3
              · subst hweq
                exact c.hTail w (hcf.1 ▸ List.mem_append_left (w :: after)
                  (List.mem_append_right before List.mem_cons_self))
              · exact c.hTail w (hcf.1 ▸ List.mem_append_right (before ++ v :: mid)
                  (List.mem_cons_of_mem v h3))⟩
          let suf' := clowInsert c_new suf
          have hclows : (clowInvolution cs).clows = pre ++ c' :: suf' :=
            clowInvolution_hitLoop cs hsp hconf c'.hTail c_new.hTail
          have hperm_suf' : suf'.Perm (c_new :: suf) := clowInsert_perm c_new suf
          have hperm_S' : (suf'.flatMap Clow.verts).Perm (rot ++ S) := by
            have h1 : (suf'.flatMap Clow.verts).Perm ((c_new :: suf).flatMap Clow.verts) :=
              hperm_suf'.flatMap (fun _ _ => List.Perm.refl _)
            simpa only [List.flatMap_cons, hcnew_verts, hS_def] using h1
          have hsuf'_nd : (suf'.flatMap Clow.verts).Nodup := by
            refine hperm_S'.nodup_iff.mpr (List.nodup_append.mpr ⟨hrot_nd, hspec.2.1, fun x hx y hy heq => ?_⟩)
            subst heq
            exact hcf.2.2 x (List.mem_append_right before (hrot_perm.subset hx)) hy
          have hv_in_rot : v ∈ rot := hrot_perm.mem_iff.mpr List.mem_cons_self
          have hv_in_S' : v ∈ suf'.flatMap Clow.verts :=
            hperm_S'.mem_iff.mpr (List.mem_append_left S hv_in_rot)
          have hbad' : ¬ ((c' :: suf').flatMap Clow.verts).Nodup := by
            intro hnd
            have hsp_nd := List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)
            have hv_c' : v ∈ c'.verts := List.mem_cons_of_mem c.head
              (List.mem_append_right before List.mem_cons_self)
            exact hsp_nd.2.2 v hv_c' v hv_in_S' rfl
          have hlen_gt : cs.clows.length + 1 = (clowInvolution cs).clows.length := by
            rw [hclows, hspec.1, List.length_append, List.length_append, List.length_cons,
              List.length_cons]
            have := hperm_suf'.length_eq; simp at this; omega
          have hne_cs : clowInvolution cs ≠ cs := fun h => by
            have := congrArg (fun x => x.clows.length) h; omega
          have hnot_cc' : ¬ (clowInvolution cs).IsCycleCover := by
            intro hcc'
            apply hbad'
            have hnd_all : ((pre ++ c' :: suf').flatMap Clow.verts).Nodup := hclows ▸ hcc'
            rw [List.flatMap_append] at hnd_all
            exact (List.nodup_append.mp hnd_all).2.1
          have hwt_neg : (clowInvolution cs).signedWeight M = -cs.signedWeight M := by
            unfold ClowSeq.signedWeight
            have hle_inv := (clowInvolution cs).clows_length_le
            have hexp : n - cs.clows.length = (n - (clowInvolution cs).clows.length) + 1 := by omega
            have hprod_suf' : (suf'.map (Clow.weight M)).prod =
                c_new.weight M * (suf.map (Clow.weight M)).prod := by
              simpa using (hperm_suf'.map (Clow.weight M)).prod_eq
            have hprod_c : c.weight M = c'.weight M * c_new.weight M := by
              change cycleProd M (c.head :: c.tail) =
                cycleProd M (c.head :: (before ++ v :: after)) * cycleProd M rot
              rw [hcf.1, cycleProd_rotateTo M hm_mem]
              have hassoc : before ++ v :: mid ++ v :: after = before ++ v :: (mid ++ v :: after) := by
                simp [List.append_assoc]
              rw [hassoc]
              exact cycleProd_splice M c.head v before after mid
            rw [hexp, pow_succ, hclows, hspec.1]
            simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, hprod_suf',
              hprod_c]
            ring
          have hinv : clowInvolution (clowInvolution cs) = cs := by
            have hsp' : splitRightmostBad (clowInvolution cs).clows = some (pre, c', suf') := by
              rw [hclows]; exact splitRightmostBad_eq_some pre c' suf' hsuf'_nd hbad'
            have hb_disj : ∀ x ∈ before, x ∉ suf'.flatMap Clow.verts := by
              intro x hx hxs
              rcases List.mem_append.mp (hperm_S'.mem_iff.mp hxs) with hxr | hxS
              · exact hbm_split.2.2 x hx x (hrot_perm.subset hxr) rfl
              · exact hcf.2.2 x (List.mem_append_left _ hx) hxS
            have hconf' : findConflictAux (suf'.flatMap Clow.verts) [] c'.tail =
                .hitLater before v after :=
              findConflictAux_eq_hitLater _ before after v hbm_split.1 hb_disj hv_in_S' c'.tail []
                (by simp [c']) (by simp)
            have hcnew_in_suf' : c_new ∈ suf' := hperm_suf'.mem_iff.mpr List.mem_cons_self
            have hfind' : suf'.find? (fun d => decide (v ∈ d.verts)) = some c_new :=
              find?_clow_unique hsuf'_nd hcnew_in_suf' hv_in_rot
            apply ClowSeq.ext
            have hrot_back : rotateTo v c_new.verts = v :: mid :=
              rotateTo_rotateTo hvm_nd hm_mem
            have hc_ht : ∀ w ∈ before ++ v :: ((rotateTo v c_new.verts).tail ++ v :: after),
                c'.head < w := by
              intro w hw
              rw [hrot_back] at hw
              exact c.hTail w (hcf.1 ▸ by simpa [List.append_assoc] using hw)
            rw [clowInvolution_hitLater (clowInvolution cs) hsp' hconf' hfind' hc_ht]
            have hc_back : (⟨c'.head, before ++ v :: ((rotateTo v c_new.verts).tail ++ v :: after),
                hc_ht⟩ : Clow n) = c := by
              refine Clow.ext rfl ?_
              dsimp only
              rw [hrot_back, hcf.1]
              simp [List.append_assoc]
            rw [hc_back, clowErase_insert hcnew_ne, hspec.1]
          exact ⟨hne_cs, hnot_cc', hwt_neg, hinv⟩

/-- **Mahajan–Vinay Sign-Reversing Cancellation (`clow_involution_cancels_non_cycle_covers`):**
The total signed weight of all non-cycle-cover clow sequences vanishes identically, leaving only
the sum over cycle covers. -/
theorem clow_involution_cancels_non_cycle_covers {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (∑ cs : ClowSeq n, cs.signedWeight M) =
      ∑ cs ∈ Finset.univ.filter ClowSeq.IsCycleCover, cs.signedWeight M := by
  have hpart : (∑ cs : ClowSeq n, cs.signedWeight M) =
      (∑ cs ∈ Finset.univ.filter ClowSeq.IsCycleCover, cs.signedWeight M) +
      (∑ cs ∈ Finset.univ.filter (fun cs : ClowSeq n => ¬ cs.IsCycleCover), cs.signedWeight M) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  suffices hzero :
      (∑ cs ∈ Finset.univ.filter (fun cs : ClowSeq n => ¬ cs.IsCycleCover),
        cs.signedWeight M) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_involution (fun cs _ => clowInvolution cs)
    (fun cs hcs => by
      have hnc := (Finset.mem_filter.mp hcs).2
      rw [(clowInvolution_props M cs hnc).2.2.1]; ring)
    (fun cs hcs _ => (clowInvolution_props M cs (Finset.mem_filter.mp hcs).2).1)
    (fun cs hcs => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (clowInvolution_props M cs (Finset.mem_filter.mp hcs).2).2.1⟩)
    (fun cs hcs => (clowInvolution_props M cs (Finset.mem_filter.mp hcs).2).2.2.2)

end PNP.AO96GapLAndDeterminantEquiv
