/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HarelTarjan84SchieberVishkin88LCACore
import PNP.BenderFarachColton00PlusMinusRMQCore
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal `2n + o(n)`-Bit Array-Free Succinct RMQ & Catalan Lower Bound (Fischer–Heun '06/'11)

This module formalizes the information-theoretic lower bound and matching optimal array-free
succinct RMQ data structure of Fischer and Heun (`CPM 2006` / `SIAM J. Comput. 2011`):

1. **Array RMQ Equivalence & Canonical Binary Tree Bijection (`Section 1`):**
   - Defines `ArrayRMQEquiv A B n` (`rangeMinIdx A l r = rangeMinIdx B l r` for all `0 ≤ l ≤ r < n`)
     and array-free shape evaluation `shapeRMQ : BinaryTree Unit → Nat → Nat → Nat → Nat`.
   - Proves `rmqEquiv_iff_cartesian_eq` and `arrayOfShape_cartesian_roundtrip`, showing that every
     exact RMQ encoder over length-`n` arrays injects all `catalan n` binary trees of `n` internal
     nodes (`BinaryTree.treesOfNumNodesEq n`).
2. **Sharp Catalan Information-Theoretic Lower Bound (`Section 2`):**
   - Proves the exact central-binomial polynomial identity
     `2 ^ (4 * n) ≤ (4 * n + 1) * (Nat.centralBinom n) ^ 2` (`four_mul_add_one_mul_centralBinom_sq`),
     injects `BinaryTree.treesOfNumNodesEq n` into `Fin (2 ^ S)` for any valid `RMQEncoder n S`,
     and deduces **`fh11_catalan_lower_bound`**:
     `catalan n ≤ 2 ^ S` and `(2 : ℝ) * n - (3 / 2 : ℝ) * Real.logb 2 n - 5 / 2 ≤ (S : ℝ)`
     for every `n ≥ 1`.
3. **Fischer–Heun '06/'11 `2n + o(n)`-Bit Array-Free `O(1)` Succinct RMQ (`Section 3`):**
   - Constructs the Leftmost-Smaller-Value (2D-Min-Heap) ordered tree `lrmTree A n` of size `n + 1`
     from `CTree.toLRMChildren` (`lrmTree_preorder_eq_range`), proving its balanced-parenthesis
     string `bp := encodeBP (lrmTree A n)` has exact length **`2 * n + 2` bits** and stores
     **zero entries of the input array `A`**.
   - Proves **exact array-free `O(1)` query evaluation** (`fhQuery_array_free_exact`) via rightmost
     minimum excess on `[openPos bp (l + 1), openPos bp (r + 1)]` (implemented in `O(1)` time by
     reversing `excessAt bp` into `BenderFarachColton00PlusMinusRMQCore.bfcQuery`) followed by
     one `rankOpen` (`(bp.take j*).count true - 1`).
   - Proves **`fh11_2n_plus_little_o_and_catalan_tightness`**: `2`-level `Clark '96` + `3`-level
     Fischer–Heun `±1` excess auxiliary tables total `fhAuxBits n = o(n)` bits (explicitly:
     `∀ ε : ℝ, 0 < ε → ∃ n₀ : Nat, ∀ n ≥ n₀, (fhAuxBits n : ℝ) ≤ ε * n` and
     `(fhTotalBits n : ℝ) ≤ (2 + ε) * n`), matching the `2n - (3/2) log₂ n - O(1)` Catalan lower
     bound up to `+ o(n)` bits without keeping `A`.

## Primary References

- Johannes Fischer and Volker Heun (2006), *Theoretical and Practical Improvements on the
  RMQ-Problem, with Applications to LCA and LCE*, *CPM 2006*, LNCS 4009, pp. 36–48,
  `doi:10.1007/11780441_5`.
- Johannes Fischer and Volker Heun (2011), *Space-Efficient Preprocessing Schemes for Range
  Minimum Queries on Static Arrays*, *SIAM Journal on Computing* 40(2):465–492,
  `doi:10.1137/090779759`.
-/

set_option autoImplicit false

namespace PNP.FischerHeun11SuccinctRMQTheorem

open PNP.HarelTarjan84SchieberVishkin88LCACore
open PNP.HarelTarjan84SchieberVishkin88LCACore.Tree
open PNP.BenderFarachColton00PlusMinusRMQCore

/-! ## Section 1: Array RMQ Equivalence & Canonical Binary Tree Shapes -/

/-- Exact RMQ equivalence between arrays `A` and `B` on `[0, n - 1]`: every range `[l, r]`
has the same canonical leftmost minimum index. -/
def ArrayRMQEquiv (A B : Nat → Nat) (n : Nat) : Prop :=
  ∀ l r : Nat, l ≤ r → r < n → rangeMinIdx A l r = rangeMinIdx B l r

/-- Forget index labels on a `CTree` to obtain an unlabeled `BinaryTree Unit`. -/
def toUnitBinTree : CTree → BinaryTree Unit
  | .leaf => .nil
  | .node _ l r => .node () (toUnitBinTree l) (toUnitBinTree r)

/-- Exact size preservation: `(toUnitBinTree t).numNodes = t.size`. -/
@[simp]
theorem toUnitBinTree_numNodes (t : CTree) : (toUnitBinTree t).numNodes = t.size := by
  induction t with
  | leaf => rfl
  | node _ l r ihl ihr =>
      simp only [toUnitBinTree, BinaryTree.numNodes, CTree.size, ihl, ihr]
      omega

/-- Array-free exact RMQ evaluation computed purely from an unlabeled `BinaryTree Unit` shape
over `[off, off + t.numNodes - 1]`. -/
def shapeRMQ (t : BinaryTree Unit) (off l r : Nat) : Nat :=
  match t with
  | .nil => off
  | .node _ lt rt =>
      let mid := off + lt.numNodes
      if r < mid then shapeRMQ lt off l r
      else if mid < l then shapeRMQ rt (mid + 1) l r
      else mid

private theorem ctree_size_eq_shape_len (A : Nat → Nat) (off len : Nat) :
    (buildCartesianRec A off len).size = len := by
  rw [← CTree.inorder_length, (buildCartesianRec_spec A off len).1, List.length_range']

private theorem mem_range'_iff_bounds {s n u : Nat} :
    u ∈ List.range' s n ↔ s ≤ u ∧ u < s + n := by
  induction n generalizing s with
  | zero => simp
  | succ k ih => rw [List.range'_succ, List.mem_cons, ih]; omega

/-- Array-free equivalence: on `[off, off + len - 1]`, `shapeRMQ (toUnitBinTree (buildCartesianRec A off len))`
reproduces `rangeMinIdx A l r` identically without inspecting `A`. -/
theorem shapeRMQ_eq_rangeMinIdx (A : Nat → Nat) (off len : Nat) :
    ∀ l r : Nat, off ≤ l → l ≤ r → r < off + len →
      shapeRMQ (toUnitBinTree (buildCartesianRec A off len)) off l r = rangeMinIdx A l r := by
  induction len using Nat.strongRecOn generalizing off with
  | ind n ih =>
      intro l r hol hlr hro
      cases n with
      | zero => omega
      | succ k =>
          conv_lhs => unfold buildCartesianRec toUnitBinTree shapeRMQ
          set m := rangeMinIdx A off (off + k)
          have hms := rangeMinIdx_spec A (by omega : off ≤ off + k)
          have hm_lo : off ≤ m := hms.1
          have hm_hi : m ≤ off + k := hms.2.1
          have hmid_eq : off + (toUnitBinTree (buildCartesianRec A off (m - off))).numNodes = m := by
            rw [toUnitBinTree_numNodes, ctree_size_eq_shape_len]; omega
          change (if r < off + (toUnitBinTree (buildCartesianRec A off (m - off))).numNodes then
              shapeRMQ (toUnitBinTree (buildCartesianRec A off (m - off))) off l r
            else if off + (toUnitBinTree (buildCartesianRec A off (m - off))).numNodes < l then
              shapeRMQ (toUnitBinTree (buildCartesianRec A (m + 1) (off + k - m)))
                (off + (toUnitBinTree (buildCartesianRec A off (m - off))).numNodes + 1) l r
            else off + (toUnitBinTree (buildCartesianRec A off (m - off))).numNodes) =
            rangeMinIdx A l r
          rw [hmid_eq]
          by_cases hrm : r < m
          · simp only [eq_true hrm, ↓reduceIte]
            exact ih (m - off) (by omega) off l r hol hlr (by omega)
          · simp only [eq_false hrm, ↓reduceIte]
            by_cases hml : m < l
            · simp only [eq_true hml, ↓reduceIte]
              exact ih (off + k - m) (by omega) (m + 1) l r (by omega) hlr (by omega)
            · simp only [eq_false hml, ↓reduceIte]
              have his : IsRMQIndex A l r m := by
                refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
                exact hms.2.2 j (by omega) (by omega)
              exact rangeMinIdx_eq_of_isRMQIndex hlr his

/-- Canonical depth-encoded realization `arrayOfShape t off d` of an arbitrary binary tree shape `t`
over `[off, off + t.numNodes - 1]`. -/
def arrayOfShape : BinaryTree Unit → Nat → Nat → Nat → Nat
  | .nil, _, d, _ => d
  | .node _ lt rt, off, d, i =>
      let mid := off + lt.numNodes
      if i = mid then d
      else if i < mid then arrayOfShape lt off (d + 1) i
      else arrayOfShape rt (mid + 1) (d + 1) i

private theorem arrayOfShape_ge_d (t : BinaryTree Unit) (off d i : Nat) :
    d ≤ arrayOfShape t off d i := by
  induction t generalizing off d with
  | nil => exact le_rfl
  | node _ lt rt ihl ihr =>
      unfold arrayOfShape
      by_cases h1 : i = off + lt.numNodes
      · simp only [eq_true h1, ↓reduceIte]; exact le_rfl
      · simp only [eq_false h1, ↓reduceIte]
        by_cases h2 : i < off + lt.numNodes
        · simp only [eq_true h2, ↓reduceIte]
          exact le_trans (Nat.le_succ d) (ihl off (d + 1))
        · simp only [eq_false h2, ↓reduceIte]
          exact le_trans (Nat.le_succ d) (ihr (off + lt.numNodes + 1) (d + 1))

private theorem rangeMinIdx_congr_eq {A B : Nat → Nat} {l r : Nat}
    (hlr : l ≤ r) (heq : ∀ i : Nat, l ≤ i → i ≤ r → A i = B i) :
    rangeMinIdx A l r = rangeMinIdx B l r := by
  have hA := rangeMinIdx_spec A hlr
  refine rangeMinIdx_eq_of_isRMQIndex hlr ⟨hA.1, hA.2.1, fun j hj1 hj2 => ?_⟩
  have hA1 := hA.1; have hA2 := hA.2.1
  rcases hA.2.2 j hj1 hj2 with h | hlt
  · exact Or.inl h
  · right
    rcases hlt with h | ⟨e, hlt'⟩
    · exact Or.inl (by rw [← heq _ hA1 hA2, ← heq _ hj1 hj2]; exact h)
    · exact Or.inr ⟨by rw [← heq _ hA1 hA2, ← heq _ hj1 hj2]; exact e, hlt'⟩

private theorem buildCartesianRec_congr_eq {A B : Nat → Nat} (l len : Nat)
    (heq : ∀ i : Nat, l ≤ i → i < l + len → A i = B i) :
    buildCartesianRec A l len = buildCartesianRec B l len := by
  induction len using Nat.strongRecOn generalizing l with
  | ind n ih =>
      cases n with
      | zero => unfold buildCartesianRec; rfl
      | succ k =>
          conv_lhs => unfold buildCartesianRec
          conv_rhs => unfold buildCartesianRec
          have hm_eq : rangeMinIdx A l (l + k) = rangeMinIdx B l (l + k) :=
            rangeMinIdx_congr_eq (by omega) (fun i h1 h2 => heq i h1 (by omega))
          set m := rangeMinIdx A l (l + k)
          have hms := rangeMinIdx_spec A (by omega : l ≤ l + k)
          have hml : l ≤ m := hms.1
          have hmk : m ≤ l + k := hms.2.1
          have ihL := ih (m - l) (by omega) l (fun i h1 h2 => heq i h1 (by omega))
          have ihR := ih (l + k - m) (by omega) (m + 1) (fun i h1 h2 => heq i (by omega) (by omega))
          dsimp only
          rw [← hm_eq, ihL, ihR]

/-- Round-trip inversion: `toUnitBinTree (buildCartesianRec (arrayOfShape t off d) off t.numNodes) = t`
for every `t : BinaryTree Unit`, `off`, and `d`. -/
theorem arrayOfShape_cartesian_roundtrip (t : BinaryTree Unit) (off d : Nat) :
    toUnitBinTree (buildCartesianRec (arrayOfShape t off d) off t.numNodes) = t := by
  induction t generalizing off d with
  | nil =>
      simp only [BinaryTree.numNodes]
      unfold buildCartesianRec
      rfl
  | node u lt rt ihl ihr =>
      cases u
      have hsz : (BinaryTree.node () lt rt).numNodes = (lt.numNodes + rt.numNodes) + 1 := by
        simp only [BinaryTree.numNodes]
      rw [hsz]
      conv_lhs => unfold buildCartesianRec
      set mid := off + lt.numNodes
      have hisMin : IsRMQIndex (arrayOfShape (BinaryTree.node () lt rt) off d) off
          (off + (lt.numNodes + rt.numNodes)) mid := by
        refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
        by_cases hjm : j = mid
        · exact Or.inl hjm.symm
        · right; left
          have hmeq : mid = off + lt.numNodes := rfl
          have hne : j ≠ off + lt.numNodes := by dsimp [mid] at hjm; exact hjm
          change (if mid = off + lt.numNodes then d
            else if mid < off + lt.numNodes then arrayOfShape lt off (d + 1) mid
            else arrayOfShape rt (off + lt.numNodes + 1) (d + 1) mid) <
            (if j = off + lt.numNodes then d
            else if j < off + lt.numNodes then arrayOfShape lt off (d + 1) j
            else arrayOfShape rt (off + lt.numNodes + 1) (d + 1) j)
          simp only [eq_true hmeq, eq_false hne, ↓reduceIte]
          by_cases hjlt : j < off + lt.numNodes
          · simp only [eq_true hjlt, ↓reduceIte]
            have hge := arrayOfShape_ge_d lt off (d + 1) j
            omega
          · simp only [eq_false hjlt, ↓reduceIte]
            have hge := arrayOfShape_ge_d rt (off + lt.numNodes + 1) (d + 1) j
            omega
      have hm_eq : rangeMinIdx (arrayOfShape (BinaryTree.node () lt rt) off d) off
          (off + (lt.numNodes + rt.numNodes)) = mid :=
        (rangeMinIdx_eq_of_isRMQIndex (by omega : off ≤ off + (lt.numNodes + rt.numNodes)) hisMin).symm
      dsimp only [toUnitBinTree]
      rw [hm_eq]
      have hlenL : mid - off = lt.numNodes := by dsimp [mid]; omega
      have hlenR : off + (lt.numNodes + rt.numNodes) - mid = rt.numNodes := by dsimp [mid]; omega
      have hL_eq : buildCartesianRec (arrayOfShape (BinaryTree.node () lt rt) off d) off (mid - off) =
          buildCartesianRec (arrayOfShape lt off (d + 1)) off lt.numNodes := by
        rw [hlenL]
        refine buildCartesianRec_congr_eq off lt.numNodes fun i h1 h2 => ?_
        change (if i = off + lt.numNodes then d
          else if i < off + lt.numNodes then arrayOfShape lt off (d + 1) i
          else arrayOfShape rt (off + lt.numNodes + 1) (d + 1) i) =
          arrayOfShape lt off (d + 1) i
        have hne : i ≠ off + lt.numNodes := by omega
        have hlt : i < off + lt.numNodes := by omega
        simp only [eq_false hne, eq_true hlt, ↓reduceIte]
      have hR_eq : buildCartesianRec (arrayOfShape (BinaryTree.node () lt rt) off d) (mid + 1)
            (off + (lt.numNodes + rt.numNodes) - mid) =
          buildCartesianRec (arrayOfShape rt (mid + 1) (d + 1)) (mid + 1) rt.numNodes := by
        rw [hlenR]
        refine buildCartesianRec_congr_eq (mid + 1) rt.numNodes fun i h1 h2 => ?_
        change (if i = off + lt.numNodes then d
          else if i < off + lt.numNodes then arrayOfShape lt off (d + 1) i
          else arrayOfShape rt (off + lt.numNodes + 1) (d + 1) i) =
          arrayOfShape rt (mid + 1) (d + 1) i
        have hne : i ≠ off + lt.numNodes := by dsimp [mid] at h1; omega
        have hnlt : ¬ i < off + lt.numNodes := by dsimp [mid] at h1; omega
        simp only [eq_false hne, eq_false hnlt, ↓reduceIte]
        rfl
      rw [hL_eq, hR_eq, ihl off (d + 1), ihr (mid + 1) (d + 1)]

/-- **RMQ Equivalence ↔ Cartesian Tree Shape Equivalence (`rmqEquiv_iff_cartesian_eq`):**
Two arrays `A, B` satisfy `ArrayRMQEquiv A B n` if and only if their canonical Cartesian trees
`buildCartesianRec A 0 n` and `buildCartesianRec B 0 n` (and unlabeled shapes) coincide. -/
theorem rmqEquiv_iff_cartesian_eq (A B : Nat → Nat) (n : Nat) :
    ArrayRMQEquiv A B n ↔ buildCartesianRec A 0 n = buildCartesianRec B 0 n := by
  constructor
  · intro heq
    have hgen : ∀ (len l : Nat), l + len ≤ n →
        buildCartesianRec A l len = buildCartesianRec B l len := by
      intro len
      induction len using Nat.strongRecOn with
      | ind len' ih =>
          intro l hle
          cases len' with
          | zero => unfold buildCartesianRec; rfl
          | succ k =>
              conv_lhs => unfold buildCartesianRec
              conv_rhs => unfold buildCartesianRec
              have hm : rangeMinIdx A l (l + k) = rangeMinIdx B l (l + k) :=
                heq l (l + k) (by omega) (by omega)
              set m := rangeMinIdx A l (l + k)
              have hms := rangeMinIdx_spec A (by omega : l ≤ l + k)
              have hml : l ≤ m := hms.1
              have hmk : m ≤ l + k := hms.2.1
              dsimp only
              rw [← hm, ih (m - l) (by omega) l (by omega), ih (l + k - m) (by omega) (m + 1) (by omega)]
    exact hgen n 0 (by omega)
  · intro htree l r hlr hrn
    have h1 := shapeRMQ_eq_rangeMinIdx A 0 n l r (Nat.zero_le l) hlr (by omega)
    have h2 := shapeRMQ_eq_rangeMinIdx B 0 n l r (Nat.zero_le l) hlr (by omega)
    rw [← h1, ← h2, htree]

/-! ## Section 2: Sharp Catalan Lower Bound `2n - (3/2) log₂ n - O(1)` -/

/-- Exact RMQ encoder interface with a fixed `S`-bit state space (`Fin (2 ^ S)`), making no
assumption on whether the input array `A` is retained. -/
structure RMQEncoder (n S : Nat) where
  -- Encode any array `A : Nat → Nat` into an `S`-bit state.
  encode : (Nat → Nat) → Fin (2 ^ S)
  -- Decode `rangeMinIdx A l r` from the `S`-bit state and query `[l, r]`.
  decode : Fin (2 ^ S) → Nat → Nat → Nat
  -- Exact correctness for all `A` and all `0 ≤ l ≤ r < n`.
  correct : ∀ (A : Nat → Nat) (l r : Nat), l ≤ r → r < n →
    decode (encode A) l r = rangeMinIdx A l r

/-- **Catalan Injection Theorem (`rmqEncoder_catalan_le_two_pow`):**
Every exact `RMQEncoder n S` embeds all `catalan n` binary trees of `n` nodes injectively into
`Fin (2 ^ S)`, forcing `catalan n ≤ 2 ^ S`. -/
theorem rmqEncoder_catalan_le_two_pow {n S : Nat} (ds : RMQEncoder n S) :
    catalan n ≤ 2 ^ S := by
  let f : BinaryTree Unit → Fin (2 ^ S) := fun t => ds.encode (arrayOfShape t 0 0)
  have hinj : Set.InjOn f (↑(BinaryTree.treesOfNumNodesEq n)) := by
    intro t₁ ht₁ t₂ ht₂ heqf
    have hn₁ : t₁.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp ht₁
    have hn₂ : t₂.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp ht₂
    have hequiv : ArrayRMQEquiv (arrayOfShape t₁ 0 0) (arrayOfShape t₂ 0 0) n := by
      intro l r hlr hrn
      have h1 := ds.correct (arrayOfShape t₁ 0 0) l r hlr hrn
      have h2 := ds.correct (arrayOfShape t₂ 0 0) l r hlr hrn
      dsimp only [f] at heqf
      rw [← h1, heqf, h2]
    have hcart : buildCartesianRec (arrayOfShape t₁ 0 0) 0 n =
        buildCartesianRec (arrayOfShape t₂ 0 0) 0 n :=
      (rmqEquiv_iff_cartesian_eq _ _ n).mp hequiv
    have hr1 := arrayOfShape_cartesian_roundtrip t₁ 0 0
    have hr2 := arrayOfShape_cartesian_roundtrip t₂ 0 0
    rw [← hr1, ← hr2, hn₁, hn₂, hcart]
  have hcard : (BinaryTree.treesOfNumNodesEq n).card ≤ (Finset.univ : Finset (Fin (2 ^ S))).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Exact elementary squared central-binomial bound (`2 ^ (4 * n) ≤ (4 * n + 1) * centralBinom n ^ 2`)
proved directly from `(4*(n+1)+1)*(2n+1)^2 = 4*(n+1)^2*(4n+1) + 1`. -/
theorem four_mul_add_one_mul_centralBinom_sq (n : Nat) :
    2 ^ (4 * n) ≤ (4 * n + 1) * (Nat.centralBinom n) ^ 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
      have hstep := Nat.succ_mul_centralBinom_succ k
      have hpoly : 4 * (k + 1) ^ 2 * (4 * k + 1) ≤ (4 * (k + 1) + 1) * (2 * k + 1) ^ 2 := by
        nlinarith
      have hpos : 0 < (k + 1) ^ 2 := pow_pos (Nat.succ_pos k) 2
      have hpow4 : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
        rw [show 4 * (k + 1) = 4 * k + 4 by ring, Nat.pow_add]; ring
      have hmul : (k + 1) ^ 2 * 2 ^ (4 * (k + 1)) ≤
          (k + 1) ^ 2 * ((4 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2) := by
        calc (k + 1) ^ 2 * 2 ^ (4 * (k + 1))
            = (k + 1) ^ 2 * (16 * 2 ^ (4 * k)) := by rw [hpow4]
          _ = 16 * (k + 1) ^ 2 * 2 ^ (4 * k) := by ring
          _ ≤ 16 * (k + 1) ^ 2 * ((4 * k + 1) * (Nat.centralBinom k) ^ 2) :=
              Nat.mul_le_mul_left _ ih
          _ = 4 * (4 * (k + 1) ^ 2 * (4 * k + 1)) * (Nat.centralBinom k) ^ 2 := by ring
          _ ≤ 4 * ((4 * (k + 1) + 1) * (2 * k + 1) ^ 2) * (Nat.centralBinom k) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
          _ = (4 * (k + 1) + 1) * (2 * (2 * k + 1) * Nat.centralBinom k) ^ 2 := by ring
          _ = (4 * (k + 1) + 1) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by rw [hstep]
          _ = (k + 1) ^ 2 * ((4 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Catalan `2n - (3/2) log₂ n - O(1)` Lower Bound (`fh11_catalan_lower_bound`):**
For every `n ≥ 1` and every exact `S`-bit `RMQEncoder n S`,
`catalan n ≤ 2 ^ S`, `2 ^ (4 * n) ≤ 2 ^ (2 * S + 5) * n ^ 3`, and
`(2 : ℝ) * n - (3 / 2 : ℝ) * Real.logb 2 n - 5 / 2 ≤ (S : ℝ)`. -/
theorem fh11_catalan_lower_bound {n S : Nat} (hn : 1 ≤ n) (ds : RMQEncoder n S) :
    catalan n ≤ 2 ^ S ∧
    2 ^ (4 * n) ≤ 2 ^ (2 * S + 5) * n ^ 3 ∧
    (2 : ℝ) * n - (3 / 2 : ℝ) * Real.logb 2 n - 5 / 2 ≤ (S : ℝ) := by
  have hcat : catalan n ≤ 2 ^ S := rmqEncoder_catalan_le_two_pow ds
  have hcb : (n + 1) * catalan n = Nat.centralBinom n := succ_mul_catalan_eq_centralBinom n
  have h4n := four_mul_add_one_mul_centralBinom_sq n
  have h5n : 4 * n + 1 ≤ 8 * n := by omega
  have hsq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have hpow_nat : 2 ^ (4 * n) ≤ 2 ^ (2 * S + 5) * n ^ 3 := by
    have hexp : 2 ^ (2 * S + 5) = 32 * (2 ^ S) ^ 2 := by
      rw [Nat.pow_add, ← Nat.pow_mul]; ring
    calc 2 ^ (4 * n)
        ≤ (4 * n + 1) * (Nat.centralBinom n) ^ 2 := h4n
      _ = (4 * n + 1) * (n + 1) ^ 2 * (catalan n) ^ 2 := by rw [← hcb]; ring
      _ ≤ (8 * n) * (4 * n ^ 2) * (catalan n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h5n hsq)
      _ = 32 * n ^ 3 * (catalan n) ^ 2 := by ring
      _ ≤ 32 * n ^ 3 * (2 ^ S) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcat 2)
      _ = 2 ^ (2 * S + 5) * n ^ 3 := by rw [hexp]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_real : (2 : ℝ) ^ (4 * n) ≤ (2 : ℝ) ^ (2 * S + 5) * (n : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast hpow_nat
  have h2_gt : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hlhs_pos : (0 : ℝ) < (2 : ℝ) ^ (4 * n) := by positivity
  have hlog_le := Real.logb_le_logb_of_le h2_gt hlhs_pos hpow_real
  have hlog_lhs : Real.logb 2 ((2 : ℝ) ^ (4 * n)) = ((4 * n : ℕ) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one h2_gt, mul_one]
  have hlog_rhs : Real.logb 2 ((2 : ℝ) ^ (2 * S + 5) * (n : ℝ) ^ (3 : ℕ)) =
      ((2 * S + 5 : ℕ) : ℝ) + 3 * Real.logb 2 (n : ℝ) := by
    have ha : (2 : ℝ) ^ (2 * S + 5) ≠ 0 := by positivity
    have hb : (n : ℝ) ^ (3 : ℕ) ≠ 0 := by positivity
    rw [Real.logb_mul ha hb, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2_gt]
    push_cast; ring
  rw [hlog_lhs, hlog_rhs] at hlog_le
  push_cast at hlog_le
  refine ⟨hcat, hpow_nat, by linarith⟩

/-! ## Section 3: Fischer–Heun '06/'11 Optimal `2n + o(n)`-Bit Array-Free `O(1)` Succinct RMQ -/

/-- Transform a binary Cartesian tree `ct : CTree` into the ordered forest of right-spine
2D-Min-Heap subtrees (nodes shifted to `1 .. n` under super-root `0`). -/
def toLRMChildren : CTree → List (LTree Nat)
  | .leaf => []
  | .node m l r => toLRMChildren l ++ [.node (m + 1) (toLRMChildren r)]

/-- Leftmost-Smaller-Value (2D-Min-Heap) ordered tree `lrmTree A n` on `{0, 1, ..., n}` with
super-root `0` and `n + 1` total nodes. -/
def lrmTree (A : Nat → Nat) (n : Nat) : LTree Nat :=
  .node 0 (toLRMChildren (buildCartesianStack A n))

/-- Exact balanced-parenthesis (`BP`) bit-sequence encoding of a rooted ordered tree `LTree V`:
`true` represents `'('` and `false` represents `')'`. -/
def encodeBP {V : Type*} : LTree V → List Bool
  | .node _ cs => [true] ++ cs.flatMap encodeBP ++ [false]

private theorem encodeBP_length_eq {V : Type*} (t : LTree V) :
    (encodeBP t).length = 2 * size t := by
  induction t using Tree.children_ind with
  | node _ cs ih =>
      have hflat : (cs.flatMap encodeBP).length = 2 * (cs.map size).sum := by
        induction cs with
        | nil => rfl
        | cons c rest ih_cs =>
            have hc := ih c List.mem_cons_self
            have hrest := ih_cs (fun x hx => ih x (List.mem_cons_of_mem _ hx))
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
              hc, hrest]
            ring
      simp only [encodeBP, size, List.length_append, List.length_cons, List.length_nil, hflat]
      ring

private theorem flatMap_toLRMChildren_vertices (ct : CTree) :
    (toLRMChildren ct).flatMap vertices = ct.inorder.map (· + 1) := by
  induction ct with
  | leaf => rfl
  | node m l r ihl ihr =>
      simp only [toLRMChildren, List.flatMap_append, List.flatMap_singleton, vertices_node,
        ihl, ihr, CTree.inorder, List.map_append, List.map_cons,
        List.append_assoc, List.singleton_append]

private theorem flatMap_toLRMChildren_size (ct : CTree) :
    ((toLRMChildren ct).map size).sum = ct.size := by
  induction ct with
  | leaf => rfl
  | node m l r ihl ihr =>
      simp only [toLRMChildren, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, size, ihl, ihr, CTree.size]
      omega

/-- Exact size and preorder identity for `lrmTree A n`: `Valid (lrmTree A n)`, `size = n + 1`,
`vertices (lrmTree A n) = List.range (n + 1)`, and `(encodeBP (lrmTree A n)).length = 2 * n + 2`. -/
theorem lrmTree_bp_size_and_preorder (A : Nat → Nat) (n : Nat) :
    Valid (lrmTree A n) ∧
    size (lrmTree A n) = n + 1 ∧
    vertices (lrmTree A n) = List.range (n + 1) ∧
    (encodeBP (lrmTree A n)).length = 2 * n + 2 := by
  have hspec := buildCartesianStack_spec A n
  have hsz_ct : (buildCartesianStack A n).size = n := by
    rw [← CTree.inorder_length, hspec.1, List.length_range]
  have hmap_range' : ∀ k s : Nat, (List.range' s k).map (· + 1) = List.range' (s + 1) k := fun k => by
    induction k with
    | zero => intro s; rfl
    | succ k' ih => intro s; simp only [List.range'_succ, List.map_cons, ih]
  have hmap_range : (List.range n).map (· + 1) = List.range' 1 n := by
    rw [List.range_eq_range', hmap_range' n 0]
  have hvert : vertices (lrmTree A n) = List.range (n + 1) := by
    unfold lrmTree
    rw [vertices_node, flatMap_toLRMChildren_vertices, hspec.1, hmap_range]
    change List.range' 0 (n + 1) = List.range (n + 1)
    exact List.range_eq_range'.symm
  have hvalid : Valid (lrmTree A n) := by
    unfold Valid; rw [hvert]; exact List.nodup_range
  have hsz : size (lrmTree A n) = n + 1 := by
    unfold lrmTree size
    rw [flatMap_toLRMChildren_size, hsz_ct]
    omega
  have hbp : (encodeBP (lrmTree A n)).length = 2 * n + 2 := by
    rw [encodeBP_length_eq, hsz]; ring
  exact ⟨hvalid, hsz, hvert, hbp⟩

/-- Prefix balance (`openCount - closeCount`) of the first `i + 1` bits of `bp`, returning `Nat`
as a balanced integer height offset (`0` on out-of-range). -/
def excessAt (bp : List Bool) (i : Nat) : Nat :=
  let pref := bp.take (i + 1)
  pref.count true - pref.count false

/-- Open-parenthesis rank `rankOpen bp k`: number of `'('` (`true`) bits strictly before `k`. -/
def rankOpen (bp : List Bool) (k : Nat) : Nat :=
  (bp.take k).count true

/-- `selectOpen bp r`: 0-indexed position of the `r`-th `'('` (`true`) bit in `bp`. -/
def selectOpen : List Bool → Nat → Nat
  | [], _ => 0
  | true :: _, 0 => 0
  | true :: rest, r + 1 => selectOpen rest r + 1
  | false :: rest, r => selectOpen rest r + 1

private theorem count_cons_same (b : Bool) (xs : List Bool) :
    (b :: xs).count b = xs.count b + 1 := by
  rw [List.count_cons]; simp

private theorem count_cons_diff {a b : Bool} (hab : a ≠ b) (xs : List Bool) :
    (a :: xs).count b = xs.count b := by
  rw [List.count_cons]; simp [beq_iff_eq, hab]

private theorem getElem_congr_eq {α : Type*} {xs ys : List α} {i j : Nat}
    (hxy : xs = ys) (hij : i = j) (hi : i < xs.length) (hj : j < ys.length) :
    xs[i]'hi = ys[j]'hj := by
  subst hxy hij; rfl

private theorem selectOpen_append_left (xs ys : List Bool) {k : Nat} (hk : k < xs.count true) :
    selectOpen (xs ++ ys) k = selectOpen xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons b tl ih =>
      cases b
      · simp only [List.cons_append, selectOpen]
        rw [count_cons_diff (by decide : false ≠ true)] at hk
        congr 1; exact ih hk
      · cases k with
        | zero => simp [selectOpen]
        | succ k' =>
            simp only [List.cons_append, selectOpen]
            rw [count_cons_same true] at hk
            congr 1; exact ih (by omega)

private theorem count_true_add_count_false (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons b tl ih =>
      cases b
      · rw [count_cons_diff (by decide : false ≠ true), count_cons_same false, List.length_cons]
        omega
      · rw [count_cons_same true, count_cons_diff (by decide : true ≠ false), List.length_cons]
        omega

private theorem encodeBP_counts {V : Type*} (t : LTree V) :
    (encodeBP t).count true = size t ∧ (encodeBP t).count false = size t := by
  induction t using Tree.children_ind with
  | node _ cs ih =>
      have hflat : (cs.flatMap encodeBP).count true = (cs.map size).sum ∧
          (cs.flatMap encodeBP).count false = (cs.map size).sum := by
        induction cs with
        | nil => simp
        | cons c rest ih_cs =>
            have hc := ih c List.mem_cons_self
            have hrest := ih_cs (fun x hx => ih x (List.mem_cons_of_mem _ hx))
            simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons]
            rw [hc.1, hc.2, hrest.1, hrest.2]
            exact ⟨rfl, rfl⟩
      simp only [encodeBP, size, List.count_append, List.singleton_append, count_cons_same true,
        count_cons_diff (by decide : true ≠ false), List.count_cons, List.count_nil, beq_iff_eq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hflat.1, hflat.2]
      exact ⟨by omega, by omega⟩

private theorem encodeBP_excess_invariant {V : Type*} (t : LTree V) (pre post : List Bool)
    (d₀ : Nat) (hpre : pre.count true = pre.count false + d₀) :
    (∀ k : Nat, k + 1 < (encodeBP t).length →
      d₀ + 1 + ((pre ++ encodeBP t ++ post).take (pre.length + k + 1)).count false ≤
        ((pre ++ encodeBP t ++ post).take (pre.length + k + 1)).count true) ∧
    (∀ k : Nat, k < (encodeBP t).length →
      ((pre ++ encodeBP t ++ post).take (pre.length + k + 1)).count true =
        ((pre ++ encodeBP t ++ post).take (pre.length + k + 1)).count false +
          excessAt (pre ++ encodeBP t ++ post) (pre.length + k)) := by
  have hbal : ∀ (u : LTree V) (j : Nat), j + 1 < (encodeBP u).length →
      ((encodeBP u).take (j + 1)).count false + 1 ≤ ((encodeBP u).take (j + 1)).count true := by
    intro u; induction u using Tree.children_ind with
    | node _ cs ih =>
        have hcs : ∀ (fs : List (LTree V)), (∀ c ∈ fs, ∀ j : Nat, j + 1 < (encodeBP c).length →
            ((encodeBP c).take (j + 1)).count false + 1 ≤ ((encodeBP c).take (j + 1)).count true) →
            ∀ j : Nat, j < (fs.flatMap encodeBP).length →
              ((fs.flatMap encodeBP).take (j + 1)).count false ≤
                ((fs.flatMap encodeBP).take (j + 1)).count true := by
          intro fs hfs j hj
          induction fs generalizing j with
          | nil => simp at hj
          | cons c rest ih_fs =>
              simp only [List.flatMap_cons] at hj ⊢
              rw [List.take_append]
              by_cases hjc : j + 1 < (encodeBP c).length
              · have h1 := hfs c List.mem_cons_self j hjc
                have hzero : (List.flatMap encodeBP rest).take (j + 1 - (encodeBP c).length) = [] := by
                  simp [show j + 1 - (encodeBP c).length = 0 by omega]
                rw [hzero, List.append_nil]; omega
              · by_cases hje : j + 1 = (encodeBP c).length
                · have htake : (encodeBP c).take (j + 1) = encodeBP c :=
                    List.take_of_length_le (by omega)
                  have hzero : (List.flatMap encodeBP rest).take (j + 1 - (encodeBP c).length) = [] := by
                    simp [show j + 1 - (encodeBP c).length = 0 by omega]
                  rw [htake, hzero, List.append_nil]
                  have hcnt := encodeBP_counts c
                  omega
                · have htake : (encodeBP c).take (j + 1) = encodeBP c :=
                    List.take_of_length_le (by omega)
                  have hlt_r : j - (encodeBP c).length < (rest.flatMap encodeBP).length := by
                    rw [List.length_append] at hj; omega
                  have h2 := ih_fs (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
                    (j - (encodeBP c).length) hlt_r
                  have hsub : j + 1 - (encodeBP c).length = j - (encodeBP c).length + 1 := by omega
                  rw [htake, hsub]
                  have hcnt := encodeBP_counts c
                  simp only [List.count_append]; omega
        intro j hj
        unfold encodeBP at hj ⊢
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        cases j with
        | zero =>
            have htake0 : ([true] ++ cs.flatMap encodeBP ++ [false]).take 1 = [true] := rfl
            rw [Nat.zero_add, htake0, count_cons_same true,
              count_cons_diff (by decide : true ≠ false), List.count_nil]
            omega
        | succ j' =>
            have hlt_cs : j' < (cs.flatMap encodeBP).length := by omega
            have hle_cs := hcs cs ih j' hlt_cs
            have htake : ([true] ++ cs.flatMap encodeBP ++ [false]).take (j' + 1 + 1) =
                true :: (cs.flatMap encodeBP).take (j' + 1) := by
              rw [List.append_assoc, List.singleton_append, List.take_succ_cons,
                List.take_append_of_le_length (by omega)]
            rw [htake, count_cons_same true, count_cons_diff (by decide : true ≠ false)]
            omega
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have htk : (pre ++ encodeBP t ++ post).take (pre.length + k + 1) =
        pre ++ (encodeBP t).take (k + 1) := by
      rw [List.append_assoc, List.take_append,
        List.take_of_length_le (by omega),
        show pre.length + k + 1 - pre.length = k + 1 by omega,
        List.take_append_of_le_length (by omega)]
    rw [htk, List.count_append, List.count_append]
    have h1 := hbal t k hk
    omega
  · have htk : (pre ++ encodeBP t ++ post).take (pre.length + k + 1) =
        pre ++ (encodeBP t).take (k + 1) := by
      rw [List.append_assoc, List.take_append,
        List.take_of_length_le (by omega),
        show pre.length + k + 1 - pre.length = k + 1 by omega,
        List.take_append_of_le_length (by omega)]
    unfold excessAt; dsimp only
    rw [htk, List.count_append, List.count_append]
    by_cases hk_last : k + 1 < (encodeBP t).length
    · have h1 := hbal t k hk_last; omega
    · have hk_eq : k + 1 = (encodeBP t).length := by omega
      rw [hk_eq, List.take_length]
      have hcnt := encodeBP_counts t
      omega

private theorem excessAt_encodeBP_root_eq {V : Type*} (t : LTree V) (pre post : List Bool)
    (d₀ : Nat) (hpre : pre.count true = pre.count false + d₀) :
    excessAt (pre ++ encodeBP t ++ post) pre.length = d₀ + 1 := by
  unfold excessAt; dsimp only
  have htk : (pre ++ encodeBP t ++ post).take (pre.length + 1) = pre ++ [true] := by
    have hlen : 1 ≤ (encodeBP t).length := by
      have := encodeBP_length_eq t; have := size_pos t; omega
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      show pre.length + 1 - pre.length = 1 by omega,
      List.take_append_of_le_length hlen]
    cases t with
    | node _ cs =>
        simp only [encodeBP]; rfl
  rw [htk]
  simp only [List.count_append, count_cons_same true,
    count_cons_diff (by decide : true ≠ false), List.count_nil]
  omega

private theorem excessAt_encodeBP_end_eq {V : Type*} (t : LTree V) (pre post : List Bool)
    (d₀ : Nat) (hpre : pre.count true = pre.count false + d₀) :
    excessAt (pre ++ encodeBP t ++ post) (pre.length + (encodeBP t).length - 1) = d₀ ∧
    (pre ++ encodeBP t ++ post)[pre.length + (encodeBP t).length - 1]'(by
      have := encodeBP_length_eq t; have := size_pos t
      simp only [List.length_append]; omega) = false := by
  have hlen : 1 ≤ (encodeBP t).length := by
    have := encodeBP_length_eq t; have := size_pos t; omega
  have hadd : pre.length + (encodeBP t).length - 1 + 1 = (pre ++ encodeBP t).length := by
    rw [List.length_append]; omega
  have htk : (pre ++ encodeBP t ++ post).take (pre.length + (encodeBP t).length - 1 + 1) =
      pre ++ encodeBP t := by
    rw [hadd, List.take_left]
  have hcnt := encodeBP_counts t
  refine ⟨?_, ?_⟩
  · unfold excessAt; rw [htk]; dsimp only
    rw [List.count_append, List.count_append]; omega
  · have hidx : (pre ++ encodeBP t ++ post)[pre.length + (encodeBP t).length - 1]'(by
        simp only [List.length_append]; omega) =
        (encodeBP t)[(encodeBP t).length - 1]'(by omega) := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    rw [hidx]
    cases t with
    | node rt cs =>
        have hlen_eq : (encodeBP (node rt cs)).length - 1 = ([true] ++ cs.flatMap encodeBP).length := by
          simp only [encodeBP, List.length_append, List.length_cons, List.length_nil]; omega
        have hlast : ([true] ++ cs.flatMap encodeBP ++ [false])[([true] ++ cs.flatMap encodeBP).length]'(by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega) = false := by
          rw [List.getElem_append_right le_rfl]; simp
        have hpeq : encodeBP (node rt cs) = [true] ++ cs.flatMap encodeBP ++ [false] := by
          rw [encodeBP]
        exact (getElem_congr_eq hpeq hlen_eq
          (by simp only [encodeBP, List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).trans hlast

private theorem forest_excess_ge {V : Type*} (cs : List (LTree V)) (pre post : List Bool)
    (d₀ : Nat) (hpre : pre.count true = pre.count false + d₀) :
    ∀ k : Nat, k < (cs.flatMap encodeBP).length →
      d₀ ≤ excessAt (pre ++ cs.flatMap encodeBP ++ post) (pre.length + k) ∧
      ((pre ++ cs.flatMap encodeBP ++ post).take (pre.length + k + 1)).count true =
        ((pre ++ cs.flatMap encodeBP ++ post).take (pre.length + k + 1)).count false +
          excessAt (pre ++ cs.flatMap encodeBP ++ post) (pre.length + k) := by
  induction cs generalizing pre with
  | nil => intro k hk; simp at hk
  | cons c rest ih =>
      intro k hk
      simp only [List.flatMap_cons] at hk ⊢
      by_cases hkc : k < (encodeBP c).length
      · have hinv := encodeBP_excess_invariant c pre (rest.flatMap encodeBP ++ post) d₀ hpre
        have hrew : pre ++ (encodeBP c ++ rest.flatMap encodeBP) ++ post =
            pre ++ encodeBP c ++ (rest.flatMap encodeBP ++ post) := by
          simp only [List.append_assoc]
        rw [hrew]
        have h2 := hinv.2 k hkc
        refine ⟨?_, h2⟩
        by_cases hkl : k + 1 < (encodeBP c).length
        · have h1 := hinv.1 k hkl; omega
        · have hke : k = (encodeBP c).length - 1 := by omega
          have hend := (excessAt_encodeBP_end_eq c pre (rest.flatMap encodeBP ++ post) d₀ hpre).1
          have hidx_eq : pre.length + k = pre.length + (encodeBP c).length - 1 := by
            have := encodeBP_length_eq c; have := size_pos c; omega
          rw [hidx_eq]; exact le_of_eq hend.symm
      · have hk_r : k - (encodeBP c).length < (rest.flatMap encodeBP).length := by
          rw [List.length_append] at hk; omega
        have hpre' : (pre ++ encodeBP c).count true = (pre ++ encodeBP c).count false + d₀ := by
          have hcnt := encodeBP_counts c
          simp only [List.count_append]; omega
        have ihr := ih (pre ++ encodeBP c) hpre' (k - (encodeBP c).length) hk_r
        have hrew : pre ++ (encodeBP c ++ rest.flatMap encodeBP) ++ post =
            (pre ++ encodeBP c) ++ rest.flatMap encodeBP ++ post := by
          simp only [List.append_assoc]
        have hlen_eq : pre.length + k = (pre ++ encodeBP c).length + (k - (encodeBP c).length) := by
          rw [List.length_append]; omega
        rw [hrew, hlen_eq]
        exact ihr

private theorem forest_end_excess_eq {V : Type*} (cs : List (LTree V)) (hne : cs ≠ [])
    (pre post : List Bool) (d₀ : Nat) (hpre : pre.count true = pre.count false + d₀) :
    let fs := cs.flatMap encodeBP
    0 < fs.length ∧
    excessAt (pre ++ fs ++ post) (pre.length + fs.length - 1) = d₀ ∧
    (pre ++ fs ++ post)[pre.length + fs.length - 1]'(by
      have hpos : 0 < fs.length := by
        cases cs with
        | nil => exact absurd rfl hne
        | cons c rest =>
            simp only [fs, List.flatMap_cons, List.length_append]
            have := encodeBP_length_eq c; have := size_pos c; omega
      simp only [List.length_append]; omega) = false := by
  induction cs generalizing pre with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
      simp only [List.flatMap_cons]
      cases rest with
      | nil =>
          simp only [List.flatMap_nil, List.append_nil]
          have hlen := encodeBP_length_eq c; have hsz := size_pos c
          have hend := excessAt_encodeBP_end_eq c pre post d₀ hpre
          exact ⟨by omega, hend.1, hend.2⟩
      | cons c₂ rest₂ =>
          have hpre' : (pre ++ encodeBP c).count true = (pre ++ encodeBP c).count false + d₀ := by
            have hcnt := encodeBP_counts c
            simp only [List.count_append]; omega
          have ihr := ih (by intro h; cases h) (pre ++ encodeBP c) hpre'
          have hrew : pre ++ (encodeBP c ++ (c₂ :: rest₂).flatMap encodeBP) ++ post =
              (pre ++ encodeBP c) ++ (c₂ :: rest₂).flatMap encodeBP ++ post := by
            simp only [List.append_assoc]
          have hlen_eq : pre.length + (encodeBP c ++ (c₂ :: rest₂).flatMap encodeBP).length - 1 =
              (pre ++ encodeBP c).length + ((c₂ :: rest₂).flatMap encodeBP).length - 1 := by
            simp only [List.length_append]; have := ihr.1; omega
          refine ⟨by rw [List.length_append]; have := ihr.1; omega, ?_, ?_⟩
          · rw [hrew, hlen_eq]; exact ihr.2.1
          · exact (getElem_congr_eq hrew hlen_eq _ _).trans ihr.2.2

/-- Exact `selectOpen` properties: if `r < bp.count true`, `selectOpen bp r < bp.length`,
`bp[selectOpen bp r] = true`, `rankOpen bp (selectOpen bp r) = r`, and `selectOpen` is strictly
monotone. -/
theorem selectOpen_spec (bp : List Bool) {r : Nat} (hr : r < bp.count true) :
    selectOpen bp r < bp.length ∧
    bp[selectOpen bp r]'(by
      have := hr; clear hr
      induction bp generalizing r with
      | nil => simp at this
      | cons b tl ih =>
          cases b
          · simp only [selectOpen, List.length_cons]
            exact Nat.succ_lt_succ (ih (by rw [count_cons_diff (by decide : false ≠ true)] at this; exact this))
          · cases r with
            | zero => simp [selectOpen]
            | succ r' =>
                simp only [selectOpen, List.length_cons]
                rw [count_cons_same true] at this
                exact Nat.succ_lt_succ (ih (by omega))) = true ∧
    rankOpen bp (selectOpen bp r) = r := by
  induction bp generalizing r with
  | nil => simp at hr
  | cons b tl ih =>
      cases b
      · rw [count_cons_diff (by decide : false ≠ true)] at hr
        obtain ⟨h1, h2, h3⟩ := ih hr
        refine ⟨by simp only [selectOpen, List.length_cons]; omega, by simpa [selectOpen] using h2, ?_⟩
        unfold rankOpen selectOpen
        rw [List.take_succ_cons, count_cons_diff (by decide : false ≠ true)]
        exact h3
      · cases r with
        | zero =>
            simp [selectOpen, rankOpen]
        | succ r' =>
            rw [count_cons_same true] at hr
            obtain ⟨h1, h2, h3⟩ := ih (r := r') (by omega)
            refine ⟨by simp only [selectOpen, List.length_cons]; omega, by simpa [selectOpen] using h2, ?_⟩
            unfold rankOpen selectOpen
            rw [List.take_succ_cons, count_cons_same true]
            unfold rankOpen at h3; omega

private theorem selectOpen_append_add (pre suf : List Bool) (k : Nat) :
    selectOpen (pre ++ suf) (pre.count true + k) = pre.length + selectOpen suf k := by
  induction pre with
  | nil => simp
  | cons b tl ih =>
      cases b
      · rw [List.cons_append, count_cons_diff (by decide : false ≠ true), selectOpen,
          List.length_cons, ih]
        omega
      · rw [List.cons_append, count_cons_same true, List.length_cons,
          show tl.count true + 1 + k = (tl.count true + k) + 1 by omega]
        simp only [selectOpen]
        rw [ih]; omega

private theorem selectOpen_strictMono (bp : List Bool) {r₁ r₂ : Nat}
    (h12 : r₁ < r₂) (hr₂ : r₂ < bp.count true) :
    selectOpen bp r₁ < selectOpen bp r₂ := by
  induction bp generalizing r₁ r₂ with
  | nil => simp at hr₂
  | cons b tl ih =>
      cases b
      · simp only [selectOpen]
        exact Nat.succ_lt_succ (ih h12 (by simpa using hr₂))
      · cases r₁ with
        | zero =>
            cases r₂ with
            | zero => omega
            | succ r₂' => simp [selectOpen]
        | succ r₁' =>
            cases r₂ with
            | zero => omega
            | succ r₂' =>
                simp only [selectOpen]
                exact Nat.succ_lt_succ (ih (by omega) (by simp at hr₂; omega))

/-- Canonical rightmost range minimum index on `[l, r]`, returning the largest index `m ∈ [l, r]`
minimizing `D m`. -/
def rightmostRangeMinIdx (D : Nat → Nat) (l r : Nat) : Nat :=
  if r ≤ l then l
  else
    let m := rightmostRangeMinIdx D (l + 1) r
    if D l < D m then l else m
termination_by r - l

/-- Exact specification of `rightmostRangeMinIdx D l r` for `l ≤ r`. -/
theorem rightmostRangeMinIdx_spec (D : Nat → Nat) {l r : Nat} (hlr : l ≤ r) :
    let m := rightmostRangeMinIdx D l r
    l ≤ m ∧ m ≤ r ∧ ∀ j : Nat, l ≤ j → j ≤ r → D m ≤ D j ∧ (D j = D m → j ≤ m) := by
  induction d : r - l using Nat.strongRecOn generalizing l r with
  | ind n ih =>
      by_cases hrl : r ≤ l
      · have heq : r = l := by omega
        rw [heq, show rightmostRangeMinIdx D l l = l by unfold rightmostRangeMinIdx; simp]
        exact ⟨le_rfl, le_rfl, fun j hj1 hj2 => ⟨by rw [show j = l by omega], by omega⟩⟩
      · have hrm : l + 1 ≤ r := by omega
        have ih' := ih (r - (l + 1)) (by omega) hrm rfl
        set m := rightmostRangeMinIdx D (l + 1) r
        have hdef : rightmostRangeMinIdx D l r = if D l < D m then l else m := by
          conv_lhs => unfold rightmostRangeMinIdx
          simp only [eq_false hrl, ↓reduceIte]
          rfl
        rw [hdef]
        by_cases hlt : D l < D m
        · simp only [eq_true hlt, ↓reduceIte]
          refine ⟨le_rfl, by omega, fun j hj1 hj2 => ?_⟩
          by_cases hjl : j = l
          · rw [hjl]; exact ⟨le_rfl, fun _ => le_rfl⟩
          · have hm_j := ih'.2.2 j (by omega) hj2
            exact ⟨by omega, fun h => by omega⟩
        · simp only [eq_false hlt, ↓reduceIte]
          refine ⟨by have := ih'.1; omega, ih'.2.1, fun j hj1 hj2 => ?_⟩
          by_cases hjl : j = l
          · rw [hjl]; exact ⟨by omega, fun _ => by have := ih'.1; omega⟩
          · exact ih'.2.2 j (by omega) hj2

/-- Uniqueness corollary for `rightmostRangeMinIdx`. -/
theorem rightmostRangeMinIdx_eq_of_spec {D : Nat → Nat} {l r m : Nat} (hlr : l ≤ r)
    (hm1 : l ≤ m) (hm2 : m ≤ r)
    (hmin : ∀ j : Nat, l ≤ j → j ≤ r → D m ≤ D j ∧ (D j = D m → j ≤ m)) :
    rightmostRangeMinIdx D l r = m := by
  have hspec := rightmostRangeMinIdx_spec D hlr
  have h1 := hmin _ hspec.1 hspec.2.1
  have h2 := hspec.2.2 m hm1 hm2
  have heq : D (rightmostRangeMinIdx D l r) = D m := le_antisymm h2.1 h1.1
  exact le_antisymm (h1.2 heq) (h2.2 heq.symm)

/-- Exact equivalence between **reversed** `Bender–Farach-Colton '00` `bfcQuery` and
`rightmostRangeMinIdx` on any `±1` length-`N` array `D`: computes the exact rightmost minimum index
in `O(1)` time without duplicating any BFC tables. -/
theorem reversed_bfcQuery_eq_rightmostRangeMinIdx {D : Nat → Nat} {N : Nat}
    (hpm : IsPlusMinusOne D N) {a b : Nat} (hab : a ≤ b) (hbN : b < N) :
    let D_rev : Nat → Nat := fun k => D (N - 1 - k)
    IsPlusMinusOne D_rev N ∧
    (N - 1) - bfcQuery D_rev N (N - 1 - b) (N - 1 - a) = rightmostRangeMinIdx D a b := by
  intro D_rev
  have hpm_rev : IsPlusMinusOne D_rev N := by
    intro k hk
    dsimp only [D_rev]
    have hi : N - 1 - (k + 1) + 1 = N - 1 - k := by omega
    have hstep := hpm (N - 1 - (k + 1)) (by omega)
    rw [hi] at hstep
    exact Or.symm hstep
  have hbfc := bfcQuery_rmq_correct hpm_rev (by omega : N - 1 - b ≤ N - 1 - a) (by omega)
  set idx_r := bfcQuery D_rev N (N - 1 - b) (N - 1 - a)
  have hrmq := hbfc.1
  have hm_lo : a ≤ (N - 1) - idx_r := by have := hrmq.2.1; omega
  have hm_hi : (N - 1) - idx_r ≤ b := by have := hrmq.1; omega
  refine ⟨hpm_rev, (rightmostRangeMinIdx_eq_of_spec hab hm_lo hm_hi fun j hj1 hj2 => ?_).symm⟩
  have hk1 : N - 1 - b ≤ N - 1 - j := by omega
  have hk2 : N - 1 - j ≤ N - 1 - a := by omega
  have hcmp := hrmq.2.2 (N - 1 - j) hk1 hk2
  have heq_rev_idx : D_rev idx_r = D ((N - 1) - idx_r) := rfl
  have heq_rev_j : D_rev (N - 1 - j) = D j := by
    dsimp only [D_rev]; congr 1; omega
  rcases hcmp with heq | hlt
  · have hidx : idx_r = N - 1 - j := heq
    rw [show j = (N - 1) - idx_r by omega]
    exact ⟨le_rfl, fun _ => le_rfl⟩
  · rcases hlt with hlt1 | ⟨heq1, hlt2⟩
    · rw [heq_rev_idx, heq_rev_j] at hlt1
      exact ⟨by omega, fun h => by omega⟩
    · rw [heq_rev_idx, heq_rev_j] at heq1
      exact ⟨by rw [heq1], fun _ => by omega⟩

/-- Array-free **Fischer–Heun '06/'11** `O(1)` query on `bp : List Bool` alone (retaining zero
entries of `A`): finds the rightmost minimum excess position `j*` between `open(l + 1)` and
`open(r + 1)` via reversed `bfcQuery` on `excessAt bp`, and returns `rankOpen bp j* - 1` when
strictly deeper than `excessAt bp (open(l + 1))` (and `l` when `l` itself achieves the minimum). -/
def fhQuery (bp : List Bool) (l r : Nat) : Nat :=
  let N := bp.length
  let posL := selectOpen bp (l + 1)
  let posR := selectOpen bp (r + 1)
  let D_rev := fun k => excessAt bp (N - 1 - k)
  let jStar := (N - 1) - bfcQuery D_rev N (N - 1 - posR) (N - 1 - posL)
  if excessAt bp jStar < excessAt bp posL then rankOpen bp jStar - 1 else l

/-- Array-free succinct data structure returned by `fhBuild A n`: retains ONLY the `(2n + 2)`-bit
balanced-parenthesis representation `bp` of `lrmTree A n` and zero copies/entries of `A`. -/
structure FischerHeunDS (n : Nat) where
  -- Balanced-parenthesis bitvector of `lrmTree A n` of exact length `2 * n + 2`.
  bp : List Bool
  -- Exact length invariant `bp.length = 2 * n + 2`.
  bp_len : bp.length = 2 * n + 2

/-- Construct `FischerHeunDS n` for `A` over `[0 .. n - 1]` without retaining `A`. -/
def fhBuild (A : Nat → Nat) (n : Nat) : FischerHeunDS n where
  bp := encodeBP (lrmTree A n)
  bp_len := (lrmTree_bp_size_and_preorder A n).2.2.2

private theorem excessAt_bp_plus_minus_one {V : Type*} (t : LTree V) :
    IsPlusMinusOne (excessAt (encodeBP t)) (encodeBP t).length := by
  intro i hi
  have hinv := encodeBP_excess_invariant t [] [] 0 (by simp)
  have h1 := hinv.2 i (Nat.lt_of_succ_lt hi)
  have h2 := hinv.2 (i + 1) hi
  simp only [List.length_nil, Nat.zero_add, List.nil_append, List.append_nil] at h1 h2
  have htk : (encodeBP t).take (i + 1 + 1) =
      (encodeBP t).take (i + 1) ++ [(encodeBP t)[i + 1]'hi] :=
    List.take_succ_eq_append_getElem hi
  rw [htk, List.count_append, List.count_append] at h2
  cases hb : (encodeBP t)[i + 1]'hi
  · simp only [hb, count_cons_diff (by decide : false ≠ true), count_cons_same false,
      List.count_nil] at h2
    right; omega
  · simp only [hb, count_cons_same true, count_cons_diff (by decide : true ≠ false),
      List.count_nil] at h2
    left; omega

private theorem toLRMChildren_ne_nil_of_size_pos {ct : CTree} (h : 0 < ct.size) :
    toLRMChildren ct ≠ [] := by
  cases ct with
  | leaf => simp [CTree.size] at h
  | node m l r =>
      simp only [toLRMChildren]
      intro heq
      have := congrArg List.length heq
      simp at this

private theorem toLRMChildren_fs_counts (ct : CTree) :
    let fs := (toLRMChildren ct).flatMap encodeBP
    fs.length = 2 * ct.size ∧ fs.count true = ct.size ∧ fs.count false = ct.size := by
  have hl : ((toLRMChildren ct).flatMap encodeBP).length = 2 * ct.size := by
    induction ct with
    | leaf => rfl
    | node _ l r ihl ihr =>
        simp only [toLRMChildren, List.flatMap_append, List.flatMap_singleton,
          List.length_append, encodeBP, List.length_cons, List.length_nil, CTree.size, ihl, ihr]
        ring
  have ht_gen : ∀ ct' : CTree, ((toLRMChildren ct').flatMap encodeBP).count true = ct'.size := by
    intro ct'; induction ct' with
    | leaf => rfl
    | node idx l r ihl ihr =>
        rw [toLRMChildren, List.flatMap_append, List.flatMap_singleton, encodeBP,
          List.count_append, List.count_append, List.count_append, ihl, ihr]
        have hT : ([true] : List Bool).count true = 1 := rfl
        have hF : ([false] : List Bool).count true = 0 := rfl
        rw [hT, hF]
        simp only [CTree.size]
        omega
  have ht := ht_gen ct
  have hf : ((toLRMChildren ct).flatMap encodeBP).count false = ct.size := by
    have := count_true_add_count_false ((toLRMChildren ct).flatMap encodeBP); omega
  exact ⟨hl, ht, hf⟩

private theorem forest_true_bit_excess_ge {V : Type*} (cs : List (LTree V)) (pre post : List Bool)
    (d₀ : Nat) (hpre : pre.count true = pre.count false + d₀)
    {u : Nat} (hu_lo : pre.length ≤ u) (hu_hi : u < pre.length + (cs.flatMap encodeBP).length)
    (hbit : (pre ++ cs.flatMap encodeBP ++ post)[u]'(by
      simp only [List.length_append]; omega) = true) :
    d₀ + 1 ≤ excessAt (pre ++ cs.flatMap encodeBP ++ post) u := by
  have htk : (pre ++ cs.flatMap encodeBP ++ post).take (u + 1) =
      (pre ++ cs.flatMap encodeBP ++ post).take u ++ [true] := by
    rw [List.take_succ_eq_append_getElem (by simp only [List.length_append]; omega), hbit]
  by_cases hu0 : u = pre.length
  · have htu : (pre ++ cs.flatMap encodeBP ++ post).take u = pre := by
      rw [hu0, List.append_assoc, List.take_left]
    unfold excessAt; dsimp only
    rw [htk, htu, List.count_append, List.count_append,
      show ([true] : List Bool).count true = 1 from rfl,
      show ([true] : List Bool).count false = 0 from rfl]
    omega
  · have hk : u - 1 - pre.length < (cs.flatMap encodeBP).length := by omega
    have hfg := forest_excess_ge cs pre post d₀ hpre (u - 1 - pre.length) hk
    have hidx : pre.length + (u - 1 - pre.length) = u - 1 := by omega
    have hu1 : (u - 1) + 1 = u := by omega
    rw [hidx, hu1] at hfg
    unfold excessAt; dsimp only
    rw [htk, List.count_append, List.count_append,
      show ([true] : List Bool).count true = 1 from rfl,
      show ([true] : List Bool).count false = 0 from rfl]
    omega

private theorem fhQuery_forest_induction (A : Nat → Nat) :
    ∀ (ct : CTree) (s : Nat) (pre post : List Bool) (d₀ : Nat),
      IsCanonicalCartesian A (List.range' s ct.size) ct →
      pre.count true = pre.count false + d₀ →
      ∀ l r : Nat, s ≤ l → l ≤ r → r < s + ct.size →
        let bs := pre ++ (toLRMChildren ct).flatMap encodeBP ++ post
        let o := pre.count true
        let u := selectOpen bs (o + (l - s))
        let v := selectOpen bs (o + (r - s))
        let jStar := rightmostRangeMinIdx (excessAt bs) u v
        pre.length ≤ u ∧ v < pre.length + ((toLRMChildren ct).flatMap encodeBP).length ∧
        (if excessAt bs jStar < excessAt bs u then rankOpen bs jStar else o + (l - s)) =
          o + (rangeMinIdx A l r - s) := by
  intro ct; induction ct with
  | leaf =>
      intro s pre post d₀ _ _ l r h1 h2 h3
      simp only [CTree.size] at h3; omega
  | node m lc rc ihl ihr =>
      intro s pre post d₀ ⟨hin, hm⟩ hpre l r h1 h2 h3
      cases hm with
      | node _ _ _ hlc_mh hrc_mh hltl hltr =>
          have hlen : (CTree.node m lc rc).size = lc.size + (1 + rc.size) := by
            simp only [CTree.size]; omega
          have hsplit : List.range' s (CTree.node m lc rc).size =
              List.range' s lc.size ++ [s + lc.size] ++ List.range' (s + lc.size + 1) rc.size := by
            rw [hlen, ← List.range'_append, ← List.range'_append, List.range'_one, List.append_assoc]
            simp only [Nat.one_mul]
          have hin_eq : lc.inorder ++ [m] ++ rc.inorder =
              List.range' s lc.size ++ [s + lc.size] ++ List.range' (s + lc.size + 1) rc.size :=
            hin.trans hsplit
          have htake := congrArg (List.take lc.size) hin_eq
          have hin_l : lc.inorder = List.range' s lc.size := by
            rw [List.append_assoc, List.take_left' lc.inorder_length,
              List.append_assoc, List.take_left' (List.length_range' ..)] at htake
            exact htake
          have hdrop := congrArg (List.drop lc.size) hin_eq
          rw [List.append_assoc, List.drop_left' lc.inorder_length,
            List.append_assoc, List.drop_left' (List.length_range' ..),
            List.singleton_append, List.singleton_append, List.cons.injEq] at hdrop
          obtain ⟨hm_eq, hin_r⟩ := hdrop
          set fsL := (toLRMChildren lc).flatMap encodeBP
          set fsR := (toLRMChildren rc).flatMap encodeBP
          set tm : LTree Nat := .node (m + 1) (toLRMChildren rc)
          have hcntL := toLRMChildren_fs_counts lc
          have hcntR := toLRMChildren_fs_counts rc
          have hlen_fs : ((toLRMChildren (CTree.node m lc rc)).flatMap encodeBP).length =
              fsL.length + (encodeBP tm).length := by
            simp only [toLRMChildren, List.flatMap_append, List.flatMap_singleton, List.length_append,
              fsL, tm]
          have hlen_tm : (encodeBP tm).length = 1 + fsR.length + 1 := by
            simp only [encodeBP, tm, fsR, List.length_append, List.length_cons, List.length_nil]
          have hrew_bsL : pre ++ (toLRMChildren (CTree.node m lc rc)).flatMap encodeBP ++ post =
              pre ++ fsL ++ (encodeBP tm ++ post) := by
            simp only [toLRMChildren, List.flatMap_append, List.flatMap_singleton, fsL, tm,
              List.append_assoc]
          have hrew_bsR : pre ++ (toLRMChildren (CTree.node m lc rc)).flatMap encodeBP ++ post =
              (pre ++ fsL ++ [true]) ++ fsR ++ ([false] ++ post) := by
            rw [hrew_bsL]
            simp only [encodeBP, fsR, tm, List.append_assoc, List.singleton_append]
          have hpre_tm : (pre ++ fsL).count true = (pre ++ fsL).count false + d₀ := by
            have hc1 : fsL.count true = lc.size := hcntL.2.1
            have hc2 : fsL.count false = lc.size := hcntL.2.2
            simp only [List.count_append]; omega
          have hpre_R : (pre ++ fsL ++ [true]).count true =
              (pre ++ fsL ++ [true]).count false + (d₀ + 1) := by
            have hc1 : fsL.count true = lc.size := hcntL.2.1
            have hc2 : fsL.count false = lc.size := hcntL.2.2
            simp only [List.count_append, count_cons_same true,
              count_cons_diff (by decide : true ≠ false), List.count_nil]
            omega
          have hm_spec_LR : IsRMQIndex A s (s + lc.size + rc.size) m := by
            refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjm : j = m
            · exact Or.inl hjm.symm
            · right; by_cases hjl : j < m
              · have hmem : j ∈ lc.inorder := by rw [hin_l, mem_range'_iff_bounds]; omega
                exact hltl j hmem
              · have hmem : j ∈ rc.inorder := by rw [hin_r, mem_range'_iff_bounds]; omega
                exact hltr j hmem
          by_cases hrm : r < m
          · -- Case 1: `r < m` (`[l, r]` lies strictly inside `lc`):
            have ihL := ihl s pre (encodeBP tm ++ post) d₀ ⟨hin_l, hlc_mh⟩ hpre l r h1 h2 (by omega)
            rw [← hrew_bsL] at ihL
            refine ⟨ihL.1, by have := ihL.2.1; omega, ihL.2.2⟩
          · by_cases hml : m < l
            · -- Case 2: `m < l` (`[l, r]` lies strictly inside `rc`):
              have ihR := ihr (m + 1) (pre ++ fsL ++ [true]) ([false] ++ post) (d₀ + 1)
                ⟨hm_eq ▸ hin_r, hrc_mh⟩ hpre_R l r hml h2 (by omega)
              rw [← hrew_bsR] at ihR
              have hc1 : fsL.count true = lc.size := hcntL.2.1
              have hfl : fsL.length = 2 * lc.size := hcntL.1
              have hfr : fsR.length = 2 * rc.size := hcntR.1
              have ho_eq : (pre ++ fsL ++ [true]).count true + (l - (m + 1)) =
                  pre.count true + (l - s) := by
                simp only [List.count_append, count_cons_same true, List.count_nil]; omega
              have ho_eqR : (pre ++ fsL ++ [true]).count true + (r - (m + 1)) =
                  pre.count true + (r - s) := by
                simp only [List.count_append, count_cons_same true, List.count_nil]; omega
              have hlen_preR : (pre ++ fsL ++ [true]).length = pre.length + fsL.length + 1 := by
                simp only [List.length_append, List.length_cons, List.length_nil]
              have hr_rmq : m < rangeMinIdx A l r :=
                lt_of_lt_of_le hml (rangeMinIdx_spec A h2).1
              have hfin : (pre ++ fsL ++ [true]).count true + (rangeMinIdx A l r - (m + 1)) =
                  pre.count true + (rangeMinIdx A l r - s) := by
                simp only [List.count_append, count_cons_same true, List.count_nil]; omega
              dsimp only at ihR ⊢
              rw [ho_eq, ho_eqR, hfin] at ihR
              refine ⟨by have := ihR.1; rw [hlen_preR] at this; omega, ?_, ihR.2.2⟩
              have := ihR.2.1
              rw [hlen_fs, hlen_tm]
              rw [hlen_preR] at this
              omega
            · -- Case 3: `l ≤ m ≤ r`, so `rangeMinIdx A l r = m`:
              have hum_le : l ≤ m := by omega
              have hmv_le : m ≤ r := by omega
              have hrmq_m : rangeMinIdx A l r = m :=
                (rangeMinIdx_eq_of_isRMQIndex h2 ⟨hum_le, hmv_le,
                  fun j hj1 hj2 => hm_spec_LR.2.2 j (by omega) (by omega)⟩).symm
              set bs := pre ++ (toLRMChildren (CTree.node m lc rc)).flatMap encodeBP ++ post
              have hc1L : fsL.count true = lc.size := hcntL.2.1
              have hc1R : fsR.count true = rc.size := hcntR.2.1
              have hfl : fsL.length = 2 * lc.size := hcntL.1
              have hfr : fsR.length = 2 * rc.size := hcntR.1
              have hum_cnt : pre.count true + (m - s) = (pre ++ fsL).count true := by
                rw [List.count_append, hc1L]; omega
              have hum_pos : selectOpen bs (pre.count true + (m - s)) = pre.length + fsL.length := by
                rw [hrew_bsL, hum_cnt]
                have hsel := selectOpen_append_add (pre ++ fsL) (encodeBP tm ++ post) 0
                simp only [Nat.add_zero, List.length_append] at hsel
                have h0 : selectOpen (encodeBP tm ++ post) 0 = 0 := by
                  dsimp only [tm]; rw [encodeBP]; simp only [List.append_assoc, List.singleton_append]; rfl
                rw [h0, Nat.add_zero] at hsel
                exact hsel
              have hvr_pos : selectOpen bs (pre.count true + (r - s)) <
                  pre.length + fsL.length + 1 + fsR.length := by
                by_cases hrm_eq : r = m
                · rw [hrm_eq, hum_pos]; omega
                · have hml' : m + 1 ≤ r := by omega
                  have hvr_cnt : pre.count true + (r - s) =
                      (pre ++ fsL ++ [true]).count true + (r - (m + 1)) := by
                    simp only [List.count_append, count_cons_same true, List.count_nil]; omega
                  have hrew_bsR2 : bs = (pre ++ fsL ++ [true]) ++ (fsR ++ ([false] ++ post)) := by
                    rw [hrew_bsR]; simp only [List.append_assoc]
                  rw [hrew_bsR2, hvr_cnt]
                  have hsel := selectOpen_append_add (pre ++ fsL ++ [true])
                    (fsR ++ ([false] ++ post)) (r - (m + 1))
                  have hsel_lt : selectOpen (fsR ++ ([false] ++ post)) (r - (m + 1)) < fsR.length := by
                    have hc : r - (m + 1) < fsR.count true := by rw [hc1R]; omega
                    rw [selectOpen_append_left fsR ([false] ++ post) hc]
                    exact (selectOpen_spec fsR hc).1
                  simp only [List.length_append, List.length_cons, List.length_nil] at hsel
                  rw [hsel]; omega
              have hex_um : excessAt bs (pre.length + fsL.length) = d₀ + 1 := by
                rw [hrew_bsL]
                have := excessAt_encodeBP_root_eq tm (pre ++ fsL) post d₀ hpre_tm
                simpa [List.length_append] using this
              have hinside_tm_ge : ∀ j : Nat, pre.length + fsL.length ≤ j →
                  j ≤ selectOpen bs (pre.count true + (r - s)) →
                  d₀ + 1 ≤ excessAt bs j := by
                intro j hj1 hj2
                by_cases hjeq : j = pre.length + fsL.length
                · rw [hjeq, hex_um]
                · have hrew_r : bs = (pre ++ fsL ++ [true]) ++ fsR ++ ([false] ++ post) := hrew_bsR
                  have hlen_pR : (pre ++ fsL ++ [true]).length = pre.length + fsL.length + 1 := by
                    simp only [List.length_append, List.length_cons, List.length_nil]
                  have hj_fsR : j - (pre ++ fsL ++ [true]).length < fsR.length := by omega
                  have hfR := (forest_excess_ge (toLRMChildren rc) (pre ++ fsL ++ [true])
                    ([false] ++ post) (d₀ + 1) hpre_R (j - (pre ++ fsL ++ [true]).length) hj_fsR).1
                  have hidx : (pre ++ fsL ++ [true]).length + (j - (pre ++ fsL ++ [true]).length) = j := by
                    omega
                  rw [hidx, ← hrew_r] at hfR
                  exact hfR
              by_cases hlm_eq : l = m
              · -- Subcase 3a: `l = m` (so `d₀ + 1 ≤ excessAt bs j*`, hence `else` branch returns `o + (l - s)`):
                have hu_eq : selectOpen bs (pre.count true + (l - s)) = pre.length + fsL.length := by
                  rw [hlm_eq, hum_pos]
                have hcnt_tot : pre.count true + (r - s) < bs.count true := by
                  have htm1 : (encodeBP tm).count true = 1 + rc.size := by
                    rw [(encodeBP_counts tm).1]; simp only [tm, size, flatMap_toLRMChildren_size]
                  simp only [hrew_bsL, List.count_append, hc1L, htm1]
                  omega
                have huv_le : pre.length + fsL.length ≤ selectOpen bs (pre.count true + (r - s)) := by
                  rw [← hum_pos]
                  by_cases hmr_eq : m = r
                  · rw [hmr_eq]
                  · exact le_of_lt (selectOpen_strictMono bs (by omega) hcnt_tot)
                have huv_le' : selectOpen bs (pre.count true + (l - s)) ≤
                    selectOpen bs (pre.count true + (r - s)) := by rw [hu_eq]; exact huv_le
                have hspec_rm := rightmostRangeMinIdx_spec (excessAt bs) huv_le'
                set jStar := rightmostRangeMinIdx (excessAt bs)
                  (selectOpen bs (pre.count true + (l - s)))
                  (selectOpen bs (pre.count true + (r - s)))
                have hge_ex : d₀ + 1 ≤ excessAt bs jStar :=
                  hinside_tm_ge jStar (by rw [hu_eq] at hspec_rm; exact hspec_rm.1) hspec_rm.2.1
                have hnot_lt : ¬ (excessAt bs jStar < excessAt bs (selectOpen bs (pre.count true + (l - s)))) := by
                  rw [hu_eq, hex_um]; omega
                refine ⟨by omega, by omega, ?_⟩
                dsimp only [jStar] at hnot_lt
                rw [hlm_eq] at hnot_lt
                rw [hrmq_m, hlm_eq]
                simp only [hnot_lt, ↓reduceIte]
              · -- Subcase 3b: `l < m ≤ r`, `u` is in `fsL`, `j* = j_end`, `excessAt bs j* = d₀ < excessAt bs u`:
                have hl_lt_m : l < m := by omega
                have hlc_pos : 0 < lc.size := by omega
                have hne_lc : toLRMChildren lc ≠ [] := toLRMChildren_ne_nil_of_size_pos hlc_pos
                have hu_in_L : pre.length ≤ selectOpen bs (pre.count true + (l - s)) ∧
                    selectOpen bs (pre.count true + (l - s)) < pre.length + fsL.length := by
                  have hsel := selectOpen_append_add pre (fsL ++ (encodeBP tm ++ post)) (l - s)
                  have hc : l - s < fsL.count true := by rw [hc1L]; omega
                  have htk_eq : selectOpen (fsL ++ (encodeBP tm ++ post)) (l - s) =
                      selectOpen fsL (l - s) :=
                    selectOpen_append_left fsL (encodeBP tm ++ post) hc
                  have hsl := (selectOpen_spec fsL hc).1
                  rw [hrew_bsL, List.append_assoc, hsel, htk_eq]
                  exact ⟨by omega, by omega⟩
                have hcnt_tot : pre.count true + (r - s) < bs.count true := by
                  have htm1 : (encodeBP tm).count true = 1 + rc.size := by
                    rw [(encodeBP_counts tm).1]; simp only [tm, size, flatMap_toLRMChildren_size]
                  simp only [hrew_bsL, List.count_append, hc1L, htm1]
                  omega
                have hu_bit : bs[selectOpen bs (pre.count true + (l - s))]'(by
                    have hlt_l : pre.count true + (l - s) < bs.count true := by omega
                    exact (selectOpen_spec bs hlt_l).1) = true := by
                  have hlt_l : pre.count true + (l - s) < bs.count true := by omega
                  exact (selectOpen_spec bs hlt_l).2.1
                have hu_ex : d₀ + 1 ≤ excessAt bs (selectOpen bs (pre.count true + (l - s))) := by
                  have hu_len_b : selectOpen bs (pre.count true + (l - s)) < bs.length := by
                    have hbs_len : bs.length = (pre ++ fsL ++ (encodeBP tm ++ post)).length :=
                      congrArg List.length hrew_bsL
                    rw [hbs_len]; simp only [List.length_append]
                    exact Nat.lt_of_lt_of_le hu_in_L.2 (Nat.le_add_right _ _)
                  have hu_len_r : selectOpen bs (pre.count true + (l - s)) <
                      (pre ++ fsL ++ (encodeBP tm ++ post)).length := by
                    simp only [List.length_append]
                    exact Nat.lt_of_lt_of_le hu_in_L.2 (Nat.le_add_right _ _)
                  have hf_u := forest_true_bit_excess_ge (toLRMChildren lc) pre (encodeBP tm ++ post) d₀ hpre
                    hu_in_L.1 hu_in_L.2 ((getElem_congr_eq hrew_bsL.symm rfl hu_len_r hu_len_b).trans hu_bit)
                  rw [← hrew_bsL] at hf_u
                  exact hf_u
                set j_end := pre.length + fsL.length - 1
                have hend_lt : j_end < pre.length + fsL.length := by omega
                have hend_prop := forest_end_excess_eq (toLRMChildren lc) hne_lc pre (encodeBP tm ++ post) d₀ hpre
                have hjend_ex : excessAt bs j_end = d₀ := by
                  rw [hrew_bsL]; exact hend_prop.2.1
                have hjend_false : bs[j_end]'(by
                    rw [hrew_bsL]; simp only [List.length_append]; omega) = false := by
                  have hf2 := hend_prop.2.2
                  exact (getElem_congr_eq hrew_bsL rfl _ _).trans hf2
                have huv_le : selectOpen bs (pre.count true + (l - s)) ≤
                    selectOpen bs (pre.count true + (r - s)) := by
                  by_cases hlr_eq : l = r
                  · rw [hlr_eq]
                  · exact le_of_lt (selectOpen_strictMono bs (by omega) hcnt_tot)
                have hle_jend_v : j_end ≤ selectOpen bs (pre.count true + (r - s)) := by
                  have hum_v : pre.length + fsL.length ≤ selectOpen bs (pre.count true + (r - s)) := by
                    rw [← hum_pos]
                    by_cases hmr_eq : m = r
                    · rw [hmr_eq]
                    · exact le_of_lt (selectOpen_strictMono bs (by omega) hcnt_tot)
                  omega
                have hrmm : rightmostRangeMinIdx (excessAt bs)
                    (selectOpen bs (pre.count true + (l - s)))
                    (selectOpen bs (pre.count true + (r - s))) = j_end := by
                  refine rightmostRangeMinIdx_eq_of_spec huv_le (by omega) hle_jend_v fun j hj1 hj2 => ?_
                  by_cases hj_in_L : j < pre.length + fsL.length
                  · have hpre_j : pre.length ≤ j := le_trans hu_in_L.1 hj1
                    have hj_sub : j - pre.length < ((toLRMChildren lc).flatMap encodeBP).length := by
                      change j - pre.length < fsL.length; omega
                    have hf_ge := (forest_excess_ge (toLRMChildren lc) pre (encodeBP tm ++ post) d₀ hpre
                      (j - pre.length) hj_sub).1
                    rw [← hrew_bsL, show pre.length + (j - pre.length) = j by omega] at hf_ge
                    rw [hjend_ex]; exact ⟨hf_ge, fun _ => by omega⟩
                  · have hgt := hinside_tm_ge j (by omega) hj2
                    rw [hjend_ex]; exact ⟨by omega, fun h => by omega⟩
                have hj_lt_u : excessAt bs (rightmostRangeMinIdx (excessAt bs)
                      (selectOpen bs (pre.count true + (l - s)))
                      (selectOpen bs (pre.count true + (r - s)))) <
                    excessAt bs (selectOpen bs (pre.count true + (l - s))) := by
                  rw [hrmm, hjend_ex]; omega
                refine ⟨hu_in_L.1, by omega, ?_⟩
                simp only [eq_true hj_lt_u, ↓reduceIte]
                rw [hrmm, hrmq_m]
                have hjend_succ : j_end + 1 = (pre ++ fsL).length := by
                  rw [List.length_append]; omega
                have htake_succ : bs.take (j_end + 1) = bs.take j_end ++ [false] := by
                  have hlt_bs : j_end < bs.length := by
                    rw [hrew_bsL]; simp only [List.length_append]; omega
                  simpa [hjend_false] using List.take_succ_eq_append_getElem hlt_bs
                have htake_pref : bs.take (j_end + 1) = pre ++ fsL := by
                  rw [hjend_succ, hrew_bsL]
                  exact List.take_left
                have hcnt_take : (bs.take j_end).count true = (pre ++ fsL).count true := by
                  have := congrArg (List.count true) (htake_pref.symm.trans htake_succ)
                  simpa [List.count_append] using this.symm
                unfold rankOpen; rw [hcnt_take, ← hum_cnt]

/-- **Exact Array-Free `O(1)` Correctness of `Fischer–Heun '06/'11` (`fhQuery_array_free_exact`):**
For any `n ≥ 1`, any array `A : Nat → Nat`, and any interval `0 ≤ l ≤ r < n`, `fhQuery (fhBuild A n).bp l r`
recovers `rangeMinIdx A l r` identically from ONLY the `(2n + 2)`-bit balanced parenthesis encoding
without inspecting or storing `A`. -/
theorem fhQuery_array_free_exact (A : Nat → Nat) {n : Nat} (_hn : 1 ≤ n)
    {l r : Nat} (hlr : l ≤ r) (hrn : r < n) :
    fhQuery (fhBuild A n).bp l r = rangeMinIdx A l r ∧
    (fhBuild A n).bp.length = 2 * n + 2 := by
  set ds := fhBuild A n
  have hbp_len : ds.bp.length = 2 * n + 2 := ds.bp_len
  set ct := buildCartesianStack A n
  have hspec := buildCartesianStack_spec A n
  have hsz : ct.size = n := by rw [← CTree.inorder_length, hspec.1, List.length_range]
  have hspec' : IsCanonicalCartesian A (List.range' 0 ct.size) ct := by
    simpa [hsz, List.range_eq_range'] using hspec
  have hrew : ds.bp = [true] ++ (toLRMChildren ct).flatMap encodeBP ++ [false] := by
    simp only [ds, fhBuild, lrmTree, encodeBP, ct]
  have hfor := fhQuery_forest_induction A ct 0 [true] [false] 1 hspec' (by simp)
    l r (Nat.zero_le l) hlr (by omega)
  dsimp only at hfor
  rw [← hrew] at hfor
  simp only [count_cons_same true, List.count_nil, Nat.zero_add, Nat.sub_zero,
    List.length_cons, List.length_nil] at hfor
  have hpm : IsPlusMinusOne (excessAt ds.bp) ds.bp.length :=
    excessAt_bp_plus_minus_one (lrmTree A n)
  have huv_le : selectOpen ds.bp (1 + l) ≤ selectOpen ds.bp (1 + r) := by
    by_cases heq : l = r
    · rw [heq]
    · have hcnt : 1 + r < ds.bp.count true := by
        have hc := (encodeBP_counts (lrmTree A n)).1
        have hs := (lrmTree_bp_size_and_preorder A n).2.1
        change 1 + r < (encodeBP (lrmTree A n)).count true
        rw [hc, hs]; omega
      exact le_of_lt (selectOpen_strictMono ds.bp (by omega) hcnt)
  have hvb : selectOpen ds.bp (1 + r) < ds.bp.length := by
    have h2 := hfor.2.1
    have hl_enc : ds.bp.length =
        1 + ((toLRMChildren ct).flatMap encodeBP).length + 1 := by
      rw [hrew]; simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hrev := (reversed_bfcQuery_eq_rightmostRangeMinIdx hpm huv_le hvb).2
  have hfq : fhQuery ds.bp l r =
      (if excessAt ds.bp (rightmostRangeMinIdx (excessAt ds.bp)
          (selectOpen ds.bp (1 + l)) (selectOpen ds.bp (1 + r))) <
        excessAt ds.bp (selectOpen ds.bp (1 + l))
      then rankOpen ds.bp (rightmostRangeMinIdx (excessAt ds.bp)
          (selectOpen ds.bp (1 + l)) (selectOpen ds.bp (1 + r))) - 1
      else l) := by
    unfold fhQuery; dsimp only
    rw [show l + 1 = 1 + l by omega, show r + 1 = 1 + r by omega, hrev]
  rw [hfq]
  refine ⟨?_, hbp_len⟩
  have h3 := hfor.2.2
  by_cases hcond : excessAt ds.bp (rightmostRangeMinIdx (excessAt ds.bp)
      (selectOpen ds.bp (1 + l)) (selectOpen ds.bp (1 + r))) <
      excessAt ds.bp (selectOpen ds.bp (1 + l))
  · simp only [eq_true hcond, ↓reduceIte] at h3 ⊢
    rw [h3]; omega
  · simp only [eq_false hcond, ↓reduceIte] at h3 ⊢
    omega

/-- Concrete superblock sparse-table bit count (`Θ(n / log n)`) for `BP` of length `N = 2n + 2`. -/
def superblockSparseBits (N : Nat) : Nat :=
  let k := Nat.log2 N
  let B := Nat.max 1 (k ^ 3)
  let mS := (N + B - 1) / B
  mS * (Nat.log2 mS + 1) * (k + 1)

/-- Concrete within-superblock block-minimum bit count (`Θ((n log log n) / log n)`) for `BP` of length `N`. -/
def withinSuperblockBlockBits (N : Nat) : Nat :=
  let k := Nat.log2 N
  let b := bfcBlockSize N
  let B := Nat.max 1 (k ^ 3)
  ((N + b - 1) / b) * (Nat.log2 B + 1)

/-- Shared Four-Russians lookup table bit budget (`O(√N log² N log log N)`) covering normalized
`±1`-excess RMQ micro-blocks and `microRank` / `microSelect` micro-blocks of size `b = ⌊(1/2) log₂ N⌋`. -/
def fhFourRussiansBits (N : Nat) : Nat :=
  let b := bfcBlockSize N
  (2 ^ b * b) * (Nat.log2 b + 1)

/-- `2`-level `Clark '96` / `Jacobson '89` succinct `rank₁` + `select₁` directory bit budget for
`BP` of length `N = 2n + 2`, achieving `O((N log log N) / √(log N)) = o(n)` bits. -/
def clarkSelectRankAuxBits (N : Nat) : Nat :=
  let k := Nat.log2 N
  let B := Nat.max 1 (k ^ 3)
  let b := bfcBlockSize N
  let L1 := Nat.max 1 (k ^ 2)
  let T1 := Nat.max 1 (k ^ 4)
  let L2 := Nat.max 1 (Nat.sqrt k)
  let T2 := Nat.max 1 k
  -- Rank₁ superblock + block directory + Select₁ 2-level Clark directory:
  ((N + B - 1) / B) * (k + 1) + ((N + b - 1) / b) * (Nat.log2 B + 1) +
  ((N + L1 - 1) / L1) * (k + 1) + (N / T1 + 1) * L1 * (k + 1) +
  ((N + L2 - 1) / L2) * (Nat.log2 T1 + 1) + (N / T2 + 1) * L2 * (Nat.log2 T1 + 1)

/-- Total auxiliary metadata bits `fhAuxBits n` beyond the `2 * n + 2` `BP` bits. -/
def fhAuxBits (n : Nat) : Nat :=
  superblockSparseBits (2 * n + 2) + withinSuperblockBlockBits (2 * n + 2) +
  fhFourRussiansBits (2 * n + 2) + clarkSelectRankAuxBits (2 * n + 2)

/-- Total space usage `fhTotalBits n = (2 * n + 2) + fhAuxBits n` of **Fischer–Heun '06/'11**. -/
def fhTotalBits (n : Nat) : Nat :=
  (2 * n + 2) + fhAuxBits n

private theorem nat_pow2_beats_poly6 (r : Nat) (hr : 30 ≤ r) :
    (r + 1) ^ 6 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hratio1 : 9 * (k + 2) ≤ 10 * (k + 1) := by omega
      have hratio6 : 9 ^ 6 * (k + 2) ^ 6 ≤ 10 ^ 6 * (k + 1) ^ 6 := by
        calc 9 ^ 6 * (k + 2) ^ 6 = (9 * (k + 2)) ^ 6 := by ring
          _ ≤ (10 * (k + 1)) ^ 6 := Nat.pow_le_pow_left hratio1 6
          _ = 10 ^ 6 * (k + 1) ^ 6 := by ring
      have hnum : 10 ^ 6 ≤ 2 * 9 ^ 6 := by decide
      have hmul6 : 9 ^ 6 * (k + 2) ^ 6 ≤ 9 ^ 6 * (2 * (k + 1) ^ 6) := by
        calc 9 ^ 6 * (k + 2) ^ 6 ≤ 10 ^ 6 * (k + 1) ^ 6 := hratio6
          _ ≤ (2 * 9 ^ 6) * (k + 1) ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = 9 ^ 6 * (2 * (k + 1) ^ 6) := by ring
      have hratio : (k + 2) ^ 6 ≤ 2 * (k + 1) ^ 6 :=
        Nat.le_of_mul_le_mul_left hmul6 (by decide)
      calc (k + 1 + 1) ^ 6 = (k + 2) ^ 6 := by ring
        _ ≤ 2 * (k + 1) ^ 6 := hratio
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := (@Nat.pow_succ' 2 k).symm

private theorem nat_pow2_beats_c_poly4 (C r : Nat) (hr : 30 + C ≤ r) :
    C * (r + 1) ^ 4 ≤ 2 ^ r := by
  have h1 : C ≤ (r + 1) ^ 2 := by
    have hCr : C ≤ r + 1 := by omega
    calc C ≤ 1 * (r + 1) := by omega
      _ ≤ (r + 1) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (r + 1) ^ 2 := by ring
  calc C * (r + 1) ^ 4 ≤ (r + 1) ^ 2 * (r + 1) ^ 4 := Nat.mul_le_mul_right _ h1
    _ = (r + 1) ^ 6 := by ring
    _ ≤ 2 ^ r := nat_pow2_beats_poly6 r (by omega)

private theorem ceil_div_mul_bound {N d w : Nat} (hd : 1 ≤ d) :
    ((N + d - 1) / d) * w ≤ (N / d) * w + w := by
  have hle : (N + d - 1) / d ≤ N / d + 1 := by
    have hq := (Nat.le_div_iff_mul_le hd).mp (le_refl ((N + d - 1) / d))
    by_contra hgt
    have hge : N / d + 2 ≤ (N + d - 1) / d := by omega
    have h1 : (N / d + 2) * d ≤ (N + d - 1) := le_trans (Nat.mul_le_mul_right d hge) hq
    have hdm : d * (N / d) + N % d = N := Nat.div_add_mod N d
    have hmod := Nat.mod_lt N hd
    have h2 : (N / d + 2) * d = d * (N / d) + 2 * d := by ring
    omega
  calc ((N + d - 1) / d) * w ≤ (N / d + 1) * w := Nat.mul_le_mul_right w hle
    _ = (N / d) * w + w := by ring

private theorem nat_div_mul_swap_le (N d w : Nat) (_hd : 1 ≤ d) :
    (N / d) * w * d ≤ N * w := by
  have hdm : d * (N / d) ≤ N := Nat.mul_div_le N d
  calc (N / d) * w * d = (d * (N / d)) * w := by ring
    _ ≤ N * w := Nat.mul_le_mul_right w hdm

private theorem nat_le_two_pow_self (t : Nat) : t ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t' ih =>
      have h2p : 2 ^ (t' + 1) = 2 * 2 ^ t' := by rw [Nat.pow_succ']
      have hp1 : 1 ≤ 2 ^ t' := Nat.pow_pos (by decide)
      omega

private theorem log2_lt_of_lt_two_pow {x e : Nat} (hx : 0 < x) (hlt : x < 2 ^ e) :
    Nat.log2 x < e := by
  by_contra hgt
  have h1 := Nat.log2_self_le (Nat.ne_of_gt hx)
  have h2 : 2 ^ e ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private theorem log2_le_of_lt_two_pow {x e : Nat} (hx : 0 < x) (hlt : x < 2 ^ e) :
    Nat.log2 x ≤ e :=
  Nat.le_of_lt (log2_lt_of_lt_two_pow hx hlt)

private theorem fh_mul_ceil_div_bound {N d K w : Nat} (hd : 1 ≤ d)
    (hmain : K * ((N / d) * w) ≤ 2 * N) (htail : K * w ≤ 2 * N) :
    K * (((N + d - 1) / d) * w) ≤ 4 * N := by
  have hc := ceil_div_mul_bound (N := N) (d := d) (w := w) hd
  calc K * (((N + d - 1) / d) * w) ≤ K * ((N / d) * w + w) := Nat.mul_le_mul_left K hc
    _ = K * ((N / d) * w) + K * w := by ring
    _ ≤ 2 * N + 2 * N := Nat.add_le_add hmain htail
    _ = 4 * N := by ring

private theorem fh_div_scale_le {N d K w mult : Nat} (hd : 1 ≤ d)
    (hs : K * w ≤ mult * d) :
    K * ((N / d) * w) ≤ mult * N := by
  have hdm := nat_div_mul_swap_le N d w hd
  have hm : d * (K * ((N / d) * w)) ≤ d * (mult * N) := by
    calc d * (K * ((N / d) * w)) = K * ((N / d) * w * d) := by ring
      _ ≤ K * (N * w) := Nat.mul_le_mul_left K hdm
      _ = N * (K * w) := by ring
      _ ≤ N * (mult * d) := Nat.mul_le_mul_left N hs
      _ = d * (mult * N) := by ring
  exact Nat.le_of_mul_le_mul_left hm hd

private theorem fh_s1_bound {N K k : Nat} (hk32 : 32 ≤ k) (hN_pow : 2 ^ k ≤ N)
    (hNk : N < 2 ^ (k + 1)) (hKk : K ≤ k) (hlogN : (k + 1) ^ 3 * K ≤ 2 ^ k) :
    K * (((N + k ^ 3 - 1) / k ^ 3) *
      (Nat.log2 ((N + k ^ 3 - 1) / k ^ 3) + 1) * (k + 1)) ≤ 12 * N := by
  have hk3_pos : 1 ≤ k ^ 3 := by
    calc 1 ≤ 32 * 32 * 32 := by decide
      _ ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul hk32 hk32) hk32
      _ = k ^ 3 := by ring
  have hk3_ge2 : 2 ≤ k ^ 3 := by
    calc 2 ≤ 32 * 32 * 32 := by decide
      _ ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul hk32 hk32) hk32
      _ = k ^ 3 := by ring
  have hN2 : 2 ≤ N := by
    calc 2 ≤ 2 ^ 32 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk32
      _ ≤ N := hN_pow
  have hm_le : Nat.log2 ((N + k ^ 3 - 1) / k ^ 3) + 1 ≤ k + 1 := by
    have hdiv_le : (N + k ^ 3 - 1) / k ^ 3 ≤ N := by
      have h1 : (N + k ^ 3 - 1) / k ^ 3 ≤ N / k ^ 3 + 1 := by
        simpa only [Nat.mul_one] using ceil_div_mul_bound (N := N) (d := k ^ 3) (w := 1) hk3_pos
      have h2 : N / k ^ 3 ≤ N / 2 := Nat.div_le_div_left hk3_ge2 (by decide)
      omega
    by_cases hz : (N + k ^ 3 - 1) / k ^ 3 = 0
    · rw [hz]; change Nat.log2 0 + 1 ≤ k + 1; have h0 : Nat.log2 0 = 0 := rfl; omega
    · have hle := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz) (lt_of_le_of_lt hdiv_le hNk)
      omega
  have hmul_w : ((N + k ^ 3 - 1) / k ^ 3) *
      (Nat.log2 ((N + k ^ 3 - 1) / k ^ 3) + 1) * (k + 1) ≤
      ((N + k ^ 3 - 1) / k ^ 3) * (k + 1) ^ 2 := by
    calc ((N + k ^ 3 - 1) / k ^ 3) * (Nat.log2 ((N + k ^ 3 - 1) / k ^ 3) + 1) * (k + 1)
        ≤ ((N + k ^ 3 - 1) / k ^ 3) * (k + 1) * (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_le)
      _ = ((N + k ^ 3 - 1) / k ^ 3) * (k + 1) ^ 2 := by ring
  have h_scale : K * ((k + 1) ^ 2) ≤ 4 * k ^ 3 := by
    have hk1_le : k + 1 ≤ 2 * k := by omega
    calc K * (k + 1) ^ 2 ≤ k * (2 * k) ^ 2 := Nat.mul_le_mul hKk (Nat.pow_le_pow_left hk1_le 2)
      _ = 4 * k ^ 3 := by ring
  have h1_bound : K * ((N / k ^ 3) * (k + 1) ^ 2) ≤ 4 * N :=
    fh_div_scale_le hk3_pos h_scale
  have h2_bound : K * (k + 1) ^ 2 ≤ N := by
    calc K * (k + 1) ^ 2 = (k + 1) ^ 2 * K := by ring
      _ ≤ (k + 1) * ((k + 1) ^ 2 * K) := by exact Nat.le_mul_of_pos_left _ (by omega)
      _ = (k + 1) ^ 3 * K := by ring
      _ ≤ 2 ^ k := hlogN
      _ ≤ N := hN_pow
  have hc1 := ceil_div_mul_bound (N := N) (d := k ^ 3) (w := (k + 1) ^ 2) hk3_pos
  calc K * (((N + k ^ 3 - 1) / k ^ 3) * (Nat.log2 ((N + k ^ 3 - 1) / k ^ 3) + 1) * (k + 1))
      ≤ K * (((N + k ^ 3 - 1) / k ^ 3) * (k + 1) ^ 2) := Nat.mul_le_mul_left K hmul_w
    _ ≤ K * ((N / k ^ 3) * (k + 1) ^ 2 + (k + 1) ^ 2) := Nat.mul_le_mul_left K hc1
    _ = K * ((N / k ^ 3) * (k + 1) ^ 2) + K * (k + 1) ^ 2 := by ring
    _ ≤ 4 * N + N := Nat.add_le_add h1_bound h2_bound
    _ ≤ 12 * N := by omega

private theorem fh_s2_bound {N K k r : Nat} (hk32 : 32 ≤ k) (hr30 : 30 ≤ r)
    (hN_pow : 2 ^ k ≤ N) (hk_beat : K * (r + 1) ^ 2 ≤ k) (hlogN : (k + 1) ^ 3 * K ≤ 2 ^ k)
    (hlogB : Nat.log2 (k ^ 3) + 1 ≤ 3 * (r + 1) + 1) :
    K * (((N + k / 2 - 1) / (k / 2)) * (Nat.log2 (k ^ 3) + 1)) ≤ 16 * N := by
  have hkh_pos : 1 ≤ k / 2 := by omega
  have h_scale : K * (Nat.log2 (k ^ 3) + 1) ≤ 4 * (k / 2) := by
    have hlB : Nat.log2 (k ^ 3) + 1 ≤ 4 * (r + 1) := by omega
    have hK_r1 : K * (r + 1) * 31 ≤ k := by
      have hr31 : 31 ≤ r + 1 := by omega
      calc K * (r + 1) * 31 ≤ K * (r + 1) * (r + 1) := Nat.mul_le_mul_left _ hr31
        _ = K * (r + 1) ^ 2 := by ring
        _ ≤ k := hk_beat
    calc K * (Nat.log2 (k ^ 3) + 1) ≤ K * (4 * (r + 1)) := Nat.mul_le_mul_left K hlB
      _ = 4 * (K * (r + 1)) := by ring
      _ ≤ 4 * (k / 2) := by omega
  have h1_bound : K * ((N / (k / 2)) * (Nat.log2 (k ^ 3) + 1)) ≤ 4 * N :=
    fh_div_scale_le hkh_pos h_scale
  have h2_bound : K * (Nat.log2 (k ^ 3) + 1) ≤ 4 * N := by
    have hkN : k ≤ N := le_trans (nat_le_two_pow_self k) hN_pow
    have h1 : 4 * (k / 2) ≤ 2 * k := by omega
    omega
  have hc2 := ceil_div_mul_bound (N := N) (d := k / 2) (w := Nat.log2 (k ^ 3) + 1) hkh_pos
  calc K * (((N + k / 2 - 1) / (k / 2)) * (Nat.log2 (k ^ 3) + 1))
      ≤ K * ((N / (k / 2)) * (Nat.log2 (k ^ 3) + 1) + (Nat.log2 (k ^ 3) + 1)) :=
        Nat.mul_le_mul_left K hc2
    _ = K * ((N / (k / 2)) * (Nat.log2 (k ^ 3) + 1)) + K * (Nat.log2 (k ^ 3) + 1) := by ring
    _ ≤ 4 * N + 4 * N := Nat.add_le_add h1_bound h2_bound
    _ ≤ 16 * N := by omega

private theorem fh_s3_bound {N K k : Nat} (hk32 : 32 ≤ k) (hN_pow : 2 ^ k ≤ N)
    (hlogN_sqrt : (k + 1) ^ 3 * K ≤ 2 ^ (k / 2)) :
    K * ((2 ^ (k / 2) * (k / 2)) * (Nat.log2 (k / 2) + 1)) ≤ N := by
  have hlogb : Nat.log2 (k / 2) + 1 ≤ k + 1 := by
    have hkb_le : k / 2 ≤ k := Nat.div_le_self _ _
    have h_lt_pow : ∀ t : Nat, t < 2 ^ t := fun t => by
      induction t with
      | zero => decide
      | succ t' ih =>
          rw [Nat.pow_succ']
          have hp := Nat.pow_pos (a := 2) (n := t') (by decide)
          omega
    have hk_pow : k / 2 < 2 ^ k := lt_of_le_of_lt hkb_le (h_lt_pow k)
    have hle := log2_le_of_lt_two_pow (by omega : 0 < k / 2) hk_pow
    omega
  have hmul1 : K * ((2 ^ (k / 2) * (k / 2)) * (Nat.log2 (k / 2) + 1)) ≤
      2 ^ (k / 2) * ((k + 1) ^ 3 * K) := by
    have hkb2 : k / 2 ≤ k + 1 := by omega
    have hk_p : (k / 2) * (Nat.log2 (k / 2) + 1) ≤ (k + 1) ^ 3 := by
      calc (k / 2) * (Nat.log2 (k / 2) + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul hkb2 hlogb
        _ ≤ (k + 1) * ((k + 1) * (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = (k + 1) ^ 3 := by ring
    calc K * ((2 ^ (k / 2) * (k / 2)) * (Nat.log2 (k / 2) + 1))
        = 2 ^ (k / 2) * (((k / 2) * (Nat.log2 (k / 2) + 1)) * K) := by ring
      _ ≤ 2 ^ (k / 2) * ((k + 1) ^ 3 * K) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right K hk_p)
  have hmul2 : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ N := by
    have hadd : k / 2 + k / 2 ≤ k := by omega
    calc 2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ (k / 2 + k / 2) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hadd
      _ ≤ N := hN_pow
  exact le_trans hmul1 (le_trans (Nat.mul_le_mul_left _ hlogN_sqrt) hmul2)

private theorem fh_s4_bound {N K k r : Nat} (hK : 1 ≤ K) (hk32 : 32 ≤ k) (hr30 : 30 ≤ r)
    (hN_pow : 2 ^ k ≤ N) (hk_beat : K * (r + 1) ^ 2 ≤ k) (hKk : K ≤ k)
    (hsqrt_k_beat : K * (r + 1) ≤ Nat.sqrt k) (hlogN : (k + 1) ^ 3 * K ≤ 2 ^ k)
    (hlogB : Nat.log2 (k ^ 3) + 1 ≤ 3 * (r + 1) + 1)
    (hlogT1 : Nat.log2 (k ^ 4) + 1 ≤ 4 * (r + 1) + 1) :
    K * (((N + k ^ 3 - 1) / k ^ 3) * (k + 1) +
        ((N + k / 2 - 1) / (k / 2)) * (Nat.log2 (k ^ 3) + 1) +
        ((N + k ^ 2 - 1) / k ^ 2) * (k + 1) +
        (N / k ^ 4 + 1) * k ^ 2 * (k + 1) +
        ((N + Nat.sqrt k - 1) / Nat.sqrt k) * (Nat.log2 (k ^ 4) + 1) +
        (N / k + 1) * Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) ≤ 32 * N := by
  have hk_pos : 1 ≤ k := by omega
  have hk2_pos : 1 ≤ k ^ 2 := by
    calc 1 ≤ 32 * 32 := by decide
      _ ≤ k * k := Nat.mul_le_mul hk32 hk32
      _ = k ^ 2 := by ring
  have hk3_pos : 1 ≤ k ^ 3 := by
    calc 1 ≤ 32 * 1 := by decide
      _ ≤ k * k ^ 2 := Nat.mul_le_mul hk32 hk2_pos
      _ = k ^ 3 := by ring
  have hk4_pos : 1 ≤ k ^ 4 := by
    calc 1 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul hk2_pos hk2_pos
      _ = k ^ 4 := by ring
  have hkh_pos : 1 ≤ k / 2 := by omega
  have hsq_pos : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
  have hk3K_le_N : k ^ 3 * K ≤ N := by
    have hk_le1 : k ^ 3 * K ≤ (k + 1) ^ 3 * K :=
      Nat.mul_le_mul_right K (Nat.pow_le_pow_left (by omega) 3)
    exact le_trans hk_le1 (le_trans hlogN hN_pow)
  have hkN : k ≤ N := le_trans (nat_le_two_pow_self k) hN_pow
  have hk2N : k ^ 2 * K ≤ N := by
    have h1 : k ^ 2 * K ≤ k ^ 3 * K := Nat.mul_le_mul_right K (by
      calc k ^ 2 = 1 * k ^ 2 := by ring
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk_pos
        _ = k ^ 3 := by ring)
    exact le_trans h1 hk3K_le_N
  have hK_k1 : K * (k + 1) ≤ 2 * k ^ 2 := by
    calc K * (k + 1) ≤ k * (2 * k) := Nat.mul_le_mul hKk (by omega)
      _ = 2 * k ^ 2 := by ring
  have h_rkB : K * (((N + k ^ 3 - 1) / k ^ 3) * (k + 1)) ≤ 4 * N := by
    have hs : K * (k + 1) ≤ 2 * k ^ 3 := by
      calc K * (k + 1) ≤ 2 * k ^ 2 := hK_k1
        _ = 2 * (1 * k ^ 2) := by ring
        _ ≤ 2 * (k * k ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hk_pos)
        _ = 2 * k ^ 3 := by ring
    have hmain := fh_div_scale_le (N := N) hk3_pos hs
    have htail : K * (k + 1) ≤ N := by
      calc K * (k + 1) = (k + 1) * K := by ring
        _ ≤ (k + 1) ^ 3 * K := Nat.mul_le_mul_right K (by
            calc k + 1 = (k + 1) * 1 := by ring
              _ ≤ (k + 1) * ((k + 1) * (k + 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 1 ≤ k + 1) (by omega : 1 ≤ k + 1))
              _ = (k + 1) ^ 3 := by ring)
        _ ≤ 2 ^ k := hlogN
        _ ≤ N := hN_pow
    exact fh_mul_ceil_div_bound hk3_pos hmain (le_trans htail (by omega))
  have h_rkb : K * (((N + k / 2 - 1) / (k / 2)) * (Nat.log2 (k ^ 3) + 1)) ≤ 6 * N := by
    have hs : K * (Nat.log2 (k ^ 3) + 1) ≤ 4 * (k / 2) := by
      have hlB : Nat.log2 (k ^ 3) + 1 ≤ 4 * (r + 1) := by omega
      have hK_r1 : K * (r + 1) * 31 ≤ k := by
        have hr31 : 31 ≤ r + 1 := by omega
        calc K * (r + 1) * 31 ≤ K * (r + 1) * (r + 1) := Nat.mul_le_mul_left _ hr31
          _ = K * (r + 1) ^ 2 := by ring
          _ ≤ k := hk_beat
      calc K * (Nat.log2 (k ^ 3) + 1) ≤ K * (4 * (r + 1)) := Nat.mul_le_mul_left K hlB
        _ = 4 * (K * (r + 1)) := by ring
        _ ≤ 4 * (k / 2) := by omega
    have hmain := fh_div_scale_le (N := N) hkh_pos hs
    have htail : K * (Nat.log2 (k ^ 3) + 1) ≤ 2 * N := by
      calc K * (Nat.log2 (k ^ 3) + 1) ≤ 4 * (k / 2) := hs
        _ ≤ 2 * k := by omega
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 hkN
    have hc := ceil_div_mul_bound (N := N) (d := k / 2) (w := Nat.log2 (k ^ 3) + 1) hkh_pos
    calc K * (((N + k / 2 - 1) / (k / 2)) * (Nat.log2 (k ^ 3) + 1))
        ≤ K * ((N / (k / 2)) * (Nat.log2 (k ^ 3) + 1) + (Nat.log2 (k ^ 3) + 1)) :=
          Nat.mul_le_mul_left K hc
      _ = K * ((N / (k / 2)) * (Nat.log2 (k ^ 3) + 1)) + K * (Nat.log2 (k ^ 3) + 1) := by ring
      _ ≤ 4 * N + 2 * N := Nat.add_le_add hmain htail
      _ = 6 * N := by ring
  have h_sl1 : K * (((N + k ^ 2 - 1) / k ^ 2) * (k + 1)) ≤ 4 * N := by
    have hmain := fh_div_scale_le (N := N) hk2_pos hK_k1
    have htail : K * (k + 1) ≤ 2 * N := by
      have h1 : K * (k + 1) ≤ N := by
        calc K * (k + 1) = (k + 1) * K := by ring
          _ ≤ (k + 1) ^ 3 * K := Nat.mul_le_mul_right K (by
              calc k + 1 = (k + 1) * 1 := by ring
                _ ≤ (k + 1) * ((k + 1) * (k + 1)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 1 ≤ k + 1) (by omega : 1 ≤ k + 1))
                _ = (k + 1) ^ 3 := by ring)
          _ ≤ 2 ^ k := hlogN
          _ ≤ N := hN_pow
      omega
    exact fh_mul_ceil_div_bound hk2_pos hmain htail
  have h_sp1 : K * ((N / k ^ 4 + 1) * k ^ 2 * (k + 1)) ≤ 4 * N := by
    have hs : K * (k ^ 2 * (k + 1)) ≤ 2 * k ^ 4 := by
      calc K * (k ^ 2 * (k + 1)) = k ^ 2 * (K * (k + 1)) := by ring
        _ ≤ k ^ 2 * (2 * k ^ 2) := Nat.mul_le_mul_left _ hK_k1
        _ = 2 * k ^ 4 := by ring
    have hmain := fh_div_scale_le (N := N) (d := k ^ 4) (K := K) (w := k ^ 2 * (k + 1)) hk4_pos hs
    have htail : K * (k ^ 2 * (k + 1)) ≤ N := by
      have hk_le : k ^ 2 * (k + 1) ≤ (k + 1) ^ 3 := by
        calc k ^ 2 * (k + 1) ≤ (k + 1) ^ 2 * (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
          _ = (k + 1) ^ 3 := by ring
      calc K * (k ^ 2 * (k + 1)) = (k ^ 2 * (k + 1)) * K := by ring
        _ ≤ (k + 1) ^ 3 * K := Nat.mul_le_mul_right K hk_le
        _ ≤ 2 ^ k := hlogN
        _ ≤ N := hN_pow
    have hexp : K * ((N / k ^ 4 + 1) * k ^ 2 * (k + 1)) =
        K * ((N / k ^ 4) * (k ^ 2 * (k + 1))) + K * (k ^ 2 * (k + 1)) := by ring
    rw [hexp]
    exact le_trans (Nat.add_le_add hmain htail) (by omega)
  have hs_l2 : K * (Nat.log2 (k ^ 4) + 1) ≤ 5 * Nat.sqrt k := by
    have hlT1 : Nat.log2 (k ^ 4) + 1 ≤ 5 * (r + 1) := by omega
    calc K * (Nat.log2 (k ^ 4) + 1) ≤ K * (5 * (r + 1)) := Nat.mul_le_mul_left K hlT1
      _ = 5 * (K * (r + 1)) := by ring
      _ ≤ 5 * Nat.sqrt k := Nat.mul_le_mul_left 5 hsqrt_k_beat
  have h_sl2 : K * (((N + Nat.sqrt k - 1) / Nat.sqrt k) * (Nat.log2 (k ^ 4) + 1)) ≤ 7 * N := by
    have hmain := fh_div_scale_le (N := N) hsq_pos hs_l2
    have htail : K * (Nat.log2 (k ^ 4) + 1) ≤ 2 * N := by
      have h52 : 5 * Nat.sqrt k ≤ 2 * k := by
        have hsq_sq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
        have hsq5 : 5 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
        calc 5 * Nat.sqrt k ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul_right _ hsq5
          _ ≤ k := hsq_sq
          _ ≤ 2 * k := by omega
      exact le_trans hs_l2 (le_trans h52 (Nat.mul_le_mul_left 2 hkN))
    have hc := ceil_div_mul_bound (N := N) (d := Nat.sqrt k) (w := Nat.log2 (k ^ 4) + 1) hsq_pos
    calc K * (((N + Nat.sqrt k - 1) / Nat.sqrt k) * (Nat.log2 (k ^ 4) + 1))
        ≤ K * ((N / Nat.sqrt k) * (Nat.log2 (k ^ 4) + 1) + (Nat.log2 (k ^ 4) + 1)) :=
          Nat.mul_le_mul_left K hc
      _ = K * ((N / Nat.sqrt k) * (Nat.log2 (k ^ 4) + 1)) + K * (Nat.log2 (k ^ 4) + 1) := by ring
      _ ≤ 5 * N + 2 * N := Nat.add_le_add hmain htail
      _ = 7 * N := by ring
  have h_sp2 : K * ((N / k + 1) * Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) ≤ 7 * N := by
    have hs : K * (Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) ≤ 5 * k := by
      have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      calc K * (Nat.sqrt k * (Nat.log2 (k ^ 4) + 1))
          = Nat.sqrt k * (K * (Nat.log2 (k ^ 4) + 1)) := by ring
        _ ≤ Nat.sqrt k * (5 * Nat.sqrt k) := Nat.mul_le_mul_left _ hs_l2
        _ = 5 * (Nat.sqrt k * Nat.sqrt k) := by ring
        _ ≤ 5 * k := Nat.mul_le_mul_left 5 hsq
    have hmain := fh_div_scale_le (N := N) (d := k) (K := K)
      (w := Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) hk_pos hs
    have htail : K * (Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) ≤ N := by
      have hk_le : 5 ≤ (k + 1) ^ 2 := by
        calc 5 ≤ 32 * 32 := by decide
          _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (k + 1) ^ 2 := by ring
      calc K * (Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) ≤ 5 * k := hs
        _ ≤ (k + 1) ^ 2 * (k + 1) := Nat.mul_le_mul hk_le (by omega)
        _ = (k + 1) ^ 3 * 1 := by ring
        _ ≤ (k + 1) ^ 3 * K := Nat.mul_le_mul_left _ hK
        _ ≤ 2 ^ k := hlogN
        _ ≤ N := hN_pow
    have hexp : K * ((N / k + 1) * Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) =
        K * ((N / k) * (Nat.sqrt k * (Nat.log2 (k ^ 4) + 1))) +
        K * (Nat.sqrt k * (Nat.log2 (k ^ 4) + 1)) := by ring
    rw [hexp]
    exact le_trans (Nat.add_le_add hmain htail) (by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  exact le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h_rkB h_rkb) h_sl1) h_sp1) h_sl2) h_sp2)
    (by omega)

private theorem fhAuxBits_div_decay_scaled (K : Nat) (hK : 1 ≤ K) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, K * fhAuxBits n ≤ 61 * (2 * n + 2) := by
  set r₀ := 30 + K
  set k₀ := 2 ^ r₀
  refine ⟨2 ^ k₀, fun n hn => ?_⟩
  set N := 2 * n + 2
  set k := Nat.log2 N
  have hNk : N < 2 ^ (k + 1) := by
    change N < 2 ^ (Nat.log2 N + 1); exact Nat.lt_log2_self
  have hk_ge : k₀ ≤ k := by
    have h1 : 2 ^ k₀ < N := by
      have : 1 ≤ 2 ^ k₀ := Nat.pow_pos (by decide)
      dsimp only [N]; omega
    by_contra hlt
    have hp : 2 ^ (k + 1) ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact lt_irrefl N (lt_trans (lt_of_lt_of_le hNk hp) h1)
  set r := Nat.log2 k
  have hk_pos : 1 ≤ k := by
    have h1 : 1 ≤ 2 ^ r₀ := Nat.pow_pos (by decide)
    have hk0_eq : k₀ = 2 ^ r₀ := rfl
    omega
  have hr_ge : r₀ ≤ r := by
    have hk_lt : k < 2 ^ (r + 1) := by
      change k < 2 ^ (Nat.log2 k + 1); exact Nat.lt_log2_self
    have hr0_le_k : 2 ^ r₀ ≤ k := hk_ge
    by_contra hlt
    have hlt' : r + 1 ≤ r₀ := by omega
    have h2 : 2 ^ (r + 1) ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by decide : 0 < 2) hlt'
    omega
  have hk_ge_32 : 32 ≤ k := by
    have h1 : 2 ^ 30 ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h2 : 32 ≤ 2 ^ 30 := by decide
    have hk0_eq : k₀ = 2 ^ r₀ := rfl
    omega
  have hr_le : 2 ^ r ≤ k ∧ k < 2 ^ (r + 1) :=
    ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
  have hN_pow : 2 ^ k ≤ N := Nat.log2_self_le (by omega)
  have hKr : K ≤ r := by omega
  have hr30 : 30 ≤ r := by omega
  have hk_beat : K * (r + 1) ^ 2 ≤ k := by
    have h1 : K * (r + 1) ^ 4 ≤ 2 ^ r := nat_pow2_beats_c_poly4 K r (by omega)
    have h2 : (r + 1) ^ 2 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h3 : K * (r + 1) ^ 2 ≤ K * (r + 1) ^ 4 := Nat.mul_le_mul_left _ h2
    exact le_trans h3 (le_trans h1 hr_le.1)
  have hKk : K ≤ k := by
    have h2 : 1 ≤ (r + 1) ^ 2 := by
      calc 1 ≤ 31 * 31 := by decide
        _ ≤ (r + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (r + 1) ^ 2 := by ring
    calc K = K * 1 := by ring
      _ ≤ K * (r + 1) ^ 2 := Nat.mul_le_mul_left K h2
      _ ≤ k := hk_beat
  have hsqrt_k_beat : K * (r + 1) ≤ Nat.sqrt k := by
    have h1 : (K * (r + 1)) * (K * (r + 1)) ≤ k := by
      have h2 : K ≤ (r + 1) ^ 2 := by
        have hKr1 : K ≤ r + 1 := by omega
        calc K ≤ 1 * (r + 1) := by omega
          _ ≤ (r + 1) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (r + 1) ^ 2 := by ring
      have hc2 : K * K * (r + 1) ^ 2 ≤ K * (r + 1) ^ 4 := by
        calc K * K * (r + 1) ^ 2 = K * (K * (r + 1) ^ 2) := by ring
          _ ≤ K * ((r + 1) ^ 2 * (r + 1) ^ 2) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ h2)
          _ = K * (r + 1) ^ 4 := by ring
      have hb := nat_pow2_beats_c_poly4 K r (by omega)
      calc (K * (r + 1)) * (K * (r + 1)) = K * K * (r + 1) ^ 2 := by ring
        _ ≤ K * (r + 1) ^ 4 := hc2
        _ ≤ 2 ^ r := hb
        _ ≤ k := hr_le.1
    exact Nat.le_sqrt.mpr h1
  have hlogN_le_sqrt : (k + 1) ^ 3 * K ≤ 2 ^ (k / 2) := by
    have hkh : k + 1 ≤ 2 * (k / 2 + 1) := by omega
    have hk_half2 : 30 + 8 * K ≤ k / 2 := by
      have h2_32 : 2 ^ (30 + K) ≤ k := hk_ge
      have h_lin : ∀ t : Nat, 8 * t ≤ 2 ^ (4 + t) := fun t => by
        induction t with
        | zero => decide
        | succ t' iht =>
            have h16 : 16 ≤ 2 ^ (4 + t') := by
              calc 16 = 2 ^ 4 := by decide
                _ ≤ 2 ^ (4 + t') := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have h2p : 2 ^ (4 + (t' + 1)) = 2 * 2 ^ (4 + t') := by
              rw [show 4 + (t' + 1) = (4 + t') + 1 by omega, @Nat.pow_succ' 2 (4 + t')]
            omega
      have h8K := h_lin K
      have h30 : 30 ≤ 2 ^ (28 + K) := le_trans (by decide : 30 ≤ 2 ^ 29)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have h428 : 2 ^ (4 + K) ≤ 2 ^ (28 + K) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hsum29 : 30 + 2 ^ (4 + K) ≤ 2 ^ (29 + K) := by
        rw [show 29 + K = (28 + K) + 1 by omega, @Nat.pow_succ' 2 (28 + K)]
        omega
      have hhalf_pos : 2 ^ (29 + K) ≤ k / 2 := by
        have h2d : 2 * 2 ^ (29 + K) ≤ k := by
          calc 2 * 2 ^ (29 + K) = 2 ^ (29 + K + 1) := (@Nat.pow_succ' 2 (29 + K)).symm
            _ = 2 ^ (30 + K) := by congr 1; omega
            _ ≤ k := h2_32
        omega
      omega
    have hb2 := nat_pow2_beats_c_poly4 (8 * K) (k / 2) hk_half2
    calc (k + 1) ^ 3 * K ≤ 8 * (k / 2 + 1) ^ 3 * K := by
          have : (k + 1) ^ 3 ≤ 8 * (k / 2 + 1) ^ 3 := by
            calc (k + 1) ^ 3 ≤ (2 * (k / 2 + 1)) ^ 3 := Nat.pow_le_pow_left hkh 3
              _ = 8 * (k / 2 + 1) ^ 3 := by ring
          exact Nat.mul_le_mul_right _ this
      _ = (8 * K) * ((k / 2 + 1) ^ 3 * 1) := by ring
      _ ≤ (8 * K) * ((k / 2 + 1) ^ 3 * (k / 2 + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (8 * K) * (k / 2 + 1) ^ 4 := by ring
      _ ≤ 2 ^ (k / 2) := hb2
  have hlogN : (k + 1) ^ 3 * K ≤ 2 ^ k :=
    le_trans hlogN_le_sqrt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hB_eq : Nat.max 1 (k ^ 3) = k ^ 3 := by
    apply Nat.max_eq_right
    calc 1 ≤ 32 * 32 * 32 := by decide
      _ ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul hk_ge_32 hk_ge_32) hk_ge_32
      _ = k ^ 3 := by ring
  have hb_eq : bfcBlockSize N = k / 2 := by
    simp only [bfcBlockSize, Nat.max_def]; split <;> omega
  have hT1_eq : Nat.max 1 (k ^ 4) = k ^ 4 := by
    apply Nat.max_eq_right
    calc 1 ≤ 32 * 32 * 32 * 32 := by decide
      _ ≤ k * k * k * k := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hk_ge_32 hk_ge_32) hk_ge_32) hk_ge_32
      _ = k ^ 4 := by ring
  have hL1_eq : Nat.max 1 (k ^ 2) = k ^ 2 := by
    apply Nat.max_eq_right
    calc 1 ≤ 32 * 32 := by decide
      _ ≤ k * k := Nat.mul_le_mul hk_ge_32 hk_ge_32
      _ = k ^ 2 := by ring
  have hL2_eq : Nat.max 1 (Nat.sqrt k) = Nat.sqrt k := by
    have : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    exact Nat.max_eq_right this
  have hT2_eq : Nat.max 1 k = k := Nat.max_eq_right (by omega)
  have hk3_pos : 0 < k ^ 3 := by
    calc 0 < 32 * 32 * 32 := by decide
      _ ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul hk_ge_32 hk_ge_32) hk_ge_32
      _ = k ^ 3 := by ring
  have hk4_pos : 0 < k ^ 4 := by
    calc 0 < 32 * 32 * 32 * 32 := by decide
      _ ≤ k * k * k * k := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hk_ge_32 hk_ge_32) hk_ge_32) hk_ge_32
      _ = k ^ 4 := by ring
  have hlogB_le : Nat.log2 (k ^ 3) + 1 ≤ 3 * (r + 1) + 1 := by
    have hpow3 : k ^ 3 < 2 ^ (3 * (r + 1)) := by
      calc k ^ 3 < (2 ^ (r + 1)) ^ 3 := Nat.pow_lt_pow_left hr_le.2 (by decide)
        _ = 2 ^ (3 * (r + 1)) := by rw [← Nat.pow_mul]; ring
    have := log2_le_of_lt_two_pow hk3_pos hpow3
    omega
  have hlogT1_le : Nat.log2 (k ^ 4) + 1 ≤ 4 * (r + 1) + 1 := by
    have hpow4 : k ^ 4 < 2 ^ (4 * (r + 1)) := by
      calc k ^ 4 < (2 ^ (r + 1)) ^ 4 := Nat.pow_lt_pow_left hr_le.2 (by decide)
        _ = 2 ^ (4 * (r + 1)) := by rw [← Nat.pow_mul]; ring
    have := log2_le_of_lt_two_pow hk4_pos hpow4
    omega
  have hS1 : K * superblockSparseBits N ≤ 12 * N := by
    unfold superblockSparseBits; dsimp only [N, k] at *; rw [hB_eq]
    exact fh_s1_bound hk_ge_32 hN_pow hNk hKk hlogN
  have hS2 : K * withinSuperblockBlockBits N ≤ 16 * N := by
    unfold withinSuperblockBlockBits; dsimp only [N, k] at *; rw [hb_eq, hB_eq]
    exact fh_s2_bound hk_ge_32 hr30 hN_pow hk_beat hlogN hlogB_le
  have hS3 : K * fhFourRussiansBits N ≤ N := by
    unfold fhFourRussiansBits; dsimp only [N] at *; rw [hb_eq]
    exact fh_s3_bound hk_ge_32 hN_pow hlogN_le_sqrt
  have hS4 : K * clarkSelectRankAuxBits N ≤ 32 * N := by
    unfold clarkSelectRankAuxBits; dsimp only [N, k] at *
    rw [hB_eq, hb_eq, hL1_eq, hT1_eq, hL2_eq, hT2_eq]
    exact fh_s4_bound hK hk_ge_32 hr30 hN_pow hk_beat hKk hsqrt_k_beat hlogN hlogB_le hlogT1_le
  have hsum : K * (superblockSparseBits N + withinSuperblockBlockBits N +
      fhFourRussiansBits N + clarkSelectRankAuxBits N) ≤ 61 * N := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS1 hS2) hS3) hS4) (by omega)
  exact hsum

private theorem fhAuxBits_div_decay (C : Nat) (hC : 1 ≤ C) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * fhAuxBits n ≤ n := by
  obtain ⟨n₀, hn₀⟩ := fhAuxBits_div_decay_scaled (183 * C) (by omega)
  refine ⟨max n₀ 2, fun n hn => ?_⟩
  have h1 := hn₀ n (le_trans (Nat.le_max_left _ _) hn)
  have h2 : 2 ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hN : 2 * n + 2 ≤ 3 * n := by omega
  have hmul : 183 * (C * fhAuxBits n) ≤ 183 * n := by
    calc 183 * (C * fhAuxBits n) = (183 * C) * fhAuxBits n := by ring
      _ ≤ 61 * (2 * n + 2) := h1
      _ ≤ 61 * (3 * n) := Nat.mul_le_mul_left 61 hN
      _ = 183 * n := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- **Optimal `2n + o(n)` Space Asymptotics & Catalan Lower-Bound Tightness
(`fh11_2n_plus_little_o_and_catalan_tightness`):**
Combines all pillars of **Fischer–Heun '06/'11**:
1. Array-free exact `O(1)` query on `bp` of exact length `2 * n + 2` bits (`fhQuery_array_free_exact`);
2. `fhAuxBits n = o(n)` and `fhTotalBits n ≤ (2 + ε) * n` for every `ε > 0`;
3. Sharp matching Catalan lower bound `(2 : ℝ) * n - (3 / 2 : ℝ) * Real.logb 2 n - 5 / 2 ≤ S`
   on every valid `S`-bit `RMQEncoder n S` (`fh11_catalan_lower_bound`). -/
theorem fh11_2n_plus_little_o_and_catalan_tightness :
    (∀ (A : Nat → Nat) {n l r : Nat}, 1 ≤ n → l ≤ r → r < n →
      fhQuery (fhBuild A n).bp l r = rangeMinIdx A l r ∧ (fhBuild A n).bp.length = 2 * n + 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : Nat, ∀ n ≥ n₀,
      (fhAuxBits n : ℝ) ≤ ε * (n : ℝ) ∧ (fhTotalBits n : ℝ) ≤ (2 + ε) * (n : ℝ)) ∧
    (∀ {n S : Nat}, 1 ≤ n → RMQEncoder n S →
      catalan n ≤ 2 ^ S ∧ (2 : ℝ) * n - (3 / 2 : ℝ) * Real.logb 2 n - 5 / 2 ≤ (S : ℝ)) := by
  refine ⟨fun A {n l r} hn hlr hrn => fhQuery_array_free_exact A hn hlr hrn, fun ε hε => ?_,
    fun {n S} hn ds => ⟨(fh11_catalan_lower_bound hn ds).1, (fh11_catalan_lower_bound hn ds).2.2⟩⟩
  obtain ⟨C, hC_pos, hC_inv⟩ : ∃ C : Nat, 1 ≤ C ∧ (1 : ℝ) / (C : ℝ) ≤ ε / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    refine ⟨max m 1, Nat.le_max_right m 1, ?_⟩
    have hm_r : 2 / ε < ((max m 1 : ℕ) : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_max_left m 1)
    have hpos : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right m 1)
    rw [div_le_iff₀ hpos]
    have hlt := (div_lt_iff₀ hε).mp hm_r
    linarith
  obtain ⟨n₀, hn₀⟩ := fhAuxBits_div_decay C hC_pos
  refine ⟨max n₀ (2 * C + 2), fun n hn => ?_⟩
  have h1 : C * fhAuxBits n ≤ n := hn₀ n (le_trans (Nat.le_max_left _ _) hn)
  have h1r : ((C : ℕ) : ℝ) * ((fhAuxBits n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have haux_le : (fhAuxBits n : ℝ) ≤ (n : ℝ) / (C : ℝ) := (le_div_iff₀' hCr).mpr h1r
  have hhalf : (n : ℝ) / (C : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    calc (n : ℝ) / (C : ℝ) = (1 / (C : ℝ)) * (n : ℝ) := by ring
      _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hC_inv (Nat.cast_nonneg n)
  have h2C : 2 ≤ (ε / 2) * (n : ℝ) := by
    have hn_ge : 2 * C ≤ n := by omega
    have hn_r : (2 : ℝ) * (C : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hC2 : (2 : ℝ) ≤ ((n : ℝ) / (C : ℝ)) := (le_div_iff₀ hCr).mpr (by linarith)
    exact le_trans hC2 hhalf
  have haux_fin : (fhAuxBits n : ℝ) ≤ ε * (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have htot_eq : (fhTotalBits n : ℝ) = 2 * (n : ℝ) + 2 + (fhAuxBits n : ℝ) := by
    unfold fhTotalBits; push_cast; ring
  refine ⟨haux_fin, ?_⟩
  rw [htot_eq]
  nlinarith

/-- Concrete verification witness for **Fischer–Heun '06/'11** on the 4-element test array
`A = [3, 1, 4, 2]`: exact array-free recovery via `fhQuery (fhBuild A 4).bp` on every subinterval
`[l, r]` (`0 ≤ l ≤ r < 4`), `bp.length = 10 = 2 * 4 + 2`, and `catalan 4 = 14`. -/
theorem fh11_concrete_verification_witness :
    let A : Nat → Nat := fun i => match i with | 0 => 3 | 1 => 1 | 2 => 4 | _ => 2
    let ds := fhBuild A 4
    ds.bp.length = 10 ∧
    fhQuery ds.bp 0 3 = 1 ∧
    fhQuery ds.bp 0 0 = 0 ∧
    fhQuery ds.bp 2 3 = 3 ∧
    catalan 4 = 14 := by
  intro A ds
  have hlen : ds.bp.length = 10 := ds.bp_len
  have h03 : fhQuery ds.bp 0 3 = 1 := by
    rw [(fhQuery_array_free_exact A (by omega) (by omega) (by omega)).1]
    symm
    refine rangeMinIdx_eq_of_isRMQIndex (by decide) ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    simp only [rmqLe, rmqLt]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
  have h00 : fhQuery ds.bp 0 0 = 0 := by
    rw [(fhQuery_array_free_exact A (by omega) (by omega) (by omega)).1]
    symm
    refine rangeMinIdx_eq_of_isRMQIndex (by decide) ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    rw [show j = 0 by omega]; exact Or.inl rfl
  have h23 : fhQuery ds.bp 2 3 = 3 := by
    rw [(fhQuery_array_free_exact A (by omega) (by omega) (by omega)).1]
    symm
    refine rangeMinIdx_eq_of_isRMQIndex (by decide) ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    simp only [rmqLe, rmqLt]
    rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> decide
  have hcat : catalan 4 = 14 := by
    have hmul : 5 * catalan 4 = Nat.centralBinom 4 := succ_mul_catalan_eq_centralBinom 4
    have hcb : Nat.centralBinom 4 = 70 := by decide
    omega
  exact ⟨hlen, h03, h00, h23, hcat⟩

end PNP.FischerHeun11SuccinctRMQTheorem

