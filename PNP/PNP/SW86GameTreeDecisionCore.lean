/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saks–Wigderson (1986) Game-Tree Decision Core, Deterministic Optimality, and Yao's Minimax

This module builds the foundational Boolean game-tree and decision-tree framework for the
Saks–Wigderson (*27th IEEE FOCS*, 1986, pp. 29–38, `doi:10.1109/SFCS.1986.44`) characterization of
randomized query complexity on uniform game trees, together with Snir's (*Theor. Comput. Sci.*
37:107–126, 1985) alternating game-tree model and Yao's (*18th IEEE FOCS*, 1977) minimax principle:

1. **Uniform Binary `NAND`, Alternating `AND`–`OR`, and General `k`-ary Game Trees:**
   - Defines Boolean assignments `Assignment n := Fin n → Bool`, left/right subtree indexing
     (`leftIdx`, `rightIdx`, `leftHalf`, `rightHalf`, `combineHalves`, `halvesEquiv`), and the
     depth-`h` uniform binary `NAND` game tree `nandEval h : Assignment (2 ^ h) → Bool`.
   - Defines the depth-`2d` alternating `OR`-of-`AND`s game tree `andOrEval d` and proves
     `andOrEval_eq_nandEval`: `andOrEval d = nandEval (2 * d)`.
   - Defines general `k`-ary uniform `NAND` game trees `kNandEval k hk h : Assignment (k ^ h) → Bool`
     and proves `kNandEval_two_eq_nandEval`.
2. **Deterministic Boolean Decision Trees (`DetTree n`) and Exact `D(NAND_h) = 2 ^ h`:**
   - Defines `DetTree n`, evaluation `eval`, query count `cost`, worst-case `depth`, queried leaf
     set `queriedSet`, `worstCost`, exactness `Computes`, and the trivial full-query tree
     `fullDetTree` (`D(f) ≤ n`).
   - Constructs a recursive partial-assignment adversary `NandAdv h ρ` and proves
     `det_nand_tree_eq_leaves`: every deterministic decision tree computing `nandEval h` queries
     all `2 ^ h` leaves on some input (`2 ^ h ≤ t.worstCost` and `2 ^ h ≤ t.depth`), matching the
     trivial `2 ^ h` upper bound.
3. **Input Distributions, Randomized Decision Trees, and Yao's Minimax Principle:**
   - Defines finite input distributions `InputDist n` and finitely supported randomized decision
     trees `RandTree n` with expected query cost `expCost`, worst-case expected cost
     `worstExpCost`, pointwise error `errProbAt`, zero-error (Las Vegas) predicate `IsZeroError`,
     and bounded-error (Monte Carlo) predicate `HasErrorAtMost`.
   - Proves three minimax lower-bound principles:
     * `yao_minimax_zero_error` (Las Vegas lower bound over any input distribution `μ`),
     * `yao_minimax_two_dist_error` (lossless affine-error lower bound against paired `0`/`1`
       distributions `μ₀`, `μ₁`, directly driving Santha's 1995 bounded-error theorem), and
     * `yao_minimax_bounded_error_markov` (classic Markov tradeoff for `2 * ε` distributional error).

## References

- Michael Saks and Avi Wigderson (1986), *Probabilistic Boolean decision trees and the complexity
  of evaluating game trees*, 27th IEEE FOCS, pp. 29–38, `doi:10.1109/SFCS.1986.44`.
- Marc Snir (1985), *Lower bounds on probabilistic linear decision trees*, Theor. Comput. Sci.
  37:107–126.
- Andrew Chi-Chih Yao (1977), *Probabilistic computations: Toward a unified measure of complexity*,
  18th IEEE FOCS, pp. 222–227.
-/

namespace PNP.SW86GameTreeDecisionCore

open Finset

/-! ## Section 1: Boolean Assignments and Binary Tree Leaf Indexing -/

/-- A Boolean input assignment on `n` leaf variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- Embed a left-subtree leaf index `Fin (2 ^ h)` into `Fin (2 ^ (h + 1))`. -/
def leftIdx {h : ℕ} (i : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- Embed a right-subtree leaf index `Fin (2 ^ h)` into `Fin (2 ^ (h + 1))`. -/
def rightIdx {h : ℕ} (i : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨i.val + 2 ^ h, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- Extract the left half of a `2 ^ (h + 1)`-bit assignment. -/
def leftHalf {h : ℕ} (x : Assignment (2 ^ (h + 1))) : Assignment (2 ^ h) :=
  fun i => x (leftIdx i)

/-- Extract the right half of a `2 ^ (h + 1)`-bit assignment. -/
def rightHalf {h : ℕ} (x : Assignment (2 ^ (h + 1))) : Assignment (2 ^ h) :=
  fun i => x (rightIdx i)

/-- Combine left and right `2 ^ h`-bit assignments into a `2 ^ (h + 1)`-bit assignment. -/
def combineHalves {h : ℕ} (xL xR : Assignment (2 ^ h)) : Assignment (2 ^ (h + 1)) :=
  fun i =>
    if hlt : i.val < 2 ^ h then
      xL ⟨i.val, hlt⟩
    else
      xR ⟨i.val - 2 ^ h, by
        have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
        have hi : i.val < 2 ^ (h + 1) := i.isLt
        omega⟩

/-- Left projection of `combineHalves`. -/
@[simp] theorem leftHalf_combineHalves {h : ℕ} (xL xR : Assignment (2 ^ h)) :
    leftHalf (combineHalves xL xR) = xL := by
  funext i
  simp [leftHalf, combineHalves, leftIdx, i.isLt]

/-- Right projection of `combineHalves`. -/
@[simp] theorem rightHalf_combineHalves {h : ℕ} (xL xR : Assignment (2 ^ h)) :
    rightHalf (combineHalves xL xR) = xR := by
  funext i
  have hnot : ¬ (i.val + 2 ^ h < 2 ^ h) := by omega
  simp [rightHalf, combineHalves, rightIdx, hnot]

/-- Reconstructing an assignment from its left and right halves. -/
@[simp] theorem combineHalves_leftHalf_rightHalf {h : ℕ} (x : Assignment (2 ^ (h + 1))) :
    combineHalves (leftHalf x) (rightHalf x) = x := by
  funext i
  by_cases hlt : i.val < 2 ^ h
  · simp [combineHalves, leftHalf, leftIdx, hlt]
  · simp only [combineHalves, rightHalf, rightIdx, hlt, dite_false]
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- Left and right leaf embeddings have disjoint ranges. -/
theorem leftIdx_ne_rightIdx {h : ℕ} (i j : Fin (2 ^ h)) : leftIdx i ≠ rightIdx j := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [leftIdx, rightIdx] at hval
  have hi := i.isLt
  omega

/-- `leftIdx` is injective. -/
theorem leftIdx_injective {h : ℕ} : Function.Injective (@leftIdx h) := by
  intro i j heq
  have hval : (leftIdx i).val = (leftIdx j).val := congrArg Fin.val heq
  exact Fin.ext hval

/-- `rightIdx` is injective. -/
theorem rightIdx_injective {h : ℕ} : Function.Injective (@rightIdx h) := by
  intro i j heq
  have hval := congrArg Fin.val heq
  dsimp [rightIdx] at hval
  exact Fin.ext (by omega)

/-- Equivalence between `Assignment (2 ^ (h + 1))` and pairs of `Assignment (2 ^ h)`. -/
def halvesEquiv (h : ℕ) : Assignment (2 ^ (h + 1)) ≃ Assignment (2 ^ h) × Assignment (2 ^ h) where
  toFun x := (leftHalf x, rightHalf x)
  invFun p := combineHalves p.1 p.2
  left_inv x := combineHalves_leftHalf_rightHalf x
  right_inv p := by simp

/-! ## Section 2: Uniform Binary `NAND`, Alternating `AND`–`OR`, and `k`-ary Game Trees -/

/-- Evaluate the depth-`h` uniform binary `NAND` game tree on `2 ^ h` Boolean leaves. -/
def nandEval : ∀ h : ℕ, Assignment (2 ^ h) → Bool
  | 0, x => x ⟨0, by decide⟩
  | h + 1, x => !(nandEval h (leftHalf x) && nandEval h (rightHalf x))

/-- Base case of `nandEval` at depth `0`. -/
@[simp] theorem nandEval_zero (x : Assignment (2 ^ 0)) : nandEval 0 x = x ⟨0, by decide⟩ := rfl

/-- Recursive step of `nandEval` on combined halves. -/
@[simp] theorem nandEval_combineHalves {h : ℕ} (xL xR : Assignment (2 ^ h)) :
    nandEval (h + 1) (combineHalves xL xR) = !(nandEval h xL && nandEval h xR) := by
  simp [nandEval]

/-- Evaluate the depth-`2d` uniform binary alternating `OR`-of-`AND`s game tree. -/
def andOrEval : ∀ d : ℕ, Assignment (2 ^ (2 * d)) → Bool
  | 0, x => x ⟨0, by decide⟩
  | d + 1, x =>
    have hmul : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    let x' : Assignment (2 ^ ((2 * d + 1) + 1)) := fun i => x ⟨i.val, by rw [hmul]; exact i.isLt⟩
    let xL := leftHalf x'
    let xR := rightHalf x'
    (andOrEval d (leftHalf xL) && andOrEval d (rightHalf xL)) ||
    (andOrEval d (leftHalf xR) && andOrEval d (rightHalf xR))

/-- De Morgan equivalence: the depth-`2d` alternating `OR`-of-`AND`s tree equals `nandEval (2 * d)`. -/
theorem andOrEval_eq_nandEval : ∀ (d : ℕ) (x : Assignment (2 ^ (2 * d))),
    andOrEval d x = nandEval (2 * d) x
  | 0, _ => rfl
  | d + 1, x => by
    have hmul : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    have hcast : ∀ (y : Assignment (2 ^ ((2 * d + 1) + 1))),
        nandEval ((2 * d + 1) + 1) y =
        ((nandEval (2 * d) (leftHalf (leftHalf y)) && nandEval (2 * d) (rightHalf (leftHalf y))) ||
        (nandEval (2 * d) (leftHalf (rightHalf y)) && nandEval (2 * d) (rightHalf (rightHalf y)))) := by
      intro y
      simp only [nandEval]
      cases nandEval (2 * d) (leftHalf (leftHalf y)) <;>
      cases nandEval (2 * d) (rightHalf (leftHalf y)) <;>
      cases nandEval (2 * d) (leftHalf (rightHalf y)) <;>
      cases nandEval (2 * d) (rightHalf (rightHalf y)) <;> rfl
    have heq : nandEval (2 * (d + 1)) x =
        nandEval ((2 * d + 1) + 1) (fun i => x ⟨i.val, by rw [hmul]; exact i.isLt⟩) := by
      cases hmul
      rfl
    rw [heq, hcast]
    simp only [andOrEval, andOrEval_eq_nandEval d]

/-- Extract the `c`-th child slice of length `k ^ h` from a `k ^ (h + 1)`-bit assignment. -/
def kChildSlice (k : ℕ) (h : ℕ) (x : Assignment (k ^ (h + 1))) (c : Fin k) : Assignment (k ^ h) :=
  fun i => x ⟨c.val * k ^ h + i.val, by
    rw [Nat.pow_succ]
    have hc : c.val + 1 ≤ k := c.isLt
    have hi : i.val < k ^ h := i.isLt
    calc c.val * k ^ h + i.val
        < c.val * k ^ h + k ^ h := Nat.add_lt_add_left hi _
      _ = (c.val + 1) * k ^ h := by ring
      _ ≤ k * k ^ h := Nat.mul_le_mul_right _ hc
      _ = k ^ h * k := Nat.mul_comm _ _⟩

/-- Evaluate the depth-`h` uniform `k`-ary `NAND` game tree (`k > 0`). -/
def kNandEval (k : ℕ) (hk : 0 < k) : ∀ h : ℕ, Assignment (k ^ h) → Bool
  | 0, x => x ⟨0, by simp⟩
  | h + 1, x => !(decide (∀ c : Fin k, kNandEval k hk h (kChildSlice k h x c) = true))

/-- For `k = 2`, the uniform `k`-ary `NAND` game tree coincides identically with `nandEval`. -/
theorem kNandEval_two_eq_nandEval : ∀ (h : ℕ) (x : Assignment (2 ^ h)),
    kNandEval 2 (by decide) h x = nandEval h x
  | 0, _ => rfl
  | h + 1, x => by
    have h0 : kChildSlice 2 h x ⟨0, by decide⟩ = leftHalf x := by
      funext i; simp [kChildSlice, leftHalf, leftIdx]
    have h1 : kChildSlice 2 h x ⟨1, by decide⟩ = rightHalf x := by
      funext i
      simp only [kChildSlice, rightHalf, rightIdx, one_mul]
      congr 1
      apply Fin.ext
      dsimp
      omega
    simp only [kNandEval, nandEval]
    have hall : (∀ c : Fin 2, kNandEval 2 (by decide) h (kChildSlice 2 h x c) = true) ↔
        (nandEval h (leftHalf x) = true ∧ nandEval h (rightHalf x) = true) := by
      constructor
      · intro H
        have H0 := H ⟨0, by decide⟩
        have H1 := H ⟨1, by decide⟩
        rw [h0, kNandEval_two_eq_nandEval h] at H0
        rw [h1, kNandEval_two_eq_nandEval h] at H1
        exact ⟨H0, H1⟩
      · rintro ⟨H0, H1⟩ c
        match c with
        | ⟨0, _⟩ => rw [h0, kNandEval_two_eq_nandEval h]; exact H0
        | ⟨1, _⟩ => rw [h1, kNandEval_two_eq_nandEval h]; exact H1
    by_cases hp : ∀ c : Fin 2, kNandEval 2 (by decide) h (kChildSlice 2 h x c) = true
    · obtain ⟨H0, H1⟩ := hall.mp hp
      simp [hp, H0, H1]
    · have hnp : ¬ (nandEval h (leftHalf x) = true ∧ nandEval h (rightHalf x) = true) :=
        fun h' => hp (hall.mpr h')
      simp only [hp, decide_false, Bool.not_false]
      cases hL : nandEval h (leftHalf x) <;> cases hR : nandEval h (rightHalf x) <;>
        simp_all

/-! ## Section 3: Deterministic Boolean Decision Trees and Exact `D(NAND_h) = 2 ^ h` -/

/-- A finite deterministic Boolean decision tree querying coordinates of `Fin n`. -/
inductive DetTree (n : ℕ) where
  -- Output leaf returning a Boolean value with zero further queries.
  | leaf (val : Bool) : DetTree n
  -- Internal query node branching on `x idx` (`lo` on `false`, `hi` on `true`).
  | query (idx : Fin n) (lo hi : DetTree n) : DetTree n

namespace DetTree

/-- Evaluate a deterministic decision tree `t` on input `x`. -/
def eval {n : ℕ} : DetTree n → Assignment n → Bool
  | .leaf v, _ => v
  | .query i lo hi, x => if x i then hi.eval x else lo.eval x

/-- Number of queries made by `t` on input `x`. -/
def cost {n : ℕ} : DetTree n → Assignment n → ℕ
  | .leaf _, _ => 0
  | .query i lo hi, x => 1 + if x i then hi.cost x else lo.cost x

/-- Worst-case syntactic depth of a deterministic decision tree `t`. -/
def depth {n : ℕ} : DetTree n → ℕ
  | .leaf _ => 0
  | .query _ lo hi => 1 + max lo.depth hi.depth

/-- Set of distinct leaf coordinates queried by `t` on input `x`. -/
def queriedSet {n : ℕ} : DetTree n → Assignment n → Finset (Fin n)
  | .leaf _, _ => ∅
  | .query i lo hi, x => insert i (if x i then hi.queriedSet x else lo.queriedSet x)

/-- Distinct queried coordinates never exceed total query count. -/
theorem card_queriedSet_le_cost {n : ℕ} : ∀ (t : DetTree n) (x : Assignment n),
    (t.queriedSet x).card ≤ t.cost x
  | .leaf _, _ => by simp [queriedSet, cost]
  | .query i lo hi, x => by
    simp only [queriedSet, cost]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by have := card_queriedSet_le_cost hi x; omega)
    · exact (Finset.card_insert_le _ _).trans (by have := card_queriedSet_le_cost lo x; omega)

/-- Query count on any input never exceeds syntactic depth. -/
theorem cost_le_depth {n : ℕ} : ∀ (t : DetTree n) (x : Assignment n),
    t.cost x ≤ t.depth
  | .leaf _, _ => by simp [cost, depth]
  | .query i lo hi, x => by
    simp only [cost, depth]
    split_ifs
    · have := cost_le_depth hi x; omega
    · have := cost_le_depth lo x; omega

/-- Worst-case query cost over all Boolean inputs `x : Assignment n`. -/
def worstCost {n : ℕ} (t : DetTree n) : ℕ :=
  Finset.univ.sup (fun x : Assignment n => t.cost x)

/-- `t.cost x ≤ t.worstCost` for every input `x`. -/
theorem cost_le_worstCost {n : ℕ} (t : DetTree n) (x : Assignment n) :
    t.cost x ≤ t.worstCost :=
  Finset.le_sup (f := fun y : Assignment n => t.cost y) (Finset.mem_univ x)

/-- `t.worstCost ≤ t.depth` for every tree `t`. -/
theorem worstCost_le_depth {n : ℕ} (t : DetTree n) : t.worstCost ≤ t.depth :=
  Finset.sup_le fun x _ => cost_le_depth t x

/-- Exact computation predicate: `t` computes `f` on every input `x`. -/
def Computes {n : ℕ} (t : DetTree n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, t.eval x = f x

/-- Auxiliary builder querying coordinates `k, k + 1, ..., n - 1` to evaluate any Boolean `f`. -/
def fullDetTreeAux {n : ℕ} (f : Assignment n → Bool) :
    (rem : ℕ) → rem ≤ n → Assignment n → DetTree n
  | 0, _, cur => .leaf (f cur)
  | rem + 1, hle, cur =>
    let idx : Fin n := ⟨n - (rem + 1), by omega⟩
    .query idx
      (fullDetTreeAux f rem (by omega) (Function.update cur idx false))
      (fullDetTreeAux f rem (by omega) (Function.update cur idx true))

/-- Correctness of `fullDetTreeAux` when `cur` already matches `x` on coordinates `< n - rem`. -/
theorem fullDetTreeAux_eval {n : ℕ} (f : Assignment n → Bool) :
    ∀ (rem : ℕ) (hle : rem ≤ n) (cur x : Assignment n),
      (∀ j : Fin n, j.val < n - rem → cur j = x j) →
      (fullDetTreeAux f rem hle cur).eval x = f x
  | 0, _, cur, x, hagree => by
    simp only [fullDetTreeAux, eval]
    congr 1
    funext j
    exact hagree j (by have := j.isLt; omega)
  | rem + 1, hle, cur, x, hagree => by
    simp only [fullDetTreeAux, eval]
    let idx : Fin n := ⟨n - (rem + 1), by omega⟩
    split_ifs with hx
    · apply fullDetTreeAux_eval f rem (by omega)
      intro j hj
      by_cases hji : j = idx
      · subst hji; rw [Function.update_self]; exact hx.symm
      · rw [Function.update_of_ne hji]
        have hlt : j.val < n - (rem + 1) := by
          have : j.val ≠ n - (rem + 1) := fun h => hji (Fin.ext h)
          omega
        exact hagree j hlt
    · apply fullDetTreeAux_eval f rem (by omega)
      intro j hj
      by_cases hji : j = idx
      · subst hji
        have hfalse : x idx = false := Bool.eq_false_iff.mpr hx
        rw [Function.update_self]; exact hfalse.symm
      · rw [Function.update_of_ne hji]
        have hlt : j.val < n - (rem + 1) := by
          have : j.val ≠ n - (rem + 1) := fun h => hji (Fin.ext h)
          omega
        exact hagree j hlt

/-- Exact depth of `fullDetTreeAux`. -/
theorem fullDetTreeAux_depth {n : ℕ} (f : Assignment n → Bool) :
    ∀ (rem : ℕ) (hle : rem ≤ n) (cur : Assignment n),
      (fullDetTreeAux f rem hle cur).depth = rem
  | 0, _, _ => rfl
  | rem + 1, hle, cur => by
    simp only [fullDetTreeAux, depth, fullDetTreeAux_depth f rem (by omega), max_self]
    omega

/-- The canonical full-query deterministic decision tree of depth `n` computing `f`. -/
def fullDetTree {n : ℕ} (f : Assignment n → Bool) : DetTree n :=
  fullDetTreeAux f n (le_refl n) (fun _ => false)

/-- `fullDetTree f` computes `f` exactly. -/
theorem fullDetTree_computes {n : ℕ} (f : Assignment n → Bool) :
    (fullDetTree f).Computes f := by
  intro x
  apply fullDetTreeAux_eval
  intro j hj
  omega

/-- `fullDetTree f` has syntactic depth `n`. -/
theorem fullDetTree_depth {n : ℕ} (f : Assignment n → Bool) :
    (fullDetTree f).depth = n :=
  fullDetTreeAux_depth f n (le_refl n) _

end DetTree

/-! ### Adversary Proof of Deterministic Optimality `D(NAND_h) = 2 ^ h` -/

/-- A partial Boolean assignment on `n` coordinates. -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

/-- Left projection of a partial assignment on `2 ^ (h + 1)` leaves. -/
def leftPartial {h : ℕ} (ρ : PartialAssign (2 ^ (h + 1))) : PartialAssign (2 ^ h) :=
  fun i => ρ (leftIdx i)

/-- Right projection of a partial assignment on `2 ^ (h + 1)` leaves. -/
def rightPartial {h : ℕ} (ρ : PartialAssign (2 ^ (h + 1))) : PartialAssign (2 ^ h) :=
  fun i => ρ (rightIdx i)

/-- Compatibility of a total assignment `x` with a partial assignment `ρ`. -/
def Compat {n : ℕ} (ρ : PartialAssign n) (x : Assignment n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, ρ i = some b → x i = b

/-- Recursive adversarial invariant on partial assignments for `NAND_h`:
either both subtrees remain adversarial, or one subtree is completely queried and fixed to
`true` while the other remains adversarial. -/
def NandAdv : ∀ h : ℕ, PartialAssign (2 ^ h) → Prop
  | 0, ρ => ρ ⟨0, by decide⟩ = none
  | h + 1, ρ =>
      (NandAdv h (leftPartial ρ) ∧ NandAdv h (rightPartial ρ)) ∨
      ((∀ i, leftPartial ρ i ≠ none) ∧
        (∃ xL, Compat (leftPartial ρ) xL ∧ nandEval h xL = true) ∧
        NandAdv h (rightPartial ρ)) ∨
      ((∀ i, rightPartial ρ i ≠ none) ∧
        (∃ xR, Compat (rightPartial ρ) xR ∧ nandEval h xR = true) ∧
        NandAdv h (leftPartial ρ))

/-- The all-unqueried partial assignment satisfies `NandAdv h`. -/
theorem nandAdv_empty : ∀ h : ℕ, NandAdv h (fun _ => none)
  | 0 => rfl
  | h + 1 => Or.inl ⟨nandAdv_empty h, nandAdv_empty h⟩

/-- Compatibility with `ρ` splits into compatibility with `leftPartial ρ` and `rightPartial ρ`. -/
theorem compat_combineHalves {h : ℕ} {ρ : PartialAssign (2 ^ (h + 1))}
    {xL xR : Assignment (2 ^ h)} (hL : Compat (leftPartial ρ) xL)
    (hR : Compat (rightPartial ρ) xR) : Compat ρ (combineHalves xL xR) := by
  intro i b hρ
  by_cases hlt : i.val < 2 ^ h
  · have hEq : i = leftIdx ⟨i.val, hlt⟩ := Fin.ext rfl
    rw [hEq] at hρ ⊢
    simpa [combineHalves, leftIdx, hlt] using hL ⟨i.val, hlt⟩ b hρ
  · have hsub : i.val - 2 ^ h < 2 ^ h := by
      have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
      have hi : i.val < 2 ^ (h + 1) := i.isLt
      omega
    have hEq : i = rightIdx ⟨i.val - 2 ^ h, hsub⟩ := by
      apply Fin.ext; dsimp [rightIdx]; omega
    rw [hEq] at hρ ⊢
    have hnot : ¬ ((i.val - 2 ^ h) + 2 ^ h < 2 ^ h) := by omega
    have hgoal : combineHalves xL xR (rightIdx ⟨i.val - 2 ^ h, hsub⟩) =
        xR ⟨i.val - 2 ^ h, hsub⟩ := by
      have := congrFun (rightHalf_combineHalves xL xR) ⟨i.val - 2 ^ h, hsub⟩
      exact this
    rw [hgoal]
    exact hR ⟨i.val - 2 ^ h, hsub⟩ b hρ

/-- Any adversarial partial assignment admits completions evaluating to both `false` and `true`. -/
theorem nandAdv_both_values : ∀ {h : ℕ} {ρ : PartialAssign (2 ^ h)},
    NandAdv h ρ →
    (∃ x₀, Compat ρ x₀ ∧ nandEval h x₀ = false) ∧
    (∃ x₁, Compat ρ x₁ ∧ nandEval h x₁ = true)
  | 0, ρ, hAdv => by
    constructor
    · refine ⟨fun _ => false, ?_, rfl⟩
      intro i b hρ
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi
      rw [hAdv] at hρ
      cases hρ
    · refine ⟨fun _ => true, ?_, rfl⟩
      intro i b hρ
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi
      rw [hAdv] at hρ
      cases hρ
  | h + 1, ρ, hAdv => by
    rcases hAdv with ⟨hL, hR⟩ | ⟨_, ⟨xL, hxL, hvL⟩, hR⟩ | ⟨_, ⟨xR, hxR, hvR⟩, hL⟩
    · obtain ⟨⟨xL0, hcL0, hvL0⟩, ⟨xL1, hcL1, hvL1⟩⟩ := nandAdv_both_values hL
      obtain ⟨⟨xR0, hcR0, hvR0⟩, ⟨xR1, hcR1, hvR1⟩⟩ := nandAdv_both_values hR
      exact ⟨⟨combineHalves xL1 xR1, compat_combineHalves hcL1 hcR1, by simp [hvL1, hvR1]⟩,
             ⟨combineHalves xL0 xR0, compat_combineHalves hcL0 hcR0, by simp [hvL0, hvR0]⟩⟩
    · obtain ⟨⟨xR0, hcR0, hvR0⟩, ⟨xR1, hcR1, hvR1⟩⟩ := nandAdv_both_values hR
      exact ⟨⟨combineHalves xL xR1, compat_combineHalves hxL hcR1, by simp [hvL, hvR1]⟩,
             ⟨combineHalves xL xR0, compat_combineHalves hxL hcR0, by simp [hvL, hvR0]⟩⟩
    · obtain ⟨⟨xL0, hcL0, hvL0⟩, ⟨xL1, hcL1, hvL1⟩⟩ := nandAdv_both_values hL
      exact ⟨⟨combineHalves xL1 xR, compat_combineHalves hcL1 hxR, by simp [hvL1, hvR]⟩,
             ⟨combineHalves xL0 xR, compat_combineHalves hcL0 hxR, by simp [hvL0, hvR]⟩⟩

/-- Updating a left-half coordinate updates `leftPartial` and leaves `rightPartial` unchanged. -/
theorem leftPartial_update_left {h : ℕ} (ρ : PartialAssign (2 ^ (h + 1)))
    (iL : Fin (2 ^ h)) (v : Option Bool) :
    leftPartial (Function.update ρ (leftIdx iL) v) = Function.update (leftPartial ρ) iL v := by
  funext j
  by_cases hji : j = iL
  · subst hji; simp [leftPartial]
  · have hne : leftIdx j ≠ leftIdx iL := fun h => hji (leftIdx_injective h)
    simp [leftPartial, hji, hne]

/-- Updating a left-half coordinate does not alter `rightPartial`. -/
theorem rightPartial_update_left {h : ℕ} (ρ : PartialAssign (2 ^ (h + 1)))
    (iL : Fin (2 ^ h)) (v : Option Bool) :
    rightPartial (Function.update ρ (leftIdx iL) v) = rightPartial ρ := by
  funext j
  have hne : rightIdx j ≠ leftIdx iL := Ne.symm (leftIdx_ne_rightIdx iL j)
  simp [rightPartial, hne]

/-- Updating a right-half coordinate updates `rightPartial` and leaves `leftPartial` unchanged. -/
theorem rightPartial_update_right {h : ℕ} (ρ : PartialAssign (2 ^ (h + 1)))
    (iR : Fin (2 ^ h)) (v : Option Bool) :
    rightPartial (Function.update ρ (rightIdx iR) v) = Function.update (rightPartial ρ) iR v := by
  funext j
  by_cases hji : j = iR
  · subst hji; simp [rightPartial]
  · have hne : rightIdx j ≠ rightIdx iR := fun h => hji (rightIdx_injective h)
    simp [rightPartial, hji, hne]

/-- Updating a right-half coordinate does not alter `leftPartial`. -/
theorem leftPartial_update_right {h : ℕ} (ρ : PartialAssign (2 ^ (h + 1)))
    (iR : Fin (2 ^ h)) (v : Option Bool) :
    leftPartial (Function.update ρ (rightIdx iR) v) = leftPartial ρ := by
  funext j
  have hne : leftIdx j ≠ rightIdx iR := leftIdx_ne_rightIdx j iR
  simp [leftPartial, hne]

/-- Adversary step lemma: if `NandAdv h ρ` holds and at least two coordinates remain unqueried
(`ρ i = none` and `∃ j ≠ i, ρ j = none`), there exists a Boolean reply `b` preserving `NandAdv`. -/
theorem nandAdv_step : ∀ {h : ℕ} {ρ : PartialAssign (2 ^ h)} {i : Fin (2 ^ h)},
    NandAdv h ρ → ρ i = none → (∃ j : Fin (2 ^ h), j ≠ i ∧ ρ j = none) →
    ∃ b : Bool, NandAdv h (Function.update ρ i (some b))
  | 0, ρ, i, _, _, ⟨j, hji, _⟩ => by
    exfalso
    exact hji (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  | h + 1, ρ, i, hAdv, hiNone, ⟨j, hji, hjNone⟩ => by
    have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
    by_cases hilt : i.val < 2 ^ h
    · -- `i` lies in the left half
      let iL : Fin (2 ^ h) := ⟨i.val, hilt⟩
      have hiEq : i = leftIdx iL := Fin.ext rfl
      rw [hiEq] at hiNone hji ⊢
      rcases hAdv with ⟨hL, hR⟩ | ⟨hLfull, _, _⟩ | ⟨hRfull, hRtrue, hL⟩
      · by_cases hOtherL : ∃ jL : Fin (2 ^ h), jL ≠ iL ∧ leftPartial ρ jL = none
        · obtain ⟨b, hb⟩ := nandAdv_step hL hiNone hOtherL
          refine ⟨b, Or.inl ⟨?_, ?_⟩⟩
          · rw [leftPartial_update_left]; exact hb
          · rw [rightPartial_update_left]; exact hR
        · push Not at hOtherL
          obtain ⟨_, ⟨xL, hcL, hvL⟩⟩ := nandAdv_both_values hL
          refine ⟨xL iL, Or.inr (Or.inl ⟨?_, ⟨xL, ?_, hvL⟩, ?_⟩)⟩
          · intro k
            rw [leftPartial_update_left]
            by_cases hk : k = iL
            · subst hk; simp
            · rw [Function.update_of_ne hk]; exact hOtherL k hk
          · intro k b hkb
            rw [leftPartial_update_left] at hkb
            by_cases hk : k = iL
            · subst hk
              rw [Function.update_self] at hkb
              exact Option.some.inj hkb
            · rw [Function.update_of_ne hk] at hkb; exact hcL k b hkb
          · rw [rightPartial_update_left]; exact hR
      · exact absurd hiNone (hLfull iL)
      · have hjlt : j.val < 2 ^ h := by
          by_contra hjge
          have hsub : j.val - 2 ^ h < 2 ^ h := by
            have := j.isLt; omega
          have hjEq : j = rightIdx ⟨j.val - 2 ^ h, hsub⟩ := by
            apply Fin.ext; dsimp [rightIdx]; omega
          rw [hjEq] at hjNone
          exact hRfull ⟨j.val - 2 ^ h, hsub⟩ hjNone
        let jL : Fin (2 ^ h) := ⟨j.val, hjlt⟩
        have hjLne : jL ≠ iL := fun heq => hji (Fin.ext (by
          have hval : jL.val = iL.val := congrArg Fin.val heq
          exact hval))
        have hjLnone : leftPartial ρ jL = none := hjNone
        obtain ⟨b, hb⟩ := nandAdv_step hL hiNone ⟨jL, hjLne, hjLnone⟩
        refine ⟨b, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩
        · rw [rightPartial_update_left]; exact hRfull
        · rw [rightPartial_update_left]; exact hRtrue
        · rw [leftPartial_update_left]; exact hb
    · -- `i` lies in the right half
      have hisub : i.val - 2 ^ h < 2 ^ h := by
        have := i.isLt; omega
      let iR : Fin (2 ^ h) := ⟨i.val - 2 ^ h, hisub⟩
      have hiEq : i = rightIdx iR := by apply Fin.ext; dsimp [rightIdx, iR]; omega
      rw [hiEq] at hiNone hji ⊢
      rcases hAdv with ⟨hL, hR⟩ | ⟨hLfull, hLtrue, hR⟩ | ⟨hRfull, _, _⟩
      · by_cases hOtherR : ∃ jR : Fin (2 ^ h), jR ≠ iR ∧ rightPartial ρ jR = none
        · obtain ⟨b, hb⟩ := nandAdv_step hR hiNone hOtherR
          refine ⟨b, Or.inl ⟨?_, ?_⟩⟩
          · rw [leftPartial_update_right]; exact hL
          · rw [rightPartial_update_right]; exact hb
        · push Not at hOtherR
          obtain ⟨_, ⟨xR, hcR, hvR⟩⟩ := nandAdv_both_values hR
          refine ⟨xR iR, Or.inr (Or.inr ⟨?_, ⟨xR, ?_, hvR⟩, ?_⟩)⟩
          · intro k
            rw [rightPartial_update_right]
            by_cases hk : k = iR
            · subst hk; simp
            · rw [Function.update_of_ne hk]; exact hOtherR k hk
          · intro k b hkb
            rw [rightPartial_update_right] at hkb
            by_cases hk : k = iR
            · subst hk
              rw [Function.update_self] at hkb
              exact Option.some.inj hkb
            · rw [Function.update_of_ne hk] at hkb; exact hcR k b hkb
          · rw [leftPartial_update_right]; exact hL
      · have hjge : ¬ (j.val < 2 ^ h) := by
          intro hjlt
          have hjEq : j = leftIdx ⟨j.val, hjlt⟩ := Fin.ext rfl
          rw [hjEq] at hjNone
          exact hLfull ⟨j.val, hjlt⟩ hjNone
        have hjsub : j.val - 2 ^ h < 2 ^ h := by
          have := j.isLt; omega
        let jR : Fin (2 ^ h) := ⟨j.val - 2 ^ h, hjsub⟩
        have hjEq : j = rightIdx jR := by apply Fin.ext; dsimp [rightIdx, jR]; omega
        have hjRne : jR ≠ iR := fun heq => hji (by rw [hjEq, heq])
        have hjRnone : rightPartial ρ jR = none := by rw [hjEq] at hjNone; exact hjNone
        obtain ⟨b, hb⟩ := nandAdv_step hR hiNone ⟨jR, hjRne, hjRnone⟩
        refine ⟨b, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
        · rw [leftPartial_update_right]; exact hLfull
        · rw [leftPartial_update_right]; exact hLtrue
        · rw [rightPartial_update_right]; exact hb
      · exact absurd hiNone (hRfull iR)

/-- Induction on `t`: from any adversarial partial assignment `ρ`, a tree computing `nandEval h`
has a completion `x` compatible with `ρ` on which every unqueried coordinate of `ρ` is queried. -/
theorem det_nand_tree_queries_unqueried {h : ℕ} :
    ∀ (t : DetTree (2 ^ h)) (ρ : PartialAssign (2 ^ h)),
      (∀ x, Compat ρ x → t.eval x = nandEval h x) →
      NandAdv h ρ →
      ∃ x : Assignment (2 ^ h), Compat ρ x ∧ ∀ j : Fin (2 ^ h), ρ j = none → j ∈ t.queriedSet x
  | .leaf v, ρ, hcomp, hAdv => by
    obtain ⟨⟨x₀, hc₀, hv₀⟩, ⟨x₁, hc₁, hv₁⟩⟩ := nandAdv_both_values hAdv
    have h0 := hcomp x₀ hc₀
    have h1 := hcomp x₁ hc₁
    simp only [DetTree.eval] at h0 h1
    rw [hv₀] at h0; rw [hv₁] at h1
    rw [h0] at h1
    cases h1
  | .query i lo hi, ρ, hcomp, hAdv => by
    cases hρi : ρ i with
    | some b =>
      cases b with
      | false =>
        have hcompLo : ∀ x, Compat ρ x → lo.eval x = nandEval h x := by
          intro x hcx
          have hxi : x i = false := hcx i false hρi
          have := hcomp x hcx
          simp [DetTree.eval, hxi] at this
          exact this
        obtain ⟨x, hcx, hq⟩ := det_nand_tree_queries_unqueried lo ρ hcompLo hAdv
        refine ⟨x, hcx, fun j hj => ?_⟩
        have hxi : x i = false := hcx i false hρi
        simp only [DetTree.queriedSet, hxi, Bool.false_eq_true, ↓reduceIte]
        exact Finset.mem_insert_of_mem (hq j hj)
      | true =>
        have hcompHi : ∀ x, Compat ρ x → hi.eval x = nandEval h x := by
          intro x hcx
          have hxi : x i = true := hcx i true hρi
          have := hcomp x hcx
          simp [DetTree.eval, hxi] at this
          exact this
        obtain ⟨x, hcx, hq⟩ := det_nand_tree_queries_unqueried hi ρ hcompHi hAdv
        refine ⟨x, hcx, fun j hj => ?_⟩
        have hxi : x i = true := hcx i true hρi
        simp only [DetTree.queriedSet, hxi, ↓reduceIte]
        exact Finset.mem_insert_of_mem (hq j hj)
    | none =>
      by_cases hOther : ∃ j : Fin (2 ^ h), j ≠ i ∧ ρ j = none
      · obtain ⟨b, hAdv'⟩ := nandAdv_step hAdv hρi hOther
        let ρ' := Function.update ρ i (some b)
        have hcompat_sub : ∀ x, Compat ρ' x → Compat ρ x := by
          intro x hcx j c hρj
          by_cases hji : j = i
          · subst hji; rw [hρi] at hρj; cases hρj
          · exact hcx j c (by simp [ρ', hji, hρj])
        have hx_i : ∀ x, Compat ρ' x → x i = b :=
          fun x hcx => hcx i b (by simp [ρ'])
        cases b with
        | false =>
          have hcompLo : ∀ x, Compat ρ' x → lo.eval x = nandEval h x := by
            intro x hcx
            have := hcomp x (hcompat_sub x hcx)
            simp [DetTree.eval, hx_i x hcx] at this
            exact this
          obtain ⟨x, hcx, hq⟩ := det_nand_tree_queries_unqueried lo ρ' hcompLo hAdv'
          refine ⟨x, hcompat_sub x hcx, fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; simp [DetTree.queriedSet]
          · have hxi : x i = false := hx_i x hcx
            simp only [DetTree.queriedSet, hxi, Bool.false_eq_true, ↓reduceIte]
            exact Finset.mem_insert_of_mem (hq j (by simp [ρ', hji, hj]))
        | true =>
          have hcompHi : ∀ x, Compat ρ' x → hi.eval x = nandEval h x := by
            intro x hcx
            have := hcomp x (hcompat_sub x hcx)
            simp [DetTree.eval, hx_i x hcx] at this
            exact this
          obtain ⟨x, hcx, hq⟩ := det_nand_tree_queries_unqueried hi ρ' hcompHi hAdv'
          refine ⟨x, hcompat_sub x hcx, fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; simp [DetTree.queriedSet]
          · have hxi : x i = true := hx_i x hcx
            simp only [DetTree.queriedSet, hxi, ↓reduceIte]
            exact Finset.mem_insert_of_mem (hq j (by simp [ρ', hji, hj]))
      · push Not at hOther
        obtain ⟨⟨x₀, hc₀, _⟩, _⟩ := nandAdv_both_values hAdv
        refine ⟨x₀, hc₀, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [DetTree.queriedSet]
        · exact absurd hj (hOther j hji)

/-- **Deterministic Optimality (`D(NAND_h) = 2 ^ h`):**
Every deterministic decision tree computing `nandEval h` queries all `2 ^ h` leaves on some input,
so its worst-case cost and syntactic depth are at least `2 ^ h`, matching `fullDetTree`. -/
theorem det_nand_tree_eq_leaves (h : ℕ) :
    (∀ t : DetTree (2 ^ h), t.Computes (nandEval h) →
      (∃ x : Assignment (2 ^ h), t.queriedSet x = Finset.univ ∧ 2 ^ h ≤ t.cost x) ∧
      2 ^ h ≤ t.worstCost ∧ 2 ^ h ≤ t.depth) ∧
    (∃ t : DetTree (2 ^ h), t.Computes (nandEval h) ∧ t.depth = 2 ^ h ∧ t.worstCost ≤ 2 ^ h) := by
  constructor
  · intro t ht
    obtain ⟨x, _, hq⟩ :=
      det_nand_tree_queries_unqueried t (fun _ => none) (fun x _ => ht x) (nandAdv_empty h)
    have huniv : t.queriedSet x = Finset.univ := by
      ext j
      simp [hq j rfl]
    have hcost : 2 ^ h ≤ t.cost x := by
      have hle := DetTree.card_queriedSet_le_cost t x
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hworst : 2 ^ h ≤ t.worstCost := hcost.trans (t.cost_le_worstCost x)
    have hdepth : 2 ^ h ≤ t.depth := hworst.trans t.worstCost_le_depth
    exact ⟨⟨x, huniv, hcost⟩, hworst, hdepth⟩
  · refine ⟨DetTree.fullDetTree (nandEval h), DetTree.fullDetTree_computes _,
      DetTree.fullDetTree_depth _, ?_⟩
    exact (DetTree.worstCost_le_depth _).trans_eq (DetTree.fullDetTree_depth (nandEval h))

/-! ## Section 4: Input Distributions, Randomized Decision Trees, and Yao's Minimax -/

/-- A finite probability distribution on Boolean assignments `Assignment n`. -/
structure InputDist (n : ℕ) where
  -- Probability mass of each input `x : Assignment n`.
  prob : Assignment n → ℝ
  -- Nonnegativity of probability masses.
  nonneg : ∀ x, 0 ≤ prob x
  -- Total probability mass equals `1`.
  sum_one : ∑ x : Assignment n, prob x = 1

/-- Expected query cost of a deterministic decision tree `t` under input distribution `μ`. -/
def DetTree.expCost {n : ℕ} (t : DetTree n) (μ : InputDist n) : ℝ :=
  ∑ x : Assignment n, μ.prob x * (t.cost x : ℝ)

/-- Distributional error probability of deterministic tree `t` for `f` under `μ`. -/
def DetTree.errProb {n : ℕ} (t : DetTree n) (μ : InputDist n) (f : Assignment n → Bool) : ℝ :=
  ∑ x : Assignment n, if t.eval x ≠ f x then μ.prob x else 0

/-- Error probability of a deterministic tree is nonnegative. -/
theorem DetTree.errProb_nonneg {n : ℕ} (t : DetTree n) (μ : InputDist n)
    (f : Assignment n → Bool) : 0 ≤ t.errProb μ f := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact μ.nonneg x
  · exact le_rfl

/-- An exact deterministic tree has zero error probability under any distribution `μ`. -/
theorem DetTree.errProb_eq_zero_of_computes {n : ℕ} {t : DetTree n} {f : Assignment n → Bool}
    (ht : t.Computes f) (μ : InputDist n) : t.errProb μ f = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  simp [ht x]

/-- Expected query cost of any deterministic tree is nonnegative. -/
theorem DetTree.expCost_nonneg {n : ℕ} (t : DetTree n) (μ : InputDist n) :
    0 ≤ t.expCost μ := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (μ.nonneg x) (Nat.cast_nonneg _)

/-- A finitely supported randomized Boolean decision tree (distribution over `DetTree n`). -/
structure RandTree (n : ℕ) where
  -- Number of deterministic trees in the support.
  k : ℕ
  -- Probability weight assigned to each deterministic tree.
  weight : Fin k → ℝ
  -- The underlying deterministic trees.
  tree : Fin k → DetTree n
  -- Nonnegativity of weights.
  nonneg : ∀ i, 0 ≤ weight i
  -- Weights sum to `1`.
  sum_one : ∑ i : Fin k, weight i = 1

namespace RandTree

/-- Expected query cost of randomized decision tree `R` on fixed input `x`. -/
def expCost {n : ℕ} (R : RandTree n) (x : Assignment n) : ℝ :=
  ∑ i : Fin R.k, R.weight i * ((R.tree i).cost x : ℝ)

/-- Worst-case expected query cost of `R` across all inputs `x : Assignment n`. -/
noncomputable def worstExpCost {n : ℕ} (R : RandTree n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Assignment n => R.expCost x)

/-- Pointwise expected cost is bounded by `worstExpCost`. -/
theorem expCost_le_worstExpCost {n : ℕ} (R : RandTree n) (x : Assignment n) :
    R.expCost x ≤ R.worstExpCost :=
  Finset.le_sup' (f := fun y : Assignment n => R.expCost y) (Finset.mem_univ x)

/-- `worstExpCost ≤ C` iff every input has expected cost at most `C`. -/
theorem worstExpCost_le_iff {n : ℕ} (R : RandTree n) (C : ℝ) :
    R.worstExpCost ≤ C ↔ ∀ x : Assignment n, R.expCost x ≤ C := by
  constructor
  · intro h x; exact (R.expCost_le_worstExpCost x).trans h
  · intro h; exact Finset.sup'_le _ _ fun x _ => h x

/-- `worstExpCost` is achieved by at least one input `x`. -/
theorem exists_expCost_eq_worstExpCost {n : ℕ} (R : RandTree n) :
    ∃ x : Assignment n, R.expCost x = R.worstExpCost := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => R.expCost y)
  exact ⟨x, hx.symm⟩

/-- Pointwise error probability of randomized tree `R` for `f` on input `x`. -/
def errProbAt {n : ℕ} (R : RandTree n) (f : Assignment n → Bool) (x : Assignment n) : ℝ :=
  ∑ i : Fin R.k, if (R.tree i).eval x ≠ f x then R.weight i else 0

/-- Zero-error (Las Vegas) randomized tree: every positive-weight branch computes `f` exactly. -/
def IsZeroError {n : ℕ} (R : RandTree n) (f : Assignment n → Bool) : Prop :=
  ∀ i : Fin R.k, 0 < R.weight i → (R.tree i).Computes f

/-- Bounded-error (Monte Carlo) randomized tree with error probability at most `ε` on every input. -/
def HasErrorAtMost {n : ℕ} (R : RandTree n) (f : Assignment n → Bool) (ε : ℝ) : Prop :=
  ∀ x : Assignment n, R.errProbAt f x ≤ ε

/-- Every zero-error randomized tree has error probability `0` on every input. -/
theorem hasErrorAtMost_zero_of_isZeroError {n : ℕ} {R : RandTree n} {f : Assignment n → Bool}
    (hR : R.IsZeroError f) : R.HasErrorAtMost f 0 := by
  intro x
  have hzero : R.errProbAt f x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hne
    · by_contra hne0
      have hpos : 0 < R.weight i := lt_of_le_of_ne (R.nonneg i) (Ne.symm hne0)
      exact hne (hR i hpos x)
    · rfl
  linarith

/-- Fubini swap for expected query cost: averaging `R.expCost` over `μ` equals averaging
`(R.tree i).expCost μ` over `R.weight`. -/
theorem sum_prob_expCost_eq_sum_weight {n : ℕ} (R : RandTree n) (μ : InputDist n) :
    ∑ x : Assignment n, μ.prob x * R.expCost x =
    ∑ i : Fin R.k, R.weight i * (R.tree i).expCost μ := by
  simp only [expCost, DetTree.expCost, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Fubini swap for error probability: averaging `R.errProbAt f` over `μ` equals averaging
`(R.tree i).errProb μ f` over `R.weight`. -/
theorem sum_prob_errProbAt_eq_sum_weight {n : ℕ} (R : RandTree n) (μ : InputDist n)
    (f : Assignment n → Bool) :
    ∑ x : Assignment n, μ.prob x * R.errProbAt f x =
    ∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ f := by
  simp only [errProbAt, DetTree.errProb, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- Expected cost under any distribution `μ` is bounded by `R.worstExpCost`. -/
theorem sum_prob_expCost_le_worstExpCost {n : ℕ} (R : RandTree n) (μ : InputDist n) :
    ∑ x : Assignment n, μ.prob x * R.expCost x ≤ R.worstExpCost := by
  calc ∑ x : Assignment n, μ.prob x * R.expCost x
      ≤ ∑ x : Assignment n, μ.prob x * R.worstExpCost := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (R.expCost_le_worstExpCost x) (μ.nonneg x)
    _ = (∑ x : Assignment n, μ.prob x) * R.worstExpCost := by rw [← Finset.sum_mul]
    _ = R.worstExpCost := by rw [μ.sum_one, one_mul]

/-- **Yao's Minimax Principle (Zero-Error / Las Vegas Lower-Bound Direction):**
If every exact deterministic tree computing `f` has expected cost at least `C` under `μ`,
then every zero-error randomized tree computing `f` has worst-case expected cost at least `C`. -/
theorem yao_minimax_zero_error {n : ℕ} (f : Assignment n → Bool) (μ : InputDist n) (C : ℝ)
    (hdet : ∀ t : DetTree n, t.Computes f → C ≤ t.expCost μ)
    (R : RandTree n) (hR : R.IsZeroError f) :
    C ≤ R.worstExpCost := by
  calc C = (∑ i : Fin R.k, R.weight i) * C := by rw [R.sum_one, one_mul]
    _ = ∑ i : Fin R.k, R.weight i * C := by rw [Finset.sum_mul]
    _ ≤ ∑ i : Fin R.k, R.weight i * (R.tree i).expCost μ := by
        apply Finset.sum_le_sum
        intro i _
        rcases eq_or_lt_of_le (R.nonneg i) with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (hdet (R.tree i) (hR i hpos)) (le_of_lt hpos)
    _ = ∑ x : Assignment n, μ.prob x * R.expCost x :=
        (R.sum_prob_expCost_eq_sum_weight μ).symm
    _ ≤ R.worstExpCost := R.sum_prob_expCost_le_worstExpCost μ

/-- **Yao's Minimax Principle (Lossless Paired-Distribution Affine Error Form):**
If every deterministic tree `t` satisfies `(1 - err_{μ₀}(t) - err_{μ₁}(t)) * L ≤ expCost_μ(t)`
for a nonnegative lower bound `L` and target distribution `μ`, then every `ε`-bounded-error
randomized tree `R` satisfies `(1 - 2 * ε) * L ≤ R.worstExpCost`. -/
theorem yao_minimax_two_dist_error {n : ℕ} (f : Assignment n → Bool)
    (μ μ₀ μ₁ : InputDist n) (L ε : ℝ) (hL : 0 ≤ L)
    (hdet : ∀ t : DetTree n,
      (1 - t.errProb μ₀ f - t.errProb μ₁ f) * L ≤ t.expCost μ)
    (R : RandTree n) (hR : R.HasErrorAtMost f ε) :
    (1 - 2 * ε) * L ≤ R.worstExpCost := by
  have herr : ∀ ν : InputDist n, ∑ i : Fin R.k, R.weight i * (R.tree i).errProb ν f ≤ ε := by
    intro ν
    rw [← R.sum_prob_errProbAt_eq_sum_weight ν f]
    calc ∑ x : Assignment n, ν.prob x * R.errProbAt f x
        ≤ ∑ x : Assignment n, ν.prob x * ε :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hR x) (ν.nonneg x)
      _ = (∑ x : Assignment n, ν.prob x) * ε := by rw [← Finset.sum_mul]
      _ = ε := by rw [ν.sum_one, one_mul]
  have herr0 := herr μ₀
  have herr1 := herr μ₁
  have hsum :
      (1 - (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₀ f) -
           (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₁ f)) * L ≤
      ∑ i : Fin R.k, R.weight i * (R.tree i).expCost μ := by
    have hlhs :
        (1 - (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₀ f) -
             (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₁ f)) * L =
        ∑ i : Fin R.k, R.weight i * ((1 - (R.tree i).errProb μ₀ f - (R.tree i).errProb μ₁ f) * L) := by
      have h1 : (1 : ℝ) = ∑ i : Fin R.k, R.weight i := R.sum_one.symm
      calc (1 - (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₀ f) -
                (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₁ f)) * L
          = ((∑ i : Fin R.k, R.weight i) -
              (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₀ f) -
              (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₁ f)) * L := by rw [h1]
        _ = (∑ i : Fin R.k, (R.weight i - R.weight i * (R.tree i).errProb μ₀ f -
              R.weight i * (R.tree i).errProb μ₁ f)) * L := by
            simp only [Finset.sum_sub_distrib]
        _ = ∑ i : Fin R.k, R.weight i * ((1 - (R.tree i).errProb μ₀ f -
              (R.tree i).errProb μ₁ f) * L) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
    rw [hlhs]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hdet (R.tree i)) (R.nonneg i)
  have h1 : (1 - 2 * ε) * L ≤
      (1 - (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₀ f) -
           (∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ₁ f)) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  calc (1 - 2 * ε) * L
      ≤ ∑ i : Fin R.k, R.weight i * (R.tree i).expCost μ := h1.trans hsum
    _ = ∑ x : Assignment n, μ.prob x * R.expCost x :=
        (R.sum_prob_expCost_eq_sum_weight μ).symm
    _ ≤ R.worstExpCost := R.sum_prob_expCost_le_worstExpCost μ

/-- **Yao's Minimax Principle (Classic Markov Bounded-Error Lower Bound):**
If every deterministic tree `t` with distributional error `≤ 2 * ε` under `μ` has expected cost at
least `C` (`C ≥ 0`), then any `ε`-error randomized tree `R` has `R.worstExpCost ≥ C / 2`. -/
theorem yao_minimax_bounded_error_markov {n : ℕ} (f : Assignment n → Bool) (μ : InputDist n)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hdet : ∀ t : DetTree n, t.errProb μ f ≤ 2 * ε → C ≤ t.expCost μ)
    (R : RandTree n) (hR : R.HasErrorAtMost f ε) :
    C / 2 ≤ R.worstExpCost := by
  let good : Finset (Fin R.k) := Finset.univ.filter (fun i => (R.tree i).errProb μ f ≤ 2 * ε)
  let bad : Finset (Fin R.k) := Finset.univ.filter (fun i => ¬ ((R.tree i).errProb μ f ≤ 2 * ε))
  have hpart : ∑ i ∈ good, R.weight i + ∑ i ∈ bad, R.weight i = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, R.sum_one]
  have hbad_le : ∑ i ∈ bad, R.weight i ≤ 1 / 2 := by
    by_cases hε0 : ε = 0
    · subst hε0
      have herr_zero : ∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ f ≤ 0 := by
        rw [← R.sum_prob_errProbAt_eq_sum_weight μ f]
        calc ∑ x : Assignment n, μ.prob x * R.errProbAt f x
            ≤ ∑ x : Assignment n, μ.prob x * 0 :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hR x) (μ.nonneg x)
          _ = 0 := by simp
      have hbad0 : ∑ i ∈ bad, R.weight i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hgt : 0 < (R.tree i).errProb μ f := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, not_le] at hi
          exact hi
        have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin R.k)),
            0 ≤ R.weight j * (R.tree j).errProb μ f :=
          fun j _ => mul_nonneg (R.nonneg j) ((R.tree j).errProb_nonneg μ f)
        have hterm_le : R.weight i * (R.tree i).errProb μ f ≤ 0 :=
          (Finset.single_le_sum hterm_nonneg (Finset.mem_univ i)).trans herr_zero
        have hterm_ge : 0 ≤ R.weight i * (R.tree i).errProb μ f := hterm_nonneg i (Finset.mem_univ i)
        have hprod0 : R.weight i * (R.tree i).errProb μ f = 0 := le_antisymm hterm_le hterm_ge
        exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hgt)
      linarith
    · have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      have herr_le : ∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ f ≤ ε := by
        rw [← R.sum_prob_errProbAt_eq_sum_weight μ f]
        calc ∑ x : Assignment n, μ.prob x * R.errProbAt f x
            ≤ ∑ x : Assignment n, μ.prob x * ε :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hR x) (μ.nonneg x)
          _ = (∑ x : Assignment n, μ.prob x) * ε := by rw [← Finset.sum_mul]
          _ = ε := by rw [μ.sum_one, one_mul]
      have hmarkov : (2 * ε) * (∑ i ∈ bad, R.weight i) ≤ ε := by
        calc (2 * ε) * (∑ i ∈ bad, R.weight i)
            = ∑ i ∈ bad, R.weight i * (2 * ε) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ ∑ i ∈ bad, R.weight i * (R.tree i).errProb μ f := by
              apply Finset.sum_le_sum
              intro i hi
              simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
              exact mul_le_mul_of_nonneg_left (le_of_lt hi) (R.nonneg i)
          _ ≤ ∑ i : Fin R.k, R.weight i * (R.tree i).errProb μ f :=
              Finset.sum_le_univ_sum_of_nonneg fun i =>
                mul_nonneg (R.nonneg i) ((R.tree i).errProb_nonneg μ f)
          _ ≤ ε := herr_le
      nlinarith
  have hgood_ge : 1 / 2 ≤ ∑ i ∈ good, R.weight i := by linarith
  calc C / 2 = (1 / 2) * C := by ring
    _ ≤ (∑ i ∈ good, R.weight i) * C := mul_le_mul_of_nonneg_right hgood_ge hC
    _ = ∑ i ∈ good, R.weight i * C := by rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ good, R.weight i * (R.tree i).expCost μ := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact mul_le_mul_of_nonneg_left (hdet (R.tree i) hi) (R.nonneg i)
    _ ≤ ∑ i : Fin R.k, R.weight i * (R.tree i).expCost μ :=
        Finset.sum_le_univ_sum_of_nonneg fun i =>
          mul_nonneg (R.nonneg i) ((R.tree i).expCost_nonneg μ)
    _ = ∑ x : Assignment n, μ.prob x * R.expCost x :=
        (R.sum_prob_expCost_eq_sum_weight μ).symm
    _ ≤ R.worstExpCost := R.sum_prob_expCost_le_worstExpCost μ

end RandTree

end PNP.SW86GameTreeDecisionCore
