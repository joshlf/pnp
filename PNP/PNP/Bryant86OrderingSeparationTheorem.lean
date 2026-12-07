/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore

/-!
# Bryant (`1986`, `1991`) Variable-Ordering Separation & Order-Independent Exponential Lower Bounds

This module formalizes the two landmark ROBDD complexity separation theorems of Randal E. Bryant
(1986, 1991) together with kernel-verified concrete witnesses for `n = 2, 3, 4`:

1. **Flagship Theorem 3 — Exponential `2^n` Variable-Ordering Sensitivity (Bryant 1986):**
   For the `2n`-variable inner-product disjunction
   `innerProd n (x_0, ..., x_{n-1}, y_0, ..., y_{n-1}) = ⋁_{i < n} (x_i ∧ y_i)`:
   - Under the **interleaved ordering** `interleavedOrder n` (`x_0, y_0, ..., x_{n-1}, y_{n-1}`),
     `goodInnerProdROBDD n` is an explicit reduced ROBDD computing `innerProd n` of linear size
     `≤ 2 * n + 2` (`≤ 3 * n + 2`) (`bryant86_good_order_linear`).
   - Under the **separated ordering** `separatedOrder n` (`x_0, ..., x_{n-1}, y_0, ..., y_{n-1}`),
     every well-ordered OBDD (hence every ROBDD) computing `innerProd n` has exponential size
     `≥ 2 ^ n` (`bryant86_bad_order_exponential`).
2. **Flagship Theorem 4 — Order-Independent Exponential ROBDD Lower Bounds (Bryant 1991):**
   - For Bryant's verbatim **Hidden Weighted Bit** function `hwb n` (`x_{w(x) - 1}` for `w(x) ≥ 1`,
     `false` for `w(x) = 0`), under **every** variable ordering `π : Equiv.Perm (Fin n)`, every
     well-ordered OBDD (hence ROBDD) computing `hwb n` satisfies:
     - `Nat.choose (n / 5) (n / 10) ≤ G.size` (`bryant91_hwb_choose_lb`) and hence
       `2 ^ (n / 5) ≤ (n / 5 + 1) * G.size` (`bryant91_hwb_div_lb`), AND
     - `2 ^ (n / 6) ≤ G.size` (`bryant91_hwb_exp_lb`, denominator-free for all `n : Nat`).
   - For the 1-bit-shifted Hidden Weighted Bit `shiftedHWB n` (`x_{(w(x_{1..n-1}) + x_0 · ⌊n/2⌋) % n}`),
     under **every** variable ordering `π : Equiv.Perm (Fin n)`, every well-ordered OBDD (hence
     ROBDD) computing `shiftedHWB n` satisfies the denominator-free bound
     **`2 ^ (n / 5) ≤ G.size`** (`bryant86_order_independent_exp_lb`) for every `n : Nat`.
3. **Kernel-Verified Concrete Witnesses (`n = 2, 3, 4`):**
   Executable `rfl`/`decide` witnesses verifying `reduceOBDD`, `bddApply`, `bddRestrict`,
   `bddSatCount` (`4^n - 3^n = 7, 37, 175`), and exact good-vs-bad ordering ROBDD sizes
   (`6` vs `8` at `n = 2`, `8` vs `16` at `n = 3`, `10` vs `32` at `n = 4`).
-/

namespace PNP.Bryant86OrderingSeparationTheorem

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore

/-! ## Section 1: Inner-Product Function & Good vs. Bad Variable Orderings -/

/-- The `2 * n`-variable inner-product disjunction `⋁_{i < n} (x_i ∧ y_i)`, where `x_i` is
variable `i` and `y_i` is variable `n + i`. -/
def innerProd (n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  (List.finRange n).any fun i => z ⟨i.val, by omega⟩ && z ⟨n + i.val, by omega⟩

/-- Exact existential characterization of `innerProd n z = true`. -/
theorem innerProd_eq_true_iff (n : Nat) (z : Fin (2 * n) → Bool) :
    innerProd n z = true ↔ ∃ i : Fin n, z ⟨i.val, by omega⟩ = true ∧ z ⟨n + i.val, by omega⟩ = true := by
  unfold innerProd
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]

/-- Interleaved variable ordering `(x_0, y_0, x_1, y_1, ..., x_{n-1}, y_{n-1})`:
level `2 * i` tests `x_i` (`i`) and level `2 * i + 1` tests `y_i` (`n + i`). -/
def interleavedOrder (n : Nat) : Equiv.Perm (Fin (2 * n)) where
  toFun k :=
    if k.val % 2 = 0 then ⟨k.val / 2, by omega⟩ else ⟨n + k.val / 2, by omega⟩
  invFun j :=
    if h : j.val < n then ⟨2 * j.val, by omega⟩ else ⟨2 * (j.val - n) + 1, by omega⟩
  left_inv k := by
    apply Fin.ext
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have hlt : k.val / 2 < n := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceIte]
      have hge : ¬ (n + k.val / 2 < n) := by omega
      simp only [hge, ↓reduceDIte]
      omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.val < n
    · simp only [h, ↓reduceDIte]
      have hev : (2 * j.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hodd : (2 * (j.val - n) + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      omega

/-- Separated variable ordering `(x_0, ..., x_{n-1}, y_0, ..., y_{n-1})`. -/
def separatedOrder (n : Nat) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.refl (Fin (2 * n))

/-- `interleavedOrder n` assigns `x_i` (`i < n`) rank `2 * i`. -/
@[simp] theorem interleavedOrder_symm_x (n : Nat) (i : Fin n) :
    ((interleavedOrder n).symm ⟨i.val, by omega⟩).val = 2 * i.val := by
  simp [interleavedOrder, i.isLt]

/-- `interleavedOrder n` assigns `y_i` (`n + i`) rank `2 * i + 1`. -/
@[simp] theorem interleavedOrder_symm_y (n : Nat) (i : Fin n) :
    ((interleavedOrder n).symm ⟨n + i.val, by omega⟩).val = 2 * i.val + 1 := by
  have hge : ¬ (n + i.val < n) := by omega
  simp [interleavedOrder, hge]

/-! ## Section 2: Explicit Linear-Size ROBDD for `innerProd n` under `interleavedOrder n` -/

/-- Builds the `2 * k` internal nodes for the bottom `k` variable pairs of `innerProd n`
(from pair `n - 1` up to pair `n - k`). -/
def goodInnerProdPairs (n : Nat) : (k : Nat) → k ≤ n → List (BDDNode (2 * n))
  | 0, _ => [.sink false, .sink true]
  | k + 1, hk =>
    let prev := goodInnerProdPairs n k (by omega)
    let tailIdx := if k = 0 then 0 else 2 * k + 1
    let i := n - 1 - k
    let yNode : BDDNode (2 * n) := .branch ⟨n + i, by omega⟩ tailIdx 1
    let xNode : BDDNode (2 * n) := .branch ⟨i, by omega⟩ tailIdx (2 * k + 2)
    prev ++ [yNode, xNode]

/-- Explicit linear-size ROBDD for `innerProd n` under `interleavedOrder n`:
size `1` for `n = 0`, and exact size `2 * n + 2` for `n ≥ 1`. -/
def goodInnerProdROBDD (n : Nat) : OBDD (2 * n) :=
  match n with
  | 0 => OBDD.const 0 false
  | n' + 1 => ⟨goodInnerProdPairs (n' + 1) (n' + 1) (Nat.le_refl _), 2 * (n' + 1) + 1⟩

/-- Length of `goodInnerProdPairs n k hk` is `2 * k + 2`. -/
theorem goodInnerProdPairs_length (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (goodInnerProdPairs n k hk).length = 2 * k + 2
  | 0, _ => rfl
  | k + 1, hk => by
    unfold goodInnerProdPairs
    rw [List.length_append, goodInnerProdPairs_length n k (by omega)]
    simp; omega

/-- Size of `goodInnerProdROBDD n` is `≤ 2 * n + 2`. -/
theorem goodInnerProdROBDD_size_le (n : Nat) : (goodInnerProdROBDD n).size ≤ 2 * n + 2 := by
  cases n with
  | zero => decide
  | succ n' =>
    unfold goodInnerProdROBDD OBDD.size
    rw [goodInnerProdPairs_length]

/-- Exact size of `goodInnerProdROBDD (n + 1)` is `2 * (n + 1) + 2`. -/
theorem goodInnerProdROBDD_size_succ (n : Nat) :
    (goodInnerProdROBDD (n + 1)).size = 2 * (n + 1) + 2 :=
  goodInnerProdPairs_length (n + 1) (n + 1) (Nat.le_refl _)

/-- Entry `0` of `goodInnerProdPairs n k hk` is `.sink false`. -/
theorem goodInnerProdPairs_get0 (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (goodInnerProdPairs n k hk)[0]? = some (.sink false)
  | 0, _ => rfl
  | k + 1, hk => by
    unfold goodInnerProdPairs
    have h0 : 0 < (goodInnerProdPairs n k (by omega)).length := by
      rw [goodInnerProdPairs_length]; omega
    rw [List.getElem?_append_left h0]
    exact goodInnerProdPairs_get0 n k (by omega)

/-- Entry `1` of `goodInnerProdPairs n k hk` is `.sink true`. -/
theorem goodInnerProdPairs_get1 (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (goodInnerProdPairs n k hk)[1]? = some (.sink true)
  | 0, _ => rfl
  | k + 1, hk => by
    unfold goodInnerProdPairs
    have h1 : 1 < (goodInnerProdPairs n k (by omega)).length := by
      rw [goodInnerProdPairs_length]; omega
    rw [List.getElem?_append_left h1]
    exact goodInnerProdPairs_get1 n k (by omega)

/-- Entry `2 * j + 2` (`j < k`) of `goodInnerProdPairs n k hk` is the `Y_{n - 1 - j}` node. -/
theorem goodInnerProdPairs_getY (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (j : Nat) (hj : j < k),
      (goodInnerProdPairs n k hk)[2 * j + 2]? =
        some (.branch ⟨n + (n - 1 - j), by omega⟩ (if j = 0 then 0 else 2 * j + 1) 1)
  | 0, _, _, hj => by omega
  | k + 1, hk, j, hj => by
    unfold goodInnerProdPairs
    by_cases hjk : j < k
    · have hlt : 2 * j + 2 < (goodInnerProdPairs n k (by omega)).length := by
        rw [goodInnerProdPairs_length]; omega
      rw [List.getElem?_append_left hlt]
      exact goodInnerProdPairs_getY n k (by omega) j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hlen : (goodInnerProdPairs n j (by omega)).length = 2 * j + 2 :=
        goodInnerProdPairs_length n j (by omega)
      rw [List.getElem?_append_right (by omega), hlen]
      simp

/-- Entry `2 * j + 3` (`j < k`) of `goodInnerProdPairs n k hk` is the `X_{n - 1 - j}` node. -/
theorem goodInnerProdPairs_getX (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (j : Nat) (hj : j < k),
      (goodInnerProdPairs n k hk)[2 * j + 3]? =
        some (.branch ⟨n - 1 - j, by omega⟩ (if j = 0 then 0 else 2 * j + 1) (2 * j + 2))
  | 0, _, _, hj => by omega
  | k + 1, hk, j, hj => by
    unfold goodInnerProdPairs
    by_cases hjk : j < k
    · have hlt : 2 * j + 3 < (goodInnerProdPairs n k (by omega)).length := by
        rw [goodInnerProdPairs_length]; omega
      rw [List.getElem?_append_left hlt]
      exact goodInnerProdPairs_getX n k (by omega) j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hlen : (goodInnerProdPairs n j (by omega)).length = 2 * j + 2 :=
        goodInnerProdPairs_length n j (by omega)
      rw [List.getElem?_append_right (by omega), hlen]
      have hsub : 2 * j + 3 - (2 * j + 2) = 1 := by omega
      simp [hsub]

/-- `goodInnerProdPairs n n` is strictly well-ordered under `interleavedOrder n`. -/
theorem goodInnerProdPairs_wellOrderedNodes (n : Nat) :
    WellOrderedNodes (interleavedOrder n) (goodInnerProdPairs n n (Nat.le_refl n)) := by
  intro u hu v lo hi hnd
  have hlen := goodInnerProdPairs_length n n (Nat.le_refl n)
  have hu_lt : u < 2 * n + 2 := hlen ▸ hu
  have hget : (goodInnerProdPairs n n (Nat.le_refl n))[u]? = some (.branch v lo hi) := by
    rw [List.getElem?_eq_getElem hu, hnd]
  match u with
  | 0 =>
    rw [goodInnerProdPairs_get0] at hget; cases hget
  | 1 =>
    rw [goodInnerProdPairs_get1] at hget; cases hget
  | u' + 2 =>
    set j := u' / 2
    have hj : j < n := by omega
    by_cases hev : u' % 2 = 0
    · have hu_eq : u' + 2 = 2 * j + 2 := by omega
      rw [hu_eq, goodInnerProdPairs_getY n n (Nat.le_refl n) j hj] at hget
      have hbr := Option.some.inj hget
      cases hbr
      refine ⟨by rw [hlen]; split <;> omega, by rw [hlen]; omega, ?_, ?_⟩
      · have hv_rk : ((interleavedOrder n).symm ⟨n + (n - 1 - j), by omega⟩).val =
            2 * (n - 1 - j) + 1 :=
          interleavedOrder_symm_y n ⟨n - 1 - j, by omega⟩
        rw [hv_rk]
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte, idxRank, goodInnerProdPairs_get0, nodeRank]
          omega
        · simp only [hj0, ↓reduceIte]
          have hidx : 2 * j + 1 = 2 * (j - 1) + 3 := by omega
          rw [hidx]
          unfold idxRank
          rw [goodInnerProdPairs_getX n n (Nat.le_refl n) (j - 1) (by omega)]
          simp only [nodeRank]
          have hrx : ((interleavedOrder n).symm ⟨n - 1 - (j - 1), by omega⟩).val =
              2 * (n - 1 - (j - 1)) :=
            interleavedOrder_symm_x n ⟨n - 1 - (j - 1), by omega⟩
          rw [hrx]
          omega
      · have hv_rk : ((interleavedOrder n).symm ⟨n + (n - 1 - j), by omega⟩).val =
            2 * (n - 1 - j) + 1 :=
          interleavedOrder_symm_y n ⟨n - 1 - j, by omega⟩
        rw [hv_rk]
        simp only [idxRank, goodInnerProdPairs_get1, nodeRank]
        omega
    · have hu_eq : u' + 2 = 2 * j + 3 := by omega
      rw [hu_eq, goodInnerProdPairs_getX n n (Nat.le_refl n) j hj] at hget
      have hbr := Option.some.inj hget
      cases hbr
      refine ⟨by rw [hlen]; split <;> omega, by rw [hlen]; omega, ?_, ?_⟩
      · have hv_rk : ((interleavedOrder n).symm ⟨n - 1 - j, by omega⟩).val = 2 * (n - 1 - j) :=
          interleavedOrder_symm_x n ⟨n - 1 - j, by omega⟩
        rw [hv_rk]
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte, idxRank, goodInnerProdPairs_get0, nodeRank]
          omega
        · simp only [hj0, ↓reduceIte]
          have hidx : 2 * j + 1 = 2 * (j - 1) + 3 := by omega
          rw [hidx]
          unfold idxRank
          rw [goodInnerProdPairs_getX n n (Nat.le_refl n) (j - 1) (by omega)]
          simp only [nodeRank]
          have hrx : ((interleavedOrder n).symm ⟨n - 1 - (j - 1), by omega⟩).val =
              2 * (n - 1 - (j - 1)) :=
            interleavedOrder_symm_x n ⟨n - 1 - (j - 1), by omega⟩
          rw [hrx]
          omega
      · have hv_rk : ((interleavedOrder n).symm ⟨n - 1 - j, by omega⟩).val = 2 * (n - 1 - j) :=
          interleavedOrder_symm_x n ⟨n - 1 - j, by omega⟩
        rw [hv_rk]
        unfold idxRank
        rw [goodInnerProdPairs_getY n n (Nat.le_refl n) j hj]
        simp only [nodeRank]
        have hry : ((interleavedOrder n).symm ⟨n + (n - 1 - j), by omega⟩).val =
            2 * (n - 1 - j) + 1 :=
          interleavedOrder_symm_y n ⟨n - 1 - j, by omega⟩
        rw [hry]
        omega

/-- Every `goodInnerProdROBDD n` is fully reduced (`IsReduced (interleavedOrder n)`). -/
theorem goodInnerProdROBDD_isReduced (n : Nat) :
    IsReduced (interleavedOrder n) (goodInnerProdROBDD n) := by
  cases n with
  | zero => exact isReduced_const (interleavedOrder 0) false
  | succ n' =>
    set m := n' + 1
    have hlen := goodInnerProdPairs_length m m (Nat.le_refl m)
    have hwo : WellOrdered (interleavedOrder m) (goodInnerProdROBDD m) :=
      ⟨by change 2 * m + 1 < (goodInnerProdPairs m m (Nat.le_refl m)).length; rw [hlen]; omega,
       goodInnerProdPairs_wellOrderedNodes m⟩
    have hreachX : ∀ d : Nat, d < m →
        Reachable (goodInnerProdPairs m m (Nat.le_refl m)) (2 * m + 1) (2 * (m - 1 - d) + 3) := by
      intro d
      induction d with
      | zero =>
        intro _
        have heq : 2 * (m - 1 - 0) + 3 = 2 * m + 1 := by omega
        rw [heq]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hj : m - 1 - d < m := by omega
        have hne : m - 1 - d ≠ 0 := by omega
        have hget := goodInnerProdPairs_getX m m (Nat.le_refl m) (m - 1 - d) hj
        simp only [hne, ↓reduceIte] at hget
        have hlo : 2 * (m - 1 - d) + 1 = 2 * (m - 1 - (d + 1)) + 3 := by omega
        rw [hlo] at hget
        exact hprev.tail (Step.lo hget)
    have hallReach : AllReachable (goodInnerProdROBDD m) := by
      intro u hu
      change Reachable (goodInnerProdPairs m m (Nat.le_refl m)) (2 * m + 1) u
      have hu_lt : u < 2 * m + 2 := by
        change u < (goodInnerProdPairs m m (Nat.le_refl m)).length at hu; rw [hlen] at hu; exact hu
      have hX0 : Reachable (goodInnerProdPairs m m (Nat.le_refl m)) (2 * m + 1) 3 := by
        have h := hreachX (m - 1) (by omega)
        have heq : 2 * (m - 1 - (m - 1)) + 3 = 3 := by omega
        rwa [heq] at h
      match u with
      | 0 =>
        have hget := goodInnerProdPairs_getX m m (Nat.le_refl m) 0 (by omega)
        simp only [↓reduceIte] at hget
        exact hX0.tail (Step.lo hget)
      | 1 =>
        have hgetX := goodInnerProdPairs_getX m m (Nat.le_refl m) 0 (by omega)
        have hgetY := goodInnerProdPairs_getY m m (Nat.le_refl m) 0 (by omega)
        simp only [↓reduceIte] at hgetX hgetY
        exact (hX0.tail (Step.hi hgetX)).tail (Step.hi hgetY)
      | u' + 2 =>
        set j := u' / 2
        have hj : j < m := by omega
        have hXj : Reachable (goodInnerProdPairs m m (Nat.le_refl m)) (2 * m + 1) (2 * j + 3) := by
          have h := hreachX (m - 1 - j) (by omega)
          have heq : m - 1 - (m - 1 - j) = j := by omega
          rwa [heq] at h
        by_cases hev : u' % 2 = 0
        · have hu_eq : u' + 2 = 2 * j + 2 := by omega
          rw [hu_eq]
          have hget := goodInnerProdPairs_getX m m (Nat.le_refl m) j hj
          exact hXj.tail (Step.hi hget)
        · have hu_eq : u' + 2 = 2 * j + 3 := by omega
          rw [hu_eq]
          exact hXj
    have hnr : NoRedundant (goodInnerProdROBDD m).nodes := by
      intro u hu v lo hi hnd
      have hu_lt : u < 2 * m + 2 := hlen ▸ hu
      have hget : (goodInnerProdPairs m m (Nat.le_refl m))[u]? = some (.branch v lo hi) := by
        change (goodInnerProdROBDD m).nodes[u]? = some (.branch v lo hi)
        rw [List.getElem?_eq_getElem hu, hnd]
      match u with
      | 0 => rw [goodInnerProdPairs_get0] at hget; cases hget
      | 1 => rw [goodInnerProdPairs_get1] at hget; cases hget
      | u' + 2 =>
        set j := u' / 2
        have hj : j < m := by omega
        by_cases hev : u' % 2 = 0
        · have hu_eq : u' + 2 = 2 * j + 2 := by omega
          rw [hu_eq, goodInnerProdPairs_getY m m (Nat.le_refl m) j hj] at hget
          cases Option.some.inj hget
          split <;> omega
        · have hu_eq : u' + 2 = 2 * j + 3 := by omega
          rw [hu_eq, goodInnerProdPairs_getX m m (Nat.le_refl m) j hj] at hget
          cases Option.some.inj hget
          split <;> omega
    have hndup : NoDuplicate (goodInnerProdROBDD m).nodes := by
      intro u w hu hw heq
      have hget_u : (goodInnerProdPairs m m (Nat.le_refl m))[u]? =
          (goodInnerProdPairs m m (Nat.le_refl m))[w]? := by
        change (goodInnerProdROBDD m).nodes[u]? = (goodInnerProdROBDD m).nodes[w]?
        rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hw, heq]
      have hu_lt : u < 2 * m + 2 := hlen ▸ hu
      have hw_lt : w < 2 * m + 2 := hlen ▸ hw
      -- Every index `u < 2 * m + 2` has a unique `idxRank` (except `0` vs `1`, which have distinct sinks)!
      by_cases hu0 : u = 0
      · subst hu0
        rw [goodInnerProdPairs_get0] at hget_u
        match w with
        | 0 => rfl
        | 1 => rw [goodInnerProdPairs_get1] at hget_u; cases hget_u
        | w' + 2 =>
          set j := w' / 2
          by_cases hev : w' % 2 = 0
          · rw [show w' + 2 = 2 * j + 2 by omega, goodInnerProdPairs_getY m m _ j (by omega)] at hget_u
            cases hget_u
          · rw [show w' + 2 = 2 * j + 3 by omega, goodInnerProdPairs_getX m m _ j (by omega)] at hget_u
            cases hget_u
      · by_cases hu1 : u = 1
        · subst hu1
          rw [goodInnerProdPairs_get1] at hget_u
          match w with
          | 0 => rw [goodInnerProdPairs_get0] at hget_u; cases hget_u
          | 1 => rfl
          | w' + 2 =>
            set j := w' / 2
            by_cases hev : w' % 2 = 0
            · rw [show w' + 2 = 2 * j + 2 by omega, goodInnerProdPairs_getY m m _ j (by omega)] at hget_u
              cases hget_u
            · rw [show w' + 2 = 2 * j + 3 by omega, goodInnerProdPairs_getX m m _ j (by omega)] at hget_u
              cases hget_u
        · -- Both `u ≥ 2` and `w ≥ 2`, so their branch variables uniquely identify them!
          have hu2 : 2 ≤ u := by omega
          obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu2
          have hw2 : 2 ≤ w := by
            match w with
            | 0 =>
              rw [goodInnerProdPairs_get0] at hget_u
              set j := u' / 2
              by_cases hev : u' % 2 = 0
              · rw [show u' + 2 = 2 * j + 2 by omega, goodInnerProdPairs_getY m m _ j (by omega)] at hget_u
                cases hget_u
              · rw [show u' + 2 = 2 * j + 3 by omega, goodInnerProdPairs_getX m m _ j (by omega)] at hget_u
                cases hget_u
            | 1 =>
              rw [goodInnerProdPairs_get1] at hget_u
              set j := u' / 2
              by_cases hev : u' % 2 = 0
              · rw [show u' + 2 = 2 * j + 2 by omega, goodInnerProdPairs_getY m m _ j (by omega)] at hget_u
                cases hget_u
              · rw [show u' + 2 = 2 * j + 3 by omega, goodInnerProdPairs_getX m m _ j (by omega)] at hget_u
                cases hget_u
            | _ + 2 => omega
          obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw2
          set ju := u' / 2
          set jw := w' / 2
          by_cases heu : u' % 2 = 0 <;> by_cases hew : w' % 2 = 0
          · rw [show u' + 2 = 2 * ju + 2 by omega, show w' + 2 = 2 * jw + 2 by omega,
                goodInnerProdPairs_getY m m _ ju (by omega),
                goodInnerProdPairs_getY m m _ jw (by omega)] at hget_u
            have hv := congrArg (fun nd => match nd with | .branch v _ _ => v.val | _ => 0)
              (Option.some.inj hget_u)
            dsimp only at hv
            omega
          · rw [show u' + 2 = 2 * ju + 2 by omega, show w' + 2 = 2 * jw + 3 by omega,
                goodInnerProdPairs_getY m m _ ju (by omega),
                goodInnerProdPairs_getX m m _ jw (by omega)] at hget_u
            have hv := congrArg (fun nd => match nd with | .branch v _ _ => v.val | _ => 0)
              (Option.some.inj hget_u)
            dsimp only at hv
            omega
          · rw [show u' + 2 = 2 * ju + 3 by omega, show w' + 2 = 2 * jw + 2 by omega,
                goodInnerProdPairs_getX m m _ ju (by omega),
                goodInnerProdPairs_getY m m _ jw (by omega)] at hget_u
            have hv := congrArg (fun nd => match nd with | .branch v _ _ => v.val | _ => 0)
              (Option.some.inj hget_u)
            dsimp only at hv
            omega
          · rw [show u' + 2 = 2 * ju + 3 by omega, show w' + 2 = 2 * jw + 3 by omega,
                goodInnerProdPairs_getX m m _ ju (by omega),
                goodInnerProdPairs_getX m m _ jw (by omega)] at hget_u
            have hv := congrArg (fun nd => match nd with | .branch v _ _ => v.val | _ => 0)
              (Option.some.inj hget_u)
            dsimp only at hv
            omega
    exact ⟨hwo, hallReach, hnr, hndup⟩

/-- `goodInnerProdROBDD n` computes `innerProd n` on every input `z : Fin (2 * n) → Bool`. -/
theorem goodInnerProdROBDD_eval :
    ∀ (n : Nat) (z : Fin (2 * n) → Bool), evalOBDD (goodInnerProdROBDD n) z = innerProd n z
  | 0, z => by
    simp [goodInnerProdROBDD, innerProd]
  | n' + 1, z => by
    let m := n' + 1
    have hwo := goodInnerProdPairs_wellOrderedNodes m
    have htail : ∀ (j : Nat) (hj : j < m),
        evalNode (goodInnerProdPairs m m (Nat.le_refl m)) (2 * j + 3) z = true ↔
          ∃ i : Fin m, m - 1 - j ≤ i.val ∧
            z ⟨i.val, by omega⟩ = true ∧ z ⟨m + i.val, by omega⟩ = true := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hgetX := goodInnerProdPairs_getX m m (Nat.le_refl m) 0 hj
        have hgetY := goodInnerProdPairs_getY m m (Nat.le_refl m) 0 hj
        simp only [↓reduceIte, Nat.sub_zero] at hgetX hgetY
        rw [evalNode_branch hwo hgetX z]
        have h0 := evalNode_sink (goodInnerProdPairs m m (Nat.le_refl m)) 0 false
          (goodInnerProdPairs_get0 m m (Nat.le_refl m)) z
        have h1 := evalNode_sink (goodInnerProdPairs m m (Nat.le_refl m)) 1 true
          (goodInnerProdPairs_get1 m m (Nat.le_refl m)) z
        rw [evalNode_branch hwo hgetY z, h0, h1]
        constructor
        · intro h
          cases hx : z ⟨m - 1, by omega⟩ <;> simp [hx] at h
          cases hy : z ⟨m + (m - 1), by omega⟩ <;> simp [hy] at h
          exact ⟨⟨m - 1, by omega⟩, Nat.le_refl _, hx, hy⟩
        · rintro ⟨i, hge, hx, hy⟩
          have hi : i.val = m - 1 := by omega
          have hx' : z ⟨m - 1, by omega⟩ = true := by
            have heq : (⟨m - 1, by omega⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ := Fin.ext hi.symm
            rw [heq]; exact hx
          have hy' : z ⟨m + (m - 1), by omega⟩ = true := by
            have heq : (⟨m + (m - 1), by omega⟩ : Fin (2 * m)) = ⟨m + i.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq]; exact hy
          simp [hx', hy']
      | succ j ih =>
        intro hj
        have hgetX := goodInnerProdPairs_getX m m (Nat.le_refl m) (j + 1) hj
        have hgetY := goodInnerProdPairs_getY m m (Nat.le_refl m) (j + 1) hj
        have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
        simp only [hne, ↓reduceIte] at hgetX hgetY
        have hprev_idx : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
        rw [hprev_idx] at hgetX hgetY
        rw [evalNode_branch hwo hgetX z, evalNode_branch hwo hgetY z]
        have h1 := evalNode_sink (goodInnerProdPairs m m (Nat.le_refl m)) 1 true
          (goodInnerProdPairs_get1 m m (Nat.le_refl m)) z
        rw [h1]
        have hih := ih (by omega)
        constructor
        · intro h
          by_cases hx : z ⟨m - 1 - (j + 1), by omega⟩ = true
          · simp only [hx, ↓reduceIte] at h
            by_cases hy : z ⟨m + (m - 1 - (j + 1)), by omega⟩ = true
            · exact ⟨⟨m - 1 - (j + 1), by omega⟩, Nat.le_refl _, hx, hy⟩
            · simp only [hy] at h
              obtain ⟨i, hge, hxi, hyi⟩ := hih.mp h
              exact ⟨i, by omega, hxi, hyi⟩
          · simp only [hx] at h
            obtain ⟨i, hge, hxi, hyi⟩ := hih.mp h
            exact ⟨i, by omega, hxi, hyi⟩
        · rintro ⟨i, hge, hxi, hyi⟩
          by_cases hi : i.val = m - 1 - (j + 1)
          · have hx' : z ⟨m - 1 - (j + 1), by omega⟩ = true := by
              have heq : (⟨m - 1 - (j + 1), by omega⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ :=
                Fin.ext hi.symm
              rw [heq]; exact hxi
            have hy' : z ⟨m + (m - 1 - (j + 1)), by omega⟩ = true := by
              have heq : (⟨m + (m - 1 - (j + 1)), by omega⟩ : Fin (2 * m)) =
                  ⟨m + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq]; exact hyi
            simp [hx', hy']
          · have hge' : m - 1 - j ≤ i.val := by omega
            have hrec := hih.mpr ⟨i, hge', hxi, hyi⟩
            cases z ⟨m - 1 - (j + 1), by omega⟩
            · simp [hrec]
            · cases z ⟨m + (m - 1 - (j + 1)), by omega⟩ <;> simp [hrec]
    apply Bool.eq_iff_iff.mpr
    rw [innerProd_eq_true_iff]
    have hroot := htail (m - 1) (by omega)
    have hr_idx : 2 * (m - 1) + 3 = 2 * m + 1 := by omega
    rw [hr_idx] at hroot
    have heval_eq : evalOBDD (goodInnerProdROBDD m) z =
        evalNode (goodInnerProdPairs m m (Nat.le_refl m)) (2 * m + 1) z := rfl
    change evalOBDD (goodInnerProdROBDD m) z = true ↔ _
    rw [heval_eq, hroot]
    constructor
    · rintro ⟨i, _, hx, hy⟩; exact ⟨i, hx, hy⟩
    · rintro ⟨i, hx, hy⟩; exact ⟨i, by omega, hx, hy⟩

/-- **Flagship Theorem 3a (Good Variable Ordering — Exact Linear Size `O(n)`):**
Under the interleaved ordering `(x_0, y_0, ..., x_{n-1}, y_{n-1})`, `innerProd n` admits an explicit
reduced ROBDD of size `≤ 2 * n + 2` (and `≤ 3 * n + 2`). -/
theorem bryant86_good_order_linear (n : Nat) :
    ∃ G : OBDD (2 * n),
      IsReduced (interleavedOrder n) G ∧
      (∀ z, evalOBDD G z = innerProd n z) ∧
      G.size ≤ 2 * n + 2 ∧ G.size ≤ 3 * n + 2 :=
  ⟨goodInnerProdROBDD n, goodInnerProdROBDD_isReduced n, goodInnerProdROBDD_eval n,
   goodInnerProdROBDD_size_le n, Nat.le_trans (goodInnerProdROBDD_size_le n) (by omega)⟩

/-- **Flagship Theorem 3b (Bad Variable Ordering — Exponential Lower Bound `≥ 2 ^ n`):**
Under the separated ordering `(x_0, ..., x_{n-1}, y_0, ..., y_{n-1})`, every well-ordered OBDD
(and in particular every ROBDD) computing `innerProd n` has at least `2 ^ n` vertices. -/
theorem bryant86_bad_order_exponential (n : Nat) (G : OBDD (2 * n))
    (hwo : WellOrdered (separatedOrder n) G)
    (heval : ∀ z, evalOBDD G z = innerProd n z) :
    2 ^ n ≤ G.size := by
  classical
  have hfool := obdd_size_ge_fooling_set hwo (k := n) (by omega) (Finset.univ : Finset (Fin n → Bool))
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  apply hfool
  intro α _ β _ hne heq
  have hex : ∃ i : Fin n, α i ≠ β i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  let z : Fin (2 * n) → Bool := fun j => decide (j.val = n + i.val)
  have hval := congrFun heq z
  unfold cofactor at hval
  rw [heval, heval] at hval
  have hα : innerProd n (patchPrefix (separatedOrder n) n α z) = α i := by
    apply Bool.eq_iff_iff.mpr
    rw [innerProd_eq_true_iff]
    constructor
    · rintro ⟨j, hxj, hyj⟩
      have hge : ¬ (j.val + n < n) := by omega
      have hy_val : patchPrefix (separatedOrder n) n α z ⟨n + j.val, by omega⟩ =
          decide (n + j.val = n + i.val) := by
        simp [patchPrefix, separatedOrder, show ¬ (n + j.val < n) by omega, z]
      rw [hy_val, decide_eq_true_eq] at hyj
      have hji : j = i := Fin.ext (by omega)
      subst hji
      simpa [patchPrefix, separatedOrder, j.isLt] using hxj
    · intro hαi
      refine ⟨i, ?_, ?_⟩
      · simpa [patchPrefix, separatedOrder, i.isLt] using hαi
      · simp [patchPrefix, separatedOrder, show ¬ (n + i.val < n) by omega, z]
  have hβ : innerProd n (patchPrefix (separatedOrder n) n β z) = β i := by
    apply Bool.eq_iff_iff.mpr
    rw [innerProd_eq_true_iff]
    constructor
    · rintro ⟨j, hxj, hyj⟩
      have hy_val : patchPrefix (separatedOrder n) n β z ⟨n + j.val, by omega⟩ =
          decide (n + j.val = n + i.val) := by
        simp [patchPrefix, separatedOrder, show ¬ (n + j.val < n) by omega, z]
      rw [hy_val, decide_eq_true_eq] at hyj
      have hji : j = i := Fin.ext (by omega)
      subst hji
      simpa [patchPrefix, separatedOrder, j.isLt] using hxj
    · intro hβi
      refine ⟨i, ?_, ?_⟩
      · simpa [patchPrefix, separatedOrder, i.isLt] using hβi
      · simp [patchPrefix, separatedOrder, show ¬ (n + i.val < n) by omega, z]
  rw [hα, hβ] at hval
  exact hi hval

/-- **Flagship Theorem 3 (Bryant 1986, Combined Exponential Variable-Ordering Separation):**
For every `n`, `innerProd n` has a linear-size (`≤ 2 * n + 2`) ROBDD under `interleavedOrder n`
and requires exponential size (`≥ 2 ^ n`) under `separatedOrder n`. -/
theorem bryant86_ordering_separation (n : Nat) :
    (∃ G : OBDD (2 * n),
      IsReduced (interleavedOrder n) G ∧
      (∀ z, evalOBDD G z = innerProd n z) ∧
      G.size ≤ 2 * n + 2) ∧
    (∀ G : OBDD (2 * n),
      WellOrdered (separatedOrder n) G →
      (∀ z, evalOBDD G z = innerProd n z) →
      2 ^ n ≤ G.size) :=
  let h := bryant86_good_order_linear n
  ⟨⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩,
   fun G hwo hev => bryant86_bad_order_exponential n G hwo hev⟩

/-! ## Section 3: Hidden Weighted Bit (`HWB_n`) & Shifted HWB Order-Independent Lower Bounds -/

/-- Hamming weight of an `n`-bit input `x : Fin n → Bool`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

/-- Hamming weight of `x` is at most `n`. -/
theorem hammingWeight_le {n : Nat} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter (fun i : Fin n => x i = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- **Bryant (1991) Hidden Weighted Bit (`HWB_n`):** returns `false` if `w(x) = 0`, and otherwise
returns the `w(x)`-th input bit `x_{w(x) - 1}` (0-indexed). -/
def hwb (n : Nat) (x : Fin n → Bool) : Bool :=
  if h : 0 < hammingWeight x then
    x ⟨hammingWeight x - 1, by have := hammingWeight_le x; omega⟩
  else
    false

/-- Hamming weight of `x` excluding bit `0` (i.e., over `{1, ..., n - 1}`). -/
def tailWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ x i = true)).card

/-- **1-Bit-Shifted Hidden Weighted Bit (`shiftedHWB n`):** uses `x_0` to select shift `0` or
`⌊n / 2⌋` added to the Hamming weight of `x_{1..n-1}` modulo `n`, outputting that bit of `x`. -/
def shiftedHWB (n : Nat) (x : Fin n → Bool) : Bool :=
  if hn : 0 < n then
    let w := tailWeight x
    let shift := if x ⟨0, hn⟩ then n / 2 else 0
    x ⟨(w + shift) % n, Nat.mod_lt _ hn⟩
  else
    false

/-- Indicator assignment of a finset `A : Finset (Fin n)`. -/
def indAssign {n : Nat} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

/-- Hamming weight of `indAssign A` equals `A.card`. -/
theorem hammingWeight_indAssign {n : Nat} (A : Finset (Fin n)) :
    hammingWeight (indAssign A) = A.card := by
  unfold hammingWeight indAssign
  have h : Finset.univ.filter (fun i : Fin n => decide (i ∈ A) = true) = A := by
    ext i; simp
  rw [h]

/-- Prefix set of variables tested before cut `k` under `π`: `L = {j | (π.symm j).val < k}`. -/
def leftVars {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => (π.symm j).val < k)

/-- Suffix set of variables tested at or after cut `k` under `π`: `R = {j | k ≤ (π.symm j).val}`. -/
def rightVars {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => k ≤ (π.symm j).val)

/-- Cardinality of `leftVars π k` is `k` whenever `k ≤ n`. -/
theorem card_leftVars {n : Nat} (π : Equiv.Perm (Fin n)) {k : Nat} (hk : k ≤ n) :
    (leftVars π k).card = k := by
  have hcard : (leftVars π k).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun j hj => (⟨(π.symm j).val,
        (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      have hval : (π.symm j₁).val = (π.symm j₂).val := congrArg (Fin.val : Fin k → Nat) heq
      exact π.symm.injective (Fin.ext hval)
    · intro i _
      refine ⟨π ⟨i.val, by omega⟩, ?_, ?_⟩
      · simp [leftVars, i.isLt]
      · apply Fin.ext; simp
  rw [hcard, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `rightVars π k` is `n - k` whenever `k ≤ n`. -/
theorem card_rightVars {n : Nat} (π : Equiv.Perm (Fin n)) {k : Nat} (hk : k ≤ n) :
    (rightVars π k).card = n - k := by
  have hdisj : Disjoint (leftVars π k) (rightVars π k) := by
    rw [Finset.disjoint_left]
    intro j hl hr
    simp only [leftVars, rightVars, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
    omega
  have hunion : leftVars π k ∪ rightVars π k = Finset.univ := by
    ext j
    simp only [leftVars, rightVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hsum : (leftVars π k).card + (rightVars π k).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_leftVars π hk] at hsum
  omega

/-- Converts a subset `A ⊆ leftVars π k` into a prefix assignment `Fin k → Bool`. -/
def subsetToPrefix {n : Nat} (π : Equiv.Perm (Fin n)) {k : Nat} (hk : k ≤ n)
    (A : Finset (Fin n)) : Fin k → Bool :=
  fun i => decide (π ⟨i.val, by omega⟩ ∈ A)

/-- Patching a suffix `indAssign Y` (`Y ⊆ rightVars π k`) with prefix `subsetToPrefix π hk A`
(`A ⊆ leftVars π k`) yields `indAssign (A ∪ Y)`. -/
theorem patchPrefix_subsetToPrefix {n : Nat} (π : Equiv.Perm (Fin n)) {k : Nat} (hk : k ≤ n)
    {A Y : Finset (Fin n)} (hA : A ⊆ leftVars π k) (hY : Y ⊆ rightVars π k) :
    patchPrefix π k (subsetToPrefix π hk A) (indAssign Y) = indAssign (A ∪ Y) := by
  funext j
  unfold patchPrefix subsetToPrefix indAssign
  by_cases hj : (π.symm j).val < k
  · simp only [hj, ↓reduceDIte]
    have hπ : π ⟨(π.symm j).val, by omega⟩ = j := by
      have : (⟨(π.symm j).val, by omega⟩ : Fin n) = π.symm j := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    rw [hπ]
    have hjY : j ∉ Y := fun hm => by
      have := (Finset.mem_filter.mp (hY hm)).2; omega
    simp [hjY]
  · simp only [hj, ↓reduceDIte]
    have hjA : j ∉ A := fun hm => by
      have := (Finset.mem_filter.mp (hA hm)).2; omega
    simp [hjA]

/-- Generic constant-weight HWB cofactor lower bound: if `T ⊆ leftVars π k` lies inside the
reachable index window `[w₀ - 1, w₀ + (n - k) - 1]` and a family `ℱ` of subsets of `leftVars π k`
all have exact cardinality `w₀` and distinct intersections with `T`, then `ℱ.card ≤ G.size`. -/
theorem hwb_const_weight_family_lb {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = hwb n x)
    {k w₀ : Nat} (hk : k ≤ n) (T : Finset (Fin n))
    (hT_win : ∀ p ∈ T, w₀ ≤ p.val + 1 ∧ p.val + 1 ≤ w₀ + (n - k))
    (ℱ : Finset (Finset (Fin n)))
    (hℱ_sub : ∀ A ∈ ℱ, A ⊆ leftVars π k ∧ A.card = w₀)
    (hℱ_dist : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → ∃ p ∈ T, (p ∈ A) ≠ (p ∈ B)) :
    ℱ.card ≤ G.size := by
  classical
  have hinj_pref : Set.InjOn (subsetToPrefix π hk) ℱ := by
    intro A hA B hB heq
    by_contra hne
    obtain ⟨p, hpT, hpdiff⟩ := hℱ_dist A hA B hB hne
    by_cases hpA : p ∈ A
    · have hpL := (hℱ_sub A hA).1 hpA
      have hp_lt : (π.symm p).val < k := (Finset.mem_filter.mp hpL).2
      have hbit := congrFun heq ⟨(π.symm p).val, hp_lt⟩
      simp only [subsetToPrefix] at hbit
      have hπ : π ⟨(π.symm p).val, by omega⟩ = p := by
        have : (⟨(π.symm p).val, by omega⟩ : Fin n) = π.symm p := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      rw [hπ] at hbit
      have hpB : p ∈ B := of_decide_eq_true (hbit.symm.trans (decide_eq_true hpA))
      exact hpdiff (propext ⟨fun _ => hpB, fun _ => hpA⟩)
    · have hpB : p ∈ B := by
        by_contra hnot
        exact hpdiff (propext ⟨fun h => False.elim (hpA h), fun h => False.elim (hnot h)⟩)
      have hpL := (hℱ_sub B hB).1 hpB
      have hp_lt : (π.symm p).val < k := (Finset.mem_filter.mp hpL).2
      have hbit := congrFun heq ⟨(π.symm p).val, hp_lt⟩
      simp only [subsetToPrefix] at hbit
      have hπ : π ⟨(π.symm p).val, by omega⟩ = p := by
        have : (⟨(π.symm p).val, by omega⟩ : Fin n) = π.symm p := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      rw [hπ] at hbit
      have hpA' : p ∈ A := of_decide_eq_true (hbit.trans (decide_eq_true hpB))
      exact hpA hpA'
  let S := ℱ.image (subsetToPrefix π hk)
  have hScard : S.card = ℱ.card := Finset.card_image_of_injOn hinj_pref
  rw [← hScard]
  apply obdd_size_ge_fooling_set hwo hk S
  intro α hα β hβ hne heq
  rw [Finset.mem_image] at hα hβ
  obtain ⟨A, hA, rfl⟩ := hα
  obtain ⟨B, hB, rfl⟩ := hβ
  have hAB : A ≠ B := fun h => hne (by rw [h])
  obtain ⟨p, hpT, hpdiff⟩ := hℱ_dist A hA B hB hAB
  obtain ⟨hw_le, hw_hi⟩ := hT_win p hpT
  have hs_le : p.val + 1 - w₀ ≤ (rightVars π k).card := by
    rw [card_rightVars π hk]; omega
  obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq hs_le
  have hdisjA : Disjoint A Y := by
    rw [Finset.disjoint_left]
    intro j hjA hjY
    have h1 := (Finset.mem_filter.mp ((hℱ_sub A hA).1 hjA)).2
    have h2 := (Finset.mem_filter.mp (hY_sub hjY)).2
    omega
  have hdisjB : Disjoint B Y := by
    rw [Finset.disjoint_left]
    intro j hjB hjY
    have h1 := (Finset.mem_filter.mp ((hℱ_sub B hB).1 hjB)).2
    have h2 := (Finset.mem_filter.mp (hY_sub hjY)).2
    omega
  have hval := congrFun heq (indAssign Y)
  unfold cofactor at hval
  rw [heval, heval,
      patchPrefix_subsetToPrefix π hk (hℱ_sub A hA).1 hY_sub,
      patchPrefix_subsetToPrefix π hk (hℱ_sub B hB).1 hY_sub] at hval
  have hwA : hammingWeight (indAssign (A ∪ Y)) = p.val + 1 := by
    rw [hammingWeight_indAssign, Finset.card_union_of_disjoint hdisjA, (hℱ_sub A hA).2, hY_card]
    omega
  have hwB : hammingWeight (indAssign (B ∪ Y)) = p.val + 1 := by
    rw [hammingWeight_indAssign, Finset.card_union_of_disjoint hdisjB, (hℱ_sub B hB).2, hY_card]
    omega
  have hpY : p ∉ Y := by
    -- If `p ∈ A ∪ B`, `p ∈ leftVars π k`; if `p ∉ A` and `p ∉ B`, impossible since `(p ∈ A) ≠ (p ∈ B)`.
    intro hpY
    have hpr : k ≤ (π.symm p).val := (Finset.mem_filter.mp (hY_sub hpY)).2
    have hpA : p ∉ A := fun h => by
      have := (Finset.mem_filter.mp ((hℱ_sub A hA).1 h)).2; omega
    have hpB : p ∉ B := fun h => by
      have := (Finset.mem_filter.mp ((hℱ_sub B hB).1 h)).2; omega
    exact hpdiff (propext ⟨fun h => False.elim (hpA h), fun h => False.elim (hpB h)⟩)
  unfold hwb at hval
  have hposA : 0 < hammingWeight (indAssign (A ∪ Y)) := by omega
  have hposB : 0 < hammingWeight (indAssign (B ∪ Y)) := by omega
  simp only [hposA, hposB, ↓reduceDIte] at hval
  have hidxA : (⟨hammingWeight (indAssign (A ∪ Y)) - 1,
      by have := hammingWeight_le (indAssign (A ∪ Y)); omega⟩ : Fin n) = p :=
    Fin.ext (by dsimp only; omega)
  have hidxB : (⟨hammingWeight (indAssign (B ∪ Y)) - 1,
      by have := hammingWeight_le (indAssign (B ∪ Y)); omega⟩ : Fin n) = p :=
    Fin.ext (by dsimp only; omega)
  rw [hidxA, hidxB] at hval
  simp only [indAssign, Finset.mem_union, hpY, or_false] at hval
  exact hpdiff (propext (decide_eq_decide.mp hval))

/-- Helper: two windows `W₁ = [a - 1, a + n - k - 1]` and `W₂ = [k - b - 1, n - b - 1]` cover all
indices in `[a - 1, n - b - 1]` when `2 * k ≤ n + a + b + 1`. -/
theorem two_window_pigeonhole {n k a b : Nat} (hk : k ≤ n) (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hoverlap : 2 * k ≤ n + a + b + 1) (L : Finset (Fin n)) (hL : L.card = k) :
    let W₁ := L.filter (fun p : Fin n => a ≤ p.val + 1 ∧ p.val + 1 ≤ a + (n - k))
    let W₂ := L.filter (fun p : Fin n => k - b ≤ p.val + 1 ∧ p.val + 1 ≤ (k - b) + (n - k))
    k + 1 ≤ W₁.card + W₂.card + (a + b) := by
  classical
  set W₁ := L.filter (fun p : Fin n => a ≤ p.val + 1 ∧ p.val + 1 ≤ a + (n - k))
  set W₂ := L.filter (fun p : Fin n => k - b ≤ p.val + 1 ∧ p.val + 1 ≤ (k - b) + (n - k))
  let OutLow : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => p.val + 1 < a)
  let OutHi : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => n - b < p.val + 1)
  have hsub : L ⊆ W₁ ∪ W₂ ∪ OutLow ∪ OutHi := by
    intro p hp
    simp only [Finset.mem_union, W₁, W₂, OutLow, OutHi, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases h1 : p.val + 1 < a
    · left; right; exact h1
    · by_cases h2 : n - b < p.val + 1
      · right; exact h2
      · left; left
        by_cases h3 : p.val + 1 ≤ a + (n - k)
        · left; exact ⟨hp, by omega, h3⟩
        · right; exact ⟨hp, by omega, by omega⟩
  have hOutLow : OutLow.card ≤ a - 1 := by
    have hsub' : OutLow.image Fin.val ⊆ Finset.range (a - 1) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [OutLow, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_range.mpr (by omega)
    calc OutLow.card = (OutLow.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (a - 1)).card := Finset.card_le_card hsub'
      _ = a - 1 := Finset.card_range _
  have hOutHi : OutHi.card ≤ b := by
    have hsub' : OutHi.image (fun p : Fin n => n - 1 - p.val) ⊆ Finset.range b := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [OutHi, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_range.mpr (by omega)
    have hinj : Function.Injective (fun p : Fin n => n - 1 - p.val) := by
      intro p₁ p₂ heq
      dsimp only at heq
      apply Fin.ext; omega
    calc OutHi.card = (OutHi.image (fun p : Fin n => n - 1 - p.val)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.range b).card := Finset.card_le_card hsub'
      _ = b := Finset.card_range _
  have hle := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (W₁ ∪ W₂ ∪ OutLow) OutHi
  have hu2 := Finset.card_union_le (W₁ ∪ W₂) OutLow
  have hu3 := Finset.card_union_le W₁ W₂
  omega

/-- **Bryant (1991) Order-Independent Binomial Lower Bound for `HWB_n`:**
For EVERY `n : Nat`, EVERY variable ordering `π : Equiv.Perm (Fin n)`, and EVERY well-ordered OBDD
`G` computing `hwb n`, `Nat.choose (n / 5) (n / 10) ≤ G.size`. -/
theorem bryant91_hwb_choose_lb (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = hwb n x) :
    Nat.choose (n / 5) (n / 10) ≤ G.size := by
  classical
  set s := n / 5
  have hs_div : n / 10 = s / 2 := by omega
  rw [hs_div]
  by_cases hs0 : s = 0
  · simp only [hs0, Nat.zero_div, Nat.choose_self]
    exact hwo.size_pos
  · by_cases hs1 : s = 1
    · simp only [hs1]
      exact hwo.size_pos
    · set a := s / 2
      set b := s - a
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      have hab : a + b = s := by omega
      set k := 3 * s - 1
      have hk : k ≤ n := by omega
      have hoverlap : 2 * k ≤ n + a + b + 1 := by omega
      have hLcard := card_leftVars π hk
      have hpig := two_window_pigeonhole hk ha hb hoverlap (leftVars π k) hLcard
      dsimp only at hpig
      set W₁ := (leftVars π k).filter (fun p : Fin n => a ≤ p.val + 1 ∧ p.val + 1 ≤ a + (n - k))
      set W₂ := (leftVars π k).filter
        (fun p : Fin n => k - b ≤ p.val + 1 ∧ p.val + 1 ≤ (k - b) + (n - k))
      have hcases : s ≤ W₁.card ∨ s ≤ W₂.card := by omega
      rcases hcases with hW1 | hW2
      · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hW1
        let ℱ := T.powersetCard a
        have hℱ_card : ℱ.card = Nat.choose s a := by
          rw [Finset.card_powersetCard, hT_card]
        rw [← hℱ_card]
        apply hwb_const_weight_family_lb hwo heval hk T (w₀ := a)
        · intro p hp
          exact (Finset.mem_filter.mp (hT_sub hp)).2
        · intro A hA
          rw [Finset.mem_powersetCard] at hA
          refine ⟨fun x hx => (Finset.mem_filter.mp (hT_sub (hA.1 hx))).1, hA.2⟩
        · intro A hA B hB hne
          rw [Finset.mem_powersetCard] at hA hB
          by_contra hall
          push Not at hall
          apply hne
          ext p
          by_cases hpT : p ∈ T
          · exact iff_of_eq (hall p hpT)
          · exact ⟨fun h => False.elim (hpT (hA.1 h)), fun h => False.elim (hpT (hB.1 h))⟩
      · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hW2
        have hTL : T ⊆ leftVars π k := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).1
        have hrest_card : (leftVars π k \ T).card = k - s := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTL, hLcard, hT_card]
        let B0 := leftVars π k \ T
        let ℱ := (T.powersetCard a).image (fun S => S ∪ B0)
        have hinj : Set.InjOn (fun S => S ∪ B0) (T.powersetCard a) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have hS₁' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)
          have hS₂' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)
          ext p
          by_cases hpT : p ∈ T
          · have hpB0 : p ∉ B0 := fun h => (Finset.mem_sdiff.mp h).2 hpT
            have hm := Finset.ext_iff.mp heq p
            simpa [hpB0] using hm
          · exact ⟨fun h => False.elim (hpT (hS₁'.1 h)), fun h => False.elim (hpT (hS₂'.1 h))⟩
        have hℱ_card : ℱ.card = Nat.choose s a := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hT_card]
        rw [← hℱ_card]
        apply hwb_const_weight_family_lb hwo heval hk T (w₀ := k - b)
        · intro p hp
          exact (Finset.mem_filter.mp (hT_sub hp)).2
        · intro A hA
          rw [Finset.mem_image] at hA
          obtain ⟨S, hS, rfl⟩ := hA
          rw [Finset.mem_powersetCard] at hS
          have hdisj : Disjoint S B0 := by
            rw [Finset.disjoint_left]
            intro p hpS hpB0
            exact (Finset.mem_sdiff.mp hpB0).2 (hS.1 hpS)
          refine ⟨Finset.union_subset (fun x hx => hTL (hS.1 hx)) Finset.sdiff_subset, ?_⟩
          rw [Finset.card_union_of_disjoint hdisj, hS.2, hrest_card]
          omega
        · intro A hA B hB hne
          rw [Finset.mem_image] at hA hB
          obtain ⟨S₁, hS₁, rfl⟩ := hA
          obtain ⟨S₂, hS₂, rfl⟩ := hB
          rw [Finset.mem_powersetCard] at hS₁ hS₂
          have hSneq : S₁ ≠ S₂ := fun h => hne (by rw [h])
          by_contra hall
          push Not at hall
          apply hSneq
          ext p
          by_cases hpT : p ∈ T
          · have hpB0 : p ∉ B0 := fun h => (Finset.mem_sdiff.mp h).2 hpT
            have hm := hall p hpT
            simpa [hpB0] using hm
          · exact ⟨fun h => False.elim (hpT (hS₁.1 h)), fun h => False.elim (hpT (hS₂.1 h))⟩

/-- Corollary matching Bryant (1991) / Wegener (2000): `2 ^ (n / 5) ≤ (n / 5 + 1) * G.size` for
every OBDD computing `hwb n` under every variable ordering `π`. -/
theorem bryant91_hwb_div_lb (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = hwb n x) :
    2 ^ (n / 5) ≤ (n / 5 + 1) * G.size := by
  set s := n / 5
  have hsum : 2 ^ s = ∑ j ∈ Finset.range (s + 1), Nat.choose s j :=
    (Nat.sum_range_choose s).symm
  have hle : ∑ j ∈ Finset.range (s + 1), Nat.choose s j ≤ (s + 1) * Nat.choose s (s / 2) := by
    calc ∑ j ∈ Finset.range (s + 1), Nat.choose s j
        ≤ ∑ _j ∈ Finset.range (s + 1), Nat.choose s (s / 2) := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.choose_le_middle j s
      _ = (s + 1) * Nat.choose s (s / 2) := by simp
  have hchoose := bryant91_hwb_choose_lb n π G hwo heval
  have hs_div : n / 10 = s / 2 := by omega
  rw [hs_div] at hchoose
  calc 2 ^ s ≤ (s + 1) * Nat.choose s (s / 2) := hsum ▸ hle
    _ ≤ (s + 1) * G.size := Nat.mul_le_mul_left (s + 1) hchoose

/-- **Denominator-Free Exponential Lower Bound on Verbatim `HWB_n`:**
For EVERY `n : Nat`, EVERY variable ordering `π : Equiv.Perm (Fin n)`, and EVERY well-ordered OBDD
`G` computing `hwb n`, `2 ^ (n / 6) ≤ G.size`. -/
theorem bryant91_hwb_exp_lb (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = hwb n x) :
    2 ^ (n / 6) ≤ G.size := by
  classical
  set t := n / 6
  by_cases ht0 : t = 0
  · simp only [ht0, pow_zero]
    exact hwo.size_pos
  · have ht1 : 1 ≤ t := by omega
    set k := 4 * t - 1
    have hk : k ≤ n := by omega
    have hoverlap : 2 * k ≤ n + t + t + 1 := by omega
    have hLcard := card_leftVars π hk
    have hpig := two_window_pigeonhole hk ht1 ht1 hoverlap (leftVars π k) hLcard
    dsimp only at hpig
    set W₁ := (leftVars π k).filter (fun p : Fin n => t ≤ p.val + 1 ∧ p.val + 1 ≤ t + (n - k))
    set W₂ := (leftVars π k).filter
      (fun p : Fin n => k - t ≤ p.val + 1 ∧ p.val + 1 ≤ (k - t) + (n - k))
    have hcases : t ≤ W₁.card ∨ t ≤ W₂.card := by omega
    -- Unified padding construction for `(w₀, W)` with `t ≤ W.card`, `w₀ ∈ {t, k - t}`.
    have hpad_lb : ∀ (w₀ : Nat) (W : Finset (Fin n)),
        t ≤ w₀ → w₀ + t ≤ k → t ≤ W.card →
        (∀ p ∈ W, p ∈ leftVars π k ∧ w₀ ≤ p.val + 1 ∧ p.val + 1 ≤ w₀ + (n - k)) →
        2 ^ t ≤ G.size := by
      intro w₀ W hw_lo hw_hi hW_card hW_spec
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hW_card
      have hTL : T ⊆ leftVars π k := fun p hp => (hW_spec p (hT_sub hp)).1
      have hrest : (leftVars π k \ T).card = k - t := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTL, hLcard, hT_card]
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (s := leftVars π k \ T)
        (n := t) (by omega)
      have hrem_card : ((leftVars π k \ T) \ P).card = k - 2 * t := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP_sub, hrest, hP_card]; omega
      obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq
        (s := (leftVars π k \ T) \ P) (n := w₀ - t) (by omega)
      -- For each `S ∈ T.powerset`, choose a padding subset `P_S ⊆ P` of cardinality `t - S.card`.
      have hchooseP : ∀ S : Finset (Fin n), S ∈ T.powerset →
          ∃ PS : Finset (Fin n), PS ⊆ P ∧ PS.card = t - S.card := by
        intro S hS
        have hSc : S.card ≤ t := hT_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)
        exact Finset.exists_subset_card_eq (by omega)
      choose padF hpadF using hchooseP
      let enc : (S : Finset (Fin n)) → S ∈ T.powerset → Finset (Fin n) :=
        fun S hS => S ∪ padF S hS ∪ B0
      let ℱ : Finset (Finset (Fin n)) := T.powerset.attach.image (fun x => enc x.1 x.2)
      have hdisjTP : Disjoint T P := by
        rw [Finset.disjoint_left]
        intro p hpT hpP
        exact (Finset.mem_sdiff.mp (hP_sub hpP)).2 hpT
      have hdisjTB0 : Disjoint T B0 := by
        rw [Finset.disjoint_left]
        intro p hpT hpB0
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hB0_sub hpB0)).1).2 hpT
      have hdisjPB0 : Disjoint P B0 := by
        rw [Finset.disjoint_left]
        intro p hpP hpB0
        exact (Finset.mem_sdiff.mp (hB0_sub hpB0)).2 hpP
      have henc_inter : ∀ (S : Finset (Fin n)) (hS : S ∈ T.powerset) (p : Fin n),
          p ∈ T → (p ∈ enc S hS ↔ p ∈ S) := by
        intro S hS p hpT
        have hpP : p ∉ padF S hS := fun h =>
          Finset.disjoint_left.mp hdisjTP hpT ((hpadF S hS).1 h)
        have hpB0 : p ∉ B0 := fun h => Finset.disjoint_left.mp hdisjTB0 hpT h
        simp [enc, hpP, hpB0]
      have hinj : Set.InjOn (fun x : {S // S ∈ T.powerset} => enc x.1 x.2) T.powerset.attach := by
        intro x _ y _ heq
        dsimp only at heq
        apply Subtype.ext
        ext p
        by_cases hpT : p ∈ T
        · rw [← henc_inter x.1 x.2 p hpT, ← henc_inter y.1 y.2 p hpT, heq]
        · exact ⟨fun h => False.elim (hpT (Finset.mem_powerset.mp x.2 h)),
                 fun h => False.elim (hpT (Finset.mem_powerset.mp y.2 h))⟩
      have hℱ_card : ℱ.card = 2 ^ t := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_powerset, hT_card]
      rw [← hℱ_card]
      apply hwb_const_weight_family_lb hwo heval hk T (w₀ := w₀)
      · intro p hp
        exact (hW_spec p (hT_sub hp)).2
      · intro A hA
        rw [Finset.mem_image] at hA
        obtain ⟨⟨S, hS⟩, _, rfl⟩ := hA
        have hSsub : S ⊆ T := Finset.mem_powerset.mp hS
        have hSP : Disjoint S (padF S hS) := hdisjTP.mono hSsub (hpadF S hS).1
        have hSP_B0 : Disjoint (S ∪ padF S hS) B0 :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hSsub hdisjTB0,
            Finset.disjoint_of_subset_left (hpadF S hS).1 hdisjPB0⟩
        refine ⟨?_, ?_⟩
        · refine Finset.union_subset (Finset.union_subset (fun x hx => hTL (hSsub hx))
            (fun x hx => (Finset.mem_sdiff.mp (hP_sub ((hpadF S hS).1 hx))).1))
            (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hB0_sub hx)).1).1)
        · dsimp only [enc]
          rw [Finset.card_union_of_disjoint hSP_B0, Finset.card_union_of_disjoint hSP,
              (hpadF S hS).2, hB0_card]
          have hSc : S.card ≤ t := hT_card ▸ Finset.card_le_card hSsub
          omega
      · intro A hA B hB hne
        rw [Finset.mem_image] at hA hB
        obtain ⟨⟨S₁, hS₁⟩, _, rfl⟩ := hA
        obtain ⟨⟨S₂, hS₂⟩, _, rfl⟩ := hB
        have hSneq : S₁ ≠ S₂ := fun h => hne (by subst h; rfl)
        by_contra hall
        push Not at hall
        apply hSneq
        ext p
        by_cases hpT : p ∈ T
        · have hm := hall p hpT
          rw [henc_inter S₁ hS₁ p hpT, henc_inter S₂ hS₂ p hpT] at hm
          exact iff_of_eq hm
        · exact ⟨fun h => False.elim (hpT (Finset.mem_powerset.mp hS₁ h)),
                 fun h => False.elim (hpT (Finset.mem_powerset.mp hS₂ h))⟩
    rcases hcases with hW1 | hW2
    · exact hpad_lb t W₁ (Nat.le_refl t) (by omega) hW1
        (fun p hp => let h := Finset.mem_filter.mp hp; ⟨h.1, h.2.1, h.2.2⟩)
    · exact hpad_lb (k - t) W₂ (by omega) (by omega) hW2
        (fun p hp => let h := Finset.mem_filter.mp hp; ⟨h.1, h.2.1, h.2.2⟩)

/-- **Flagship Theorem 4 (Order-Independent Exponential `2 ^ (n / 5)` ROBDD Lower Bound):**
For EVERY `n : Nat`, EVERY variable ordering `π : Equiv.Perm (Fin n)`, and EVERY well-ordered OBDD
(hence ROBDD) `G` computing `shiftedHWB n`, `2 ^ (n / 5) ≤ G.size`. -/
theorem bryant86_order_independent_exp_lb (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = shiftedHWB n x) :
    2 ^ (n / 5) ≤ G.size := by
  classical
  set t := n / 5
  by_cases ht0 : t = 0
  · simp only [ht0, pow_zero]
    exact hwo.size_pos
  · by_cases ht1 : t = 1
    · -- `5 ≤ n < 10`: `2 ^ 1 = 2 ≤ G.size` since `shiftedHWB n` is non-constant!
      rw [ht1, pow_one]
      have hn : 0 < n := by omega
      have hfalse : evalOBDD G (fun _ => false) = false := by
        rw [heval]; simp [shiftedHWB, hn]
      have htrue : evalOBDD G (fun _ => true) = true := by
        rw [heval]; simp [shiftedHWB, hn]
      by_contra hlt
      have hsize1 : G.size = 1 := by have := hwo.size_pos; omega
      have hroot0 : G.root = 0 := by have := hwo.root_lt; unfold OBDD.size at hsize1; omega
      have h0lt : 0 < G.nodes.length := by unfold OBDD.size at hsize1; omega
      cases hnd : G.nodes[0]'h0lt with
      | sink b =>
        have hg : G.nodes[0]? = some (.sink b) := by rw [List.getElem?_eq_getElem h0lt, hnd]
        have hf : b = false := by
          simpa [evalOBDD, hroot0, evalNode_sink G.nodes 0 b hg] using hfalse
        have ht' : b = true := by
          simpa [evalOBDD, hroot0, evalNode_sink G.nodes 0 b hg] using htrue
        rw [hf] at ht'; cases ht'
      | branch v lo hi =>
        have hc := hwo.nodes_wo 0 h0lt v lo hi hnd
        have hlo0 : lo = 0 := by unfold OBDD.size at hsize1; omega
        rw [hlo0, idxRank_getElem π G.nodes 0 h0lt, hnd] at hc
        simp [nodeRank] at hc
    · -- Main case `t ≥ 2` (`n ≥ 10`): balanced cut `k = n / 2`!
      have hn : 0 < n := by omega
      have ht2 : 2 ≤ t := by omega
      set k := n / 2
      have hk : k ≤ n := by omega
      have hLcard := card_leftVars π hk
      have hRcard := card_rightVars π hk
      let zeroFin : Fin n := ⟨0, hn⟩
      let L' := (leftVars π k).erase zeroFin
      let R' := (rightVars π k).erase zeroFin
      have hL'_ge : 2 * t ≤ L'.card := by
        have h1 : (leftVars π k).card - 1 ≤ L'.card := Finset.pred_card_le_card_erase
        omega
      have hR'_ge : n - k - 1 ≤ R'.card := by
        have h1 : (rightVars π k).card - 1 ≤ R'.card := Finset.pred_card_le_card_erase
        omega
      -- Define the two complementary modular windows of length `R'.card + 1 ≥ ⌈n / 2⌉`!
      let W0 := L'.filter (fun p : Fin n => (p.val + n - t % n) % n ≤ R'.card)
      let W1 := L'.filter (fun p : Fin n => (p.val + n - (t + n / 2) % n) % n ≤ R'.card)
      have hcover : L' ⊆ W0 ∪ W1 := by
        intro p hp
        simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
        have hR1 : n - k ≤ R'.card + 1 := by omega
        have htn : t < n := by omega
        have htmod : t % n = t := Nat.mod_eq_of_lt htn
        have hshift_lt : t + n / 2 < n := by omega
        have hshift_mod : (t + n / 2) % n = t + n / 2 := Nat.mod_eq_of_lt hshift_lt
        rw [htmod, hshift_mod]
        by_cases h1 : (p.val + n - t) % n ≤ R'.card
        · exact Or.inl ⟨hp, h1⟩
        · refine Or.inr ⟨hp, ?_⟩
          -- Modular arithmetic: since `R'.card + 1 ≥ ⌈n / 2⌉ ≥ n / 2`, any residue outside
          -- `[t, t + R'.card]` mod `n` lies in `[t + n / 2, t + n / 2 + R'.card]` mod `n`!
          have hgt : R'.card < (p.val + n - t) % n := by omega
          have hlt_n : (p.val + n - t) % n < n := Nat.mod_lt _ hn
          have hmod_rel : (p.val + n - (t + n / 2)) % n = (p.val + n - t) % n - n / 2 := by
            by_cases hpt : t ≤ p.val
            · have hA : (p.val + n - t) % n = p.val - t := by
                have : p.val + n - t = (p.val - t) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hA] at hgt ⊢
              have hpt2 : t + n / 2 ≤ p.val := by omega
              have : p.val + n - (t + n / 2) = (p.val - (t + n / 2)) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            · have hA : (p.val + n - t) % n = p.val + n - t := Nat.mod_eq_of_lt (by omega)
              rw [hA] at hgt ⊢
              have : p.val + n - (t + n / 2) < n := by omega
              rw [Nat.mod_eq_of_lt this]
              omega
          rw [hmod_rel]
          omega
      have hpig : L'.card ≤ W0.card + W1.card :=
        Nat.le_trans (Finset.card_le_card hcover) (Finset.card_union_le W0 W1)
      -- Choose `b₀ : Bool` (`false` for `W0`, `true` for `W1`) with `t ≤ W_{b₀}.card`.
      have hex_b : ∃ b₀ : Bool,
          t ≤ (L'.filter (fun p : Fin n =>
            (p.val + n - (t + if b₀ then n / 2 else 0) % n) % n ≤ R'.card)).card := by
        by_cases h0 : t ≤ W0.card
        · exact ⟨false, by simpa [W0] using h0⟩
        · have h1 : t ≤ W1.card := by omega
          exact ⟨true, by simpa [W1] using h1⟩
      obtain ⟨b₀, hWb⟩ := hex_b
      set shift := if b₀ then n / 2 else 0
      set W := L'.filter (fun p : Fin n => (p.val + n - (t + shift) % n) % n ≤ R'.card)
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hWb
      have hTL' : T ⊆ L' := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).1
      have hrest : (L' \ T).card = L'.card - t := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTL', hT_card]
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (s := L' \ T) (n := t) (by omega)
      have hchooseP : ∀ S : Finset (Fin n), S ∈ T.powerset →
          ∃ PS : Finset (Fin n), PS ⊆ P ∧ PS.card = t - S.card := by
        intro S hS
        have hSc : S.card ≤ t := hT_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)
        exact Finset.exists_subset_card_eq (by omega)
      choose padF hpadF using hchooseP
      let zeroL : Finset (Fin n) := if b₀ && decide (zeroFin ∈ leftVars π k) then {zeroFin} else ∅
      let enc : (S : Finset (Fin n)) → S ∈ T.powerset → Finset (Fin n) :=
        fun S hS => S ∪ padF S hS ∪ zeroL
      have hdisjTP : Disjoint T P := by
        rw [Finset.disjoint_left]
        intro p hpT hpP
        exact (Finset.mem_sdiff.mp (hP_sub hpP)).2 hpT
      have hzero_not_L' : zeroFin ∉ L' := Finset.notMem_erase zeroFin _
      have hdisjTZ : Disjoint T zeroL := by
        rw [Finset.disjoint_left]
        intro p hpT hpZ
        have hp_eq : p = zeroFin := by
          unfold zeroL at hpZ
          split at hpZ
          · exact Finset.mem_singleton.mp hpZ
          · cases hpZ
        subst hp_eq
        exact hzero_not_L' (hTL' hpT)
      have hdisjPZ : Disjoint P zeroL := by
        rw [Finset.disjoint_left]
        intro p hpP hpZ
        have hp_eq : p = zeroFin := by
          unfold zeroL at hpZ
          split at hpZ
          · exact Finset.mem_singleton.mp hpZ
          · cases hpZ
        subst hp_eq
        exact hzero_not_L' (Finset.mem_sdiff.mp (hP_sub hpP)).1
      have henc_subL : ∀ (S : Finset (Fin n)) (hS : S ∈ T.powerset), enc S hS ⊆ leftVars π k := by
        intro S hS p hp
        simp only [enc, Finset.mem_union] at hp
        rcases hp with (hpS | hpP) | hpZ
        · exact Finset.mem_of_mem_erase (hTL' (Finset.mem_powerset.mp hS hpS))
        · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hP_sub ((hpadF S hS).1 hpP))).1
        · unfold zeroL at hpZ
          by_cases hcond : (b₀ && decide (zeroFin ∈ leftVars π k)) = true
          · simp only [hcond, ↓reduceIte, Finset.mem_singleton] at hpZ
            subst hpZ
            exact of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).2
          · simp only [hcond] at hpZ; cases hpZ
      have henc_inter : ∀ (S : Finset (Fin n)) (hS : S ∈ T.powerset) (p : Fin n),
          p ∈ T → (p ∈ enc S hS ↔ p ∈ S) := by
        intro S hS p hpT
        have hpP : p ∉ padF S hS := fun h =>
          Finset.disjoint_left.mp hdisjTP hpT ((hpadF S hS).1 h)
        have hpZ : p ∉ zeroL := fun h => Finset.disjoint_left.mp hdisjTZ hpT h
        simp [enc, hpP, hpZ]
      let pref : {S // S ∈ T.powerset} → (Fin k → Bool) :=
        fun x => subsetToPrefix π hk (enc x.1 x.2)
      have hinj_pref : Function.Injective pref := by
        intro x y heq
        apply Subtype.ext
        ext p
        by_cases hpT : p ∈ T
        · have hpL : p ∈ leftVars π k := Finset.mem_of_mem_erase (hTL' hpT)
          have hp_lt : (π.symm p).val < k := (Finset.mem_filter.mp hpL).2
          have hbit := congrFun heq ⟨(π.symm p).val, hp_lt⟩
          simp only [pref, subsetToPrefix] at hbit
          have hπ : π ⟨(π.symm p).val, by omega⟩ = p := by
            have : (⟨(π.symm p).val, by omega⟩ : Fin n) = π.symm p := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]
          rw [hπ] at hbit
          have henc_iff := decide_eq_decide.mp hbit
          rwa [henc_inter x.1 x.2 p hpT, henc_inter y.1 y.2 p hpT] at henc_iff
        · exact ⟨fun h => False.elim (hpT (Finset.mem_powerset.mp x.2 h)),
                 fun h => False.elim (hpT (Finset.mem_powerset.mp y.2 h))⟩
      let Sset : Finset (Fin k → Bool) := T.powerset.attach.image pref
      have hScard : Sset.card = 2 ^ t := by
        rw [Finset.card_image_of_injective _ hinj_pref, Finset.card_attach, Finset.card_powerset,
            hT_card]
      rw [← hScard]
      apply obdd_size_ge_fooling_set hwo hk Sset
      intro α hα β hβ hne heq
      rw [Finset.mem_image] at hα hβ
      obtain ⟨x, _, rfl⟩ := hα
      obtain ⟨y, _, rfl⟩ := hβ
      have hxy : x.1 ≠ y.1 := fun h => hne (by congr 1; exact Subtype.ext h)
      have hexp : ∃ p ∈ T, (p ∈ x.1) ≠ (p ∈ y.1) := by
        by_contra hall
        push Not at hall
        apply hxy
        ext p
        by_cases hpT : p ∈ T
        · exact iff_of_eq (hall p hpT)
        · exact ⟨fun h => False.elim (hpT (Finset.mem_powerset.mp x.2 h)),
                 fun h => False.elim (hpT (Finset.mem_powerset.mp y.2 h))⟩
      obtain ⟨p, hpT, hpdiff⟩ := hexp
      have hpW := (Finset.mem_filter.mp (hT_sub hpT)).2
      set s := (p.val + n - (t + shift) % n) % n
      obtain ⟨Y', hY'_sub, hY'_card⟩ := Finset.exists_subset_card_eq hpW
      let zeroR : Finset (Fin n) := if b₀ && decide (zeroFin ∈ rightVars π k) then {zeroFin} else ∅
      let Y := Y' ∪ zeroR
      have hY_sub : Y ⊆ rightVars π k := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq' | hqZ
        · exact Finset.mem_of_mem_erase (hY'_sub hq')
        · unfold zeroR at hqZ
          by_cases hcond : (b₀ && decide (zeroFin ∈ rightVars π k)) = true
          · simp only [hcond, ↓reduceIte, Finset.mem_singleton] at hqZ
            subst hqZ
            exact of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).2
          · simp only [hcond] at hqZ; cases hqZ
      have hval := congrFun heq (indAssign Y)
      unfold cofactor at hval
      rw [heval, heval] at hval
      simp only [pref] at hval
      rw [patchPrefix_subsetToPrefix π hk (henc_subL x.1 x.2) hY_sub,
          patchPrefix_subsetToPrefix π hk (henc_subL y.1 y.2) hY_sub] at hval
      -- Compute `indAssign (enc S ∪ Y) zeroFin = b₀` and `tailWeight (indAssign (enc S ∪ Y)) = t + s`!
      have hzero_bit : ∀ (S : Finset (Fin n)) (hS : S ∈ T.powerset),
          indAssign (enc S hS ∪ Y) zeroFin = b₀ := by
        intro S hS
        unfold indAssign
        have hzS : zeroFin ∉ S := fun h => hzero_not_L' (hTL' (Finset.mem_powerset.mp hS h))
        have hzP : zeroFin ∉ padF S hS := fun h =>
          hzero_not_L' (Finset.mem_sdiff.mp (hP_sub ((hpadF S hS).1 h))).1
        have hzY' : zeroFin ∉ Y' := fun h => (Finset.notMem_erase zeroFin _) (hY'_sub h)
        by_cases h0L : zeroFin ∈ leftVars π k
        · have h0R : zeroFin ∉ rightVars π k := fun h => by
            have h1 := (Finset.mem_filter.mp h0L).2
            have h2 := (Finset.mem_filter.mp h).2; omega
          cases hb0 : b₀ <;> simp [enc, Y, zeroL, zeroR, hzS, hzP, hzY', h0L, h0R, hb0]
        · have h0R : zeroFin ∈ rightVars π k := by
            simp only [leftVars, rightVars, Finset.mem_filter, Finset.mem_univ, true_and] at h0L ⊢
            omega
          cases hb0 : b₀ <;> simp [enc, Y, zeroL, zeroR, hzS, hzP, hzY', h0L, h0R, hb0]
      have htail_eq : ∀ (S : Finset (Fin n)) (hS : S ∈ T.powerset),
          tailWeight (indAssign (enc S hS ∪ Y)) = t + s := by
        intro S hS
        unfold tailWeight indAssign
        have hfilt : Finset.univ.filter
            (fun i : Fin n => 0 < i.val ∧ decide (i ∈ enc S hS ∪ Y) = true) =
            (S ∪ padF S hS) ∪ Y' := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_union, enc, Y]
          constructor
          · rintro ⟨hi_pos, (h1 | hzL) | (hY' | hzR)⟩
            · exact Or.inl h1
            · exfalso
              unfold zeroL at hzL
              split at hzL
              · have heq0 := Finset.mem_singleton.mp hzL; subst heq0; simp [zeroFin] at hi_pos
              · cases hzL
            · exact Or.inr hY'
            · exfalso
              unfold zeroR at hzR
              split at hzR
              · have heq0 := Finset.mem_singleton.mp hzR; subst heq0; simp [zeroFin] at hi_pos
              · cases hzR
          · rintro ((hiS | hiP) | hiY')
            · have hne0 : i ≠ zeroFin := fun h => hzero_not_L' (h ▸ hTL' (Finset.mem_powerset.mp hS hiS))
              have hpos : 0 < i.val := by
                have : i.val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
                omega
              exact ⟨hpos, Or.inl (Or.inl (Or.inl hiS))⟩
            · have hne0 : i ≠ zeroFin := fun h =>
                hzero_not_L' (h ▸ (Finset.mem_sdiff.mp (hP_sub ((hpadF S hS).1 hiP))).1)
              have hpos : 0 < i.val := by
                have : i.val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
                omega
              exact ⟨hpos, Or.inl (Or.inl (Or.inr hiP))⟩
            · have hne0 : i ≠ zeroFin := fun h =>
                (Finset.notMem_erase zeroFin _) (h ▸ hY'_sub hiY')
              have hpos : 0 < i.val := by
                have : i.val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
                omega
              exact ⟨hpos, Or.inr (Or.inl hiY')⟩
        rw [hfilt]
        have hSsub : S ⊆ T := Finset.mem_powerset.mp hS
        have hSP : Disjoint S (padF S hS) := hdisjTP.mono hSsub (hpadF S hS).1
        have hLY : Disjoint (S ∪ padF S hS) Y' := by
          rw [Finset.disjoint_left]
          intro q hqL hqY
          have h1 : q ∈ leftVars π k := by
            rcases Finset.mem_union.mp hqL with hqS | hqP
            · exact Finset.mem_of_mem_erase (hTL' (hSsub hqS))
            · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hP_sub ((hpadF S hS).1 hqP))).1
          have h2 : q ∈ rightVars π k := Finset.mem_of_mem_erase (hY'_sub hqY)
          have hlt1 := (Finset.mem_filter.mp h1).2
          have hge2 := (Finset.mem_filter.mp h2).2
          omega
        rw [Finset.card_union_of_disjoint hLY, Finset.card_union_of_disjoint hSP,
            (hpadF S hS).2, hY'_card]
        have hSc : S.card ≤ t := hT_card ▸ Finset.card_le_card hSsub
        omega
      -- Evaluate `shiftedHWB` on both sides: `(t + s + shift) % n = p.val`!
      have hmod_p : (t + s + shift) % n = p.val := by
        have hts_lt : (t + shift) % n < n := Nat.mod_lt _ hn
        have h1 : ((t + shift) + s) % n = ((t + shift) % n + (p.val + n - (t + shift) % n)) % n := by
          calc ((t + shift) + s) % n
              = ((t + shift) % n + s % n) % n := Nat.add_mod _ _ _
            _ = ((t + shift) % n + (p.val + n - (t + shift) % n) % n) % n := by
                dsimp only [s]; rw [Nat.mod_mod]
            _ = ((t + shift) % n + (p.val + n - (t + shift) % n)) % n := Nat.add_mod_mod _ _ _
        have h2 : (t + shift) % n + (p.val + n - (t + shift) % n) = p.val + n := by omega
        have hcomm : t + s + shift = (t + shift) + s := by omega
        rw [hcomm, h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
      have hsh_eq : ∀ (S : Finset (Fin n)) (hS : S ∈ T.powerset),
          shiftedHWB n (indAssign (enc S hS ∪ Y)) = indAssign (enc S hS ∪ Y) p := by
        intro S hS
        unfold shiftedHWB
        simp only [hn, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        have hz : indAssign (enc S hS ∪ Y) zeroFin = b₀ := hzero_bit S hS
        change (tailWeight (indAssign (enc S hS ∪ Y)) +
          if indAssign (enc S hS ∪ Y) zeroFin = true then n / 2 else 0) % n = p.val
        rw [hz, htail_eq S hS]
        exact hmod_p
      rw [hsh_eq x.1 x.2, hsh_eq y.1 y.2] at hval
      have hpY : p ∉ Y := by
        intro hpY
        have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hTL' hpT))).2
        have h2 := (Finset.mem_filter.mp (hY_sub hpY)).2
        omega
      simp only [indAssign, Finset.mem_union, hpY, or_false] at hval
      have hiff := decide_eq_decide.mp hval
      rw [henc_inter x.1 x.2 p hpT, henc_inter y.1 y.2 p hpT] at hiff
      exact hpdiff (propext hiff)

/-! ## Section 4: Kernel-Verified Concrete Witnesses (`n = 2, 3, 4`) -/

/-- Builds an ROBDD for `innerProd n` under any variable ordering `π` by folding `bddOr` and
`bddAnd` over the `n` variable pairs `(x_i, y_i)`. -/
def buildInnerProdROBDD (n : Nat) (π : Equiv.Perm (Fin (2 * n))) : OBDD (2 * n) :=
  (List.finRange n).foldl
    (fun acc i =>
      let pair := bddAnd π (OBDD.var (2 * n) ⟨i.val, by omega⟩)
        (OBDD.var (2 * n) ⟨n + i.val, by omega⟩)
      bddOr π acc pair)
    (OBDD.const (2 * n) false)

/-- Explicit redundant and unmerged 2-variable OBDD for `x_0 ∨ x_1` (size `7` before reduction). -/
def redundantOr2 : OBDD 2 :=
  ⟨[ .sink false
   , .sink true
   , .sink true
   , .branch ⟨1, by decide⟩ 0 1
   , .branch ⟨1, by decide⟩ 2 2
   , .branch ⟨0, by decide⟩ 3 4
   , .sink false ], 5⟩

/-- Concrete witness: `reduceOBDD` shrinks `redundantOr2` from `7` nodes to `4` reduced nodes,
preserves `x_0 || x_1` on all inputs, and satisfies `#SAT = 3`. -/
theorem witness_reduce_and_satcount_n2 :
    redundantOr2.size = 7 ∧
    (reduceOBDD (Equiv.refl (Fin 2)) redundantOr2).size = 4 ∧
    isReducedBool (Equiv.refl (Fin 2)) (reduceOBDD (Equiv.refl (Fin 2)) redundantOr2) = true ∧
    bddSatCount (Equiv.refl (Fin 2)) (reduceOBDD (Equiv.refl (Fin 2)) redundantOr2) = 3 := by
  decide

/-- Concrete witness: `bddApply (· && ·)`, `bddApply (· || ·)`, `bddApply xor`, and `bddRestrict`
on `n = 2` produce reduced ROBDDs with exact `#SAT` counts (`1`, `3`, `2`, `2`). -/
theorem witness_apply_and_restrict_n2 :
    let π := Equiv.refl (Fin 2)
    let x0 := OBDD.var 2 ⟨0, by decide⟩
    let x1 := OBDD.var 2 ⟨1, by decide⟩
    isReducedBool π (bddAnd π x0 x1) = true ∧
    bddSatCount π (bddAnd π x0 x1) = 1 ∧
    isReducedBool π (bddOr π x0 x1) = true ∧
    bddSatCount π (bddOr π x0 x1) = 3 ∧
    isReducedBool π (bddXor π x0 x1) = true ∧
    bddSatCount π (bddXor π x0 x1) = 2 ∧
    isReducedBool π (bddRestrict (bddXor π x0 x1) ⟨0, by decide⟩ true) = true ∧
    bddSatCount π (bddRestrict (bddXor π x0 x1) ⟨0, by decide⟩ true) = 2 := by
  decide

/-- Concrete witness (`n = 2`, 4 variables): `goodInnerProdROBDD 2` has `6` reduced nodes vs.
`8` reduced nodes under `separatedOrder 2`, both counting exact `#SAT = 4^2 - 3^2 = 7`. -/
theorem witness_ordering_sep_n2 :
    (goodInnerProdROBDD 2).size = 6 ∧
    isReducedBool (interleavedOrder 2) (goodInnerProdROBDD 2) = true ∧
    bddSatCount (interleavedOrder 2) (goodInnerProdROBDD 2) = 7 ∧
    (buildInnerProdROBDD 2 (separatedOrder 2)).size = 8 ∧
    isReducedBool (separatedOrder 2) (buildInnerProdROBDD 2 (separatedOrder 2)) = true ∧
    bddSatCount (separatedOrder 2) (buildInnerProdROBDD 2 (separatedOrder 2)) = 7 := by
  decide

/-- Concrete witness (`n = 3`, 6 variables): `goodInnerProdROBDD 3` has `8` reduced nodes vs.
`16` reduced nodes (`2×` larger!) under `separatedOrder 3`, both counting exact `#SAT = 37`. -/
theorem witness_ordering_sep_n3 :
    (goodInnerProdROBDD 3).size = 8 ∧
    isReducedBool (interleavedOrder 3) (goodInnerProdROBDD 3) = true ∧
    bddSatCount (interleavedOrder 3) (goodInnerProdROBDD 3) = 37 ∧
    (buildInnerProdROBDD 3 (separatedOrder 3)).size = 16 ∧
    isReducedBool (separatedOrder 3) (buildInnerProdROBDD 3 (separatedOrder 3)) = true ∧
    bddSatCount (separatedOrder 3) (buildInnerProdROBDD 3 (separatedOrder 3)) = 37 := by
  decide

/-- Least set bit position `< n` of a positive mask `m` (returns `0` if none). -/
def leastBitAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, m => if m % 2 = 1 then i else leastBitAux fuel (i + 1) (m / 2)

/-- Explicit canonical `2 ^ (n + 1)`-node separated-order ROBDD for `innerProd n` (`n ≥ 1`):
sinks at `0, 1`; `y`-disjunction DAG for non-empty masks `m ∈ [1, 2^n)` at indices `m + 1`;
and complete binary `x`-decision tree of depth `n` at indices `2^n + 2^d + mask` (root `2^n + 1`). -/
def badInnerProdROBDD (n : Nat) : OBDD (2 * n) :=
  if hn : n = 0 then
    OBDD.const (2 * n) false
  else
    let yIdx : Nat → Nat := fun m => if m = 0 then 0 else m + 1
    let yNodes : List (BDDNode (2 * n)) :=
      (List.range (2 ^ n - 1)).map fun k =>
        let m := k + 1
        let i := min (leastBitAux n 0 m) (n - 1)
        let m' := m - 2 ^ i
        .branch ⟨n + i, by omega⟩ (yIdx m') 1
    let xNodes : List (BDDNode (2 * n)) :=
      (List.range n).flatMap fun d =>
        (List.range (2 ^ d)).map fun mask =>
          let nextLo := if d + 1 < n then 2 ^ n + 2 ^ (d + 1) + mask else yIdx mask
          let nextHi := if d + 1 < n then 2 ^ n + 2 ^ (d + 1) + mask + 2 ^ d else yIdx (mask + 2 ^ d)
          .branch ⟨min d (n - 1), by omega⟩ nextLo nextHi
    ⟨[.sink false, .sink true] ++ yNodes ++ xNodes, 2 ^ n + 1⟩

/-- Concrete witness (`n = 4`, 8 variables): `goodInnerProdROBDD 4` has `10` reduced nodes vs.
`32` reduced nodes (`badInnerProdROBDD 4`, `> 3×` larger!) under `separatedOrder 4`, both verified
reduced (`isReducedBool = true`), agreeing with `innerProd 4` on all `256` truth-table inputs, and
counting exact `#SAT = 4^4 - 3^4 = 175`. -/
theorem witness_ordering_sep_n4 :
    (goodInnerProdROBDD 4).size = 10 ∧
    isReducedBool (interleavedOrder 4) (goodInnerProdROBDD 4) = true ∧
    bddSatCount (interleavedOrder 4) (goodInnerProdROBDD 4) = 175 ∧
    (badInnerProdROBDD 4).size = 32 ∧
    isReducedBool (separatedOrder 4) (badInnerProdROBDD 4) = true ∧
    bddSatCount (separatedOrder 4) (badInnerProdROBDD 4) = 175 ∧
    (List.range 16).all (fun mx =>
      (List.range 16).all fun my =>
        let m := mx + 16 * my
        let z : Fin 8 → Bool := fun i => (m / 2 ^ i.val) % 2 == 1
        evalOBDD (badInnerProdROBDD 4) z == innerProd 4 z) = true := by
  decide

end PNP.Bryant86OrderingSeparationTheorem
