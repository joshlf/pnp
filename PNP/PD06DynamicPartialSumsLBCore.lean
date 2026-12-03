/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD06InformationTransferTreeCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dynamic Partial Sums & Bit-Reversal Interleaving Core (PD06 §3)

This module formalizes the dynamic partial sums problem over `ZMod (2 ^ δ)` and the
bit-reversal interleaved hard operation sequence of Mihai Pǎtraşcu and Erik D. Demaine
(*Logarithmic Lower Bounds in the Cell-Probe Model*, *SIAM J. Comput.* 35(4):932–963,
2006, `doi:10.1137/s0097539705447256`):

1. **Dynamic Partial Sums (`PartialSumOp`, `psArrayAt`, `psTrueAns`, `CorrectPartialSumDS`):**
   Operations `update(idx, delta)` adding `delta : ZMod B` to `A[idx]` and `query(idx)`
   returning the prefix sum `∑_{j ≤ idx} A[j] mod B`, with an exact closed-form
   characterization of the array state after any prefix of operations.
2. **Bit-Reversal Involution (`bitRevNat`, `bitRev`):**
   Recursive `k`-bit reversal on `Fin (2 ^ k)`, bit-splitting identity
   `bitRevNat (a + b) (hi * 2 ^ b + lo) = bitRevNat b lo * 2 ^ a + bitRevNat a hi`,
   exact involution `bitRev k (bitRev k t) = t`, and exact interleaving at EVERY
   internal node `v = ⟨ℓ, j⟩` of `T_k`: the indices in `L(v)` and `R(v)` alternate
   strictly as `u(0) < w(0) < u(1) < w(1) < … < u(m - 1) < w(m - 1)`.
3. **Hard Interleaved Sequence & Exact Invertibility (`bitRevOps`,
   `pd06_interleaved_partial_sums_injective`):**
   For `N = 2 ^ k`, `bitRevOps k δ Δ` executes `2 ^ (k + 1)` operations (at leaf `t`,
   `update (bitRev k t) (Δ t)` followed by `query (bitRev k t)`). At every lifted
   internal node `liftNode v` of `T_{k+1}`, holding all updates outside `L(v)` fixed,
   the `R(liftNode v)` query answers uniquely determine all `|L(v)|` updates in `L(v)`,
   forcing `(2 ^ δ) ^ |L(v)| = 2 ^ (δ * |L(v)|)` distinct `R`-answer tuples.
-/

namespace PNP.PD06DynamicPartialSumsLBCore

open scoped BigOperators
open PNP.PD06InformationTransferTreeCore

/-! ## Section 1: Dynamic Partial Sums over `ZMod B` -/

/-- Operations of the dynamic partial sums problem on an array of length `n`
over the additive group `ZMod B`. -/
inductive PartialSumOp (n B : ℕ) : Type where
  | update (idx : Fin n) (delta : ZMod B)
  | query (idx : Fin n)
  deriving DecidableEq

/-- Single-step state transition on array `A : Fin n → ZMod B`. -/
def psStep {n B : ℕ} (A : Fin n → ZMod B) : PartialSumOp n B → (Fin n → ZMod B)
  | .update idx delta => Function.update A idx (A idx + delta)
  | .query _ => A

/-- Prefix sum `∑_{j ≤ idx} A[j]` in `ZMod B`. -/
def psPrefixSum {n B : ℕ} (A : Fin n → ZMod B) (idx : Fin n) : ZMod B :=
  ∑ j : Fin n, if j.val ≤ idx.val then A j else 0

/-- Ground-truth answer of a single partial-sums operation on array `A`. -/
def psAnswer {n B : ℕ} (A : Fin n → ZMod B) : PartialSumOp n B → ZMod B
  | .update _ _ => 0
  | .query idx => psPrefixSum A idx

/-- Ground-truth array state after executing the first `t` operations of `ops`,
starting from the all-zero array. -/
def psArrayAt {n B N : ℕ} (ops : Fin N → PartialSumOp n B) : ℕ → (Fin n → ZMod B)
  | 0 => fun _ => 0
  | t + 1 =>
    if h : t < N then
      psStep (psArrayAt ops t) (ops ⟨t, h⟩)
    else
      psArrayAt ops t

/-- Ground-truth answer at step `t : Fin N` of operation sequence `ops`. -/
def psTrueAns {n B N : ℕ} (ops : Fin N → PartialSumOp n B) (t : Fin N) : ZMod B :=
  psAnswer (psArrayAt ops t.val) (ops t)

/-- Contribution of a single operation `op` to array cell `j`. -/
def opContrib {n B : ℕ} (j : Fin n) : PartialSumOp n B → ZMod B
  | .update idx delta => if idx = j then delta else 0
  | .query _ => 0

/-- Closed-form expression for `psArrayAt ops t j` as the sum of all updates to cell `j`
at times strictly before `t`. -/
theorem psArrayAt_eq_sum {n B N : ℕ} (ops : Fin N → PartialSumOp n B) (t : ℕ) (j : Fin n) :
    psArrayAt ops t j =
      ∑ s : Fin N, if s.val < t then opContrib j (ops s) else 0 := by
  induction t with
  | zero =>
    simp [psArrayAt]
  | succ t ih =>
    simp only [psArrayAt]
    split_ifs with ht
    · have hsplit :
          (∑ s : Fin N, if s.val < t + 1 then opContrib j (ops s) else 0) =
            (∑ s : Fin N, if s.val < t then opContrib j (ops s) else 0) +
              opContrib j (ops ⟨t, ht⟩) := by
        have hpt : ∀ s : Fin N,
            (if s.val < t + 1 then opContrib j (ops s) else 0) =
              (if s.val < t then opContrib j (ops s) else 0) +
                (if s = ⟨t, ht⟩ then opContrib j (ops s) else 0) := by
          intro s
          by_cases hlt : s.val < t
          · have hne : s ≠ ⟨t, ht⟩ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hlt1 : s.val < t + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1, hne]
          · by_cases heq : s = ⟨t, ht⟩
            · subst heq
              simp
            · have hne_val : s.val ≠ t := fun h => heq (Fin.ext h)
              have hnot1 : ¬ s.val < t + 1 := by omega
              simp [hlt, hnot1, heq]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib]
        congr 1
        simp
      rw [hsplit, ← ih]
      cases hop : ops ⟨t, ht⟩ with
      | query idx =>
        simp [psStep, opContrib]
      | update idx delta =>
        simp only [psStep, opContrib]
        by_cases h : idx = j
        · subst h; simp
        · have h' : j ≠ idx := Ne.symm h
          simp [h, h']
    · rw [ih]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : s.val < t + 1 ↔ s.val < t := by
        have hs := s.isLt
        omega
      simp [h1]

/-- Contribution of a single operation to the prefix sum up to index `q`. -/
def opPrefixContrib {n B : ℕ} (q : Fin n) : PartialSumOp n B → ZMod B
  | .update idx delta => if idx.val ≤ q.val then delta else 0
  | .query _ => 0

/-- Closed-form expression for `psPrefixSum (psArrayAt ops t) q`. -/
theorem psPrefixSum_psArrayAt {n B N : ℕ} (ops : Fin N → PartialSumOp n B)
    (t : ℕ) (q : Fin n) :
    psPrefixSum (psArrayAt ops t) q =
      ∑ s : Fin N, if s.val < t then opPrefixContrib q (ops s) else 0 := by
  unfold psPrefixSum
  simp_rw [psArrayAt_eq_sum]
  have hpush : ∀ j : Fin n,
      (if j.val ≤ q.val then ∑ s : Fin N, if s.val < t then opContrib j (ops s) else 0 else 0) =
        ∑ s : Fin N, if s.val < t then (if j.val ≤ q.val then opContrib j (ops s) else 0) else 0 := by
    intro j
    by_cases hj : j.val ≤ q.val
    · simp [hj]
    · simp [hj]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.val < t
  · simp only [hs, ↓reduceIte]
    cases ops s with
    | query idx => simp [opContrib, opPrefixContrib]
    | update idx delta =>
      simp only [opContrib, opPrefixContrib]
      have hite : ∀ j : Fin n,
          (if j.val ≤ q.val then (if idx = j then delta else 0) else 0) =
            if j = idx then (if idx.val ≤ q.val then delta else 0) else 0 := by
        intro j
        by_cases hji : j = idx
        · subst hji; simp
        · have hij : idx ≠ j := Ne.symm hji
          simp [hji, hij]
      simp_rw [hite]
      simp
  · simp [hs]

/-- A cell-probe data structure `ds` is correct on operation sequence `ops` if every
query operation returns the exact ground-truth prefix sum `psTrueAns ops t`. -/
def CorrectOnSeq {n B w N : ℕ}
    (ds : CellProbeDS (PartialSumOp n B) (ZMod B) w)
    (ops : Fin N → PartialSumOp n B) : Prop :=
  ∀ t : Fin N, (∃ idx, ops t = .query idx) → ansAt ds ops t = psTrueAns ops t

/-- A cell-probe data structure `ds` solves dynamic partial sums if it is correct on
every finite sequence of operations. -/
def CorrectPartialSumDS {n B w : ℕ}
    (ds : CellProbeDS (PartialSumOp n B) (ZMod B) w) : Prop :=
  ∀ (N : ℕ) (ops : Fin N → PartialSumOp n B), CorrectOnSeq ds ops

instance (δ : ℕ) : NeZero (2 ^ δ) := ⟨pow_ne_zero δ (by decide)⟩

/-! ## Section 2: Bit-Reversal Involution & Perfect Interleaving -/

/-- Reverse the lowest `k` binary digits of natural number `x`. -/
def bitRevNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRevNat k (x / 2)

/-- Unfolding equation for `bitRevNat (k + 1) x`. -/
theorem bitRevNat_succ (k x : ℕ) :
    bitRevNat (k + 1) x = (x % 2) * 2 ^ k + bitRevNat k (x / 2) := rfl

/-- `bitRevNat k x < 2 ^ k` for all `k` and `x`. -/
theorem bitRevNat_lt (k x : ℕ) : bitRevNat k x < 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bitRevNat]
  | succ k ih =>
    rw [bitRevNat_succ]
    have hmod : x % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt x (by decide))
    have hrec := ih (x / 2)
    have hmul : x % 2 * 2 ^ k ≤ 2 ^ k := by
      calc x % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hmod
        _ = 2 ^ k := one_mul _
    rw [pow_succ]
    omega

/-- Bit-splitting identity: reversing `a + b` bits of `hi * 2 ^ b + lo` (with `lo < 2 ^ b`)
places the reversed low `b` bits in the upper `b` positions and the reversed upper `a` bits
in the lower `a` positions. -/
theorem bitRevNat_split (a b hi lo : ℕ) (hlo : lo < 2 ^ b) :
    bitRevNat (a + b) (hi * 2 ^ b + lo) =
      bitRevNat b lo * 2 ^ a + bitRevNat a hi := by
  induction b generalizing lo with
  | zero =>
    have hlo0 : lo = 0 := by simpa using hlo
    subst hlo0
    simp [bitRevNat]
  | succ b ih =>
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd, bitRevNat_succ, bitRevNat_succ]
    have hmod : (hi * 2 ^ (b + 1) + lo) % 2 = lo % 2 := by
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
      rw [hpow, ← mul_assoc, mul_comm hi 2, mul_assoc]
      simp
    have hdiv : (hi * 2 ^ (b + 1) + lo) / 2 = hi * 2 ^ b + lo / 2 := by
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
      rw [hpow, ← mul_assoc, mul_comm hi 2, mul_assoc]
      rw [Nat.mul_add_div (by decide)]
    have hlo_div : lo / 2 < 2 ^ b := by
      have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
      omega
    rw [hmod, hdiv, ih (lo / 2) hlo_div, pow_add]
    ring

/-- Reversing `1` bit of `x < 2` is the identity. -/
theorem bitRevNat_one {x : ℕ} (hx : x < 2) : bitRevNat 1 x = x := by
  simp [bitRevNat]
  omega

/-- `bitRevNat k` is an involution on `[0, 2 ^ k)`. -/
theorem bitRevNat_bitRevNat (k x : ℕ) (hx : x < 2 ^ k) :
    bitRevNat k (bitRevNat k x) = x := by
  induction k generalizing x with
  | zero =>
    simp [bitRevNat]
    omega
  | succ k ih =>
    conv_lhs => arg 2; rw [bitRevNat_succ]
    have hsplit := bitRevNat_split 1 k (x % 2) (bitRevNat k (x / 2)) (bitRevNat_lt k (x / 2))
    have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [h1k] at hsplit
    rw [hsplit]
    have hxdiv : x / 2 < 2 ^ k := by
      rw [pow_succ] at hx
      omega
    rw [ih (x / 2) hxdiv, bitRevNat_one (Nat.mod_lt x (by decide))]
    omega

/-- Bit-reversal bijection on `Fin (2 ^ k)`. -/
def bitRev (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) where
  toFun t := ⟨bitRevNat k t.val, bitRevNat_lt k t.val⟩
  invFun t := ⟨bitRevNat k t.val, bitRevNat_lt k t.val⟩
  left_inv t := Fin.ext (bitRevNat_bitRevNat k t.val t.isLt)
  right_inv t := Fin.ext (bitRevNat_bitRevNat k t.val t.isLt)

/-- Bit-reversal value for the `r`-th leaf of `L(v)` at internal node `v = ⟨ℓ, j⟩`:
`(bitRev k (v.leftStart + r)).val = bitRevNat (k - 1 - ℓ) r * 2 ^ (ℓ + 1) + bitRevNat ℓ j`. -/
theorem bitRev_left_eq {k : ℕ} (v : TreeNode k) (r : Fin v.half) :
    (bitRev k ⟨v.leftStart + r.val, by have := v.midPoint_le; omega⟩).val =
      bitRevNat (k - 1 - v.level.val) r.val * 2 ^ (v.level.val + 1) +
        bitRevNat v.level.val v.idx.val := by
  change bitRevNat k (v.leftStart + r.val) = _
  have hk : (v.level.val + 1) + (k - 1 - v.level.val) = k := by
    have := v.level.isLt; omega
  have hls : v.leftStart = (2 * v.idx.val) * 2 ^ (k - 1 - v.level.val) := by
    unfold TreeNode.leftStart TreeNode.half
    ring
  rw [hls]
  have hsp := bitRevNat_split (v.level.val + 1) (k - 1 - v.level.val)
    (2 * v.idx.val) r.val r.isLt
  rw [hk] at hsp
  rw [hsp]
  congr 1
  rw [bitRevNat_succ]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Bit-reversal value for the `r`-th leaf of `R(v)` at internal node `v = ⟨ℓ, j⟩`:
`(bitRev k (v.midPoint + r)).val = bitRevNat (k - 1 - ℓ) r * 2 ^ (ℓ + 1) + 2 ^ ℓ + bitRevNat ℓ j`. -/
theorem bitRev_right_eq {k : ℕ} (v : TreeNode k) (r : Fin v.half) :
    (bitRev k ⟨v.midPoint + r.val, by have := v.midPoint_add_half_le; omega⟩).val =
      bitRevNat (k - 1 - v.level.val) r.val * 2 ^ (v.level.val + 1) +
        2 ^ v.level.val + bitRevNat v.level.val v.idx.val := by
  change bitRevNat k (v.midPoint + r.val) = _
  have hk : (v.level.val + 1) + (k - 1 - v.level.val) = k := by
    have := v.level.isLt; omega
  have hmp : v.midPoint = (2 * v.idx.val + 1) * 2 ^ (k - 1 - v.level.val) := by
    unfold TreeNode.midPoint TreeNode.leftStart TreeNode.half
    ring
  rw [hmp]
  have hsp := bitRevNat_split (v.level.val + 1) (k - 1 - v.level.val)
    (2 * v.idx.val + 1) r.val r.isLt
  rw [hk] at hsp
  rw [hsp]
  have hbr : bitRevNat (v.level.val + 1) (2 * v.idx.val + 1) =
      2 ^ v.level.val + bitRevNat v.level.val v.idx.val := by
    rw [bitRevNat_succ]
    have hmod : (2 * v.idx.val + 1) % 2 = 1 := by omega
    have hdiv : (2 * v.idx.val + 1) / 2 = v.idx.val := by omega
    rw [hmod, hdiv, one_mul]
  rw [hbr]
  omega

/-- **Perfect Interleaving Lemma (`bitRev_interleave_le_iff`):**
For any internal node `v` of `T_k` and any `r_L, r_R : Fin v.half`,
the bit-reversed array index of the `r_L`-th leaf in `L(v)` is `≤` the bit-reversed
array index of the `r_R`-th leaf in `R(v)` if and only if
`bitRevNat (k - 1 - v.level) r_L ≤ bitRevNat (k - 1 - v.level) r_R`. -/
theorem bitRev_interleave_le_iff {k : ℕ} (v : TreeNode k) (rL rR : Fin v.half) :
    (bitRev k ⟨v.leftStart + rL.val, by have := v.midPoint_le; omega⟩).val ≤
      (bitRev k ⟨v.midPoint + rR.val, by have := v.midPoint_add_half_le; omega⟩).val ↔
    bitRevNat (k - 1 - v.level.val) rL.val ≤ bitRevNat (k - 1 - v.level.val) rR.val := by
  rw [bitRev_left_eq, bitRev_right_eq]
  set p := bitRevNat (k - 1 - v.level.val) rL.val
  set q := bitRevNat (k - 1 - v.level.val) rR.val
  set B := 2 ^ v.level.val
  have hB : 0 < B := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h2B : 2 ^ (v.level.val + 1) = 2 * B := by rw [pow_succ, mul_comm]
  rw [h2B]
  constructor
  · intro hle
    by_contra hgt
    have hqp : q + 1 ≤ p := by omega
    have h1 : (q + 1) * (2 * B) ≤ p * (2 * B) := Nat.mul_le_mul_right _ hqp
    have h2 : q * (2 * B) + B < (q + 1) * (2 * B) := by
      calc q * (2 * B) + B < q * (2 * B) + 2 * B := by omega
        _ = (q + 1) * (2 * B) := by ring
    omega
  · intro hle
    have h1 : p * (2 * B) ≤ q * (2 * B) := Nat.mul_le_mul_right _ hle
    omega

/-! ## Section 3: Hard Interleaved Operation Sequence & Exact Invertibility -/

/-- Pǎtraşcu–Demaine hard bit-reversal interleaved operation sequence of length
`2 ^ (k + 1)` on an array of size `2 ^ k` over `ZMod (2 ^ δ)`. At leaf `leaf : Fin (2 ^ k)`,
step `2 * leaf` performs `update (bitRev k leaf) (Δ leaf)` and step `2 * leaf + 1`
performs `query (bitRev k leaf)`. -/
def bitRevOps (k δ : ℕ) (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)) :
    Fin (2 ^ (k + 1)) → PartialSumOp (2 ^ k) (2 ^ δ) := fun t =>
  let leaf : Fin (2 ^ k) := ⟨t.val / 2, by
    have h : t.val < 2 ^ k * 2 := by simpa [pow_succ] using t.isLt
    omega⟩
  if t.val % 2 = 0 then
    .update (bitRev k leaf) (Δ leaf)
  else
    .query (bitRev k leaf)

/-- Evaluation of `bitRevOps` at an even time step `2 * leaf`. -/
theorem bitRevOps_even (k δ : ℕ) (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)) (leaf : Fin (2 ^ k)) :
    bitRevOps k δ Δ ⟨2 * leaf.val, by have := leaf.isLt; rw [pow_succ]; omega⟩ =
      .update (bitRev k leaf) (Δ leaf) := by
  unfold bitRevOps
  have hmod : (2 * leaf.val) % 2 = 0 := by omega
  have hdiv : (2 * leaf.val) / 2 = leaf.val := by omega
  simp [hmod, hdiv]

/-- Evaluation of `bitRevOps` at an odd time step `2 * leaf + 1`. -/
theorem bitRevOps_odd (k δ : ℕ) (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)) (leaf : Fin (2 ^ k)) :
    bitRevOps k δ Δ ⟨2 * leaf.val + 1, by have := leaf.isLt; rw [pow_succ]; omega⟩ =
      .query (bitRev k leaf) := by
  unfold bitRevOps
  have hmod : (2 * leaf.val + 1) % 2 = 1 := by omega
  have hdiv : (2 * leaf.val + 1) / 2 = leaf.val := by omega
  simp [hmod, hdiv]

/-- Lift an internal node `v` of `T_k` (over `2 ^ k` leaves) to the corresponding
internal node of `T_{k+1}` (over `2 ^ (k + 1)` update/query operations). -/
def liftNode {k : ℕ} (v : TreeNode k) : TreeNode (k + 1) :=
  ⟨⟨v.level.val, Nat.lt_succ_of_lt v.level.isLt⟩, v.idx⟩

/-- `liftNode` is injective. -/
theorem liftNode_injective {k : ℕ} : Function.Injective (@liftNode k) := by
  intro v₁ v₂ h
  cases v₁ with | mk l₁ i₁ =>
  cases v₂ with | mk l₂ i₂ =>
  unfold liftNode at h
  injection h with hl hi
  have hl' : l₁ = l₂ := Fin.ext (by simpa using congrArg Fin.val hl)
  subst hl'
  have hi' : i₁ = i₂ := eq_of_heq hi
  subst hi'
  rfl

/-- `(liftNode v).half = 2 * v.half`. -/
theorem liftNode_half {k : ℕ} (v : TreeNode k) :
    (liftNode v).half = 2 * v.half := by
  unfold liftNode TreeNode.half
  dsimp only
  have hlt := v.level.isLt
  have heq : k + 1 - 1 - v.level.val = (k - 1 - v.level.val) + 1 := by omega
  rw [heq, pow_succ, mul_comm]

/-- `(liftNode v).leftStart = 2 * v.leftStart`. -/
theorem liftNode_leftStart {k : ℕ} (v : TreeNode k) :
    (liftNode v).leftStart = 2 * v.leftStart := by
  unfold TreeNode.leftStart
  rw [liftNode_half]
  change v.idx.val * (2 * (2 * v.half)) = 2 * (v.idx.val * (2 * v.half))
  ring

/-- `(liftNode v).midPoint = 2 * v.midPoint`. -/
theorem liftNode_midPoint {k : ℕ} (v : TreeNode k) :
    (liftNode v).midPoint = 2 * v.midPoint := by
  unfold TreeNode.midPoint
  rw [liftNode_leftStart, liftNode_half]
  ring

/-- `(liftNode v).rightEnd = 2 * v.rightEnd`. -/
theorem liftNode_rightEnd {k : ℕ} (v : TreeNode k) :
    (liftNode v).rightEnd = 2 * v.rightEnd := by
  unfold TreeNode.rightEnd
  rw [liftNode_midPoint, liftNode_half]
  ring

/-- If `Δ₁` and `Δ₂` agree outside `L(v)`, then `bitRevOps k δ Δ₁` and `bitRevOps k δ Δ₂`
agree strictly before `(liftNode v).leftStart`. -/
theorem bitRevOps_prefix_eq_of_outside_eq {k δ : ℕ} (v : TreeNode k)
    {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)}
    (hout : ∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf) :
    ∀ i : Fin (2 ^ (k + 1)), i.val < (liftNode v).leftStart →
      bitRevOps k δ Δ₁ i = bitRevOps k δ Δ₂ i := by
  intro i hi
  rw [liftNode_leftStart] at hi
  unfold bitRevOps
  dsimp only
  split_ifs with hmod
  · congr 1
    apply hout
    intro hin
    have hls := hin.1
    dsimp only at hls
    omega
  · rfl

/-- If `Δ₁` and `Δ₂` agree outside `L(v)`, then `bitRevOps k δ Δ₁` and `bitRevOps k δ Δ₂`
agree throughout `R(liftNode v)`. -/
theorem bitRevOps_right_eq_of_outside_eq {k δ : ℕ} (v : TreeNode k)
    {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)}
    (hout : ∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf) :
    ∀ i : Fin (2 ^ (k + 1)), (liftNode v).inRight i →
      bitRevOps k δ Δ₁ i = bitRevOps k δ Δ₂ i := by
  intro i hi
  have hlo := hi.1
  rw [liftNode_midPoint] at hlo
  unfold bitRevOps
  dsimp only
  split_ifs with hmod
  · congr 1
    apply hout
    intro hin
    have hmp := hin.2
    dsimp only at hmp
    omega
  · rfl

/-- Exact formula for `psTrueAns` on an odd (query) step `2 * t + 1` of `bitRevOps`:
it equals the sum of `Δ leaf` over all `leaf ≤ t` with `bitRev k leaf ≤ bitRev k t`. -/
theorem psTrueAns_bitRevOps_odd (k δ : ℕ) (Δ : Fin (2 ^ k) → ZMod (2 ^ δ))
    (t : Fin (2 ^ k)) :
    psTrueAns (bitRevOps k δ Δ) ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩ =
      ∑ leaf : Fin (2 ^ k),
        if leaf.val ≤ t.val ∧ (bitRev k leaf).val ≤ (bitRev k t).val then Δ leaf else 0 := by
  unfold psTrueAns
  rw [bitRevOps_odd]
  dsimp only [psAnswer]
  rw [psPrefixSum_psArrayAt]
  -- Reindex the sum over `s : Fin (2 ^ (k + 1))` by splitting even (`2 * leaf`) and odd (`2 * leaf + 1`).
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by
        have h1 := p.1.isLt; have h2 := p.2.isLt; rw [pow_succ]; omega⟩
      invFun := fun s =>
        (⟨s.val / 2, by
            have h : s.val < 2 ^ k * 2 := by simpa [pow_succ] using s.isLt
            omega⟩,
         ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> dsimp <;> have := b.isLt <;> omega
      right_inv := fun s => by
        ext; dsimp; omega }
  let g : Fin (2 ^ (k + 1)) → ZMod (2 ^ δ) := fun s =>
    if s.val < 2 * t.val + 1 then opPrefixContrib (bitRev k t) (bitRevOps k δ Δ s) else 0
  have hsplit : (∑ s : Fin (2 ^ (k + 1)), g s) =
      ∑ leaf : Fin (2 ^ k),
        (g ⟨2 * leaf.val, by have := leaf.isLt; rw [pow_succ]; omega⟩ +
         g ⟨2 * leaf.val + 1, by have := leaf.isLt; rw [pow_succ]; omega⟩) := by
    calc
      ∑ s : Fin (2 ^ (k + 1)), g s
          = ∑ p : Fin (2 ^ k) × Fin 2, g (e p) :=
        (Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl)).symm
      _ = ∑ leaf : Fin (2 ^ k), ∑ b : Fin 2, g (e (leaf, b)) :=
        Fintype.sum_prod_type (fun p => g (e p))
      _ = _ := by
        refine Finset.sum_congr rfl fun leaf _ => ?_
        rw [Fin.sum_univ_two]
        simp [e]
  change (∑ s : Fin (2 ^ (k + 1)), g s) = _
  rw [hsplit]
  refine Finset.sum_congr rfl fun leaf _ => ?_
  dsimp only [g]
  rw [bitRevOps_even, bitRevOps_odd]
  dsimp only [opPrefixContrib]
  have hlt_iff : 2 * leaf.val < 2 * t.val + 1 ↔ leaf.val ≤ t.val := by omega
  by_cases h1 : leaf.val ≤ t.val
  · have h2 : 2 * leaf.val < 2 * t.val + 1 := hlt_iff.mpr h1
    by_cases h3 : (bitRev k leaf).val ≤ (bitRev k t).val
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  · have h2 : ¬ 2 * leaf.val < 2 * t.val + 1 := fun h => h1 (hlt_iff.mp h)
    simp [h1, h2]

/-- **Exact Invertibility of Interleaved Partial Sums (`pd06_interleaved_partial_sums_injective`):**
Fix an internal node `v` of `T_k`. If `Δ₁, Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)` agree outside
`L(v)` and yield identical true query answers across all `t ∈ R(v)`, then `Δ₁ = Δ₂`. -/
theorem pd06_interleaved_partial_sums_injective {k δ : ℕ} (v : TreeNode k)
    {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)}
    (hout : ∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf)
    (hans : ∀ t : Fin (2 ^ k), v.inRight t →
      psTrueAns (bitRevOps k δ Δ₁) ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩ =
      psTrueAns (bitRevOps k δ Δ₂) ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩) :
    Δ₁ = Δ₂ := by
  -- Define `d q` as the difference `Δ₁ - Δ₂` at the `q`-th sorted index in `L(v)`.
  let b := k - 1 - v.level.val
  have hm : v.half = 2 ^ b := rfl
  let leafOfQ : Fin (2 ^ b) → Fin (2 ^ k) := fun p =>
    ⟨v.leftStart + (bitRev b p).val, by
      have hp : (bitRev b p).val < v.half := (bitRev b p).isLt
      have := v.midPoint_le; omega⟩
  let rightOfQ : Fin (2 ^ b) → Fin (2 ^ k) := fun q =>
    ⟨v.midPoint + (bitRev b q).val, by
      have hq : (bitRev b q).val < v.half := (bitRev b q).isLt
      have := v.midPoint_add_half_le; omega⟩
  let d : Fin (2 ^ b) → ZMod (2 ^ δ) := fun p => Δ₁ (leafOfQ p) - Δ₂ (leafOfQ p)
  -- Step 1: For every `q : Fin (2 ^ b)`, `∑ p, (if p ≤ q then d p else 0) = 0`.
  have hprefix_zero : ∀ q : Fin (2 ^ b),
      (∑ p : Fin (2 ^ b), if p.val ≤ q.val then d p else 0) = 0 := by
    intro q
    have hr_in : v.inRight (rightOfQ q) := by
      refine ⟨Nat.le_add_right _ _, ?_⟩
      dsimp only [rightOfQ]
      have hq : (bitRev b q).val < v.half := (bitRev b q).isLt
      unfold TreeNode.rightEnd
      omega
    have heq := hans (rightOfQ q) hr_in
    rw [psTrueAns_bitRevOps_odd, psTrueAns_bitRevOps_odd] at heq
    have hdiff : (∑ leaf : Fin (2 ^ k),
        if leaf.val ≤ (rightOfQ q).val ∧ (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val
        then (Δ₁ leaf - Δ₂ leaf) else 0) = 0 := by
      have hsub : (∑ leaf : Fin (2 ^ k),
          if leaf.val ≤ (rightOfQ q).val ∧ (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val
          then (Δ₁ leaf - Δ₂ leaf) else 0) =
        (∑ leaf : Fin (2 ^ k),
          if leaf.val ≤ (rightOfQ q).val ∧ (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val
          then Δ₁ leaf else 0) -
        (∑ leaf : Fin (2 ^ k),
          if leaf.val ≤ (rightOfQ q).val ∧ (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val
          then Δ₂ leaf else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun leaf _ => ?_
        split_ifs <;> simp
      rw [hsub, heq, sub_self]
    -- Restrict the sum to `leaf ∈ L(v)`, since `Δ₁ leaf - Δ₂ leaf = 0` outside `L(v)`.
    have honlyL : (∑ leaf : Fin (2 ^ k),
        if leaf.val ≤ (rightOfQ q).val ∧ (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val
        then (Δ₁ leaf - Δ₂ leaf) else 0) =
      ∑ leaf ∈ Finset.univ.filter (fun leaf : Fin (2 ^ k) => v.inLeft leaf),
        if (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val then (Δ₁ leaf - Δ₂ leaf) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun leaf _ => ?_
      by_cases hL : v.inLeft leaf
      · have hle_r : leaf.val ≤ (rightOfQ q).val := by
          have := hL.2
          dsimp only [rightOfQ]
          omega
        simp [hL, hle_r]
      · have h0 : Δ₁ leaf - Δ₂ leaf = 0 := sub_eq_zero.mpr (hout leaf hL)
        simp [hL, h0]
    rw [honlyL] at hdiff
    -- Biject `Fin (2 ^ b)` onto `L(v)` via `leafOfQ` and apply `bitRev_interleave_le_iff`.
    have hbij : (∑ leaf ∈ Finset.univ.filter (fun leaf : Fin (2 ^ k) => v.inLeft leaf),
          if (bitRev k leaf).val ≤ (bitRev k (rightOfQ q)).val then (Δ₁ leaf - Δ₂ leaf) else 0) =
        ∑ p : Fin (2 ^ b), if p.val ≤ q.val then d p else 0 := by
      symm
      refine Finset.sum_bij (fun (p : Fin (2 ^ b)) _ => leafOfQ p) ?_ ?_ ?_ ?_
      · intro p _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, ?_⟩
        dsimp only [leafOfQ]
        have hp : (bitRev b p).val < v.half := (bitRev b p).isLt
        unfold TreeNode.midPoint
        omega
      · intro p₁ _ p₂ _ heqL
        have hv : (bitRev b p₁).val = (bitRev b p₂).val := by
          have := congrArg Fin.val heqL
          dsimp only [leafOfQ] at this
          omega
        exact (bitRev b).injective (Fin.ext hv)
      · intro leaf hleaf
        have hL : v.inLeft leaf := (Finset.mem_filter.mp hleaf).2
        unfold TreeNode.inLeft TreeNode.midPoint at hL
        let r : Fin (2 ^ b) := ⟨leaf.val - v.leftStart, by change leaf.val - v.leftStart < v.half; omega⟩
        refine ⟨bitRev b r, Finset.mem_univ _, ?_⟩
        ext
        dsimp only [leafOfQ]
        have hinv : (bitRev b (bitRev b r)).val = r.val := congrArg Fin.val ((bitRev b).left_inv r)
        rw [hinv]
        dsimp only [r]
        omega
      · intro p _
        have hinter := bitRev_interleave_le_iff v
          ⟨(bitRev b p).val, (bitRev b p).isLt⟩
          ⟨(bitRev b q).val, (bitRev b q).isLt⟩
        have hbp : bitRevNat b (bitRev b p).val = p.val :=
          bitRevNat_bitRevNat b p.val p.isLt
        have hbq : bitRevNat b (bitRev b q).val = q.val :=
          bitRevNat_bitRevNat b q.val q.isLt
        have hiff : (bitRev k (leafOfQ p)).val ≤ (bitRev k (rightOfQ q)).val ↔ p.val ≤ q.val := by
          simpa [leafOfQ, rightOfQ, b, hbp, hbq] using hinter
        simp [hiff, d]
    rwa [hbij] at hdiff
  -- Step 2: Consecutive prefix differences force `d p = 0` for all `p : Fin (2 ^ b)`.
  have hd_zero : ∀ (m : ℕ) (hm' : m < 2 ^ b), d ⟨m, hm'⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm0
      have h0 := hprefix_zero ⟨0, hm0⟩
      have hsingle : (∑ p : Fin (2 ^ b), if p.val ≤ 0 then d p else 0) = d ⟨0, hm0⟩ := by
        have hpt : ∀ p : Fin (2 ^ b),
            (if p.val ≤ 0 then d p else 0) = if p = ⟨0, hm0⟩ then d p else 0 := by
          intro p
          split_ifs with h1 h2 h3
          · rfl
          · exfalso; exact h2 (Fin.ext (by dsimp only; omega))
          · exfalso; subst h3; exact h1 (le_refl 0)
          · rfl
        simp_rw [hpt]
        rw [Finset.sum_ite_eq']
        simp
      rwa [hsingle] at h0
    | succ m ih =>
      intro hm1
      have hm0 : m < 2 ^ b := by omega
      have h1 := hprefix_zero ⟨m + 1, hm1⟩
      have h0 := hprefix_zero ⟨m, hm0⟩
      have hstep :
          (∑ p : Fin (2 ^ b), if p.val ≤ m + 1 then d p else 0) =
            (∑ p : Fin (2 ^ b), if p.val ≤ m then d p else 0) + d ⟨m + 1, hm1⟩ := by
        have hpt : ∀ p : Fin (2 ^ b),
            (if p.val ≤ m + 1 then d p else 0) =
              (if p.val ≤ m then d p else 0) + (if p = ⟨m + 1, hm1⟩ then d p else 0) := by
          intro p
          by_cases hle : p.val ≤ m
          · have hne : p ≠ ⟨m + 1, hm1⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            have hle1 : p.val ≤ m + 1 := by omega
            simp [hle, hle1, hne]
          · by_cases heq : p = ⟨m + 1, hm1⟩
            · subst heq; simp
            · have hne_val : p.val ≠ m + 1 := fun h => heq (Fin.ext h)
              have hnot1 : ¬ p.val ≤ m + 1 := by omega
              simp [hle, hnot1, heq]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib]
        congr 1
        simp
      rw [hstep, h0, zero_add] at h1
      exact h1
  -- Step 3: Conclude `Δ₁ leaf = Δ₂ leaf` for every `leaf : Fin (2 ^ k)`.
  funext leaf
  by_cases hL : v.inLeft leaf
  · unfold TreeNode.inLeft TreeNode.midPoint at hL
    let r : Fin (2 ^ b) := ⟨leaf.val - v.leftStart, by change leaf.val - v.leftStart < v.half; omega⟩
    let p : Fin (2 ^ b) := bitRev b r
    have hleaf_eq : leafOfQ p = leaf := by
      ext
      dsimp only [leafOfQ, p]
      have hinv : (bitRev b (bitRev b r)).val = r.val := congrArg Fin.val ((bitRev b).left_inv r)
      rw [hinv]
      dsimp only [r]
      omega
    have h0 : d p = 0 := hd_zero p.val p.isLt
    dsimp only [d] at h0
    rw [hleaf_eq] at h0
    exact sub_eq_zero.mp h0
  · exact hout leaf hL

/-- **Data-Structure Answer Injectivity (`pd06_answersInR_injective_of_correct`):**
If `ds` is correct on both `bitRevOps k δ Δ₁` and `bitRevOps k δ Δ₂`, `Δ₁` and `Δ₂`
agree outside `L(v)`, and `ds` produces identical `R(liftNode v)` answer lists on both,
then `Δ₁ = Δ₂`. -/
theorem pd06_answersInR_injective_of_correct {k δ w : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (v : TreeNode k) {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)}
    (hc₁ : CorrectOnSeq ds (bitRevOps k δ Δ₁))
    (hc₂ : CorrectOnSeq ds (bitRevOps k δ Δ₂))
    (hout : ∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf)
    (heq : answersInR ds (bitRevOps k δ Δ₁) (liftNode v) =
           answersInR ds (bitRevOps k δ Δ₂) (liftNode v)) :
    Δ₁ = Δ₂ := by
  apply pd06_interleaved_partial_sums_injective v hout
  intro t ht
  have h1 := hc₁ ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩
    ⟨bitRev k t, bitRevOps_odd k δ Δ₁ t⟩
  have h2 := hc₂ ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩
    ⟨bitRev k t, bitRevOps_odd k δ Δ₂ t⟩
  rw [← h1, ← h2]
  -- Extract index `idx = 2 * (t.val - v.midPoint) + 1 < (liftNode v).half` from `answersInR`.
  have hidx_lt : 2 * (t.val - v.midPoint) + 1 < (liftNode v).half := by
    rw [liftNode_half]
    have hlo := ht.1
    have hhi := ht.2
    unfold TreeNode.rightEnd at hhi
    omega
  have hget := congrArg (fun L => L[2 * (t.val - v.midPoint) + 1]?) heq
  have hget_eval : ∀ Δ,
      (answersInR ds (bitRevOps k δ Δ) (liftNode v))[2 * (t.val - v.midPoint) + 1]? =
        some (ansAt ds (bitRevOps k δ Δ) ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩) := by
    intro Δ
    unfold answersInR sliceAns
    have hlt_len : 2 * (t.val - v.midPoint) + 1 < (List.finRange (liftNode v).half).length := by
      simpa using hidx_lt
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt_len, List.getElem_finRange]
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    ext
    simp only [Fin.val_cast]
    rw [liftNode_midPoint]
    have hlo := ht.1
    omega
  rw [hget_eval Δ₁, hget_eval Δ₂] at hget
  exact Option.some.inj hget

/-! ## Section 4: Node-Wise Coordinate Decomposition of `(Fin (2 ^ k) → ZMod (2 ^ δ))` -/

/-- Type of update assignments outside `L(v)`. -/
abbrev OutsideAssign (k δ : ℕ) (v : TreeNode k) : Type :=
  { leaf : Fin (2 ^ k) // ¬ v.inLeft leaf } → ZMod (2 ^ δ)

/-- Type of update assignments inside `L(v)` (indexed by `Fin v.half`). -/
abbrev InsideAssign (k δ : ℕ) (v : TreeNode k) : Type :=
  Fin v.half → ZMod (2 ^ δ)

/-- Combine an outside assignment and an inside assignment for node `v` into a full
update vector `Fin (2 ^ k) → ZMod (2 ^ δ)`. -/
def mergeNode {k δ : ℕ} (v : TreeNode k)
    (outA : OutsideAssign k δ v) (inA : InsideAssign k δ v) :
    Fin (2 ^ k) → ZMod (2 ^ δ) := fun leaf =>
  if h : v.inLeft leaf then
    inA ⟨leaf.val - v.leftStart, by
      unfold TreeNode.inLeft TreeNode.midPoint at h; omega⟩
  else
    outA ⟨leaf, h⟩

/-- Equivalence decomposing `Fin (2 ^ k) → ZMod (2 ^ δ)` into outside and inside
assignments at internal node `v`. -/
def splitNodeEquiv {k δ : ℕ} (v : TreeNode k) :
    (Fin (2 ^ k) → ZMod (2 ^ δ)) ≃ OutsideAssign k δ v × InsideAssign k δ v where
  toFun Δ :=
    (fun x => Δ x.1,
     fun r => Δ ⟨v.leftStart + r.val, by have := v.midPoint_le; omega⟩)
  invFun p := mergeNode v p.1 p.2
  left_inv Δ := by
    funext leaf
    dsimp only [mergeNode]
    split_ifs with h
    · congr 1
      ext
      dsimp only
      have hlo := h.1
      omega
    · rfl
  right_inv := by
    rintro ⟨outA, inA⟩
    ext x
    · unfold mergeNode
      simp [x.2]
    · unfold mergeNode
      have hin : v.inLeft ⟨v.leftStart + x.val, by have := v.midPoint_le; omega⟩ :=
        ⟨Nat.le_add_right _ _, by dsimp only; unfold TreeNode.midPoint; omega⟩
      simp only [hin, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega

/-- Two merged assignments sharing the same `outA` agree outside `L(v)`. -/
theorem mergeNode_outside_eq {k δ : ℕ} (v : TreeNode k)
    (outA : OutsideAssign k δ v) (in₁ in₂ : InsideAssign k δ v) :
    ∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → mergeNode v outA in₁ leaf = mergeNode v outA in₂ leaf := by
  intro leaf hnot
  simp [mergeNode, hnot]

/-- `mergeNode v outA` is injective in its inside argument `inA`. -/
theorem mergeNode_injective {k δ : ℕ} (v : TreeNode k) (outA : OutsideAssign k δ v) :
    Function.Injective (mergeNode v outA) := by
  intro in₁ in₂ h
  have h1 := congrArg (fun Δ => (splitNodeEquiv v Δ).2) h
  have hr₁ : (splitNodeEquiv v (mergeNode v outA in₁)).2 = in₁ :=
    congrArg Prod.snd ((splitNodeEquiv v).right_inv (outA, in₁))
  have hr₂ : (splitNodeEquiv v (mergeNode v outA in₂)).2 = in₂ :=
    congrArg Prod.snd ((splitNodeEquiv v).right_inv (outA, in₂))
  rwa [hr₁, hr₂] at h1

/-- Exact cardinality of the inside-assignment space at node `v`:
`|InsideAssign k δ v| = 2 ^ (δ * v.half)`. -/
theorem card_insideAssign (k δ : ℕ) (v : TreeNode k) :
    Fintype.card (InsideAssign k δ v) = 2 ^ (δ * v.half) := by
  unfold InsideAssign
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

/-- Exact cardinality of the full update space:
`|Fin (2 ^ k) → ZMod (2 ^ δ)| = 2 ^ (δ * 2 ^ k)`. -/
theorem card_fullAssign (k δ : ℕ) :
    Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) = 2 ^ (δ * 2 ^ k) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

/-- Exact cardinality product identity:
`|Fin (2 ^ k) → ZMod (2 ^ δ)| = |OutsideAssign k δ v| * |InsideAssign k δ v|`. -/
theorem card_fullAssign_eq_mul (k δ : ℕ) (v : TreeNode k) :
    Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) =
      Fintype.card (OutsideAssign k δ v) * Fintype.card (InsideAssign k δ v) := by
  rw [Fintype.card_congr (splitNodeEquiv v), Fintype.card_prod]

/-- **Node-Level Forced Answer Cardinality (`pd06_forced_answers_card`):**
For any correct cell-probe data structure `ds`, any internal node `v` of `T_k`, and any
fixed outside assignment `outA`, the map `inA ↦ answersInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)`
is injective on `InsideAssign k δ v`, forcing `2 ^ (δ * v.half)` distinct `R`-answer tuples. -/
theorem pd06_forced_answers_card {k δ w : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds)
    (v : TreeNode k) (outA : OutsideAssign k δ v) :
    Function.Injective (fun inA : InsideAssign k δ v =>
      answersInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)) := by
  intro in₁ in₂ heq
  apply mergeNode_injective v outA
  exact pd06_answersInR_injective_of_correct ds v
    (hcorr _ _) (hcorr _ _) (mergeNode_outside_eq v outA in₁ in₂) heq

end PNP.PD06DynamicPartialSumsLBCore
