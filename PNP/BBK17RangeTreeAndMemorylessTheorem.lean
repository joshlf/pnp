/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import PNP.BBK17NonAdapCellProbeCore

/-!
# Packed Non-Adaptive Range Tree and Memoryless Lower Bound (Boninger–Brody–Kephart, 2017)

This module formalizes Sections 3 and 4 of:
- Joseph Boninger, Joshua Brody, and Owen Kephart, *Non-Adaptive Data Structure Bounds for Dynamic
  Predecessor Search*, FSTTCS 2017, LIPIcs Vol. 93, Art. 20, pp. 20:1–20:12 (2018),
  `doi:10.4230/LIPIcs.FSTTCS.2017.20`.

All constructions are executable and all theorems are proved purely in natural-number arithmetic
(`ℕ`), with zero real numbers, zero rationals, zero measure theory, and zero black boxes.

## Contents

1. **Base-`B` Packed Cell Arithmetic & Complete-Tree Geometry (`Section 1`):**
   - Exact option encoding `encodeOpt` / `decodeOpt` over `{0, ..., m}` (requiring
     `Nat.clog 2 (m + 1)` bits per node, fixing the `m = 8` off-by-one boundary).
   - Executable base-`B` multi-slot cell packing `packDigits` / `unpackDigit` with exact round-trip
     recovery (`unpackDigit_packDigits`) and `2 ^ h - 1` nodes per height-`h` subtree.
   - Super-level block addressing `blockAddr`, local slot addressing `slotIdx`, and node-index
     injectivity (`nodeCell_slot_injective`).
2. **Executable Height-`h` Packed Non-Adaptive Binary Range Tree (`Section 2`, Theorem 3):**
   - Complete binary max-tree over `2 ^ k ≥ m` leaves packed into height-`h` subtrees
     (`2 ^ h - 1` nodes per `w`-bit word whenever `(2 ^ h - 1) * Nat.clog 2 (m + 1) ≤ w`).
   - Exact `RangeTreeInv` preservation for memoryless `Insert` (`≤ k / h + 1` probes),
     non-adaptive `Delete` (`≤ 2 * (k / h + 1) - 1` probes), and non-adaptive `Pred`
     (`≤ 2 * (k / h + 1) - 1` probes), proved via the binary-prefix partition of `{x | x ≤ i}`.
   - Optimal word-packing instantiation `theorem3_optimal_word_packing` achieving
     `t_q, t_u ≤ 2 * (Nat.clog 2 m / Nat.log 2 (w / Nat.clog 2 (m + 1) + 1) + 1)`.
3. **Memoryless `Max()` and `Predecessor` Lower Bound (`Section 3`, Theorem 4):**
   - Explicit memoryless `Max()` encoder and iterated-`Delete(Max())` decoder (`memlessMaxDecodeLoop`)
     tolerant of arbitrary adversarial memory contents outside `C_Max`.
   - Exact capacity-`n` binomial lower bound `∑ r ∈ range (n + 1), m.choose r ≤ 2 ^ (w * t_q)`
     (`theorem4_memoryless_max_binomial`), specializing at `n ≥ m` to `m ≤ w * t_q`
     (`theorem4_memoryless_max` and `theorem4_memoryless_predecessor`).
   - Concrete 1-cell memoryless `Max()` witness (`counterexample_capacity_n_guard`) demonstrating
     that `n ≥ m` is necessary for `m ≤ w * max t_q t_u`.
-/

set_option autoImplicit false

namespace PNP.BBK17RangeTreeAndMemorylessTheorem

open scoped BigOperators
open PNP.BBK17NonAdapCellProbeCore

/-! ### Section 1: Option Encoding, Base-`B` Cell Packing, and Packed Tree Geometry -/

/-- Encode `Option (Fin m)` into `{0, ..., m}` (`none ↦ 0`, `some x ↦ x.1 + 1`). -/
def encodeOpt {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some x => x.1 + 1

/-- Decode `{0, ..., m}` back into `Option (Fin m)` (`0 ↦ none`, `v + 1 ↦ some v` for `v < m`). -/
def decodeOpt {m : ℕ} (v : ℕ) : Option (Fin m) :=
  if h : 0 < v ∧ v ≤ m then some ⟨v - 1, by omega⟩ else none

/-- `decodeOpt` is a left inverse to `encodeOpt`. -/
theorem decodeOpt_encodeOpt {m : ℕ} (o : Option (Fin m)) : decodeOpt (encodeOpt o) = o := by
  cases o with
  | none => simp [encodeOpt, decodeOpt]
  | some x =>
      have hx : 0 < x.1 + 1 ∧ x.1 + 1 ≤ m := ⟨Nat.succ_pos x.1, x.2⟩
      simp [encodeOpt, decodeOpt, hx]

/-- Every encoded optional universe element is strictly below `m + 1`. -/
theorem encodeOpt_lt {m : ℕ} (o : Option (Fin m)) : encodeOpt o < m + 1 := by
  cases o with
  | none => exact Nat.succ_pos m
  | some x => exact Nat.succ_lt_succ x.2

/-- Number of bits required to represent `{⊥, 1, ..., m}`: `Nat.clog 2 (m + 1)`. -/
def nodeBits (m : ℕ) : ℕ := Nat.clog 2 (m + 1)

/-- Slot radix `2 ^ (Nat.clog 2 (m + 1))`, strictly exceeding `m` and positive. -/
def slotBase (m : ℕ) : ℕ := 2 ^ nodeBits m

/-- `m + 1 ≤ slotBase m` for every universe size `m`. -/
theorem succ_le_slotBase (m : ℕ) : m + 1 ≤ slotBase m :=
  Nat.le_pow_clog (by decide : 1 < 2) (m + 1)

/-- `slotBase m` is always strictly positive. -/
theorem slotBase_pos (m : ℕ) : 0 < slotBase m :=
  Nat.pow_pos (by decide : 0 < 2)

/-- Number of nodes in a complete binary tree of height `h` (`h` levels of nodes: `0, ..., h - 1`):
`∑ r ∈ Finset.range h, 2 ^ r = 2 ^ h - 1`. -/
theorem complete_binary_tree_node_count (h : ℕ) :
    (∑ r ∈ Finset.range h, 2 ^ r) = 2 ^ h - 1 := by
  induction h with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/-- Pack `N` base-`B` digits `f : Fin N → ℕ` into a single natural number. -/
def packDigits (N B : ℕ) (f : Fin N → ℕ) : ℕ :=
  ∑ s : Fin N, f s * B ^ s.1

/-- Extract the `s`-th base-`B` digit of a packed natural number `val`. -/
def unpackDigit (B val s : ℕ) : ℕ :=
  (val / B ^ s) % B

/-- If every digit is strictly below `B`, then `packDigits N B f < B ^ N`. -/
theorem packDigits_lt {N B : ℕ} (_hB : 0 < B) (f : Fin N → ℕ) (hf : ∀ s : Fin N, f s < B) :
    packDigits N B f < B ^ N := by
  induction N with
  | zero =>
      simp [packDigits]
  | succ k ih =>
      unfold packDigits
      rw [Fin.sum_univ_castSucc]
      have hprev : ∑ i : Fin k, f i.castSucc * B ^ i.1 < B ^ k :=
        ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have hlast : f (Fin.last k) + 1 ≤ B := hf (Fin.last k)
      have hmul : (f (Fin.last k) + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right (B ^ k) hlast
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

/-- Recursive decomposition of `packDigits (N + 1)` into least-significant digit plus `B * rest`. -/
theorem packDigits_succ (N B : ℕ) (f : Fin (N + 1) → ℕ) :
    packDigits (N + 1) B f = f 0 + B * packDigits N B (fun i => f i.succ) := by
  unfold packDigits
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, pow_succ']
  ring

/-- Extracting digit `s` from `packDigits N B f` recovers `f s` exactly whenever all digits lie
strictly below `B`. -/
theorem unpackDigit_packDigits {N B : ℕ} (f : Fin N → ℕ) (hf : ∀ s : Fin N, f s < B) (s : Fin N) :
    unpackDigit B (packDigits N B f) s.1 = f s := by
  induction N with
  | zero => exact Fin.elim0 s
  | succ k ih =>
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf s)
      rw [packDigits_succ]
      refine Fin.cases ?_ ?_ s
      · simp only [unpackDigit, Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
      · intro s'
        simp only [unpackDigit, Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt (hf 0), Nat.zero_add]
        exact ih (fun i => f i.succ) (fun i => hf i.succ) s'

/-- Packing all zeros produces `0`. -/
theorem packDigits_zero (N B : ℕ) : packDigits N B (fun _ => 0) = 0 := by
  simp [packDigits]

/-- Packing condition: `(2 ^ h - 1) * Nat.clog 2 (m + 1) ≤ w` implies
`slotBase m ^ (2 ^ h - 1) ≤ 2 ^ w`. -/
theorem slotBase_pow_le_two_pow {m h w : ℕ} (hw : (2 ^ h - 1) * nodeBits m ≤ w) :
    slotBase m ^ (2 ^ h - 1) ≤ 2 ^ w := by
  unfold slotBase
  rw [← pow_mul, Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw

/-- Number of height-`h` super-levels needed to cover depths `0, 1, ..., k`. -/
def superLevels (k h : ℕ) : ℕ := k / h + 1

/-- Starting cell index of super-level `ℓ` when each block has height `h`. -/
def levelOffset (h ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ, 2 ^ (j * h)

/-- Total number of memory cells in the packed range tree. -/
def treeNumCells (k h : ℕ) : ℕ :=
  levelOffset h (superLevels k h)

/-- Monotonicity of `levelOffset h` in the super-level index. -/
theorem levelOffset_mono {h ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) :
    levelOffset h ℓ₁ ≤ levelOffset h ℓ₂ := by
  unfold levelOffset
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)

/-- Step identity for `levelOffset`: `levelOffset h (ℓ + 1) = levelOffset h ℓ + 2 ^ (ℓ * h)`. -/
theorem levelOffset_succ (h ℓ : ℕ) :
    levelOffset h (ℓ + 1) = levelOffset h ℓ + 2 ^ (ℓ * h) := by
  unfold levelOffset
  rw [Finset.sum_range_succ]

/-- Cell address of block `B < 2 ^ (ℓ * h)` at super-level `ℓ < superLevels k h`. -/
def blockAddr (k h : ℕ) (ℓ : ℕ) (hℓ : ℓ < superLevels k h) (B : ℕ) (hB : B < 2 ^ (ℓ * h)) :
    Fin (treeNumCells k h) :=
  ⟨levelOffset h ℓ + B, by
    have h1 : levelOffset h ℓ + B < levelOffset h (ℓ + 1) := by
      rw [levelOffset_succ]
      omega
    exact Nat.lt_of_lt_of_le h1 (levelOffset_mono hℓ)⟩

/-- `blockAddr` is injective in the pair `(ℓ, B)`. -/
theorem blockAddr_injective {k h ℓ₁ ℓ₂ B₁ B₂ : ℕ}
    {hℓ₁ : ℓ₁ < superLevels k h} {hℓ₂ : ℓ₂ < superLevels k h}
    {hB₁ : B₁ < 2 ^ (ℓ₁ * h)} {hB₂ : B₂ < 2 ^ (ℓ₂ * h)}
    (heq : blockAddr k h ℓ₁ hℓ₁ B₁ hB₁ = blockAddr k h ℓ₂ hℓ₂ B₂ hB₂) :
    ℓ₁ = ℓ₂ ∧ B₁ = B₂ := by
  have hval : levelOffset h ℓ₁ + B₁ = levelOffset h ℓ₂ + B₂ := congrArg Fin.val heq
  have hℓeq : ℓ₁ = ℓ₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : levelOffset h ℓ₁ + B₁ < levelOffset h (ℓ₁ + 1) := by
        rw [levelOffset_succ]; omega
      have h2 : levelOffset h (ℓ₁ + 1) ≤ levelOffset h ℓ₂ := levelOffset_mono hlt
      omega
    · have h1 : levelOffset h ℓ₂ + B₂ < levelOffset h (ℓ₂ + 1) := by
        rw [levelOffset_succ]; omega
      have h2 : levelOffset h (ℓ₂ + 1) ≤ levelOffset h ℓ₁ := levelOffset_mono hgt
      omega
  subst hℓeq
  exact ⟨rfl, by omega⟩

/-- Local slot index `(2 ^ r - 1) + o` inside a height-`h` packed block for local depth `r < h`
and local horizontal offset `o < 2 ^ r`. -/
def slotIdx (h r : ℕ) (hr : r < h) (o : ℕ) (ho : o < 2 ^ r) : Fin (2 ^ h - 1) :=
  ⟨(2 ^ r - 1) + o, by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have h2 : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    rw [pow_succ'] at h2
    omega⟩

/-- `slotIdx` is injective in `(r, o)`. -/
theorem slotIdx_injective {h r₁ r₂ o₁ o₂ : ℕ}
    {hr₁ : r₁ < h} {hr₂ : r₂ < h} {ho₁ : o₁ < 2 ^ r₁} {ho₂ : o₂ < 2 ^ r₂}
    (heq : slotIdx h r₁ hr₁ o₁ ho₁ = slotIdx h r₂ hr₂ o₂ ho₂) :
    r₁ = r₂ ∧ o₁ = o₂ := by
  have hval : (2 ^ r₁ - 1) + o₁ = (2 ^ r₂ - 1) + o₂ := congrArg Fin.val heq
  have h1 : 1 ≤ 2 ^ r₁ := Nat.one_le_pow r₁ 2 (by decide)
  have h2 : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by decide)
  have hplus : 2 ^ r₁ + o₁ = 2 ^ r₂ + o₂ := by omega
  have hreq : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
      rw [pow_succ'] at hp
      omega
    · have hp : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
      rw [pow_succ'] at hp
      omega
  subst hreq
  exact ⟨rfl, by omega⟩

/-- Memory cell hosting complete-binary-tree node `(d, p)` (`d ≤ k`, `p < 2 ^ d`). -/
def nodeCell (k h : ℕ) (_hh : 1 ≤ h) (d : ℕ) (hd : d ≤ k) (p : ℕ) (hp : p < 2 ^ d) :
    Fin (treeNumCells k h) :=
  blockAddr k h (d / h)
    (Nat.lt_succ_of_le (Nat.div_le_div_right hd))
    (p / 2 ^ (d % h))
    (Nat.div_lt_of_lt_mul (by
      have hdm : d / h * h + d % h = d := by
        have := Nat.div_add_mod d h
        rw [Nat.mul_comm] at this
        exact this
      rw [← pow_add, Nat.add_comm, hdm]
      exact hp))

/-- Local slot inside `nodeCell` hosting complete-binary-tree node `(d, p)`. -/
def nodeSlot (h : ℕ) (hh : 1 ≤ h) (d p : ℕ) : Fin (2 ^ h - 1) :=
  slotIdx h (d % h) (Nat.mod_lt d hh) (p % 2 ^ (d % h))
    (Nat.mod_lt p (Nat.pow_pos (by decide : 0 < 2)))

/-- Distinct tree nodes `(d₁, p₁)` and `(d₂, p₂)` map to distinct `(nodeCell, nodeSlot)` pairs. -/
theorem nodeCell_slot_injective {k h : ℕ} (hh : 1 ≤ h)
    {d₁ d₂ p₁ p₂ : ℕ} {hd₁ : d₁ ≤ k} {hd₂ : d₂ ≤ k} {hp₁ : p₁ < 2 ^ d₁} {hp₂ : p₂ < 2 ^ d₂}
    (hc : nodeCell k h hh d₁ hd₁ p₁ hp₁ = nodeCell k h hh d₂ hd₂ p₂ hp₂)
    (hs : nodeSlot h hh d₁ p₁ = nodeSlot h hh d₂ p₂) :
    d₁ = d₂ ∧ p₁ = p₂ := by
  have ⟨hdiv_d, hdiv_p⟩ := blockAddr_injective hc
  have ⟨hmod_d, hmod_p⟩ := slotIdx_injective hs
  have hd : d₁ = d₂ := by
    have h1 := Nat.div_add_mod d₁ h
    have h2 := Nat.div_add_mod d₂ h
    rw [hdiv_d, hmod_d] at h1
    omega
  subst hd
  have hp : p₁ = p₂ := by
    have h1 := Nat.div_add_mod p₁ (2 ^ (d₁ % h))
    have h2 := Nat.div_add_mod p₂ (2 ^ (d₁ % h))
    rw [hdiv_p, hmod_p] at h1
    omega
  exact ⟨rfl, hp⟩

/-! ### Section 2: Executable Height-`h` Packed Non-Adaptive Binary Range Tree (Theorem 3) -/

/-- Exact subtree maximum of `T ⊆ Fin m` at node `(d, p)` (`0` if empty, `x.1 + 1` for the largest
`x ∈ T` in `(d, p)`'s subtree). -/
def subtreeMax {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (d p : ℕ) : ℕ :=
  (T.filter (fun x => x.1 / 2 ^ (k - d) = p)).sup (fun x => x.1 + 1)

/-- Every `subtreeMax` value is at most `m` (hence strictly below `m + 1 ≤ slotBase m`). -/
theorem subtreeMax_lt_slotBase {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (d p : ℕ) :
    subtreeMax k T d p < slotBase m := by
  have hle : subtreeMax k T d p ≤ m := by
    unfold subtreeMax
    exact Finset.sup_le fun x _ => x.2
  exact Nat.lt_of_le_of_lt hle (succ_le_slotBase m)

/-- On the empty set, every `subtreeMax` is `0`. -/
theorem subtreeMax_empty {m : ℕ} (k d p : ℕ) :
    subtreeMax (m := m) k ∅ d p = 0 := by
  simp [subtreeMax]

/-- Effect of inserting `i` on `subtreeMax`: nodes on the path to `i` take `max _ (i.1 + 1)`,
while off-path nodes remain unchanged. -/
theorem subtreeMax_insert {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (i : Fin m) (d p : ℕ) :
    subtreeMax k (insert i T) d p =
      if i.1 / 2 ^ (k - d) = p then max (subtreeMax k T d p) (i.1 + 1)
      else subtreeMax k T d p := by
  unfold subtreeMax
  by_cases h : i.1 / 2 ^ (k - d) = p
  · simp [h, Finset.filter_insert, Finset.sup_insert, max_comm]
  · simp [h, Finset.filter_insert]

/-- At the leaf level `d = k`, erasing `i` sets leaf `i`'s `subtreeMax` to `0`. -/
theorem subtreeMax_erase_leaf {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (i : Fin m) :
    subtreeMax k (T.erase i) k i.1 = 0 := by
  unfold subtreeMax
  have hemp : (T.erase i).filter (fun x => x.1 / 2 ^ (k - k) = i.1) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.sub_self, pow_zero, Nat.div_one,
      Finset.notMem_empty, iff_false, not_and]
    intro hne hval
    exact hne.1 (Fin.ext hval)
  rw [hemp]
  rfl

/-- Erasing `i` leaves every node `(d, p)` off the path to `i` unchanged. -/
theorem subtreeMax_erase_of_ne {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (i : Fin m) (d p : ℕ)
    (hne : i.1 / 2 ^ (k - d) ≠ p) :
    subtreeMax k (T.erase i) d p = subtreeMax k T d p := by
  unfold subtreeMax
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxT⟩, hdiv⟩
    exact ⟨hxT, hdiv⟩
  · rintro ⟨hxT, hdiv⟩
    refine ⟨⟨?_, hxT⟩, hdiv⟩
    rintro rfl
    exact hne hdiv

/-- Exact internal-node max recurrence: for `d < k`, `subtreeMax k T d p` is the maximum of its
left and right children `(d + 1, 2 * p)` and `(d + 1, 2 * p + 1)`. -/
theorem subtreeMax_children {m : ℕ} (k : ℕ) (T : Finset (Fin m)) {d : ℕ} (hd : d < k) (p : ℕ) :
    subtreeMax k T d p =
      max (subtreeMax k T (d + 1) (2 * p)) (subtreeMax k T (d + 1) (2 * p + 1)) := by
  unfold subtreeMax
  rw [← Finset.sup_union]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  have hexp : k - d = (k - (d + 1)) + 1 := by omega
  have hdiv : x.1 / 2 ^ (k - d) = (x.1 / 2 ^ (k - (d + 1))) / 2 := by
    rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul]
  constructor
  · rintro ⟨hxT, hp⟩
    rw [hdiv] at hp
    have hq := Nat.div_add_mod (x.1 / 2 ^ (k - (d + 1))) 2
    rcases Nat.mod_two_eq_zero_or_one (x.1 / 2 ^ (k - (d + 1))) with h0 | h1
    · left; exact ⟨hxT, by omega⟩
    · right; exact ⟨hxT, by omega⟩
  · rintro (⟨hxT, h0⟩ | ⟨hxT, h1⟩)
    · exact ⟨hxT, by rw [hdiv, h0]; omega⟩
    · exact ⟨hxT, by rw [hdiv, h1]; omega⟩

/-- Relation between `encodeOpt (predStd T i)` and `Finset.sup` over `T.filter (· ≤ i)`. -/
theorem encodeOpt_predStd_eq_sup {m : ℕ} (T : Finset (Fin m)) (i : Fin m) :
    encodeOpt (predStd T i) = (T.filter (· ≤ i)).sup (fun x => x.1 + 1) := by
  unfold predStd
  split_ifs with h
  · simp only [encodeOpt]
    apply le_antisymm
    · exact Finset.le_sup (f := fun x : Fin m => x.1 + 1) (Finset.max'_mem _ h)
    · exact Finset.sup_le fun x hx => Nat.succ_le_succ (Finset.le_max' _ x hx)
  · have hemp : T.filter (· ≤ i) = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    simp [encodeOpt, hemp]

/-- Binary-prefix decomposition of `{x < 2 ^ k | x ≤ i}`: `x ≤ i` holds iff either `x = i` or
there is a depth `d < k` where `i`'s bit is `1` (`(i / 2 ^ (k - (d + 1))) % 2 = 1`) and `x` lies
in the left sibling subtree `(d + 1, i / 2 ^ (k - (d + 1)) - 1)`. -/
theorem binary_prefix_le_iff :
    ∀ (k x i : ℕ), x < 2 ^ k → i < 2 ^ k →
      (x ≤ i ↔
        x = i ∨ ∃ d < k,
          (i / 2 ^ (k - (d + 1))) % 2 = 1 ∧
          x / 2 ^ (k - (d + 1)) = i / 2 ^ (k - (d + 1)) - 1) := by
  intro k
  induction k with
  | zero =>
      intro x i hx hi
      simp only [pow_zero] at hx hi
      constructor
      · intro _; left; omega
      · intro _; omega
  | succ k ih =>
      intro x i hx hi
      have hx2 : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
      have hi2 : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
      constructor
      · intro hle
        by_cases hdiv : x / 2 = i / 2
        · by_cases hEq : x = i
          · exact Or.inl hEq
          · right
            refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
            · simp only [Nat.sub_self, pow_zero, Nat.div_one]
              omega
            · simp only [Nat.sub_self, pow_zero, Nat.div_one]
              omega
        · have hlt2 : x / 2 < i / 2 := by omega
          have hsub := (ih (x / 2) (i / 2) hx2 hi2).1 (Nat.le_of_lt hlt2)
          rcases hsub with heq2 | ⟨d, hd, hodd, hpref⟩
          · exact absurd heq2 hdiv
          · right
            refine ⟨d, Nat.lt_succ_of_lt hd, ?_, ?_⟩
            · have hexp : k + 1 - (d + 1) = (k - (d + 1)) + 1 := by omega
              rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
              exact hodd
            · have hexp : k + 1 - (d + 1) = (k - (d + 1)) + 1 := by omega
              rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              exact hpref
      · rintro (rfl | ⟨d, hd, hodd, hpref⟩)
        · exact le_refl x
        · have hqpos : 0 < i / 2 ^ (k + 1 - (d + 1)) := by
            by_contra h0
            have hz : i / 2 ^ (k + 1 - (d + 1)) = 0 := Nat.eq_zero_of_not_pos h0
            rw [hz] at hodd
            exact absurd hodd (by decide)
          have hlt : x / 2 ^ (k + 1 - (d + 1)) < i / 2 ^ (k + 1 - (d + 1)) := by
            rw [hpref]
            exact Nat.sub_lt hqpos Nat.zero_lt_one
          by_contra hnot
          have hge : i ≤ x := Nat.le_of_lt (lt_of_not_ge hnot)
          have hdiv_ge := Nat.div_le_div_right (c := 2 ^ (k + 1 - (d + 1))) hge
          omega

/-- Path horizontal index `i / 2 ^ (k - d)` at depth `d ≤ k`. -/
def pathPos {m : ℕ} (k : ℕ) (i : Fin m) (d : ℕ) : ℕ :=
  i.1 / 2 ^ (k - d)

/-- `pathPos k i d < 2 ^ d` whenever `m ≤ 2 ^ k` and `d ≤ k`. -/
theorem pathPos_lt {m k : ℕ} (hk : m ≤ 2 ^ k) (i : Fin m) {d : ℕ} (hd : d ≤ k) :
    pathPos k i d < 2 ^ d := by
  unfold pathPos
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, Nat.sub_add_cancel hd]
  exact Nat.lt_of_lt_of_le i.2 hk

/-- Path block index at super-level `ℓ < superLevels k h`. -/
def pathBlock {m : ℕ} (k h : ℕ) (i : Fin m) (ℓ : ℕ) : ℕ :=
  i.1 / 2 ^ (k - ℓ * h)

/-- For every super-level `ℓ < superLevels k h`, `ℓ * h ≤ k`. -/
theorem mul_h_le_k {k h ℓ : ℕ} (hℓ : ℓ < superLevels k h) : ℓ * h ≤ k := by
  have hle : ℓ ≤ k / h := Nat.lt_succ_iff.1 hℓ
  exact Nat.le_trans (Nat.mul_le_mul_right h hle) (Nat.div_mul_le_self k h)

/-- `pathBlock k h i ℓ < 2 ^ (ℓ * h)` for every `ℓ < superLevels k h`. -/
theorem pathBlock_lt {m k h : ℕ} (hk : m ≤ 2 ^ k) (i : Fin m) {ℓ : ℕ} (hℓ : ℓ < superLevels k h) :
    pathBlock k h i ℓ < 2 ^ (ℓ * h) := by
  unfold pathBlock
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, Nat.sub_add_cancel (mul_h_le_k hℓ)]
  exact Nat.lt_of_lt_of_le i.2 hk

/-- Every path node `(d, pathPos k i d)` lives in block `(d / h, pathBlock k h i (d / h))`. -/
theorem nodeCell_pathPos_eq {m k h : ℕ} (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    {d : ℕ} (hd : d ≤ k) :
    nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) =
      blockAddr k h (d / h) (Nat.lt_succ_of_le (Nat.div_le_div_right hd))
        (pathBlock k h i (d / h))
        (pathBlock_lt hk i (Nat.lt_succ_of_le (Nat.div_le_div_right hd))) := by
  unfold nodeCell blockAddr pathPos pathBlock
  apply Fin.ext
  dsimp only
  congr 1
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  have hdm : d / h * h + d % h = d := by
    have := Nat.div_add_mod d h
    rw [Nat.mul_comm] at this
    exact this
  omega

/-- Binary sibling index: swaps `2q ↔ 2q + 1`. -/
def sibOf (x : ℕ) : ℕ :=
  if x % 2 = 0 then x + 1 else x - 1

/-- `sibOf x < 2 ^ e` whenever `x < 2 ^ e` and `1 ≤ e`. -/
theorem sibOf_lt {x e : ℕ} (hx : x < 2 ^ e) (he : 1 ≤ e) : sibOf x < 2 ^ e := by
  have heven : 2 ^ e % 2 = 0 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
    rw [pow_succ]
    omega
  unfold sibOf
  split_ifs with h <;> omega

/-- `sibOf x` differs from `x`. -/
theorem sibOf_ne (x : ℕ) : sibOf x ≠ x := by
  unfold sibOf
  split_ifs <;> omega

/-- `sibOf x` shares the exact same parent `x / 2`. -/
theorem sibOf_div_two (x : ℕ) : sibOf x / 2 = x / 2 := by
  unfold sibOf
  split_ifs <;> omega

/-- Unordered pair `{x, sibOf x}` equals `{2 * (x / 2), 2 * (x / 2) + 1}`, so `max` over
`(x, sibOf x)` equals `max` over `(2 * (x / 2), 2 * (x / 2) + 1)`. -/
theorem max_self_sibOf (f : ℕ → ℕ) (x : ℕ) :
    max (f x) (f (sibOf x)) = max (f (2 * (x / 2))) (f (2 * (x / 2) + 1)) := by
  unfold sibOf
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · have hx : x = 2 * (x / 2) := by omega
    simp only [h0, ite_true]
    rw [← hx]
  · have hx : x = 2 * (x / 2) + 1 := by omega
    have hsub : x - 1 = 2 * (x / 2) := by omega
    simp only [h1, show (1 : ℕ) ≠ 0 by decide, ite_false, hsub]
    rw [← hx, max_comm]

/-- Static set of memory cells probed by `Insert(i)`: one path block per super-level
(`≤ k / h + 1` cells). -/
def rangeInsertCells (m k h : ℕ) (hk : m ≤ 2 ^ k) (i : Fin m) : Finset (Fin (treeNumCells k h)) :=
  (Finset.range (superLevels k h)).attach.image fun ℓ =>
    blockAddr k h ℓ.1 (Finset.mem_range.1 ℓ.2)
      (pathBlock k h i ℓ.1) (pathBlock_lt hk i (Finset.mem_range.1 ℓ.2))

/-- `Insert(i)` probes at most `superLevels k h = k / h + 1` cells. -/
theorem rangeInsertCells_card_le (m k h : ℕ) (hk : m ≤ 2 ^ k) (i : Fin m) :
    (rangeInsertCells m k h hk i).card ≤ superLevels k h := by
  unfold rangeInsertCells
  calc ((Finset.range (superLevels k h)).attach.image _).card
      ≤ (Finset.range (superLevels k h)).attach.card := Finset.card_image_le
    _ = superLevels k h := by rw [Finset.card_attach, Finset.card_range]

/-- Every path node cell lies in `rangeInsertCells`. -/
theorem nodeCell_pathPos_mem_insertCells {m k h : ℕ} (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    {d : ℕ} (hd : d ≤ k) :
    nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) ∈ rangeInsertCells m k h hk i := by
  rw [nodeCell_pathPos_eq hk hh i hd]
  unfold rangeInsertCells
  exact Finset.mem_image.2
    ⟨⟨d / h, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hd))⟩,
     Finset.mem_attach _ _, rfl⟩

/-- Sibling cells at super-levels `1 ≤ ℓ < superLevels k h` needed by `Delete(i)` and `Pred(i)`. -/
def rangeSibCells (m k h : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m) :
    Finset (Fin (treeNumCells k h)) :=
  ((Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ)).attach.image
    fun (ℓ : {x // x ∈ (Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ)}) =>
      have hmem := Finset.mem_filter.1 ℓ.2
      have hℓlt : ℓ.1 < superLevels k h := Finset.mem_range.1 hmem.1
      have hℓ1 : 1 ≤ ℓ.1 := hmem.2
      have hpos : 1 ≤ ℓ.1 * h := Nat.mul_pos hℓ1 hh
      blockAddr k h ℓ.1 hℓlt
        (sibOf (pathBlock k h i ℓ.1)) (sibOf_lt (pathBlock_lt hk i hℓlt) hpos)

/-- At most `superLevels k h - 1` sibling cells exist across super-levels `1, ..., L - 1`. -/
theorem rangeSibCells_card_le (m k h : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m) :
    (rangeSibCells m k h hk hh i).card ≤ superLevels k h - 1 := by
  unfold rangeSibCells
  have hsub : (Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ) ⊆
      (Finset.range (superLevels k h)).erase 0 := by
    intro ℓ hℓ
    have h' := Finset.mem_filter.1 hℓ
    exact Finset.mem_erase.2 ⟨by omega, h'.1⟩
  have h0mem : 0 ∈ Finset.range (superLevels k h) :=
    Finset.mem_range.2 (Nat.succ_pos _)
  calc (((Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ)).attach.image _).card
      ≤ ((Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ)).attach.card :=
        Finset.card_image_le
    _ = ((Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ)).card :=
        Finset.card_attach
    _ ≤ ((Finset.range (superLevels k h)).erase 0).card := Finset.card_le_card hsub
    _ = superLevels k h - 1 := by rw [Finset.card_erase_of_mem h0mem, Finset.card_range]

/-- Static set of memory cells probed by `Delete(i)` (and enclosing `Pred(i)`): path cells plus
super-level sibling cells (`≤ 2 * superLevels k h - 1` cells). -/
def rangeDeleteCells (m k h : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m) :
    Finset (Fin (treeNumCells k h)) :=
  rangeInsertCells m k h hk i ∪ rangeSibCells m k h hk hh i

/-- `Delete(i)` probes at most `2 * superLevels k h - 1` cells. -/
theorem rangeDeleteCells_card_le (m k h : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m) :
    (rangeDeleteCells m k h hk hh i).card ≤ 2 * superLevels k h - 1 := by
  unfold rangeDeleteCells
  have h1 := rangeInsertCells_card_le m k h hk i
  have h2 := rangeSibCells_card_le m k h hk hh i
  have hL : 1 ≤ superLevels k h := Nat.succ_pos _
  have hu := Finset.card_union_le (rangeInsertCells m k h hk i) (rangeSibCells m k h hk hh i)
  omega

/-- Every sibling node `(d + 1, sibOf (pathPos k i (d + 1)))` (`d < k`) resides in a cell of
`rangeDeleteCells m k h hk hh i`. -/
theorem nodeCell_sib_mem_deleteCells {m k h : ℕ} (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    {d : ℕ} (hd : d < k) :
    nodeCell k h hh (d + 1) hd (sibOf (pathPos k i (d + 1)))
      (sibOf_lt (pathPos_lt hk i hd) (Nat.succ_pos d)) ∈ rangeDeleteCells m k h hk hh i := by
  by_cases hmod : (d + 1) % h = 0
  · apply Finset.mem_union_right
    unfold rangeSibCells
    have hℓlt : (d + 1) / h < superLevels k h :=
      Nat.lt_succ_of_le (Nat.div_le_div_right hd)
    have hℓ1 : 1 ≤ (d + 1) / h := by
      have hdm : h * ((d + 1) / h) + (d + 1) % h = d + 1 := Nat.div_add_mod (d + 1) h
      by_contra h0
      have hz : (d + 1) / h = 0 := Nat.lt_one_iff.1 (lt_of_not_ge h0)
      rw [hz, Nat.mul_zero, hmod] at hdm
      omega
    have hmem : (d + 1) / h ∈ (Finset.range (superLevels k h)).filter (fun ℓ => 1 ≤ ℓ) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hℓlt, hℓ1⟩
    refine Finset.mem_image.2 ⟨⟨(d + 1) / h, hmem⟩, Finset.mem_attach _ _, ?_⟩
    unfold nodeCell blockAddr pathPos pathBlock
    apply Fin.ext
    dsimp only
    congr 1
    simp only [hmod, pow_zero, Nat.div_one]
    have heq : (d + 1) / h * h = d + 1 := by
      have hdm := Nat.div_add_mod (d + 1) h
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
      exact hdm
    rw [heq]
  · apply Finset.mem_union_left
    unfold rangeInsertCells
    have hℓlt : (d + 1) / h < superLevels k h :=
      Nat.lt_succ_of_le (Nat.div_le_div_right hd)
    refine Finset.mem_image.2 ⟨⟨(d + 1) / h, Finset.mem_range.2 hℓlt⟩, Finset.mem_attach _ _, ?_⟩
    unfold nodeCell blockAddr pathPos pathBlock
    apply Fin.ext
    dsimp only
    congr 1
    have hmod_pos : 1 ≤ (d + 1) % h := by omega
    obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hmod_pos
    have hdiv_sib : sibOf (i.1 / 2 ^ (k - (d + 1))) / 2 ^ ((d + 1) % h) =
        (i.1 / 2 ^ (k - (d + 1))) / 2 ^ ((d + 1) % h) := by
      rw [hr', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, sibOf_div_two]
    rw [hdiv_sib, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    have hdm : (d + 1) / h * h + (d + 1) % h = d + 1 := by
      have := Nat.div_add_mod (d + 1) h
      rw [Nat.mul_comm] at this
      exact this
    omega

/-- Read a tree node's stored value from packed memory `mem`. -/
def readNode (m k h w : ℕ) (hh : 1 ≤ h) (mem : Mem (treeNumCells k h) w)
    (d : ℕ) (hd : d ≤ k) (p : ℕ) (hp : p < 2 ^ d) : ℕ :=
  unpackDigit (slotBase m) (mem (nodeCell k h hh d hd p hp)).1 (nodeSlot h hh d p).1

/-- Repack a single `w`-bit cell by applying `upd` to each of its `2 ^ h - 1` slots. -/
def updateCellWord (m h w : ℕ) (hw : (2 ^ h - 1) * nodeBits m ≤ w)
    (oldWord : Fin (2 ^ w)) (upd : Fin (2 ^ h - 1) → ℕ → ℕ)
    (hupd : ∀ s v, v < slotBase m → upd s v < slotBase m) : Fin (2 ^ w) :=
  ⟨packDigits (2 ^ h - 1) (slotBase m) (fun s => upd s (unpackDigit (slotBase m) oldWord.1 s.1)),
   Nat.lt_of_lt_of_le
     (packDigits_lt (slotBase_pos m) _ (fun s => hupd s _ (Nat.mod_lt _ (slotBase_pos m))))
     (slotBase_pow_le_two_pow hw)⟩

/-- Reading slot `s` from `updateCellWord` equals `upd s` applied to the old slot value. -/
theorem unpackDigit_updateCellWord (m h w : ℕ) (hw : (2 ^ h - 1) * nodeBits m ≤ w)
    (oldWord : Fin (2 ^ w)) (upd : Fin (2 ^ h - 1) → ℕ → ℕ)
    (hupd : ∀ s v, v < slotBase m → upd s v < slotBase m) (s : Fin (2 ^ h - 1)) :
    unpackDigit (slotBase m) (updateCellWord m h w hw oldWord upd hupd).1 s.1 =
      upd s (unpackDigit (slotBase m) oldWord.1 s.1) :=
  unpackDigit_packDigits _ (fun s' => hupd s' _ (Nat.mod_lt _ (slotBase_pos m))) s

/-- Wait-free `List.find?` helper over `List.range (k + 1)` locating the unique depth `d ≤ k`
whose path node `(d, pathPos k i d)` maps to `(c, s)`, if any. -/
def findPathDepth (m k h : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    (c : Fin (treeNumCells k h)) (s : Fin (2 ^ h - 1)) : Option ℕ :=
  (List.range (k + 1)).find? fun d =>
    if hd : d ≤ k then
      decide (nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) = c ∧
        nodeSlot h hh d (pathPos k i d) = s)
    else false

/-- `findPathDepth` returns `some d` iff `d ≤ k` and `(d, pathPos k i d)` maps to `(c, s)`. -/
theorem findPathDepth_eq_some_iff {m k h : ℕ} (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    (c : Fin (treeNumCells k h)) (s : Fin (2 ^ h - 1)) (d : ℕ) :
    findPathDepth m k h hk hh i c s = some d ↔
      ∃ hd : d ≤ k,
        nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) = c ∧
        nodeSlot h hh d (pathPos k i d) = s := by
  unfold findPathDepth
  constructor
  · intro hfind
    have hmem : d ∈ List.range (k + 1) := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    have hd : d ≤ k := Nat.lt_succ_iff.1 (List.mem_range.1 hmem)
    simp only [hd, dite_true, decide_eq_true_eq] at hpred
    exact ⟨hd, hpred⟩
  · rintro ⟨hd, hc, hs⟩
    cases hres : (List.range (k + 1)).find? (fun d' =>
        if hd' : d' ≤ k then
          decide (nodeCell k h hh d' hd' (pathPos k i d') (pathPos_lt hk i hd') = c ∧
            nodeSlot h hh d' (pathPos k i d') = s)
        else false) with
    | none =>
        have hfalse := List.find?_eq_none.1 hres d (List.mem_range.2 (Nat.lt_succ_of_le hd))
        simp only [hd, dite_true, decide_eq_true_eq] at hfalse
        exact absurd ⟨hc, hs⟩ hfalse
    | some d' =>
        have hmem' : d' ∈ List.range (k + 1) := List.mem_of_find?_eq_some hres
        have hpred' := List.find?_some hres
        have hd' : d' ≤ k := Nat.lt_succ_iff.1 (List.mem_range.1 hmem')
        simp only [hd', dite_true, decide_eq_true_eq] at hpred'
        have hdeq : d' = d :=
          (nodeCell_slot_injective hh (hpred'.1.trans hc.symm) (hpred'.2.trans hs.symm)).1
        rw [hdeq]

/-- `findPathDepth` returns `none` iff no path node maps to `(c, s)`. -/
theorem findPathDepth_eq_none_iff {m k h : ℕ} (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    (c : Fin (treeNumCells k h)) (s : Fin (2 ^ h - 1)) :
    findPathDepth m k h hk hh i c s = none ↔
      ∀ (d : ℕ) (hd : d ≤ k),
        ¬ (nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) = c ∧
           nodeSlot h hh d (pathPos k i d) = s) := by
  constructor
  · intro hnone d hd hboth
    have hsome := (findPathDepth_eq_some_iff hk hh i c s d).2 ⟨hd, hboth⟩
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases hres : findPathDepth m k h hk hh i c s with
    | none => rfl
    | some d =>
        obtain ⟨hd, hboth⟩ := (findPathDepth_eq_some_iff hk hh i c s d).1 hres
        exact absurd hboth (hall d hd)

/-- Computable `Insert(i)` cell update using `findPathDepth` (depends ONLY on `i`, `c`, `oldWord`). -/
def rangeInsertCellUpdateComp (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) (i : Fin m)
    (c : Fin (treeNumCells k h)) (oldWord : Fin (2 ^ w)) : Fin (2 ^ w) :=
  updateCellWord m h w hw oldWord
    (fun s v =>
      match findPathDepth m k h hk hh i c s with
      | some _ => max v (i.1 + 1)
      | none => v)
    (fun s v hv => by
      cases findPathDepth m k h hk hh i c s with
      | none => exact hv
      | some _ => exact max_lt hv (Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.2) (succ_le_slotBase m)))

/-- Bottom-up path recomputation for `Delete(i)` given a read-only view `view` of
`rangeDeleteCells m k h hk hh i`. Here `rem ≤ k` represents height above the leaf level
(`d = k - rem`). -/
def deletePathVal (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    (view : rangeDeleteCells m k h hk hh i → Fin (2 ^ w)) :
    (rem : ℕ) → rem ≤ k → ℕ
  | 0, _ => 0
  | rem + 1, hrem =>
      have hd : k - (rem + 1) < k := by omega
      have hchild : k - (rem + 1) + 1 ≤ k := hd
      let sibWord :=
        view ⟨nodeCell k h hh (k - (rem + 1) + 1) hchild
                (sibOf (pathPos k i (k - (rem + 1) + 1)))
                (sibOf_lt (pathPos_lt hk i hchild) (Nat.succ_pos _)),
              nodeCell_sib_mem_deleteCells hk hh i hd⟩
      let sibVal :=
        unpackDigit (slotBase m) sibWord.1
          (nodeSlot h hh (k - (rem + 1) + 1) (sibOf (pathPos k i (k - (rem + 1) + 1)))).1
      max (deletePathVal m k h w hk hh i view rem (by omega)) sibVal

/-- Every value computed by `deletePathVal` is strictly below `slotBase m`. -/
theorem deletePathVal_lt_slotBase (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    (view : rangeDeleteCells m k h hk hh i → Fin (2 ^ w)) (rem : ℕ) (hrem : rem ≤ k) :
    deletePathVal m k h w hk hh i view rem hrem < slotBase m := by
  induction rem with
  | zero => exact slotBase_pos m
  | succ rem ih =>
      simp only [deletePathVal]
      exact max_lt (ih (by omega)) (Nat.mod_lt _ (slotBase_pos m))

/-- Computable `Delete(i)` cell transition using `findPathDepth`. -/
def rangeDeleteUpdateValComp (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) (i : Fin m)
    (view : rangeDeleteCells m k h hk hh i → Fin (2 ^ w)) :
    rangeDeleteCells m k h hk hh i → Fin (2 ^ w) :=
  fun c =>
    updateCellWord m h w hw (view c)
      (fun s v =>
        match findPathDepth m k h hk hh i c.1 s with
        | none => v
        | some d =>
            if hd : d ≤ k then deletePathVal m k h w hk hh i view (k - d) (by omega) else v)
      (fun s v hv => by
        cases findPathDepth m k h hk hh i c.1 s with
        | none => exact hv
        | some d =>
            dsimp only
            split_ifs
            · exact deletePathVal_lt_slotBase m k h w hk hh i view (k - d) (by omega)
            · exact hv)

/-- Computable `Pred(i)` evaluation over `rangeDeleteCells m k h hk hh i`: takes the maximum of
leaf `(k, i)` and every left-sibling `(d + 1, pathPos k i (d + 1) - 1)` where the path to `i`
branches right (`pathPos k i (d + 1) % 2 = 1`). -/
def rangePredEval (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (i : Fin m)
    (view : rangeDeleteCells m k h hk hh i → Fin (2 ^ w)) : Option (Fin m) :=
  let leafWord :=
    view ⟨nodeCell k h hh k (le_refl k) (pathPos k i k) (pathPos_lt hk i (le_refl k)),
          Finset.mem_union_left _ (nodeCell_pathPos_mem_insertCells hk hh i (le_refl k))⟩
  let leafVal := unpackDigit (slotBase m) leafWord.1 (nodeSlot h hh k (pathPos k i k)).1
  let leftMax :=
    (List.range k).foldl
      (fun acc d =>
        if hd : d < k then
          if pathPos k i (d + 1) % 2 = 1 then
            let sibWord :=
              view ⟨nodeCell k h hh (d + 1) hd (sibOf (pathPos k i (d + 1)))
                      (sibOf_lt (pathPos_lt hk i hd) (Nat.succ_pos d)),
                    nodeCell_sib_mem_deleteCells hk hh i hd⟩
            let sibVal :=
              unpackDigit (slotBase m) sibWord.1
                (nodeSlot h hh (d + 1) (sibOf (pathPos k i (d + 1)))).1
            max acc sibVal
          else acc
        else acc)
      leafVal
  decodeOpt leftMax

/-- **Executable Height-`h` Packed Non-Adaptive Binary Range Tree (`Theorem 3`,
Boninger–Brody–Kephart 2017):**
Stores a complete binary max-tree over `2 ^ k ≥ m` leaves packed into height-`h` subtrees
(`2 ^ h - 1` nodes per `w`-bit word). Supports memoryless `Insert` in `≤ k / h + 1` probes and
non-adaptive `Delete` and `Pred` in `≤ 2 * (k / h + 1) - 1` probes. -/
def packedRangeTreeDS (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) :
    NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m))
      (treeNumCells k h) w (2 * superLevels k h - 1) (2 * superLevels k h - 1) where
  initMem := fun _ => ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩
  updateCells
    | .insert i => rangeInsertCells m k h hk i
    | .delete i => rangeDeleteCells m k h hk hh i
  updateCells_card_le u := by
    cases u with
    | insert i =>
        dsimp only
        have h1 := rangeInsertCells_card_le m k h hk i
        have hL : 1 ≤ superLevels k h := Nat.succ_pos _
        omega
    | delete i => exact rangeDeleteCells_card_le m k h hk hh i
  updateVal
    | .insert i => fun view c => rangeInsertCellUpdateComp m k h w hk hh hw i c.1 (view c)
    | .delete i => rangeDeleteUpdateValComp m k h w hk hh hw i
  queryCells i := rangeDeleteCells m k h hk hh i
  queryCells_card_le i := rangeDeleteCells_card_le m k h hk hh i
  queryEval i := rangePredEval m k h w hk hh i

/-- Representation invariant of `packedRangeTreeDS`: every tree node `(d, p)` stores
`subtreeMax k T d p`. -/
def RangeTreeInv (m k h w : ℕ) (hh : 1 ≤ h) (T : Finset (Fin m))
    (mem : Mem (treeNumCells k h) w) : Prop :=
  ∀ (d : ℕ) (hd : d ≤ k) (p : ℕ) (hp : p < 2 ^ d),
    readNode m k h w hh mem d hd p hp = subtreeMax k T d p

/-- The all-zero initial memory satisfies `RangeTreeInv` for `T = ∅`. -/
theorem rangeTreeInv_init (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) :
    RangeTreeInv m k h w hh ∅ (packedRangeTreeDS m k h w hk hh hw).initMem := by
  intro d hd p hp
  simp [readNode, packedRangeTreeDS, unpackDigit, subtreeMax_empty]

/-- `Insert(i)` preserves `RangeTreeInv`. -/
theorem rangeTreeInv_insert (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) (T : Finset (Fin m)) (mem : Mem (treeNumCells k h) w)
    (hinv : RangeTreeInv m k h w hh T mem) (i : Fin m) :
    RangeTreeInv m k h w hh (insert i T)
      ((packedRangeTreeDS m k h w hk hh hw).stepUpdate (.insert i) mem) := by
  intro d hd p hp
  rw [subtreeMax_insert]
  unfold readNode
  dsimp only [NonAdapDynDS.stepUpdate, packedRangeTreeDS]
  by_cases hmem : nodeCell k h hh d hd p hp ∈ rangeInsertCells m k h hk i
  · simp only [hmem, dite_true, rangeInsertCellUpdateComp]
    rw [unpackDigit_updateCellWord]
    by_cases hpath : i.1 / 2 ^ (k - d) = p
    · have hpEq : pathPos k i d = p := hpath
      have hfind :
          findPathDepth m k h hk hh i (nodeCell k h hh d hd p hp) (nodeSlot h hh d p) = some d := by
        refine (findPathDepth_eq_some_iff hk hh i _ _ d).2 ⟨hd, ?_, ?_⟩
        · simp [hpEq]
        · simp [hpEq]
      simp only [hfind, hpath, ite_true]
      have hold := hinv d hd p hp
      unfold readNode at hold
      rw [hold]
    · have hnone :
          findPathDepth m k h hk hh i (nodeCell k h hh d hd p hp) (nodeSlot h hh d p) = none := by
        refine (findPathDepth_eq_none_iff hk hh i _ _).2 fun d' hd' hboth => ?_
        have ⟨hdeq, hpeq⟩ := nodeCell_slot_injective hh hboth.1 hboth.2
        subst hdeq
        exact hpath hpeq
      simp only [hnone, hpath, ite_false]
      exact hinv d hd p hp
  · simp only [hmem, dite_false]
    have hpath : i.1 / 2 ^ (k - d) ≠ p := by
      intro heq
      have hcell := nodeCell_pathPos_mem_insertCells hk hh i hd
      have hEqCell : nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) =
          nodeCell k h hh d hd p hp := by
        simp [pathPos, heq]
      rw [hEqCell] at hcell
      exact hmem hcell
    simp only [hpath, ite_false]
    exact hinv d hd p hp

/-- Bottom-up `deletePathVal` computes `subtreeMax k (T.erase i) (k - rem) (pathPos k i (k - rem))`
whenever `mem` satisfies `RangeTreeInv` for `T`. -/
theorem deletePathVal_eq_subtreeMax (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (T : Finset (Fin m)) (mem : Mem (treeNumCells k h) w)
    (hinv : RangeTreeInv m k h w hh T mem) (i : Fin m) :
    ∀ (rem : ℕ) (hrem : rem ≤ k),
      deletePathVal m k h w hk hh i (fun c => mem c.1) rem hrem =
        subtreeMax k (T.erase i) (k - rem) (pathPos k i (k - rem)) := by
  intro rem
  induction rem with
  | zero =>
      intro _
      simp only [deletePathVal, Nat.sub_zero]
      have hpk : pathPos k i k = i.1 := by simp [pathPos]
      rw [hpk, subtreeMax_erase_leaf]
  | succ rem ih =>
      intro hrem
      simp only [deletePathVal]
      have hd_lt : k - (rem + 1) < k := by omega
      have hsucc : k - (rem + 1) + 1 = k - rem := by omega
      have hinv_sib :=
        hinv (k - (rem + 1) + 1) hd_lt (sibOf (pathPos k i (k - (rem + 1) + 1)))
          (sibOf_lt (pathPos_lt hk i hd_lt) (Nat.succ_pos _))
      unfold readNode at hinv_sib
      rw [ih (by omega), hinv_sib]
      have hne_sib :
          i.1 / 2 ^ (k - (k - (rem + 1) + 1)) ≠ sibOf (pathPos k i (k - (rem + 1) + 1)) :=
        (sibOf_ne _).symm
      rw [← subtreeMax_erase_of_ne k T i _ _ hne_sib, subtreeMax_children k (T.erase i) hd_lt]
      have hparent : pathPos k i (k - (rem + 1) + 1) / 2 = pathPos k i (k - (rem + 1)) := by
        unfold pathPos
        have hexp : k - (k - (rem + 1)) = (k - (k - (rem + 1) + 1)) + 1 := by omega
        rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul]
      have hmax := max_self_sibOf (subtreeMax k (T.erase i) (k - (rem + 1) + 1))
        (pathPos k i (k - (rem + 1) + 1))
      rw [hparent] at hmax
      rw [← hmax, hsucc]

/-- `Delete(i)` preserves `RangeTreeInv`. -/
theorem rangeTreeInv_delete (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) (T : Finset (Fin m)) (mem : Mem (treeNumCells k h) w)
    (hinv : RangeTreeInv m k h w hh T mem) (i : Fin m) :
    RangeTreeInv m k h w hh (T.erase i)
      ((packedRangeTreeDS m k h w hk hh hw).stepUpdate (.delete i) mem) := by
  intro d hd p hp
  unfold readNode
  dsimp only [NonAdapDynDS.stepUpdate, packedRangeTreeDS]
  by_cases hmem : nodeCell k h hh d hd p hp ∈ rangeDeleteCells m k h hk hh i
  · simp only [hmem, dite_true, rangeDeleteUpdateValComp]
    rw [unpackDigit_updateCellWord]
    by_cases hpath : i.1 / 2 ^ (k - d) = p
    · have hpEq : pathPos k i d = p := hpath
      have hfind :
          findPathDepth m k h hk hh i (nodeCell k h hh d hd p hp) (nodeSlot h hh d p) = some d := by
        refine (findPathDepth_eq_some_iff hk hh i _ _ d).2 ⟨hd, ?_, ?_⟩
        · simp [hpEq]
        · simp [hpEq]
      simp only [hfind, hd, dite_true]
      rw [deletePathVal_eq_subtreeMax m k h w hk hh T mem hinv i (k - d) (by omega)]
      have hkd : k - (k - d) = d := Nat.sub_sub_self hd
      simp only [hkd, hpEq]
    · have hnone :
          findPathDepth m k h hk hh i (nodeCell k h hh d hd p hp) (nodeSlot h hh d p) = none := by
        refine (findPathDepth_eq_none_iff hk hh i _ _).2 fun d' hd' hboth => ?_
        have ⟨hdeq, hpeq⟩ := nodeCell_slot_injective hh hboth.1 hboth.2
        subst hdeq
        exact hpath hpeq
      simp only [hnone]
      rw [subtreeMax_erase_of_ne k T i d p hpath]
      exact hinv d hd p hp
  · simp only [hmem, dite_false]
    have hpath : i.1 / 2 ^ (k - d) ≠ p := by
      intro heq
      have hcell : nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) ∈
          rangeDeleteCells m k h hk hh i :=
        Finset.mem_union_left _ (nodeCell_pathPos_mem_insertCells hk hh i hd)
      have hEqCell : nodeCell k h hh d hd (pathPos k i d) (pathPos_lt hk i hd) =
          nodeCell k h hh d hd p hp := by
        simp [pathPos, heq]
      rw [hEqCell] at hcell
      exact hmem hcell
    rw [subtreeMax_erase_of_ne k T i d p hpath]
    exact hinv d hd p hp

/-- Any sequence of `Insert` / `Delete` operations preserves `RangeTreeInv`. -/
theorem rangeTreeInv_runOps (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) (ops : List (UpdateOp m)) :
    RangeTreeInv m k h w hh (applyOps ops)
      ((packedRangeTreeDS m k h w hk hh hw).runOps ops) := by
  have haux : ∀ (T : Finset (Fin m)) (mem : Mem (treeNumCells k h) w),
      RangeTreeInv m k h w hh T mem →
      RangeTreeInv m k h w hh (applyOpsFrom T ops)
        ((packedRangeTreeDS m k h w hk hh hw).runOpsFrom mem ops) := by
    induction ops with
    | nil => intro T mem hinv; exact hinv
    | cons op rest ih =>
        intro T mem hinv
        cases op with
        | insert i =>
            exact ih _ _ (rangeTreeInv_insert m k h w hk hh hw T mem hinv i)
        | delete i =>
            exact ih _ _ (rangeTreeInv_delete m k h w hk hh hw T mem hinv i)
  exact haux ∅ _ (rangeTreeInv_init m k h w hk hh hw)

/-- Foldl-of-max characterization over a list of natural numbers. -/
theorem foldl_max_eq_sup (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc d => max acc (f d)) init = max init (L.toFinset.sup f) := by
  induction L generalizing init with
  | nil => simp
  | cons d rest ih =>
      simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert]
      rw [ih (max init (f d))]
      exact max_assoc init (f d) (rest.toFinset.sup f)

/-- Helper lemma: `foldl` with an agreeing step function produces the same result. -/
theorem foldl_congr {α β : Type} (L : List β) (f g : α → β → α) (init : α)
    (h : ∀ acc x, x ∈ L → f acc x = g acc x) :
    L.foldl f init = L.foldl g init := by
  induction L generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl_cons]
      rw [h init x (List.mem_cons_self ..)]
      exact ih (g init x) (fun acc y hy => h acc y (List.mem_cons_of_mem x hy))

/-- `Pred(i)` on any memory satisfying `RangeTreeInv` returns exact `predStd T i`. -/
theorem rangePredEval_correct (m k h w : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w)
    (T : Finset (Fin m)) (mem : Mem (treeNumCells k h) w)
    (hinv : RangeTreeInv m k h w hh T mem) (i : Fin m) :
    (packedRangeTreeDS m k h w hk hh hw).evalQuery i mem = predStd T i := by
  unfold NonAdapDynDS.evalQuery packedRangeTreeDS rangePredEval
  dsimp only
  let f : ℕ → ℕ := fun d =>
    if _hd : d < k then
      if pathPos k i (d + 1) % 2 = 1 then
        subtreeMax k T (d + 1) (pathPos k i (d + 1) - 1)
      else 0
    else 0
  have hleaf :
      unpackDigit (slotBase m)
        (mem (nodeCell k h hh k (le_refl k) (pathPos k i k) (pathPos_lt hk i (le_refl k)))).1
        (nodeSlot h hh k (pathPos k i k)).1 = subtreeMax k T k i.1 := by
    have h1 := hinv k (le_refl k) (pathPos k i k) (pathPos_lt hk i (le_refl k))
    unfold readNode at h1
    rw [h1]
    congr 1
    simp [pathPos]
  have hfold :
      (List.range k).foldl
        (fun acc d =>
          if hd : d < k then
            if pathPos k i (d + 1) % 2 = 1 then
              max acc
                (unpackDigit (slotBase m)
                  (mem (nodeCell k h hh (d + 1) hd (sibOf (pathPos k i (d + 1)))
                    (sibOf_lt (pathPos_lt hk i hd) (Nat.succ_pos d)))).1
                  (nodeSlot h hh (d + 1) (sibOf (pathPos k i (d + 1)))).1)
            else acc
          else acc)
        (unpackDigit (slotBase m)
          (mem (nodeCell k h hh k (le_refl k) (pathPos k i k) (pathPos_lt hk i (le_refl k)))).1
          (nodeSlot h hh k (pathPos k i k)).1) =
      (List.range k).foldl (fun acc d => max acc (f d)) (subtreeMax k T k i.1) := by
    rw [hleaf]
    apply foldl_congr
    intro acc d hdmem
    have hd : d < k := List.mem_range.1 hdmem
    simp only [f, hd, dite_true]
    by_cases hodd : pathPos k i (d + 1) % 2 = 1
    · simp only [hodd, ite_true]
      have hsib : sibOf (pathPos k i (d + 1)) = pathPos k i (d + 1) - 1 := by
        unfold sibOf
        simp [hodd]
      have h1 := hinv (d + 1) hd (sibOf (pathPos k i (d + 1)))
        (sibOf_lt (pathPos_lt hk i hd) (Nat.succ_pos d))
      unfold readNode at h1
      rw [h1, hsib]
    · simp [hodd]
  rw [hfold, foldl_max_eq_sup]
  have hrange : (List.range k).toFinset = Finset.range k := by
    ext x
    simp
  rw [hrange]
  have heq_enc :
      max (subtreeMax k T k i.1) ((Finset.range k).sup f) = encodeOpt (predStd T i) := by
    rw [encodeOpt_predStd_eq_sup]
    apply le_antisymm
    · apply max_le
      · unfold subtreeMax
        apply Finset.sup_le
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hxle : x ≤ i := by
          have : x.1 = i.1 := by simpa using hx'.2
          exact le_of_eq (Fin.ext this)
        exact Finset.le_sup (f := fun x : Fin m => x.1 + 1) (Finset.mem_filter.2 ⟨hx'.1, hxle⟩)
      · apply Finset.sup_le
        intro d hdmem
        have hd : d < k := Finset.mem_range.1 hdmem
        simp only [f, hd, dite_true]
        split_ifs with hodd
        · unfold subtreeMax
          apply Finset.sup_le
          intro x hx
          have hx' := Finset.mem_filter.1 hx
          have hxle : x ≤ i := by
            have hle_nat : x.1 ≤ i.1 :=
              (binary_prefix_le_iff k x.1 i.1 (Nat.lt_of_lt_of_le x.2 hk)
                (Nat.lt_of_lt_of_le i.2 hk)).2
                (Or.inr ⟨d, hd, hodd, hx'.2⟩)
            exact hle_nat
          exact Finset.le_sup (f := fun x : Fin m => x.1 + 1) (Finset.mem_filter.2 ⟨hx'.1, hxle⟩)
        · exact Nat.zero_le _
    · apply Finset.sup_le
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hdecomp :=
        (binary_prefix_le_iff k x.1 i.1 (Nat.lt_of_lt_of_le x.2 hk)
          (Nat.lt_of_lt_of_le i.2 hk)).1 hx'.2
      rcases hdecomp with heq | ⟨d, hd, hodd, hpref⟩
      · refine le_trans ?_ (le_max_left _ _)
        unfold subtreeMax
        exact Finset.le_sup (f := fun y : Fin m => y.1 + 1)
          (Finset.mem_filter.2 ⟨hx'.1, by simp [heq]⟩)
      · refine le_trans ?_ (le_max_right _ _)
        have hfd : x.1 + 1 ≤ f d := by
          have hodd' : pathPos k i (d + 1) % 2 = 1 := hodd
          simp only [f, hd, dite_true, hodd', ite_true]
          unfold subtreeMax pathPos
          exact Finset.le_sup (f := fun y : Fin m => y.1 + 1)
            (Finset.mem_filter.2 ⟨hx'.1, hpref⟩)
        exact le_trans hfd (Finset.le_sup (Finset.mem_range.2 hd))
  rw [heq_enc, decodeOpt_encodeOpt]

/-- **Theorem 3 (Packed Range Tree Correctness and Bounds, Boninger–Brody–Kephart 2017):**
For any `m, k, h, w` with `m ≤ 2 ^ k`, `1 ≤ h`, and `(2 ^ h - 1) * Nat.clog 2 (m + 1) ≤ w`,
`packedRangeTreeDS m k h w hk hh hw` solves dynamic standard predecessor search for every
capacity `n`, using at most `k / h + 1` memoryless cell probes per `Insert` and at most
`2 * (k / h + 1) - 1 ≤ 2 * (k / h + 1)` non-adaptive cell probes per `Delete` and `Pred`. -/
theorem theorem3_packed_range_tree (m k h w n : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h)
    (hw : (2 ^ h - 1) * nodeBits m ≤ w) :
    (packedRangeTreeDS m k h w hk hh hw).SolvesPredecessor n ∧
      (∀ i : Fin m,
        ((packedRangeTreeDS m k h w hk hh hw).updateCells (.insert i)).card ≤ k / h + 1) ∧
      (∀ i : Fin m,
        ((packedRangeTreeDS m k h w hk hh hw).updateCells (.delete i)).card ≤ 2 * (k / h + 1)) ∧
      (∀ i : Fin m,
        ((packedRangeTreeDS m k h w hk hh hw).queryCells i).card ≤ 2 * (k / h + 1)) ∧
      (∀ (i : Fin m) (view₁ view₂) (c),
        view₁ c = view₂ c →
          (packedRangeTreeDS m k h w hk hh hw).updateVal (.insert i) view₁ c =
            (packedRangeTreeDS m k h w hk hh hw).updateVal (.insert i) view₂ c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ops _ i
    exact rangePredEval_correct m k h w hk hh hw (applyOps ops) _
      (rangeTreeInv_runOps m k h w hk hh hw ops) i
  · intro i
    exact rangeInsertCells_card_le m k h hk i
  · intro i
    dsimp only [packedRangeTreeDS]
    have h := rangeDeleteCells_card_le m k h hk hh i
    unfold superLevels at h
    omega
  · intro i
    dsimp only [packedRangeTreeDS]
    have h := rangeDeleteCells_card_le m k h hk hh i
    unfold superLevels at h
    omega
  · intro i view₁ view₂ c hEq
    simp only [packedRangeTreeDS, hEq]

/-- **Theorem 3 (Optimal Word-Packing Instantiation):**
Whenever `w ≥ Nat.clog 2 (m + 1)`, setting `k := Nat.clog 2 m` and
`h := Nat.log 2 (w / Nat.clog 2 (m + 1) + 1)` satisfies `1 ≤ h` and
`(2 ^ h - 1) * Nat.clog 2 (m + 1) ≤ w`, yielding a non-adaptive predecessor data structure with
worst-case update and query time
`t_u, t_q ≤ 2 * (Nat.clog 2 m / Nat.log 2 (w / Nat.clog 2 (m + 1) + 1) + 1)`
(matching `O(log m / log(w / log m))`). -/
theorem theorem3_optimal_word_packing (m w n : ℕ) (hm : 1 ≤ m) (hwm : nodeBits m ≤ w) :
    let k := Nat.clog 2 m
    let h := Nat.log 2 (w / nodeBits m + 1)
    let t := 2 * (k / h + 1) - 1
    1 ≤ h ∧
      (2 ^ h - 1) * nodeBits m ≤ w ∧
      ∃ (s : ℕ) (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t t),
        ds.SolvesPredecessor n ∧ t ≤ 2 * (k / h + 1) := by
  intro k h t
  have hbits_pos : 0 < nodeBits m := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hdiv_ge1 : 1 ≤ w / nodeBits m := (Nat.le_div_iff_mul_le hbits_pos).2 (by simpa using hwm)
  have hh1 : 1 ≤ h := by
    change 1 ≤ Nat.log 2 (w / nodeBits m + 1)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hpow : 2 ^ h ≤ w / nodeBits m + 1 :=
    Nat.pow_log_le_self 2 (by omega)
  have hpack : (2 ^ h - 1) * nodeBits m ≤ w := by
    calc (2 ^ h - 1) * nodeBits m
        ≤ (w / nodeBits m) * nodeBits m := Nat.mul_le_mul_right (nodeBits m) (by omega)
      _ ≤ w := Nat.div_mul_le_self w (nodeBits m)
  have hk : m ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) m
  refine ⟨hh1, hpack, treeNumCells k h, packedRangeTreeDS m k h w hk hh1 hpack, ?_, ?_⟩
  · exact (theorem3_packed_range_tree m k h w n hk hh1 hpack).1
  · omega

/-- Counterexample showing that `Theorem 3` requires `Nat.clog 2 (m + 1)` bits per node rather than
`Nat.clog 2 m`: at `m = 8`, `Nat.clog 2 8 = 3` yields only `2 ^ 3 = 8 < 9 = m + 1` distinct values
(insufficient for `{⊥, 1, ..., 8}`), whereas `Nat.clog 2 9 = 4` yields `2 ^ 4 = 16 ≥ 9`. -/
theorem counterexample_node_bits_m8 :
    2 ^ Nat.clog 2 8 < 8 + 1 ∧ 8 + 1 ≤ 2 ^ nodeBits 8 := by
  decide

/-! ### Section 3: Memoryless `Max()` and `Predecessor` Lower Bound (Theorem 4) -/

/-- The finite type of subsets of `Fin m` having cardinality at most `n`. -/
abbrev SubsetsLe (m n : ℕ) : Type := { T : Finset (Fin m) // T.card ≤ n }

/-- Exact cardinality of `SubsetsLe m n`: `∑ r ∈ Finset.range (n + 1), m.choose r`. -/
theorem card_subsetsLe (m n : ℕ) :
    Fintype.card (SubsetsLe m n) = ∑ r ∈ Finset.range (n + 1), m.choose r := by
  let U : Finset (Finset (Fin m)) :=
    (Finset.range (n + 1)).biUnion (fun r => (Finset.univ : Finset (Fin m)).powersetCard r)
  have hfilt : (Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ n)) = U := by
    ext T
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨T.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨r, hr, hcard⟩
      omega
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
        (fun r => (Finset.univ : Finset (Fin m)).powersetCard r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    have h1 := (Finset.mem_powersetCard.1 hT₁).2
    have h2 := (Finset.mem_powersetCard.1 hT₂).2
    exact hne (h1.symm.trans h2)
  rw [Fintype.card_subtype, hfilt, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Iterated memoryless `Max()` decoder loop (Boninger–Brody–Kephart, Section 4): repeatedly
queries `Max()`, records the returned maximum element `k`, and simulates `Delete(k)` on the
decoder's local memory (whose contents outside `C_Max` may be arbitrary). -/
def memlessMaxDecodeLoop {m s w t_u t_q : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q) :
    ℕ → Mem s w → Finset (Fin m) → Finset (Fin m)
  | 0, _, acc => acc
  | fuel + 1, mem, acc =>
      match ds.toNonAdapDynDS.evalQuery () mem with
      | none => acc
      | some k =>
          memlessMaxDecodeLoop ds fuel
            (ds.toNonAdapDynDS.stepUpdate (.delete k) mem) (insert k acc)

/-- Inductive correctness invariant of `memlessMaxDecodeLoop`: given any capacity-respecting
history `ops` producing `T = applyOps ops` (`T.card ≤ fuel`), any decoder memory `memDec` that
agrees with `ds.toNonAdapDynDS.runOps ops` on `C_Max = ds.queryCells ()` (with arbitrary contents
outside `C_Max`), and any accumulator `acc`, the loop outputs `T ∪ acc`. -/
theorem memlessMaxDecodeLoop_correct {m s w t_u t_q n : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.toNonAdapDynDS.SolvesMax n) :
    ∀ (fuel : ℕ) (ops : List (UpdateOp m)) (memDec : Mem s w) (acc : Finset (Fin m)),
      RespectsCapacity n ∅ ops →
      (applyOps ops).card ≤ fuel →
      (∀ c ∈ ds.queryCells (), memDec c = ds.toNonAdapDynDS.runOps ops c) →
      memlessMaxDecodeLoop ds fuel memDec acc = applyOps ops ∪ acc := by
  intro fuel
  induction fuel with
  | zero =>
      intro ops memDec acc _ hcard _
      have hemp : applyOps ops = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      simp [memlessMaxDecodeLoop, hemp]
  | succ fuel ih =>
      intro ops memDec acc hcap hcard hagree
      have hq : ds.toNonAdapDynDS.evalQuery () memDec = maxOp (applyOps ops) := by
        rw [ds.toNonAdapDynDS.evalQuery_eq_of_agrees_on () hagree, hsolve ops hcap]
      simp only [memlessMaxDecodeLoop, hq]
      cases hmax : maxOp (applyOps ops) with
      | none =>
          have hemp : applyOps ops = ∅ := (maxOp_eq_none_iff _).1 hmax
          simp [hemp]
      | some k =>
          have hkMem : k ∈ applyOps ops := ((maxOp_eq_some_iff _ k).1 hmax).1
          let ops' := ops ++ [.delete k]
          have hcap' : RespectsCapacity n ∅ ops' := respectsCapacity_append_delete hcap k
          have happly' : applyOps ops' = (applyOps ops).erase k := by
            simp [ops', applyOps_append, applyOpsFrom, applyUpdateOp]
          have hcard' : (applyOps ops').card ≤ fuel := by
            rw [happly', Finset.card_erase_of_mem hkMem]
            have hpos : 1 ≤ (applyOps ops).card := Finset.card_pos.2 ⟨k, hkMem⟩
            omega
          have hrun' :
              ds.toNonAdapDynDS.runOps ops' =
                ds.toNonAdapDynDS.stepUpdate (.delete k) (ds.toNonAdapDynDS.runOps ops) := by
            simp [ops', NonAdapDynDS.runOps_append, NonAdapDynDS.runOpsFrom]
          have hagree' :
              ∀ c ∈ ds.queryCells (),
                ds.toNonAdapDynDS.stepUpdate (.delete k) memDec c =
                  ds.toNonAdapDynDS.runOps ops' c := by
            rw [hrun']
            exact ds.stepUpdate_agrees_on (ds.queryCells ()) (.delete k) hagree
          dsimp only
          rw [ih ops' (ds.toNonAdapDynDS.stepUpdate (.delete k) memDec) (insert k acc)
                hcap' hcard' hagree', happly']
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hxk : x = k
          · subst hxk; simp [hkMem]
          · simp [hxk]

/-- Full memoryless `Max()` decoder parameterized by an arbitrary adversarial background memory
`junk : Mem s w` outside `C_Max`. -/
def memlessMaxDecode {m s w t_u t_q : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q)
    (junk : Mem s w) (msg : ds.queryCells () → Fin (2 ^ w)) : Finset (Fin m) :=
  memlessMaxDecodeLoop ds m (overwriteCells (ds.queryCells ()) junk msg) ∅

/-- Exact recovery of any `T ⊆ Fin m` (`|T| ≤ n`) from the contents of `C_Max` alone, for ANY
arbitrary background memory `junk` outside `C_Max`. -/
theorem memlessMaxDecode_encode {m s w t_u t_q n : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.toNonAdapDynDS.SolvesMax n) (junk : Mem s w)
    (T : Finset (Fin m)) (hT : T.card ≤ n) :
    memlessMaxDecode ds junk
      (restrictCells (ds.queryCells ()) (ds.toNonAdapDynDS.runOps (insertListOfFinset T))) = T := by
  unfold memlessMaxDecode
  have hcap := respectsCapacity_insertListOfFinset T hT
  have happly := applyOps_insertListOfFinset T
  have hcard : (applyOps (insertListOfFinset T)).card ≤ m := by
    rw [happly]
    calc T.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ T
      _ = m := by simp
  have hagree :
      ∀ c ∈ ds.queryCells (),
        overwriteCells (ds.queryCells ()) junk
          (restrictCells (ds.queryCells ()) (ds.toNonAdapDynDS.runOps (insertListOfFinset T))) c =
          ds.toNonAdapDynDS.runOps (insertListOfFinset T) c := by
    intro c hc
    simp [overwriteCells, restrictCells, hc]
  rw [memlessMaxDecodeLoop_correct ds hsolve m (insertListOfFinset T) _ ∅ hcap hcard hagree,
    happly, Finset.union_empty]

/-- **Theorem 4 (Capacity-`n` Binomial Strengthening):**
Any memoryless data structure solving `Max` on universe `Fin m` with capacity `n`, word size `w`,
and query complexity `t_q` must satisfy `∑ r ∈ Finset.range (n + 1), m.choose r ≤ 2 ^ (w * t_q)`. -/
theorem theorem4_memoryless_max_binomial {m s w t_u t_q n : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.toNonAdapDynDS.SolvesMax n) :
    (∑ r ∈ Finset.range (n + 1), m.choose r) ≤ 2 ^ (w * t_q) := by
  let enc : SubsetsLe m n → (ds.queryCells () → Fin (2 ^ w)) :=
    fun T => restrictCells (ds.queryCells ()) (ds.toNonAdapDynDS.runOps (insertListOfFinset T.1))
  let dec : (ds.queryCells () → Fin (2 ^ w)) → SubsetsLe m n :=
    fun msg =>
      let S := memlessMaxDecode ds ds.initMem msg
      if hS : S.card ≤ n then ⟨S, hS⟩ else ⟨∅, Nat.zero_le n⟩
  have hdec : ∀ T : SubsetsLe m n, dec (enc T) = T := by
    intro T
    have hrec : memlessMaxDecode ds ds.initMem (enc T) = T.1 :=
      memlessMaxDecode_encode ds hsolve ds.initMem T.1 T.2
    simp only [dec, hrec, T.2, dite_true]
  have hcard := card_le_pow_of_cell_coding (ds.queryCells ()) enc dec hdec
  rw [card_subsetsLe] at hcard
  have hpow : 2 ^ (w * (ds.queryCells ()).card) ≤ 2 ^ (w * t_q) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_left w (ds.queryCells_card_le ()))
  exact Nat.le_trans hcard hpow

/-- **Theorem 4 (Boninger–Brody–Kephart 2017, `Max`):**
Any memoryless data structure solving dynamic `Max` on universe `Fin m` with capacity `n ≥ m`
must satisfy `m ≤ w * t_q` (and hence `m ≤ w * max t_q t_u`, i.e., `max{t_q, t_u} ≥ m / w`). -/
theorem theorem4_memoryless_max {m s w t_u t_q n : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.toNonAdapDynDS.SolvesMax n) (hmn : m ≤ n) :
    m ≤ w * t_q ∧ m ≤ w * max t_q t_u := by
  have hbin := theorem4_memoryless_max_binomial ds hsolve
  have hsum : 2 ^ m ≤ ∑ r ∈ Finset.range (n + 1), m.choose r := by
    rw [← Nat.sum_range_choose m]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hmn))
  have hpow : 2 ^ m ≤ 2 ^ (w * t_q) := Nat.le_trans hsum hbin
  have hle : m ≤ w * t_q := by
    by_contra hnot
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (lt_of_not_ge hnot)
    omega
  exact ⟨hle, Nat.le_trans hle (Nat.mul_le_mul_left w (le_max_left t_q t_u))⟩

/-- **Theorem 4 (Boninger–Brody–Kephart 2017, `Predecessor`):**
Any memoryless data structure solving dynamic `Predecessor` on universe `Fin m` with capacity
`n ≥ m` satisfies `m ≤ w * t_q` and `m ≤ w * max t_q t_u`. -/
theorem theorem4_memoryless_predecessor {m s w t_u t_q n : ℕ}
    (ds : MemorylessDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.toNonAdapDynDS.SolvesPredecessor n) (hmn : m ≤ n) :
    m ≤ w * t_q ∧ m ≤ w * max t_q t_u := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    exact theorem4_memoryless_max (ds.predToMax hm)
      (MemorylessDynDS.SolvesPredecessor.toMax hm hsolve) hmn

/-- Explicit 1-cell memoryless `Max()` data structure for capacity `n = 1` on `m = 8, w = 4`
(`t_u = 1, t_q = 1`): stores `0` for `∅` and `j + 1` for `{j}`. -/
def singletonMemlessMaxDS : MemorylessDynDS (UpdateOp 8) Unit (Option (Fin 8)) 1 4 1 1 where
  initMem := fun _ => ⟨0, by decide⟩
  updateCells _ := {0}
  updateCells_card_le _ := by decide
  cellUpdate u _ oldVal :=
    match u with
    | .insert j => ⟨j.1 + 1, by omega⟩
    | .delete j => if oldVal.1 = j.1 + 1 then ⟨0, by decide⟩ else oldVal
  queryCells _ := {0}
  queryCells_card_le _ := by decide
  queryEval _ view := decodeOpt (view ⟨0, Finset.mem_singleton_self 0⟩).1

/-- Counterexample showing that the `n ≥ m` capacity guard in Theorem 4 is essential:
`singletonMemlessMaxDS` is a valid memoryless `Max()` data structure for `m = 8, w = 4, n = 1`
with `t_u = 1, t_q = 1`, yet `w * max t_q t_u = 4 < 8 = m`. -/
theorem counterexample_capacity_n_guard :
    singletonMemlessMaxDS.toNonAdapDynDS.SolvesMax 1 ∧ 4 * max 1 1 < 8 := by
  refine ⟨?_, by decide⟩
  have hinv : ∀ (ops : List (UpdateOp 8)) (T : Finset (Fin 8)) (mem : Mem 1 4),
      RespectsCapacity 1 T ops →
      (mem 0).1 = encodeOpt (maxOp T) →
      (singletonMemlessMaxDS.toNonAdapDynDS.runOpsFrom mem ops 0).1 =
        encodeOpt (maxOp (applyOpsFrom T ops)) := by
    intro ops
    induction ops with
    | nil =>
        intro T mem _ h0
        exact h0
    | cons op rest ih =>
        intro T mem hcap h0
        apply ih (applyUpdateOp T op) _ hcap.2
        have hTle : T.card ≤ 1 := hcap.1
        cases op with
        | insert j =>
            have hT'le : (insert j T).card ≤ 1 :=
              card_applyOpsFrom_le_of_respectsCapacity
                (ops := []) (T := insert j T) (by
                  cases rest with
                  | nil => exact hcap.2
                  | cons _ _ => exact hcap.2.1)
            have hEq : insert j T = {j} := by
              have hsub : {j} ⊆ insert j T := Finset.singleton_subset_iff.2 (Finset.mem_insert_self j T)
              exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hT'le)).symm
            have hmax : maxOp (insert j T) = some j := by
              rw [hEq]
              exact (maxOp_eq_some_iff {j} j).2 ⟨Finset.mem_singleton_self j,
                fun x hx => by rw [Finset.mem_singleton.1 hx]⟩
            simp [NonAdapDynDS.stepUpdate, MemorylessDynDS.toNonAdapDynDS,
              singletonMemlessMaxDS, applyUpdateOp, hmax, encodeOpt]
        | delete j =>
            simp only [NonAdapDynDS.stepUpdate, MemorylessDynDS.toNonAdapDynDS,
              singletonMemlessMaxDS, Finset.mem_singleton, dite_true, applyUpdateOp]
            by_cases hj : j ∈ T
            · have hEq : T = {j} := by
                have hsub : {j} ⊆ T := Finset.singleton_subset_iff.2 hj
                exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hTle)).symm
              have hmaxT : maxOp T = some j := by
                rw [hEq]
                exact (maxOp_eq_some_iff {j} j).2 ⟨Finset.mem_singleton_self j,
                  fun x hx => by rw [Finset.mem_singleton.1 hx]⟩
              have herase : T.erase j = ∅ := by rw [hEq]; simp
              rw [hmaxT, encodeOpt] at h0
              simp [h0, herase, maxOp_empty, encodeOpt]
            · have herase : T.erase j = T := Finset.erase_eq_of_notMem hj
              rw [herase]
              have hne : (mem 0).1 ≠ j.1 + 1 := by
                rw [h0]
                cases hmax : maxOp T with
                | none => simp [encodeOpt]
                | some y =>
                    simp only [encodeOpt]
                    intro heq
                    have hy : y ∈ T := ((maxOp_eq_some_iff T y).1 hmax).1
                    exact hj (Fin.ext (by omega : j.1 = y.1) ▸ hy)
              have hne' : encodeOpt (maxOp T) ≠ j.1 + 1 := h0 ▸ hne
              simp [h0, hne']
  intro ops hcap
  have hmem0 := hinv ops ∅ singletonMemlessMaxDS.initMem hcap
    (by simp [singletonMemlessMaxDS, maxOp_empty, encodeOpt])
  simp only [NonAdapDynDS.evalQuery, MemorylessDynDS.toNonAdapDynDS, singletonMemlessMaxDS]
  change decodeOpt (singletonMemlessMaxDS.toNonAdapDynDS.runOpsFrom singletonMemlessMaxDS.initMem ops 0).1 = _
  rw [hmem0, decodeOpt_encodeOpt]
  rfl

end PNP.BBK17RangeTreeAndMemorylessTheorem

