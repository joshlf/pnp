/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.CommROABPFiniteDiffOperatorCore
import PNP.CommSetMultilinABPDerivCore
import PNP.NisanWigdersonDetPermDepth3LB

/-!
# Explicit Width-`C(2n, n)` Commutative ROABP & SMABP for the Determinant (`BT24` §4)

This module constructs an explicit, characteristic-free commutative `ROABP` and commutative
`SetMultilinABP` (in both row and column partitions) of exact width `Nat.choose (2 * n) n`
for the `n × n` symbolic determinant `detPoly R n` over **every** commutative ring
`[CommRing R]` (`Bhargava–Tengse`, *FSTTCS 2024*, `doi:10.4230/lipics.fsttcs.2024.10`,
`doi:10.48550/arXiv.2407.10143`), without invoking external Gröbner-basis apolarity
(`Det_n^⊥`):

1. **Equal-Size Minor Pairs & Exact Width `C(2n, n)` (`Section 1`):**
   - Defines `MinorPair n` as bitmask pairs `(s, t) ∈ Fin (2^n) × Fin (2^n)` satisfying
     `|(bitmaskToSubset s)| = |(bitmaskToSubset t)|`, proves the explicit bijection
     `minorPair_equiv_powersetCard n : MinorPair n ≃ { U : Finset (Fin (2 * n)) // U.card = n }`
     and exact cardinality `Fintype.card (MinorPair n) = Nat.choose (2 * n) n`, plus a computable
     enumeration `allMinorStates n : List (MinorPair n)` of length `Nat.choose (2 * n) n`.
2. **Signed Laplace Transition Matrices `[CommRing R]` (`Section 2`, `[BT24-E3]` Repair):**
   - Defines `detLaplaceMat R n i j` with signed Laplace cofactor transitions
     `(-1)^(rankIn i S + rankIn j T)` between `(S, T)` and `(insert i S, insert j T)` for
     `i ∉ S`, `j ∉ T`, proves pairwise commutativity `detLaplaceMat_comm` for all `i₁, j₁, i₂, j₂`
     and same-row / same-col annihilation (`detLaplaceMat_same_row_mul_zero`,
     `detLaplaceMat_same_col_mul_zero`) over every `[CommRing R]`.
   - Proves the inversion-count sign law `neg_one_pow_invCount_eq_sign`, constructs the explicit
     `Nat.choose (2 * n) n`-width commutative `SetMultilinABP`s (`detCommRowSMABP`,
     `detCommColSMABP`) and commutative `ROABP`s (`detCommROABP`, `detCommROABPRaw`), and
     proves that all compute **`+detPoly R n`** identically over **every** `[CommRing R]`.
3. **All-Orders `pdDimAll` & `birdDetDAG` Structural Bridges (`Section 3`):**
   - Sums `detPoly_pdDimEq_eq F n r` across `0 ≤ r ≤ n` via Vandermonde minor counting to
     prove `detPoly_pdDimAll_eq : pdDimAll F (detPoly F n) = Nat.choose (2 * n) n` over every
     `[Field F]`, matching `detCommROABP` and `detCommRowSMABP` widths with zero `(d + 1)²` loss,
     and connects to `AlgebraicNaturalProofsCore.birdDetDAG_toMvPoly` and
     `permRyserDiagSMABP`.
4. **Repaired `BT24` `-Det_2` Glitch Witness & Concrete `+Det_2`/`+Det_3` `decide` Checks (`Section 4`):**
   - Formalizes the exact `6 × 6` matrices `bt24M11, bt24M12, bt24M21, bt24M22` from `BT24` §4.2,
     verifies pairwise commutativity, and proves their `(0, 5)` product entry equals **`-detPoly ℤ 2`**
     (exhibiting the `[BT24-E3]` global sign inversion), contrasted with kernel-checked `decide`
     witnesses confirming `+detCommROABPRaw ℤ 2` (width `6`) and `+detCommROABPRaw ℤ 3` (width `20`).
-/

set_option autoImplicit false

namespace PNP.DetMinorCommROABPExplicit

open scoped BigOperators
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.NW97PartialDerivativeDimCore
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.CommROABPFiniteDiffOperatorCore
open PNP.CommSetMultilinABPDerivCore

/-! ## Section 1: Equal-Size Minor Pairs & Exact `C(2n, n)` State Space -/

section MinorPairStates

/-- Computable bit test `(x / 2^k) % 2 == 1` used by fast kernel-decidable minor states. -/
def minorTestBit (x k : Nat) : Bool :=
  (x / 2 ^ k) % 2 == 1

/-- Computable population count of `x` on the low `n` bits `0..n-1`. -/
def minorPopCount (n x : Nat) : Nat :=
  ((List.range n).filter (minorTestBit x)).length

/-- Computable rank `|{u < k | u ∈ bitmask x}|` of index `k` inside bitmask `x`. -/
def minorRankIn (x k : Nat) : Nat :=
  ((List.range k).filter (minorTestBit x)).length

private theorem minorTestBit_lt_pow {a m : Nat} (ha : a < 2 ^ m) :
    minorTestBit a m = false := by
  unfold minorTestBit
  rw [Nat.div_eq_of_lt ha]
  simp

private theorem minorTestBit_add_pow_self {a m : Nat} (ha : a < 2 ^ m) :
    minorTestBit (a + 2 ^ m) m = true := by
  unfold minorTestBit
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha, zero_add]
  simp

private theorem minorTestBit_add_pow_lt {a m k : Nat} (hkm : k < m) :
    minorTestBit (a + 2 ^ m) k = minorTestBit a k := by
  unfold minorTestBit
  have hexp : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
    rw [← pow_succ', ← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  rw [hexp, mul_comm (2 ^ k), Nat.add_mul_div_right _ _ hpos]
  exact Nat.add_mul_mod_self_left (a / 2 ^ k) 2 (2 ^ (m - k - 1)) ▸ rfl

private theorem sum_range_pow_two_aux : ∀ m : Nat, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have := sum_range_pow_two_aux m
      omega

private theorem minorTestBit_sum_pow_two_lt :
    ∀ (m : Nat) (f : Nat → Bool) (k : Nat), k < m →
      minorTestBit (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) k = f k
  | 0, _, _, hk => by omega
  | m + 1, f, k, hk => by
      have hsum_eq : (∑ i ∈ Finset.range (m + 1), if f i then 2 ^ i else 0) =
          (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) +
            (if f m then 2 ^ m else 0) :=
        Finset.sum_range_succ _ m
      have hlt_pow : (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) < 2 ^ m := by
        have hle : (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) ≤
            ∑ i ∈ Finset.range m, 2 ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> simp
        have hs := sum_range_pow_two_aux m
        omega
      rw [hsum_eq]
      by_cases hkm : k = m
      · subst hkm
        cases hfm : f k
        · simp [minorTestBit_lt_pow hlt_pow]
        · simp [minorTestBit_add_pow_self hlt_pow]
      · have hlt : k < m := by omega
        cases hfm : f m
        · simp [minorTestBit_sum_pow_two_lt m f k hlt]
        · simp only [ite_true, minorTestBit_add_pow_lt hlt, minorTestBit_sum_pow_two_lt m f k hlt]

private theorem subsetToBitmask_val {n : Nat} (S : Finset (Fin n)) :
    ((bitmaskSubsetEquiv n).symm S).val = ∑ j ∈ S, 2 ^ j.val := rfl

/-- Exact membership equivalence `j ∈ bitmaskToSubset s ↔ minorTestBit s.val j.val = true`. -/
theorem mem_bitmaskToSubset_iff {n : Nat} (s : Fin (2 ^ n)) (j : Fin n) :
    j ∈ bitmaskToSubset s ↔ minorTestBit s.val j.val = true := by
  have hs : s = (bitmaskSubsetEquiv n).symm (bitmaskToSubset s) :=
    ((bitmaskSubsetEquiv n).left_inv s).symm
  have hval : s.val = ∑ k ∈ bitmaskToSubset s, 2 ^ k.val := by
    conv_lhs => rw [hs]
    exact subsetToBitmask_val (bitmaskToSubset s)
  let S := bitmaskToSubset s
  let f : Nat → Bool := fun k => if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ S) else false
  have hsum : (∑ k ∈ S, 2 ^ k.val) = ∑ k ∈ Finset.range n, if f k then 2 ^ k else 0 := by
    have hite : (∑ k ∈ S, 2 ^ k.val) = ∑ k : Fin n, if k ∈ S then 2 ^ k.val else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    rw [hite]
    have hf : (fun k : Fin n => if k ∈ S then 2 ^ k.val else 0) =
        fun k : Fin n => if f k.val then 2 ^ k.val else 0 := by
      funext k; simp [f, k.isLt]
    rw [hf, Fin.sum_univ_eq_sum_range (fun k => if f k then 2 ^ k else 0) n]
  rw [hval, hsum, minorTestBit_sum_pow_two_lt n f j.val j.isLt]
  simp [f, j.isLt, S]

/-- `insert j (bitmaskToSubset s)` corresponds to bitmask `s.val + 2 ^ j.val` whenever `j` is not
yet present in `bitmaskToSubset s`. -/
theorem bitmaskToSubset_eq_insert_iff {n : Nat} (s q : Fin (2 ^ n)) (j : Fin n)
    (hj : j ∉ bitmaskToSubset s) :
    bitmaskToSubset q = insert j (bitmaskToSubset s) ↔ q.val = s.val + 2 ^ j.val := by
  have hmem_bit := fun (x : Fin (2 ^ n)) => mem_bitmaskToSubset_iff x
  have hq_sub : ((bitmaskSubsetEquiv n).symm (insert j (bitmaskToSubset s))).val =
      s.val + 2 ^ j.val := by
    rw [subsetToBitmask_val, Finset.sum_insert hj]
    have hs : s.val = ∑ k ∈ bitmaskToSubset s, 2 ^ k.val := by
      conv_lhs => rw [← (bitmaskSubsetEquiv n).left_inv s]
      exact subsetToBitmask_val (bitmaskToSubset s)
    rw [← hs, add_comm]
  constructor
  · intro hq
    have hinv : q = (bitmaskSubsetEquiv n).symm (insert j (bitmaskToSubset s)) := by
      rw [← hq]
      exact ((bitmaskSubsetEquiv n).left_inv q).symm
    rw [hinv, hq_sub]
  · intro hval
    have hlt : s.val + 2 ^ j.val < 2 ^ n := hval ▸ q.isLt
    have hq_eq : q = (bitmaskSubsetEquiv n).symm (insert j (bitmaskToSubset s)) := by
      apply Fin.ext
      rw [hval, hq_sub]
    rw [hq_eq]
    exact (bitmaskSubsetEquiv n).right_inv (insert j (bitmaskToSubset s))

/-- Cardinality of `bitmaskToSubset s` equals computable `minorPopCount n s.val`. -/
theorem card_bitmaskToSubset_eq_minorPopCount {n : Nat} (s : Fin (2 ^ n)) :
    (bitmaskToSubset s).card = minorPopCount n s.val := by
  unfold minorPopCount
  have h1_set : bitmaskToSubset s =
      Finset.univ.filter fun j : Fin n => minorTestBit s.val j.val = true := by
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact mem_bitmaskToSubset_iff s j
  rw [h1_set]
  have hrange : ∀ m : Nat, ∀ p : Nat → Bool,
      (Finset.univ.filter fun j : Fin m => p j.val = true).card =
        ((List.range m).filter p).length := by
    intro m p
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append]
        have hfin_eq : (Finset.univ.filter fun j : Fin (m + 1) => p j.val = true).card =
            (Finset.univ.filter fun j : Fin m => p j.val = true).card +
              (if p m = true then 1 else 0) := by
          let e : Fin (m + 1) ≃ Fin m ⊕ Unit :=
            { toFun := fun j => if h : j.val < m then Sum.inl ⟨j.val, h⟩ else Sum.inr ()
              invFun := Sum.elim Fin.castSucc (fun _ => Fin.last m)
              left_inv := fun j => by
                by_cases h : j.val < m
                · simp [h]
                · simp [h]; apply Fin.ext; dsimp; have := j.isLt; omega
              right_inv := fun x => by
                cases x with
                | inl a => simp [a.isLt]
                | inr u => simp }
          have hset : (Finset.univ.filter fun j : Fin (m + 1) => p j.val = true) =
              Finset.map e.symm.toEmbedding
                ((Finset.univ.filter fun j : Fin m => p j.val = true).disjSum
                  (if p m = true then Finset.univ else ∅)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.toEmbedding_apply, Finset.mem_disjSum]
            constructor
            · intro hp
              by_cases hj : j.val < m
              · refine ⟨Sum.inl ⟨j.val, hj⟩, Or.inl ⟨⟨j.val, hj⟩, hp, rfl⟩, ?_⟩
                simp [e]
              · have hjm : j.val = m := by have := j.isLt; omega
                refine ⟨Sum.inr (), Or.inr ⟨(), ?_, rfl⟩, ?_⟩
                · have hpm : p m = true := by simpa [hjm] using hp
                  simp [hpm]
                · simp [e, Fin.ext_iff, hjm]
            · rintro ⟨x, hx, rfl⟩
              rcases hx with ⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩
              · simpa [e] using ha
              · split_ifs at hu with hpm
                · simpa [e] using hpm
                · exact absurd hu (Finset.notMem_empty _)
          rw [hset, Finset.card_map, Finset.card_disjSum]
          split_ifs <;> simp
        rw [hfin_eq, ih]
        cases hpm : p m <;> simp [hpm]
  exact hrange n (minorTestBit s.val)

/-- Rank `|{u ∈ S | u < k}|` of element `k` relative to subset `S ⊆ Fin n`. -/
def rankIn {n : Nat} (k : Fin n) (S : Finset (Fin n)) : Nat :=
  (S.filter (· < k)).card

/-- For `s : Fin (2 ^ n)` and `k : Fin n`, `rankIn k (bitmaskToSubset s)` equals computable
`minorRankIn s.val k.val`. -/
theorem rankIn_bitmaskToSubset_eq_minorRankIn {n : Nat} (s : Fin (2 ^ n)) (k : Fin n) :
    rankIn k (bitmaskToSubset s) = minorRankIn s.val k.val := by
  unfold rankIn minorRankIn
  have h1 : ((bitmaskToSubset s).filter (· < k)).card =
      ((Finset.range k.val).filter fun u => minorTestBit s.val u = true).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, mem_bitmaskToSubset_iff] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.2, hj.1⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      have hun : u < n := lt_trans hu.1 k.isLt
      refine ⟨⟨u, hun⟩, ?_, rfl⟩
      rw [Finset.mem_filter, mem_bitmaskToSubset_iff]
      exact ⟨hu.2, hu.1⟩
  rw [h1]
  have hlist : ∀ (l : List Nat) (hl : l.Nodup) (p : Nat → Bool),
      (l.filter p).length = (l.toFinset.filter fun u => p u = true).card := by
    intro l hl p
    induction l with
    | nil => simp
    | cons a tl ih =>
        rw [List.nodup_cons] at hl
        have hat : a ∉ tl.toFinset := by simpa using hl.1
        rw [List.filter_cons, List.toFinset_cons]
        cases hpa : p a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hflt : ((insert a tl.toFinset).filter fun u => p u = true) =
              tl.toFinset.filter fun u => p u = true := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, hpu⟩
              · rw [hpa] at hpu; cases hpu
              · exact ⟨hu, hpu⟩
            · rintro ⟨hu, hpu⟩; exact ⟨Or.inr hu, hpu⟩
          rw [hflt, ih hl.2]
        · have hflt : ((insert a tl.toFinset).filter fun u => p u = true) =
              insert a (tl.toFinset.filter fun u => p u = true) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, hpu⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hu, hpu⟩
            · rintro (rfl | ⟨hu, hpu⟩)
              · exact ⟨Or.inl rfl, hpa⟩
              · exact ⟨Or.inr hu, hpu⟩
          have ha_not : a ∉ tl.toFinset.filter fun u => p u = true := fun h =>
            hat (Finset.mem_filter.mp h).1
          have hlen : (if true = true then a :: List.filter p tl else List.filter p tl).length =
              (List.filter p tl).length + 1 := by simp
          rw [hlen, hflt, Finset.card_insert_of_notMem ha_not, ih hl.2, add_comm]
  have hfr := hlist (List.range k.val) List.nodup_range (minorTestBit s.val)
  simpa [List.toFinset_range] using hfr.symm

/-- State space of equal-size minor pairs `(S, T) ⊆ [n] × [n]` with `|S| = |T|`, represented by
bitmasks `(s, t) : Fin (2 ^ n) × Fin (2 ^ n)`. -/
abbrev MinorPair (n : Nat) : Type :=
  { p : Fin (2 ^ n) × Fin (2 ^ n) // (bitmaskToSubset p.1).card = (bitmaskToSubset p.2).card }

/-- Row subset `S` corresponding to a `MinorPair n`. -/
def MinorPair.rows {n : Nat} (p : MinorPair n) : Finset (Fin n) :=
  bitmaskToSubset p.1.1

/-- Column subset `T` corresponding to a `MinorPair n`. -/
def MinorPair.cols {n : Nat} (p : MinorPair n) : Finset (Fin n) :=
  bitmaskToSubset p.1.2

/-- Equality `p.rows.card = p.cols.card`. -/
theorem MinorPair.rows_card_eq_cols {n : Nat} (p : MinorPair n) :
    p.rows.card = p.cols.card := p.2

/-- Empty minor state `(∅, ∅) : MinorPair n`. -/
def emptyMinorPair (n : Nat) : MinorPair n :=
  ⟨((bitmaskSubsetEquiv n).symm ∅, (bitmaskSubsetEquiv n).symm ∅), by simp⟩

/-- Full minor state `([n], [n]) : MinorPair n`. -/
def fullMinorPair (n : Nat) : MinorPair n :=
  ⟨((bitmaskSubsetEquiv n).symm Finset.univ, (bitmaskSubsetEquiv n).symm Finset.univ), by simp⟩

/-- Row subset of `emptyMinorPair n` is `∅`. -/
@[simp] theorem emptyMinorPair_rows (n : Nat) : (emptyMinorPair n).rows = ∅ :=
  (bitmaskSubsetEquiv n).right_inv ∅

/-- Column subset of `emptyMinorPair n` is `∅`. -/
@[simp] theorem emptyMinorPair_cols (n : Nat) : (emptyMinorPair n).cols = ∅ :=
  (bitmaskSubsetEquiv n).right_inv ∅

/-- Row subset of `fullMinorPair n` is `Finset.univ`. -/
@[simp] theorem fullMinorPair_rows (n : Nat) : (fullMinorPair n).rows = Finset.univ :=
  (bitmaskSubsetEquiv n).right_inv Finset.univ

/-- Column subset of `fullMinorPair n` is `Finset.univ`. -/
@[simp] theorem fullMinorPair_cols (n : Nat) : (fullMinorPair n).cols = Finset.univ :=
  (bitmaskSubsetEquiv n).right_inv Finset.univ

/-- Transpose symmetry swapping row and column subsets `(S, T) ↦ (T, S)`. -/
def MinorPair.swap {n : Nat} (p : MinorPair n) : MinorPair n :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

/-- `MinorPair.swap` is involutive. -/
@[simp] theorem MinorPair.swap_swap {n : Nat} (p : MinorPair n) : p.swap.swap = p := by
  ext <;> rfl

/-- `MinorPair.swap (emptyMinorPair n) = emptyMinorPair n`. -/
@[simp] theorem emptyMinorPair_swap (n : Nat) : (emptyMinorPair n).swap = emptyMinorPair n := rfl

/-- `MinorPair.swap (fullMinorPair n) = fullMinorPair n`. -/
@[simp] theorem fullMinorPair_swap (n : Nat) : (fullMinorPair n).swap = fullMinorPair n := rfl

private theorem card_split_fin2n {n : Nat} (U : Finset (Fin (2 * n))) :
    U.card = (Finset.univ.filter fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ U).card +
      (Finset.univ.filter fun j : Fin n => (⟨n + j.val, by omega⟩ : Fin (2 * n)) ∈ U).card := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨n + j.val, by omega⟩)
      invFun := fun u => if h : u.val < n then Sum.inl ⟨u.val, h⟩ else Sum.inr ⟨u.val - n, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.isLt]
        | inr j =>
            have hn : ¬ (n + j.val < n) := by omega
            simp [hn]
      right_inv := fun u => by
        by_cases hu : u.val < n
        · simp [hu]
        · apply Fin.ext; simp [hu]; omega }
  have hmap : U = Finset.map e.toEmbedding
      ((Finset.univ.filter fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ U).disjSum
        (Finset.univ.filter fun j : Fin n => (⟨n + j.val, by omega⟩ : Fin (2 * n)) ∈ U)) := by
    ext u
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_disjSum,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      by_cases hlt : u.val < n
      · exact ⟨Sum.inl ⟨u.val, hlt⟩, Or.inl ⟨⟨u.val, hlt⟩, hu, rfl⟩, Fin.ext rfl⟩
      · have huLt : u.val < 2 * n := u.isLt
        have hsub : u.val - n < n := by omega
        have heq : (⟨n + (u.val - n), by omega⟩ : Fin (2 * n)) = u := Fin.ext (by dsimp only; omega)
        refine ⟨Sum.inr ⟨u.val - n, hsub⟩, Or.inr ⟨⟨u.val - n, hsub⟩, ?_, rfl⟩, heq⟩
        · rwa [heq]
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact hi
      · exact hj
  conv_lhs => rw [hmap]
  rw [Finset.card_map, Finset.card_disjSum]

private theorem card_filter_not_eq {n : Nat} (p : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n => p j = true).card +
      (Finset.univ.filter fun j : Fin n => p j = false).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => p j = true)
      (Finset.univ.filter fun j : Fin n => p j = false) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    rw [hj₁.2] at hj₂
    cases hj₂.2
  have hunion : (Finset.univ.filter fun j : Fin n => p j = true) ∪
      (Finset.univ.filter fun j : Fin n => p j = false) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p j <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private def subFin2n {n : Nat} (u : Fin (2 * n)) (h : ¬ u.val < n) : Fin n :=
  ⟨u.val - n, by have huLt : u.val < 2 * n := u.isLt; omega⟩

/-- Explicit bijection `MinorPair n ≃ { U : Finset (Fin (2 * n)) // U.card = n }`, identifying
`(S, T)` with `S ⊔ ([n] \ T)` in `Fin (2 * n)`. -/
def minorPair_equiv_powersetCard (n : Nat) :
    MinorPair n ≃ { U : Finset (Fin (2 * n)) // U.card = n } where
  toFun p :=
    ⟨Finset.univ.filter fun u : Fin (2 * n) =>
      if h : u.val < n then decide (⟨u.val, h⟩ ∈ p.rows)
      else decide (subFin2n u h ∉ p.cols), by
      classical
      let S := p.rows
      let T := p.cols
      have hcard := card_split_fin2n (Finset.univ.filter fun u : Fin (2 * n) =>
        if h : u.val < n then decide (⟨u.val, h⟩ ∈ S)
        else decide (subFin2n u h ∉ T))
      have h1 : (Finset.univ.filter fun i : Fin n =>
          (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ Finset.univ.filter fun u : Fin (2 * n) =>
            if h : u.val < n then decide (⟨u.val, h⟩ ∈ S)
            else decide (subFin2n u h ∉ T)) = S := by
        ext i; simp
      have h2 : (Finset.univ.filter fun j : Fin n =>
          (⟨n + j.val, by omega⟩ : Fin (2 * n)) ∈ Finset.univ.filter fun u : Fin (2 * n) =>
            if h : u.val < n then decide (⟨u.val, h⟩ ∈ S)
            else decide (subFin2n u h ∉ T)) = Finset.univ \ T := by
        ext j
        have hn : ¬ ((⟨n + j.val, by omega⟩ : Fin (2 * n)).val < n) := by dsimp; omega
        have hsub : subFin2n (⟨n + j.val, by omega⟩ : Fin (2 * n)) hn = j := by
          apply Fin.ext; dsimp [subFin2n]; omega
        simp [hsub]
      rw [h1, h2] at hcard
      have hc1 : (Finset.univ.filter fun j : Fin n => decide (j ∈ T) = true) = T := by
        ext j; simp
      have hc2 : (Finset.univ.filter fun j : Fin n => decide (j ∈ T) = false) =
          Finset.univ \ T := by
        ext j; simp
      have hcT := card_filter_not_eq (fun j : Fin n => decide (j ∈ T))
      rw [hc1, hc2] at hcT
      have hST : S.card = T.card := p.2
      dsimp only [S, T] at hcard hcT hST ⊢
      rw [hcard, hST]
      exact hcT⟩
  invFun U :=
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ U.1
    let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      (⟨n + j.val, by omega⟩ : Fin (2 * n)) ∉ U.1
    ⟨((bitmaskSubsetEquiv n).symm S, (bitmaskSubsetEquiv n).symm T), by
      have hS : bitmaskToSubset ((bitmaskSubsetEquiv n).symm S) = S :=
        (bitmaskSubsetEquiv n).right_inv S
      have hT : bitmaskToSubset ((bitmaskSubsetEquiv n).symm T) = T :=
        (bitmaskSubsetEquiv n).right_inv T
      rw [hS, hT]
      have hc := card_split_fin2n U.1
      rw [U.2] at hc
      let K : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
        (⟨n + j.val, by omega⟩ : Fin (2 * n)) ∈ U.1
      have hc_eq : n = S.card + K.card := hc
      have hdisj : Disjoint T K := by
        rw [Finset.disjoint_left]
        intro j hjT hjK
        simp only [T, K, Finset.mem_filter, Finset.mem_univ, true_and] at hjT hjK
        exact hjT hjK
      have hunion : T ∪ K = Finset.univ := by
        ext j
        simp only [T, K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hKT : T.card + K.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      exact Nat.add_right_cancel (hc_eq.symm.trans hKT.symm)⟩
  left_inv p := by
    ext1
    apply Prod.ext
    · apply (bitmaskSubsetEquiv n).injective
      rw [Equiv.apply_symm_apply]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : (⟨i.val, by omega⟩ : Fin (2 * n)).val < n
      · have hi : (⟨(⟨i.val, by omega⟩ : Fin (2 * n)).val, hlt⟩ : Fin n) = i := Fin.ext rfl
        simp [hlt, hi, MinorPair.rows, bitmaskSubsetEquiv, decide_eq_true_eq]
      · exact absurd i.isLt hlt
    · apply (bitmaskSubsetEquiv n).injective
      rw [Equiv.apply_symm_apply]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : (⟨n + j.val, by omega⟩ : Fin (2 * n)).val < n
      · exfalso; dsimp at hlt; omega
      · have hsub : subFin2n (⟨n + j.val, by omega⟩ : Fin (2 * n)) hlt = j := by
          apply Fin.ext; dsimp [subFin2n]; omega
        simp [hlt, hsub, MinorPair.cols, bitmaskSubsetEquiv]
  right_inv U := by
    apply Subtype.ext
    ext u
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ U.1
    let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      (⟨n + j.val, by omega⟩ : Fin (2 * n)) ∉ U.1
    have hS : bitmaskToSubset ((bitmaskSubsetEquiv n).symm S) = S :=
      (bitmaskSubsetEquiv n).right_inv S
    have hT : bitmaskToSubset ((bitmaskSubsetEquiv n).symm T) = T :=
      (bitmaskSubsetEquiv n).right_inv T
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    dsimp only [MinorPair.rows, MinorPair.cols]
    change (if h : u.val < n then
        decide (⟨u.val, h⟩ ∈ bitmaskToSubset ((bitmaskSubsetEquiv n).symm S))
      else decide (subFin2n u h ∉ bitmaskToSubset ((bitmaskSubsetEquiv n).symm T))) = true ↔
      u ∈ U.1
    rw [hS, hT]
    by_cases hu : u.val < n
    · simp [S, hu]
    · have huLt : u.val < 2 * n := u.isLt
      have hu_eq : (⟨n + (subFin2n u hu).val, by dsimp [subFin2n]; omega⟩ : Fin (2 * n)) = u :=
        Fin.ext (by dsimp [subFin2n]; omega)
      simp [T, hu, hu_eq]

/-- **Exact Combinatorial Width `Fintype.card (MinorPair n) = Nat.choose (2 * n) n`:**
For every `n : Nat`, the equal-size minor state space `MinorPair n` has cardinality `C(2n, n)`. -/
theorem minorPair_card_eq (n : Nat) : Fintype.card (MinorPair n) = Nat.choose (2 * n) n := by
  let e2 : { U : Finset (Fin (2 * n)) // U.card = n } ≃
      (Finset.univ : Finset (Fin (2 * n))).powersetCard n :=
    { toFun := fun U => ⟨U.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U.1, U.2⟩⟩
      invFun := fun U => ⟨U.1, (Finset.mem_powersetCard.mp U.2).2⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  rw [Fintype.card_congr ((minorPair_equiv_powersetCard n).trans e2), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Computable list enumerating all `MinorPair n` states via `minorPopCount`. -/
def allMinorStates (n : Nat) : List (MinorPair n) :=
  (List.finRange (2 ^ n)).flatMap fun s₁ =>
    (List.finRange (2 ^ n)).filterMap fun s₂ =>
      if h : minorPopCount n s₁.val = minorPopCount n s₂.val then
        some ⟨(s₁, s₂), by
          rw [card_bitmaskToSubset_eq_minorPopCount, card_bitmaskToSubset_eq_minorPopCount]
          exact h⟩
      else none

/-- Every `p : MinorPair n` belongs to `allMinorStates n`. -/
theorem mem_allMinorStates {n : Nat} (p : MinorPair n) : p ∈ allMinorStates n := by
  unfold allMinorStates
  rw [List.mem_flatMap]
  refine ⟨p.1.1, List.mem_finRange p.1.1, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨p.1.2, List.mem_finRange p.1.2, ?_⟩
  have hpop : minorPopCount n p.1.1.val = minorPopCount n p.1.2.val := by
    rw [← card_bitmaskToSubset_eq_minorPopCount, ← card_bitmaskToSubset_eq_minorPopCount]
    exact p.2
  simp [hpop]

private theorem nodup_filterMap_of_inj {α β : Type*} (f : α → Option β)
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hl => by
      rw [List.nodup_cons] at hl
      cases hfa : f a with
      | none =>
          rw [List.filterMap_cons_none hfa]
          exact nodup_filterMap_of_inj f hinj hl.2
      | some b =>
          rw [List.filterMap_cons_some hfa, List.nodup_cons]
          refine ⟨fun hb => ?_, nodup_filterMap_of_inj f hinj hl.2⟩
          rw [List.mem_filterMap] at hb
          obtain ⟨a', ha', hfa'⟩ := hb
          exact hl.1 ((hinj a a' b hfa hfa') ▸ ha')

/-- `allMinorStates n` is duplicate-free (`Nodup`). -/
theorem nodup_allMinorStates (n : Nat) : (allMinorStates n).Nodup := by
  unfold allMinorStates
  rw [List.nodup_flatMap]
  refine ⟨fun s₁ _ => ?_, ?_⟩
  · refine nodup_filterMap_of_inj _ ?_ (List.nodup_finRange _)
    intro s₂ s₂' b hb₁ hb₂
    split_ifs at hb₁ with h1
    split_ifs at hb₂ with h2
    injection hb₁ with hp₁
    injection hb₂ with hp₂
    exact congrArg (fun p : MinorPair n => p.1.2) (hp₁.trans hp₂.symm)
  · refine (List.nodup_finRange _).imp ?_
    intro a b hab p hpa hpb
    rw [List.mem_filterMap] at hpa hpb
    obtain ⟨s₂, _, hfa⟩ := hpa
    obtain ⟨s₂', _, hfb⟩ := hpb
    split_ifs at hfa with ha
    split_ifs at hfb with hb
    injection hfa with hpa'
    injection hfb with hpb'
    exact hab (congrArg (fun q : MinorPair n => q.1.1) (hpa'.trans hpb'.symm))

/-- Exact length identity `(allMinorStates n).length = Nat.choose (2 * n) n`. -/
theorem allMinorStates_length (n : Nat) : (allMinorStates n).length = Nat.choose (2 * n) n := by
  rw [← List.toFinset_card_of_nodup (nodup_allMinorStates n)]
  have huniv : (allMinorStates n).toFinset = Finset.univ := by
    ext p; simp [mem_allMinorStates p]
  rw [huniv, Finset.card_univ, minorPair_card_eq]

private def listFinIdxOf {α : Type*} [DecidableEq α] (a : α) :
    (l : List α) → a ∈ l → Fin l.length
  | [], h => nomatch h
  | x :: xs, h =>
      if hax : a = x then ⟨0, Nat.zero_lt_succ _⟩
      else
        let r := listFinIdxOf a xs ((List.mem_cons.mp h).resolve_left hax)
        ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

private theorem listFinIdxOf_get {α : Type*} [DecidableEq α] (a : α) :
    ∀ (l : List α) (h : a ∈ l), l[(listFinIdxOf a l h).val] = a
  | [], h => nomatch h
  | x :: xs, h => by
      dsimp only [listFinIdxOf]
      split_ifs with hax
      · exact hax.symm
      · exact listFinIdxOf_get a xs _

private theorem getElem_listFinIdxOf {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (_hnd : l.Nodup) (k : Fin l.length) (hmem : l[k.val] ∈ l),
      listFinIdxOf l[k.val] l hmem = k
  | [], _, k, _ => Fin.elim0 k
  | x :: xs, hnd, ⟨0, hk⟩, hmem => by simp [listFinIdxOf]
  | x :: xs, hnd, ⟨k + 1, hk⟩, hmem => by
      rw [List.nodup_cons] at hnd
      have hk' : k < xs.length := by simpa [List.length_cons] using Nat.lt_of_succ_lt_succ hk
      have hne : xs[k]'hk' ≠ x := fun heq => hnd.1 (heq ▸ List.getElem_mem hk')
      have ih := getElem_listFinIdxOf xs hnd.2 ⟨k, hk'⟩ (List.getElem_mem hk')
      dsimp only [listFinIdxOf]
      split_ifs with hax
      · exact absurd hax hne
      · apply Fin.ext
        simpa using congrArg Fin.val ih

/-- Computable equivalence `Fin (allMinorStates n).length ≃ MinorPair n`. -/
def minorRawEquiv (n : Nat) : Fin (allMinorStates n).length ≃ MinorPair n where
  toFun k := let l := allMinorStates n; l[k.val]
  invFun p := listFinIdxOf p (allMinorStates n) (mem_allMinorStates p)
  left_inv k := getElem_listFinIdxOf (allMinorStates n) (nodup_allMinorStates n) k _
  right_inv p := listFinIdxOf_get p (allMinorStates n) (mem_allMinorStates p)

/-- Theoretical-width equivalence `Fin (Nat.choose (2 * n) n) ≃ MinorPair n`. -/
noncomputable def minorIdxEquiv (n : Nat) : Fin (Nat.choose (2 * n) n) ≃ MinorPair n :=
  (finCongr (allMinorStates_length n).symm).trans (minorRawEquiv n)

end MinorPairStates

/-! ## Section 2: Signed Laplace Transition Matrices & Explicit `+Det_n` Construction -/

section SignedLaplaceConstruction

/-- Laplace cofactor sign `(-1 : ℤ) ^ (rankIn i S + rankIn j T)` for appending `(i, j)` to `(S, T)`. -/
def lapSign {n : Nat} (i j : Fin n) (S T : Finset (Fin n)) : Int :=
  (-1 : Int) ^ (rankIn i S + rankIn j T)

/-- Computable signed Laplace transition matrix on `MinorPair n` over `[CommRing R]`. -/
def detLaplaceMat (R : Type) [CommRing R] (n : Nat) (i j : Fin n) :
    Matrix (MinorPair n) (MinorPair n) R :=
  Matrix.of fun p q =>
    if !minorTestBit p.1.1.val i.val && !minorTestBit p.1.2.val j.val &&
        (q.1.1.val == p.1.1.val + 2 ^ i.val) && (q.1.2.val == p.1.2.val + 2 ^ j.val) then
      if (minorRankIn p.1.1.val i.val + minorRankIn p.1.2.val j.val) % 2 = 0 then 1 else -1
    else 0

/-- Exact mathematical characterization of `detLaplaceMat R n i j p q` via `insert` and `lapSign`. -/
theorem detLaplaceMat_apply (R : Type) [CommRing R] (n : Nat) (i j : Fin n)
    (p q : MinorPair n) :
    detLaplaceMat R n i j p q =
      if i ∉ p.rows ∧ j ∉ p.cols ∧ q.rows = insert i p.rows ∧ q.cols = insert j p.cols then
        ((lapSign i j p.rows p.cols : Int) : R)
      else 0 := by
  dsimp only [detLaplaceMat, Matrix.of_apply, MinorPair.rows, MinorPair.cols]
  have hp1 : i ∉ bitmaskToSubset p.1.1 ↔ minorTestBit p.1.1.val i.val = false := by
    rw [mem_bitmaskToSubset_iff]; cases minorTestBit p.1.1.val i.val <;> simp
  have hp2 : j ∉ bitmaskToSubset p.1.2 ↔ minorTestBit p.1.2.val j.val = false := by
    rw [mem_bitmaskToSubset_iff]; cases minorTestBit p.1.2.val j.val <;> simp
  have hcond : ((!minorTestBit p.1.1.val i.val && !minorTestBit p.1.2.val j.val &&
        (q.1.1.val == p.1.1.val + 2 ^ i.val) && (q.1.2.val == p.1.2.val + 2 ^ j.val)) = true) ↔
      (i ∉ bitmaskToSubset p.1.1 ∧ j ∉ bitmaskToSubset p.1.2 ∧
        bitmaskToSubset q.1.1 = insert i (bitmaskToSubset p.1.1) ∧
        bitmaskToSubset q.1.2 = insert j (bitmaskToSubset p.1.2)) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, hq1⟩, hq2⟩
      have hi' := hp1.mpr hi
      have hj' := hp2.mpr hj
      exact ⟨hi', hj', (bitmaskToSubset_eq_insert_iff p.1.1 q.1.1 i hi').mpr hq1,
        (bitmaskToSubset_eq_insert_iff p.1.2 q.1.2 j hj').mpr hq2⟩
    · rintro ⟨hi, hj, hq1, hq2⟩
      exact ⟨⟨⟨hp1.mp hi, hp2.mp hj⟩, (bitmaskToSubset_eq_insert_iff p.1.1 q.1.1 i hi).mp hq1⟩,
        (bitmaskToSubset_eq_insert_iff p.1.2 q.1.2 j hj).mp hq2⟩
  by_cases h : i ∉ bitmaskToSubset p.1.1 ∧ j ∉ bitmaskToSubset p.1.2 ∧
      bitmaskToSubset q.1.1 = insert i (bitmaskToSubset p.1.1) ∧
      bitmaskToSubset q.1.2 = insert j (bitmaskToSubset p.1.2)
  · have h' := hcond.mpr h
    simp only [h', h, ↓reduceIte]
    rw [lapSign, rankIn_bitmaskToSubset_eq_minorRankIn, rankIn_bitmaskToSubset_eq_minorRankIn]
    rcases Nat.mod_two_eq_zero_or_one (minorRankIn p.1.1.val i.val + minorRankIn p.1.2.val j.val)
      with hm | hm
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
      simp [hk, pow_mul]
    · have hk : ∃ k, minorRankIn p.1.1.val i.val + minorRankIn p.1.2.val j.val = 2 * k + 1 :=
        ⟨(minorRankIn p.1.1.val i.val + minorRankIn p.1.2.val j.val) / 2, by omega⟩
      obtain ⟨k, hk⟩ := hk
      simp [hk, pow_add, pow_mul]
  · by_cases h1 : (!minorTestBit p.1.1.val i.val && !minorTestBit p.1.2.val j.val &&
        (q.1.1.val == p.1.1.val + 2 ^ i.val) && (q.1.2.val == p.1.2.val + 2 ^ j.val)) = true
    · exact absurd (hcond.mp h1) h
    · simp [h1, h]

private theorem rankIn_insert_of_notMem {n : Nat} (a b : Fin n) (S : Finset (Fin n)) (hb : b ∉ S) :
    rankIn a (insert b S) = rankIn a S + if b < a then 1 else 0 := by
  unfold rankIn
  by_cases hba : b < a
  · have hflt : (insert b S).filter (· < a) = insert b (S.filter (· < a)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxa⟩
      · rintro (rfl | ⟨hx, hxa⟩)
        · exact ⟨Or.inl rfl, hba⟩
        · exact ⟨Or.inr hx, hxa⟩
    have hb_flt : b ∉ S.filter (· < a) := fun h => hb (Finset.mem_filter.mp h).1
    rw [hflt, Finset.card_insert_of_notMem hb_flt]; simp [hba]
  · have hflt : (insert b S).filter (· < a) = S.filter (· < a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxa⟩
        · exact absurd hxa hba
        · exact ⟨hx, hxa⟩
      · rintro ⟨hx, hxa⟩; exact ⟨Or.inr hx, hxa⟩
    rw [hflt]; simp [hba]

private theorem neg_one_pow_eq_of_sum_even {a b k : Nat} (h : a + b = 2 * k) :
    (-1 : Int) ^ a = (-1 : Int) ^ b := by
  have h1 : (-1 : Int) ^ a * (-1 : Int) ^ b = 1 := by
    rw [← pow_add, h, pow_mul]
    simp
  calc (-1 : Int) ^ a = (-1 : Int) ^ a * ((-1 : Int) ^ b * (-1 : Int) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
    _ = ((-1 : Int) ^ a * (-1 : Int) ^ b) * (-1 : Int) ^ b := by ring
    _ = (-1 : Int) ^ b := by rw [h1, one_mul]

/-- Multiplication of two Laplace transition matrices `(detLaplaceMat R n i₁ j₁) *
(detLaplaceMat R n i₂ j₂)` vanishes unless `i₁ ≠ i₂`, `j₁ ≠ j₂`, `i₁, i₂ ∉ p.rows`,
`j₁, j₂ ∉ p.cols`, and `(r.rows, r.cols) = (insert i₂ (insert i₁ p.rows), insert j₂ (insert j₁ p.cols))`. -/
theorem detLaplaceMat_mul_entry (R : Type) [CommRing R] (n : Nat) (i₁ j₁ i₂ j₂ : Fin n)
    (p r : MinorPair n) :
    (detLaplaceMat R n i₁ j₁ * detLaplaceMat R n i₂ j₂) p r =
      if _h : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧ j₂ ∉ p.cols ∧
          r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols) then
        ((lapSign i₁ j₁ p.rows p.cols *
          lapSign i₂ j₂ (insert i₁ p.rows) (insert j₁ p.cols) : Int) : R)
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧ j₂ ∉ p.cols ∧
      r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols)
  · rcases h with ⟨hi12, hj12, hi1, hi2, hj1, hj2, hr1, hr2⟩
    have hq_ex : ∃ q : MinorPair n, q.rows = insert i₁ p.rows ∧ q.cols = insert j₁ p.cols := by
      let q : MinorPair n :=
        ⟨((bitmaskSubsetEquiv n).symm (insert i₁ p.rows),
          (bitmaskSubsetEquiv n).symm (insert j₁ p.cols)), by
          have h1 : bitmaskToSubset ((bitmaskSubsetEquiv n).symm (insert i₁ p.rows)) =
              insert i₁ p.rows := (bitmaskSubsetEquiv n).right_inv (insert i₁ p.rows)
          have h2 : bitmaskToSubset ((bitmaskSubsetEquiv n).symm (insert j₁ p.cols)) =
              insert j₁ p.cols := (bitmaskSubsetEquiv n).right_inv (insert j₁ p.cols)
          rw [h1, h2, Finset.card_insert_of_notMem hi1, Finset.card_insert_of_notMem hj1,
            p.rows_card_eq_cols]⟩
      refine ⟨q, (bitmaskSubsetEquiv n).right_inv (insert i₁ p.rows),
        (bitmaskSubsetEquiv n).right_inv (insert j₁ p.cols)⟩
    obtain ⟨q₀, hq1, hq2⟩ := hq_ex
    rw [Finset.sum_eq_single q₀]
    · have hcond : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧ j₂ ∉ p.cols ∧
          r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols) :=
        ⟨hi12, hj12, hi1, hi2, hj1, hj2, hr1, hr2⟩
      have hl : i₁ ∉ p.rows ∧ j₁ ∉ p.cols ∧ q₀.rows = insert i₁ p.rows ∧
          q₀.cols = insert j₁ p.cols := ⟨hi1, hj1, hq1, hq2⟩
      have hr : i₂ ∉ q₀.rows ∧ j₂ ∉ q₀.cols ∧ r.rows = insert i₂ q₀.rows ∧
          r.cols = insert j₂ q₀.cols := by
        rw [hq1, hq2]
        exact ⟨by simp [hi12.symm, hi2], by simp [hj12.symm, hj2], hr1, hr2⟩
      have hL : detLaplaceMat R n i₁ j₁ p q₀ = ((lapSign i₁ j₁ p.rows p.cols : Int) : R) := by
        rw [detLaplaceMat_apply]; simp [hl]
      have hR : detLaplaceMat R n i₂ j₂ q₀ r =
          ((lapSign i₂ j₂ (insert i₁ p.rows) (insert j₁ p.cols) : Int) : R) := by
        rw [detLaplaceMat_apply]; simp [hr]; rw [hq1, hq2]
      rw [hL, hR]
      simp [hcond]
    · intro q _ hqq
      rw [detLaplaceMat_apply, detLaplaceMat_apply]
      by_cases hq_match : i₁ ∉ p.rows ∧ j₁ ∉ p.cols ∧ q.rows = insert i₁ p.rows ∧
          q.cols = insert j₁ p.cols
      · exfalso; apply hqq
        apply Subtype.ext
        apply Prod.ext <;> apply (bitmaskSubsetEquiv n).injective
        · exact hq_match.2.2.1.trans hq1.symm
        · exact hq_match.2.2.2.trans hq2.symm
      · simp [hq_match]
    · intro hqn; exact absurd (Finset.mem_univ q₀) hqn
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [detLaplaceMat_apply, detLaplaceMat_apply]
    split_ifs with h1 h2
    · exfalso; apply h
      have hi12 : i₁ ≠ i₂ := by
        rintro rfl
        exact h2.1 (h1.2.2.1 ▸ Finset.mem_insert_self _ _)
      have hj12 : j₁ ≠ j₂ := by
        rintro rfl
        exact h2.2.1 (h1.2.2.2 ▸ Finset.mem_insert_self _ _)
      have hi2 : i₂ ∉ p.rows := fun hm => h2.1 (h1.2.2.1 ▸ Finset.mem_insert_of_mem hm)
      have hj2 : j₂ ∉ p.cols := fun hm => h2.2.1 (h1.2.2.2 ▸ Finset.mem_insert_of_mem hm)
      exact ⟨hi12, hj12, h1.1, hi2, h1.2.1, hj2, h1.2.2.1 ▸ h2.2.2.1, h1.2.2.2 ▸ h2.2.2.2⟩
    · simp
    · simp
    · simp

/-- **Exact Matrix Commutativity (`detLaplaceMat_comm`):**
Over **every** `[CommRing R]`, all `n^2` signed Laplace transition matrices `detLaplaceMat R n i j`
commute with one another pairwise. -/
theorem detLaplaceMat_comm (R : Type) [CommRing R] (n : Nat) (i₁ j₁ i₂ j₂ : Fin n) :
    detLaplaceMat R n i₁ j₁ * detLaplaceMat R n i₂ j₂ =
      detLaplaceMat R n i₂ j₂ * detLaplaceMat R n i₁ j₁ := by
  ext p r
  rw [detLaplaceMat_mul_entry, detLaplaceMat_mul_entry]
  by_cases h1 : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧ j₂ ∉ p.cols ∧
      r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols)
  · rcases h1 with ⟨hi12, hj12, hi1, hi2, hj1, hj2, hr1, hr2⟩
    have h1' : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧ j₂ ∉ p.cols ∧
        r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols) :=
      ⟨hi12, hj12, hi1, hi2, hj1, hj2, hr1, hr2⟩
    have h2 : i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ∉ p.rows ∧ i₁ ∉ p.rows ∧ j₂ ∉ p.cols ∧ j₁ ∉ p.cols ∧
        r.rows = insert i₁ (insert i₂ p.rows) ∧ r.cols = insert j₁ (insert j₂ p.cols) :=
      ⟨hi12.symm, hj12.symm, hi2, hi1, hj2, hj1, hr1.trans (Finset.insert_comm _ _ _),
        hr2.trans (Finset.insert_comm _ _ _)⟩
    have hlhs : (if h : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧
        j₂ ∉ p.cols ∧ r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols)
        then ((lapSign i₁ j₁ p.rows p.cols *
          lapSign i₂ j₂ (insert i₁ p.rows) (insert j₁ p.cols) : Int) : R) else 0) =
        ((lapSign i₁ j₁ p.rows p.cols *
          lapSign i₂ j₂ (insert i₁ p.rows) (insert j₁ p.cols) : Int) : R) := by
      simp [h1']
    have hrhs : (if h : i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ∉ p.rows ∧ i₁ ∉ p.rows ∧ j₂ ∉ p.cols ∧
        j₁ ∉ p.cols ∧ r.rows = insert i₁ (insert i₂ p.rows) ∧ r.cols = insert j₁ (insert j₂ p.cols)
        then ((lapSign i₂ j₂ p.rows p.cols *
          lapSign i₁ j₁ (insert i₂ p.rows) (insert j₂ p.cols) : Int) : R) else 0) =
        ((lapSign i₂ j₂ p.rows p.cols *
          lapSign i₁ j₁ (insert i₂ p.rows) (insert j₂ p.cols) : Int) : R) := by
      simp [h2]
    rw [hlhs, hrhs]
    congr 1
    unfold lapSign
    rw [← pow_add, ← pow_add, rankIn_insert_of_notMem i₂ i₁ p.rows hi1,
      rankIn_insert_of_notMem j₂ j₁ p.cols hj1, rankIn_insert_of_notMem i₁ i₂ p.rows hi2,
      rankIn_insert_of_notMem j₁ j₂ p.cols hj2]
    have hi_swap : (if i₁ < i₂ then 1 else 0) + (if i₂ < i₁ then 1 else 0) = 1 := by
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · have hnot : ¬ (i₂ < i₁) := by omega
        simp [hlt, hnot]
      · exact absurd heq hi12
      · have hnot : ¬ (i₁ < i₂) := by omega
        simp [hnot, hgt]
    have hj_swap : (if j₁ < j₂ then 1 else 0) + (if j₂ < j₁ then 1 else 0) = 1 := by
      rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · have hnot : ¬ (j₂ < j₁) := by omega
        simp [hlt, hnot]
      · exact absurd heq hj12
      · have hnot : ¬ (j₁ < j₂) := by omega
        simp [hnot, hgt]
    apply neg_one_pow_eq_of_sum_even
      (k := rankIn i₁ p.rows + rankIn j₁ p.cols + rankIn i₂ p.rows + rankIn j₂ p.cols + 1)
    omega
  · have h2 : ¬ (i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ∉ p.rows ∧ i₁ ∉ p.rows ∧ j₂ ∉ p.cols ∧ j₁ ∉ p.cols ∧
        r.rows = insert i₁ (insert i₂ p.rows) ∧ r.cols = insert j₁ (insert j₂ p.cols)) := by
      rintro ⟨hi21, hj21, hi2, hi1, hj2, hj1, hr1, hr2⟩
      exact h1 ⟨hi21.symm, hj21.symm, hi1, hi2, hj1, hj2,
        hr1.trans (Finset.insert_comm _ _ _), hr2.trans (Finset.insert_comm _ _ _)⟩
    have hlhs : (if h : i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ i₁ ∉ p.rows ∧ i₂ ∉ p.rows ∧ j₁ ∉ p.cols ∧
        j₂ ∉ p.cols ∧ r.rows = insert i₂ (insert i₁ p.rows) ∧ r.cols = insert j₂ (insert j₁ p.cols)
        then ((lapSign i₁ j₁ p.rows p.cols *
          lapSign i₂ j₂ (insert i₁ p.rows) (insert j₁ p.cols) : Int) : R) else 0) = 0 := by
      simp [h1]
    have hrhs : (if h : i₂ ≠ i₁ ∧ j₂ ≠ j₁ ∧ i₂ ∉ p.rows ∧ i₁ ∉ p.rows ∧ j₂ ∉ p.cols ∧
        j₁ ∉ p.cols ∧ r.rows = insert i₁ (insert i₂ p.rows) ∧ r.cols = insert j₁ (insert j₂ p.cols)
        then ((lapSign i₂ j₂ p.rows p.cols *
          lapSign i₁ j₁ (insert i₂ p.rows) (insert j₂ p.cols) : Int) : R) else 0) = 0 := by
      simp [h2]
    rw [hlhs, hrhs]

/-- Two transitions in the same matrix row annihilate: `A_{i, j₁} * A_{i, j₂} = 0`. -/
theorem detLaplaceMat_same_row_mul_zero (R : Type) [CommRing R] (n : Nat) (i j₁ j₂ : Fin n) :
    detLaplaceMat R n i j₁ * detLaplaceMat R n i j₂ = 0 := by
  ext p r
  rw [detLaplaceMat_mul_entry, Matrix.zero_apply]
  split_ifs with h
  · exact absurd rfl h.1
  · rfl

/-- Two transitions in the same matrix column annihilate: `A_{i₁, j} * A_{i₂, j} = 0`. -/
theorem detLaplaceMat_same_col_mul_zero (R : Type) [CommRing R] (n : Nat) (i₁ i₂ j : Fin n) :
    detLaplaceMat R n i₁ j * detLaplaceMat R n i₂ j = 0 := by
  ext p r
  rw [detLaplaceMat_mul_entry, Matrix.zero_apply]
  split_ifs with h
  · exact absurd rfl h.2.1
  · rfl

/-- Ordered upper pairs `{(i, j) ∈ Fin n × Fin n | i < j}`. -/
private def upperPairs (n : Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Number of inversions `|{ (i, j) | i < j ∧ σ j < σ i }|` of a permutation `σ : Equiv.Perm (Fin n)`. -/
def invCount {n : Nat} (σ : Equiv.Perm (Fin n)) : Nat :=
  (upperPairs n).filter (fun p => σ p.2 < σ p.1) |>.card

private def pairSign {n : Nat} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Int :=
  if σ p.2 < σ p.1 then -1 else 1

private theorem neg_one_pow_invCount_eq_prod {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (-1 : Int) ^ invCount σ = ∏ p ∈ upperPairs n, pairSign σ p := by
  unfold invCount pairSign
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private def ltPair {n : Nat} (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private instance {n : Nat} (p q : Fin n × Fin n) : Decidable (ltPair p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private theorem not_ltPair_iff_of_ne {n : Nat} {p q : Fin n × Fin n} (hne : p ≠ q) :
    ¬ ltPair p q ↔ ltPair q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · simp [ltPair, h1, h1.asymm, h1.ne, h1.ne']
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · simp [ltPair, h1, h2, h2.asymm]
    · exact absurd (Prod.ext h1 h2) hne
    · simp [ltPair, h1, h2, h2.asymm]
  · simp [ltPair, h1, h1.asymm, h1.ne']

private theorem pairSign_swap_mul {n : Nat} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a < b) :
    (∏ p ∈ upperPairs n, pairSign (σ * Equiv.swap a b) p * pairSign σ p) = -1 := by
  let f := fun p : Fin n × Fin n => pairSign (σ * Equiv.swap a b) p * pairSign σ p
  change (∏ p ∈ upperPairs n, f p) = -1
  have hswap_ab : f (a, b) = -1 := by
    have hne : σ b ≠ σ a := fun h => absurd (σ.injective h) hab.ne'
    dsimp only [f, pairSign]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · simp [hlt, hlt.asymm]
    · exact absurd heq hne.symm
    · simp [hgt, hgt.asymm]
  have hlt_a : ∀ k, k < a → f (k, a) * f (k, b) = 1 := fun k hk => by
    have hka : k ≠ a := hk.ne
    have hkb : k ≠ b := (lt_trans hk hab).ne
    dsimp only [f, pairSign]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hka hkb]
    cases h1 : decide (σ b < σ k) <;> cases h2 : decide (σ a < σ k) <;> simp_all
  have hgt_b : ∀ k, b < k → f (a, k) * f (b, k) = 1 := fun k hk => by
    have hka : k ≠ a := (lt_trans hab hk).ne'
    have hkb : k ≠ b := hk.ne'
    dsimp only [f, pairSign]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hka hkb]
    cases h1 : decide (σ k < σ b) <;> cases h2 : decide (σ k < σ a) <;> simp_all
  have hmid : ∀ k, a < k → k < b → f (a, k) * f (k, b) = 1 := fun k h1 h2 => by
    have hka : k ≠ a := h1.ne'
    have hkb : k ≠ b := h2.ne
    have hnek1 : σ k ≠ σ a := fun h => hka (σ.injective h)
    have hnek2 : σ k ≠ σ b := fun h => hkb (σ.injective h)
    dsimp only [f, pairSign]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hka hkb]
    rcases lt_trichotomy (σ k) (σ a) with hka' | heq | hak <;>
      rcases lt_trichotomy (σ k) (σ b) with hkb' | heqb | hbk
    · simp [hka', hka'.asymm, hkb', hkb'.asymm]
    · exact absurd heqb hnek2
    · simp [hka', hka'.asymm, hbk, hbk.asymm]
    · exact absurd heq hnek1
    · exact absurd heq hnek1
    · exact absurd heq hnek1
    · simp [hak, hak.asymm, hkb', hkb'.asymm]
    · exact absurd heqb hnek2
    · simp [hak, hak.asymm, hbk, hbk.asymm]
  let sw := Equiv.swap a b
  let touch : Fin n × Fin n → Prop := fun p => p.1 = a ∨ p.1 = b ∨ p.2 = a ∨ p.2 = b
  let ι : Fin n × Fin n → Fin n × Fin n := fun p =>
    if sw p.1 < sw p.2 then (sw p.1, sw p.2) else (sw p.2, sw p.1)
  let S_touch := (upperPairs n).filter touch
  let S_rest := (upperPairs n).filter fun p => ¬ touch p
  have hsplit1 : (∏ p ∈ upperPairs n, f p) =
      (∏ p ∈ S_touch, f p) * (∏ p ∈ S_rest, f p) :=
    (Finset.prod_filter_mul_prod_filter_not (upperPairs n) touch f).symm
  have hrest : (∏ p ∈ S_rest, f p) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have hnt : ¬ touch p := (Finset.mem_filter.mp hp).2
    have ha1 : p.1 ≠ a := fun h => hnt (Or.inl h)
    have hb1 : p.1 ≠ b := fun h => hnt (Or.inr (Or.inl h))
    have ha2 : p.2 ≠ a := fun h => hnt (Or.inr (Or.inr (Or.inl h)))
    have hb2 : p.2 ≠ b := fun h => hnt (Or.inr (Or.inr (Or.inr h)))
    dsimp only [f, pairSign]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha2 hb2,
      Equiv.swap_apply_of_ne_of_ne ha1 hb1]
    split_ifs <;> norm_num
  have hab_mem : (a, b) ∈ S_touch := by
    simp [S_touch, upperPairs, touch, hab]
  have hsplit2 : (∏ p ∈ S_touch, f p) = f (a, b) * ∏ p ∈ S_touch.erase (a, b), f p :=
    (Finset.mul_prod_erase S_touch f hab_mem).symm
  let S₁ := S_touch.erase (a, b)
  have hι_mem : ∀ p ∈ S₁, ι p ∈ S₁ := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_filter] at hp
    rcases hp with ⟨hp_ne, hp_up, hp_t⟩
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_up).2
    have hsw_ne : sw p.1 ≠ sw p.2 := fun h => hp_lt.ne (sw.injective h)
    have hι_lt : (ι p).1 < (ι p).2 := by
      dsimp only [ι]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hsw_ne.symm
    have hι_t : touch (ι p) := by
      rcases hp_t with h | h | h | h
      · have hsw : sw p.1 = b := by simp [sw, h]
        dsimp only [ι]; split_ifs <;> simp [touch, hsw]
      · have hsw : sw p.1 = a := by simp [sw, h]
        dsimp only [ι]; split_ifs <;> simp [touch, hsw]
      · have hsw : sw p.2 = b := by simp [sw, h]
        dsimp only [ι]; split_ifs <;> simp [touch, hsw]
      · have hsw : sw p.2 = a := by simp [sw, h]
        dsimp only [ι]; split_ifs <;> simp [touch, hsw]
    have hι_ne : ι p ≠ (a, b) := by
      intro he
      have him1 : (ι p).1 = a := congrArg Prod.fst he
      have him2 : (ι p).2 = b := congrArg Prod.snd he
      dsimp only [ι] at him1 him2
      split_ifs at him1 him2
      · have hp1_eq : p.1 = b := sw.injective (by simpa [sw] using him1)
        have hp2_eq : p.2 = a := sw.injective (by simpa [sw] using him2)
        omega
      · exact hp_ne (Prod.ext (sw.injective (by simpa [sw] using him2))
          (sw.injective (by simpa [sw] using him1)))
    exact Finset.mem_erase.mpr ⟨hι_ne, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι_lt⟩, hι_t⟩⟩
  have hι_inv : ∀ p ∈ S₁, ι (ι p) = p := by
    intro p hp
    have hp_lt : p.1 < p.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1).2
    have hsw_lt : ∀ x : Fin n, sw (sw x) = x := fun x => by simp [sw]
    by_cases h1 : sw p.1 < sw p.2
    · simp only [ι, h1, ↓reduceIte, hsw_lt, hp_lt]
    · have hnot : ¬ (p.2 < p.1) := by omega
      simp only [ι, h1, ↓reduceIte, hsw_lt, hnot]
  have hι_ne_self : ∀ p ∈ S₁, ι p ≠ p := by
    intro p hp he
    rw [Finset.mem_erase, Finset.mem_filter] at hp
    rcases hp with ⟨hp_ne, hp_up, hp_t⟩
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_up).2
    by_cases h1 : sw p.1 < sw p.2
    · simp only [ι, h1, ↓reduceIte] at he
      have hs1 : sw p.1 = p.1 := congrArg Prod.fst he
      have hs2 : sw p.2 = p.2 := congrArg Prod.snd he
      have hna : ∀ z : Fin n, sw z = z → z ≠ a ∧ z ≠ b := fun z hz => by
        dsimp only [sw] at hz
        constructor
        · intro hza; rw [hza, Equiv.swap_apply_left] at hz; exact hab.ne' hz
        · intro hzb; rw [hzb, Equiv.swap_apply_right] at hz; exact hab.ne hz
      exact absurd hp_t (by
        have ⟨h1a, h1b⟩ := hna p.1 hs1
        have ⟨h2a, h2b⟩ := hna p.2 hs2
        simp [touch, h1a, h1b, h2a, h2b])
    · simp only [ι, h1, ↓reduceIte] at he
      have hs2 : sw p.1 = p.2 := congrArg Prod.snd he
      have hp_cases : ∀ x y : Fin n, x < y → sw x = y → x = a ∧ y = b := fun x y hxy hsw => by
        by_cases hxa : x = a
        · exact ⟨hxa, by simp [sw, hxa] at hsw; exact hsw.symm⟩
        · by_cases hxb : x = b
          · dsimp only [sw] at hsw
            rw [hxb, Equiv.swap_apply_right] at hsw
            rw [hxb] at hxy
            rw [← hsw] at hxy
            exact absurd hxy hab.asymm
          · dsimp only [sw] at hsw
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hsw
            exact absurd hsw hxy.ne
      rcases hp_cases p.1 p.2 hp_lt hs2 with ⟨rfl, rfl⟩
      exact hp_ne rfl
  have hι_mul_one : ∀ p ∈ S₁, f p * f (ι p) = 1 := by
    intro p hp
    rcases p with ⟨i, j⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hp
    rcases hp with ⟨hp_ne, hp_up, hp_t⟩
    have hp_lt : i < j := (Finset.mem_filter.mp hp_up).2
    rcases hp_t with h | h | h | h <;> dsimp only at h
    · rcases lt_trichotomy j b with h2b | h2b | h2b
      · have hij : a < j := h ▸ hp_lt
        have hι : ι (i, j) = (j, b) := by
          dsimp only [ι, sw]
          rw [h, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.ne' h2b.ne]
          simp [lt_asymm h2b]
        rw [hι, h]; exact hmid j hij h2b
      · exact absurd (Prod.ext h h2b) hp_ne
      · have hι : ι (i, j) = (b, j) := by
          dsimp only [ι, sw]
          rw [h, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (lt_trans hab h2b).ne' h2b.ne']
          simp [h2b]
        rw [hι, h]; exact hgt_b j h2b
    · have ha2 : a < j := lt_trans hab (h ▸ hp_lt)
      have hι : ι (i, j) = (a, j) := by
        dsimp only [ι, sw]
        rw [h, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha2.ne' (h ▸ hp_lt).ne']
        simp [ha2]
      rw [hι, h, mul_comm]; exact hgt_b j (h ▸ hp_lt)
    · have h1a : i < a := h ▸ hp_lt
      have h1b' : i < b := lt_trans h1a hab
      have hι : ι (i, j) = (i, b) := by
        dsimp only [ι, sw]
        rw [h, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1a.ne h1b'.ne]
        simp [h1b']
      rw [hι, h]; exact hlt_a i h1a
    · rcases lt_trichotomy i a with h1a | h1a | h1a
      · have h1b : i ≠ b := (lt_trans h1a hab).ne
        have hι : ι (i, j) = (i, a) := by
          dsimp only [ι, sw]
          rw [h, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1a.ne h1b]
          simp [h1a]
        rw [hι, h, mul_comm]; exact hlt_a i h1a
      · exact absurd (Prod.ext h1a h) hp_ne
      · have h1b : i < b := h ▸ hp_lt
        have hι : ι (i, j) = (a, i) := by
          dsimp only [ι, sw]
          rw [h, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1a.ne' h1b.ne]
          simp [lt_asymm h1a]
        rw [hι, h, mul_comm]; exact hmid i h1a h1b
  have hS1_one : (∏ p ∈ S₁, f p) = 1 := by
    let A := S₁.filter fun p => ltPair p (ι p)
    let B := S₁.filter fun p => ¬ ltPair p (ι p)
    have hsp : (∏ p ∈ S₁, f p) = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) :=
      (Finset.prod_filter_mul_prod_filter_not S₁ (fun p => ltPair p (ι p)) f).symm
    have hB : (∏ p ∈ A, f (ι p)) = ∏ q ∈ B, f q := by
      refine Finset.prod_bij (fun p _ => ι p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨hι_mem p hp.1, ?_⟩
        rw [hι_inv p hp.1]
        exact (not_ltPair_iff_of_ne (hι_ne_self p hp.1)).mpr hp.2
      · intro p₁ hp₁ p₂ hp₂ he
        rw [← hι_inv p₁ (Finset.mem_filter.mp hp₁).1,
          ← hι_inv p₂ (Finset.mem_filter.mp hp₂).1, he]
      · intro q hq
        rw [Finset.mem_filter] at hq
        refine ⟨ι q, Finset.mem_filter.mpr ⟨hι_mem q hq.1, ?_⟩, hι_inv q hq.1⟩
        rw [hι_inv q hq.1]
        exact (not_ltPair_iff_of_ne (hι_ne_self q hq.1).symm).mp hq.2
    rw [hsp, ← hB, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => hι_mul_one p (Finset.mem_filter.mp hp).1
  rw [hsplit1, hsplit2, hS1_one, hrest, hswap_ab, mul_one, mul_one]

/-- **Exact Inversion-Count Sign Identity (`neg_one_pow_invCount_eq_sign`):**
Over every `n : Nat` and permutation `σ : Equiv.Perm (Fin n)`,
`(-1 : ℤ) ^ invCount σ = (Equiv.Perm.sign σ : ℤ)`. -/
theorem neg_one_pow_invCount_eq_sign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (-1 : Int) ^ invCount σ = (Equiv.Perm.sign σ : Int) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
      have h0 : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
        unfold invCount upperPairs
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hlt
        simp only [Equiv.Perm.coe_one, id_eq] at hlt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact absurd (lt_trans hp hlt) (lt_irrefl _)
      simp [h0]
  | swap_mul τ a b hab ih =>
      rw [map_mul, Units.val_mul, Equiv.Perm.sign_swap hab]
      have hconj : Equiv.swap a b * τ = τ * Equiv.swap (τ.symm a) (τ.symm b) := by
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all [Equiv.eq_symm_apply]
      have hab' : τ.symm a ≠ τ.symm b := τ.symm.injective.ne hab
      have hmul : (-1 : Int) ^ invCount (Equiv.swap a b * τ) * (-1 : Int) ^ invCount τ = -1 := by
        rw [hconj, neg_one_pow_invCount_eq_prod, neg_one_pow_invCount_eq_prod,
          ← Finset.prod_mul_distrib]
        rcases lt_or_gt_of_ne hab' with hlt | hgt
        · exact pairSign_swap_mul τ (τ.symm a) (τ.symm b) hlt
        · rw [Equiv.swap_comm]
          exact pairSign_swap_mul τ (τ.symm b) (τ.symm a) hgt
      have hsq : (-1 : Int) ^ invCount τ * (-1 : Int) ^ invCount τ = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      calc (-1 : Int) ^ invCount (Equiv.swap a b * τ)
          = (-1 : Int) ^ invCount (Equiv.swap a b * τ) *
              ((-1 : Int) ^ invCount τ * (-1 : Int) ^ invCount τ) := by rw [hsq, mul_one]
        _ = ((-1 : Int) ^ invCount (Equiv.swap a b * τ) * (-1 : Int) ^ invCount τ) *
              (-1 : Int) ^ invCount τ := by ring
        _ = (-1) * (-1 : Int) ^ invCount τ := by rw [hmul]
        _ = (-1 : Int) * (Equiv.Perm.sign τ : Int) := by rw [ih]

/-- Row-partitioned `SetMultilinABP` parameterized by state indexing equivalence `e : Fin w ≃ MinorPair n`. -/
def detCommRowSMABPOfEquiv (R : Type) [CommRing R] (n w : Nat) (e : Fin w ≃ MinorPair n) :
    SetMultilinABP R (n * n) n w flatMatRow where
  order := VarOrder.id n
  init k := if e k = emptyMinorPair n then 1 else 0
  coeffMat idx := (detLaplaceMat R n (flatMatRow idx) (flatMatCol idx)).reindex e.symm e.symm
  final k := if e k = fullMinorPair n then 1 else 0

/-- Explicit `Nat.choose (2 * n) n`-width commutative row-partitioned `SetMultilinABP` computing
`+detPoly R n` over **every** `[CommRing R]`. -/
noncomputable def detCommRowSMABP (R : Type) [CommRing R] (n : Nat) :
    SetMultilinABP R (n * n) n (Nat.choose (2 * n) n) flatMatRow :=
  detCommRowSMABPOfEquiv R n (Nat.choose (2 * n) n) (minorIdxEquiv n)

/-- Computable `allMinorStates n`-width commutative row-partitioned `SetMultilinABP`. -/
def detCommRowSMABPRaw (R : Type) [CommRing R] (n : Nat) :
    SetMultilinABP R (n * n) n (allMinorStates n).length flatMatRow :=
  detCommRowSMABPOfEquiv R n (allMinorStates n).length (minorRawEquiv n)

/-- Explicit `Nat.choose (2 * n) n`-width commutative column-partitioned `SetMultilinABP` computing
`+detPoly R n` over **every** `[CommRing R]`. -/
noncomputable def detCommColSMABP (R : Type) [CommRing R] (n : Nat) :
    SetMultilinABP R (n * n) n (Nat.choose (2 * n) n) flatMatCol where
  order := VarOrder.id n
  init k := if minorIdxEquiv n k = emptyMinorPair n then 1 else 0
  coeffMat idx := (detLaplaceMat R n (flatMatRow idx) (flatMatCol idx)).reindex
    (minorIdxEquiv n).symm (minorIdxEquiv n).symm
  final k := if minorIdxEquiv n k = fullMinorPair n then 1 else 0

private theorem reindex_mul_self {T α β : Type} [CommRing T] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M N : Matrix α α T) :
    M.reindex e e * N.reindex e e = (M * N).reindex e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k => M (e.symm i) k * N k (e.symm j)

/-- `detCommRowSMABPOfEquiv R n w e` is commutative (`IsCommutativeSMABP`). -/
theorem detCommRowSMABPOfEquiv_isCommutative (R : Type) [CommRing R] (n w : Nat)
    (e : Fin w ≃ MinorPair n) :
    IsCommutativeSMABP (detCommRowSMABPOfEquiv R n w e) := by
  intro v₁ v₂
  dsimp only [detCommRowSMABPOfEquiv]
  rw [reindex_mul_self, reindex_mul_self, detLaplaceMat_comm]

/-- `detCommRowSMABP R n` is commutative (`IsCommutativeSMABP`). -/
theorem detCommRowSMABP_isCommutative (R : Type) [CommRing R] (n : Nat) :
    IsCommutativeSMABP (detCommRowSMABP R n) :=
  detCommRowSMABPOfEquiv_isCommutative R n (Nat.choose (2 * n) n) (minorIdxEquiv n)

/-- `detCommColSMABP R n` is commutative (`IsCommutativeSMABP`). -/
theorem detCommColSMABP_isCommutative (R : Type) [CommRing R] (n : Nat) :
    IsCommutativeSMABP (detCommColSMABP R n) := by
  intro v₁ v₂
  dsimp only [detCommColSMABP]
  rw [reindex_mul_self, reindex_mul_self, detLaplaceMat_comm]

private def rowPrefixSet {n : Nat} (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k

private theorem rowPrefixSet_zero {n : Nat} : rowPrefixSet (n := n) 0 = ∅ := by
  ext i; simp [rowPrefixSet]

private theorem rowPrefixSet_succ {n : Nat} {k : Nat} (hk : k < n) :
    rowPrefixSet (n := n) (k + 1) = insert ⟨k, hk⟩ (rowPrefixSet k) := by
  ext i
  simp only [rowPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private theorem rowPrefixSet_self {n : Nat} : rowPrefixSet (n := n) n = Finset.univ := by
  ext i; simp [rowPrefixSet]

private theorem mem_rowPrefixSet_self_not {n : Nat} {k : Nat} (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉ rowPrefixSet k := by
  simp [rowPrefixSet]

private theorem rankIn_rowPrefixSet {n : Nat} (k : Nat) (hk : k < n) :
    rankIn ⟨k, hk⟩ (rowPrefixSet k) = k := by
  have h1 : (rowPrefixSet (n := n) k).filter (· < ⟨k, hk⟩) = rowPrefixSet k := by
    ext i
    simp only [Finset.mem_filter, rowPrefixSet, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  unfold rankIn
  rw [h1]
  have hbij : (rowPrefixSet (n := n) k).card = k := by
    trans (Finset.range k).card
    · refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro u hu; rw [Finset.mem_range] at hu
        exact ⟨⟨u, lt_trans hu hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    · rw [Finset.card_range]
  exact hbij

private def listMatProd {T α : Type} [CommRing T] [Fintype α] [DecidableEq α] :
    List (Matrix α α T) → Matrix α α T
  | [] => 1
  | M :: Ms => M * listMatProd Ms

private theorem listMatProd_append {T α : Type} [CommRing T] [Fintype α] [DecidableEq α] :
    ∀ As Bs : List (Matrix α α T), listMatProd (As ++ Bs) = listMatProd As * listMatProd Bs
  | [], Bs => by simp [listMatProd]
  | A :: As, Bs => by simp [listMatProd, listMatProd_append As Bs, Matrix.mul_assoc]

private theorem prodMatList_map_reindex_fin {R : Type} [CommRing R] {w : Nat}
    (e : Fin w ≃ Fin w) (Ms : List (Matrix (Fin w) (Fin w) R)) :
    prodMatList (Ms.map fun M => M.reindex e e) = (prodMatList Ms).reindex e e := by
  induction Ms with
  | nil =>
      ext i j
      simp [prodMatList, Matrix.one_apply, e.symm.injective.eq_iff]
  | cons M tl ih =>
      rw [List.map_cons, prodMatList, prodMatList, ih, reindex_mul_self]

private theorem prodMatList_map_reindex_equiv {R : Type} [CommRing R] {α : Type} {w : Nat}
    [Fintype α] [DecidableEq α] (e : α ≃ Fin w) (Ms : List (Matrix α α R)) :
    prodMatList (Ms.map fun M => M.reindex e e) = (listMatProd Ms).reindex e e := by
  induction Ms with
  | nil =>
      ext i j
      simp [prodMatList, listMatProd, Matrix.one_apply, e.symm.injective.eq_iff]
  | cons M tl ih =>
      rw [List.map_cons, prodMatList, listMatProd, ih, reindex_mul_self]

private def prefixImage {m n : Nat} (f : Fin m → Fin n) (a : Nat) : Finset (Fin n) :=
  (Finset.univ.filter fun b : Fin m => b.val < a).image f

private theorem prefixImage_zero {m n : Nat} (f : Fin m → Fin n) : prefixImage f 0 = ∅ := by
  ext x; simp [prefixImage]

private theorem prefixImage_snoc {k n : Nat} (f : Fin k → Fin n) (j : Fin n) (a : Nat) (ha : a ≤ k) :
    prefixImage (Fin.snoc (α := fun _ => Fin n) f j) a =
      if a < k then prefixImage f a else Finset.univ.image f := by
  by_cases hak : a < k
  · simp only [hak, ↓reduceIte]
    ext y
    simp only [prefixImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hba, rfl⟩
      have hbk : b.val < k := lt_trans hba hak
      have hcast : b = Fin.castSucc ⟨b.val, hbk⟩ := Fin.ext rfl
      refine ⟨⟨b.val, hbk⟩, hba, ?_⟩
      exact (congrArg (Fin.snoc (α := fun _ => Fin n) f j) hcast |>.trans
        (by simp only [Fin.snoc_castSucc])).symm
    · rintro ⟨b, hba, rfl⟩
      exact ⟨b.castSucc, hba, by simp only [Fin.snoc_castSucc]⟩
  · have haeq : a = k := by omega
    subst haeq
    simp only [lt_self_iff_false, ↓reduceIte]
    ext y
    simp only [prefixImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hbk, rfl⟩
      have hcast : b = Fin.castSucc ⟨b.val, hbk⟩ := Fin.ext rfl
      refine ⟨⟨b.val, hbk⟩, ?_⟩
      exact (congrArg (Fin.snoc (α := fun _ => Fin n) f j) hcast |>.trans
        (by simp only [Fin.snoc_castSucc])).symm
    · rintro ⟨b, rfl⟩
      exact ⟨b.castSucc, b.isLt, by simp only [Fin.snoc_castSucc]⟩

private theorem invCount_add_rankIn_prefix {n : Nat} (σ : Equiv.Perm (Fin n)) :
    ∀ a : Fin n,
      a.val + rankIn (σ a) (prefixImage σ a.val) =
        2 * (Finset.univ.filter fun b : Fin n => b < a ∧ σ b < σ a).card +
          (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b).card := by
  intro a
  have h1 : rankIn (σ a) (prefixImage σ a.val) =
      (Finset.univ.filter fun b : Fin n => b < a ∧ σ b < σ a).card := by
    unfold rankIn prefixImage
    refine Finset.card_bij (fun y _ => σ.symm y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_image] at hy
      rcases hy with ⟨⟨b, hba, rfl⟩, hlt⟩
      rw [Equiv.symm_apply_apply]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hba ⊢
      exact ⟨hba, hlt⟩
    · intro y₁ _ y₂ _ h; exact σ.symm.injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨σ b, ?_, σ.symm_apply_apply b⟩
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, rfl⟩, hb.2⟩
  have h2 : (Finset.univ.filter fun b : Fin n => b < a).card =
      (Finset.univ.filter fun b : Fin n => b < a ∧ σ b < σ a).card +
        (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b).card := by
    have hdisj : Disjoint (Finset.univ.filter fun b : Fin n => b < a ∧ σ b < σ a)
        (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b) := by
      rw [Finset.disjoint_left]; intro b h₁ h₂
      have := (Finset.mem_filter.mp h₁).2.2
      have := (Finset.mem_filter.mp h₂).2.2
      omega
    have hunion : (Finset.univ.filter fun b : Fin n => b < a ∧ σ b < σ a) ∪
        (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b) =
        Finset.univ.filter fun b : Fin n => b < a := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hb
        rcases lt_trichotomy (σ b) (σ a) with hlt | heq | hgt
        · exact Or.inl ⟨hb, hlt⟩
        · exact absurd (σ.injective heq) hb.ne
        · exact Or.inr ⟨hb, hgt⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h3 : (Finset.univ.filter fun b : Fin n => b < a).card = a.val := by
    trans (Finset.range a.val).card
    · refine Finset.card_bij (fun (b : Fin n) _ => b.val) ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hb).2
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro u hu; rw [Finset.mem_range] at hu
        exact ⟨⟨u, lt_trans hu a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    · rw [Finset.card_range]
  omega

private def colPairEmb {n : Nat} (a : Fin n) : Fin n ↪ Fin n × Fin n where
  toFun b := (b, a)
  inj' _ _ h := (Prod.ext_iff.mp h).1

private theorem invCount_eq_sum_filter {n : Nat} (σ : Equiv.Perm (Fin n)) :
    invCount σ = ∑ a : Fin n, (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b).card := by
  unfold invCount upperPairs
  have hsplit : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1) =
      (Finset.univ : Finset (Fin n)).biUnion fun a =>
        (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b).map (colPairEmb a) := by
    ext ⟨b, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      colPairEmb]
    constructor
    · intro h; exact ⟨a, b, h, rfl⟩
    · rintro ⟨a', b', hb, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact hb
  have hflt : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter
      fun p => σ p.2 < σ p.1) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1) := by
    ext p; simp only [Finset.mem_filter, and_assoc]
  rw [hflt, hsplit, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
  · intro a₁ _ a₂ _ ha
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp1 hp2
    obtain ⟨b₁, _, rfl⟩ := hp1
    obtain ⟨b₂, _, he⟩ := hp2
    exact ha (Prod.ext_iff.mp he).2.symm

-- Explicit signed Laplace product for a row-major prefix over `MinorPair n`.
private noncomputable def detRowLayerMat (R : Type) [CommRing R] (n : Nat) (i : Fin n) :
    Matrix (MinorPair n) (MinorPair n) (MvPolynomial (Fin (n * n)) R) :=
  ∑ j : Fin n,
    (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R) •
      (detLaplaceMat R n i j).map MvPolynomial.C

private theorem detRowLayerMat_eq_reindex_evalPartLayer (R : Type) [CommRing R] (n w : Nat)
    (e : Fin w ≃ MinorPair n) (i : Fin n) :
    (detCommRowSMABPOfEquiv R n w e).evalPartLayer MvPolynomial.C MvPolynomial.X i =
      (detRowLayerMat R n i).reindex e.symm e.symm := by
  unfold SetMultilinABP.evalPartLayer SetMultilinABP.evalPartMat detRowLayerMat
  have hord : (detCommRowSMABPOfEquiv R n w e).order.posToVar i = i := rfl
  rw [hord]
  have hblock : partBlock flatMatRow i = Finset.univ.image (flatMatIdx i) := by
    ext idx
    simp only [mem_partBlock_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hr; exact ⟨flatMatCol idx, by rw [← hr, flatMatIdx_row_col]⟩
    · rintro ⟨j, rfl⟩; exact flatMatRow_flatMatIdx i j
  rw [hblock, Finset.sum_image (fun j₁ _ j₂ _ h => (flatMatIdx_injective h).2)]
  ext r c
  simp only [detCommRowSMABPOfEquiv, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.map_apply, Equiv.symm_symm]

private theorem prodMatList_detRowLayerMat_entry (R : Type) [CommRing R] (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (q : MinorPair n),
      (listMatProd ((List.finRange k).map fun a : Fin k =>
        detRowLayerMat R n ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩)) (emptyMinorPair n) q =
        if q.rows = rowPrefixSet k then
          ∑ f : Fin k → Fin n,
            if Function.Injective f ∧ Finset.univ.image f = q.cols then
              MvPolynomial.C ((-1 : R) ^ ∑ a : Fin k,
                (a.val + rankIn (f a) (prefixImage f a.val))) *
                ∏ a : Fin k,
                  (MvPolynomial.X (flatMatIdx ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩ (f a)) :
                    MvPolynomial (Fin (n * n)) R)
            else 0
        else 0 := by
  intro k
  induction k with
  | zero =>
      intro hk q
      simp only [List.finRange_zero, List.map_nil, listMatProd, Matrix.one_apply, rowPrefixSet_zero]
      by_cases hq : q.rows = ∅
      · have hqc : q.cols = ∅ := by
          rw [← Finset.card_eq_zero, ← q.rows_card_eq_cols, hq, Finset.card_empty]
        have hqe : q = emptyMinorPair n := by
          apply Subtype.ext; apply Prod.ext <;> apply (bitmaskSubsetEquiv n).injective
          · exact hq.trans (emptyMinorPair_rows n).symm
          · exact hqc.trans (emptyMinorPair_cols n).symm
        subst hqe
        have hone : (if emptyMinorPair n = emptyMinorPair n then
            (1 : MvPolynomial (Fin (n * n)) R) else 0) = 1 := by simp
        have hinj0 : Function.Injective (default : Fin 0 → Fin n) := fun x => Fin.elim0 x
        have himg0 : Finset.univ.image (default : Fin 0 → Fin n) = ∅ := by
          ext y; simp
        rw [hone, emptyMinorPair_cols, Fintype.sum_unique]
        split_ifs with h
        · simp
        · exact absurd ⟨hinj0, himg0⟩ h
      · have hne : emptyMinorPair n ≠ q := fun heq => hq (heq ▸ emptyMinorPair_rows n)
        simp [hq, hne]
  | succ k ih =>
      intro hk q
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hfin_app : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        apply List.ext_getElem (by simp)
        intro i h1 _
        have h1' : i < k + 1 := by simpa using h1
        by_cases hi : i < k
        · have hl : i < ((List.finRange k).map Fin.castSucc).length := by simp [hi]
          rw [List.getElem_append_left hl]; simp
        · have hl : ((List.finRange k).map Fin.castSucc).length ≤ i := by simp; omega
          rw [List.getElem_append_right hl]; apply Fin.ext; simp; omega
      rw [hfin_app, List.map_append, List.map_singleton, listMatProd_append, listMatProd,
        listMatProd, Matrix.mul_one, Matrix.mul_apply]
      have hmap_prev : (List.map (fun a : Fin (k + 1) =>
          detRowLayerMat R n ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩)
          ((List.finRange k).map Fin.castSucc)) =
          (List.finRange k).map (fun a : Fin k =>
            detRowLayerMat R n ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩) := by
        rw [List.map_map]; rfl
      rw [hmap_prev]
      let rIdx : Fin n := ⟨k, hk⟩
      have h_prev_mul : ∀ p : MinorPair n,
          (listMatProd ((List.finRange k).map fun a : Fin k =>
            detRowLayerMat R n ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩)) (emptyMinorPair n) p *
            detRowLayerMat R n rIdx p q =
          ∑ j : Fin n,
            if hcond : p.rows = rowPrefixSet k ∧ j ∉ p.cols ∧
                q.rows = insert rIdx p.rows ∧ q.cols = insert j p.cols then
              (∑ f : Fin k → Fin n,
                if Function.Injective f ∧ Finset.univ.image f = p.cols then
                  MvPolynomial.C ((-1 : R) ^ (∑ a : Fin k,
                    (a.val + rankIn (f a) (prefixImage f a.val)) +
                    (rankIn rIdx (rowPrefixSet k) + rankIn j p.cols))) *
                    ((∏ a : Fin k,
                      MvPolynomial.X (flatMatIdx ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ (f a))) *
                      MvPolynomial.X (flatMatIdx rIdx j))
                else 0)
            else 0 := by
        intro p
        rw [ih hk' p]
        unfold detRowLayerMat
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          detLaplaceMat_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hkr : rIdx ∉ rowPrefixSet k := mem_rowPrefixSet_self_not hk
        by_cases hpr : p.rows = rowPrefixSet k
        · by_cases hjc : j ∉ p.cols ∧ q.rows = insert rIdx p.rows ∧ q.cols = insert j p.cols
          · simp [hpr, hkr, hjc.1, hjc.2.1, hjc.2.2]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs
            · rw [lapSign, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add]
              ring
            · rw [zero_mul]
          · have hf : ¬ (rIdx ∉ p.rows ∧ j ∉ p.cols ∧ q.rows = insert rIdx p.rows ∧
                q.cols = insert j p.cols) := fun ha => hjc ha.2
            have hf2 : ¬ (p.rows = rowPrefixSet k ∧ j ∉ p.cols ∧ q.rows = insert rIdx p.rows ∧
                q.cols = insert j p.cols) := fun ha => hjc ha.2
            simp [hf, hf2]
        · simp [hpr]
      have hlast : detRowLayerMat R n ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ =
          detRowLayerMat R n rIdx := congrArg (detRowLayerMat R n) (Fin.ext (Fin.val_last k))
      simp_rw [hlast]
      rw [Finset.sum_congr rfl fun p _ => h_prev_mul p]
      rw [Finset.sum_comm]
      by_cases hq_rows : q.rows = rowPrefixSet (k + 1)
      · conv_rhs => simp only [hq_rows, ↓reduceIte]
        have hsum_j : ∀ j : Fin n,
            (∑ p : MinorPair n,
              if hcond : p.rows = rowPrefixSet k ∧ j ∉ p.cols ∧
                  q.rows = insert rIdx p.rows ∧ q.cols = insert j p.cols then
                (∑ f : Fin k → Fin n,
                  if Function.Injective f ∧ Finset.univ.image f = p.cols then
                    MvPolynomial.C ((-1 : R) ^ (∑ a : Fin k,
                      (a.val + rankIn (f a) (prefixImage f a.val)) +
                      (rankIn rIdx (rowPrefixSet k) + rankIn j p.cols))) *
                      ((∏ a : Fin k,
                        MvPolynomial.X (flatMatIdx ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ (f a))) *
                        MvPolynomial.X (flatMatIdx rIdx j))
                  else 0)
              else 0) =
            if hjq : j ∈ q.cols then
              ∑ f : Fin k → Fin n,
                if Function.Injective f ∧ Finset.univ.image f = q.cols.erase j then
                  MvPolynomial.C ((-1 : R) ^ (∑ a : Fin k,
                    (a.val + rankIn (f a) (prefixImage f a.val)) +
                    (rankIn rIdx (rowPrefixSet k) + rankIn j (Finset.univ.image f)))) *
                    ((∏ a : Fin k,
                      MvPolynomial.X (flatMatIdx ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ (f a))) *
                      MvPolynomial.X (flatMatIdx rIdx j))
                else 0
            else 0 := by
          intro j
          by_cases hjq : j ∈ q.cols
          · simp only [hjq, ↓reduceDIte]
            have hp0_ex : ∃ p₀ : MinorPair n, p₀.rows = rowPrefixSet k ∧ p₀.cols = q.cols.erase j := by
              have hcard_row : (rowPrefixSet (n := n) k).card = k := by
                have := rankIn_rowPrefixSet k hk
                unfold rankIn at this
                have hflt : (rowPrefixSet (n := n) k).filter (· < ⟨k, hk⟩) = rowPrefixSet k := by
                  ext i; simp [rowPrefixSet, Fin.lt_def]
                rwa [hflt] at this
              have hcard_q : q.cols.card = k + 1 := by
                rw [← q.rows_card_eq_cols, hq_rows, rowPrefixSet_succ hk,
                  Finset.card_insert_of_notMem (mem_rowPrefixSet_self_not hk), hcard_row]
              let p₀ : MinorPair n :=
                ⟨((bitmaskSubsetEquiv n).symm (rowPrefixSet k),
                  (bitmaskSubsetEquiv n).symm (q.cols.erase j)), by
                  have h1 : bitmaskToSubset ((bitmaskSubsetEquiv n).symm (rowPrefixSet k)) =
                      rowPrefixSet k := (bitmaskSubsetEquiv n).right_inv (rowPrefixSet k)
                  have h2 : bitmaskToSubset ((bitmaskSubsetEquiv n).symm (q.cols.erase j)) =
                      q.cols.erase j := (bitmaskSubsetEquiv n).right_inv (q.cols.erase j)
                  rw [h1, h2, hcard_row, Finset.card_erase_of_mem hjq, hcard_q]; simp⟩
              exact ⟨p₀, (bitmaskSubsetEquiv n).right_inv _, (bitmaskSubsetEquiv n).right_inv _⟩
            obtain ⟨p₀, hp0_r, hp0_c⟩ := hp0_ex
            rw [Finset.sum_eq_single p₀]
            · have hj_not : j ∉ p₀.cols := hp0_c ▸ Finset.notMem_erase j q.cols
              have hq_r : q.rows = insert rIdx p₀.rows := by
                rw [hq_rows, hp0_r, rowPrefixSet_succ hk]
              have hq_c : q.cols = insert j p₀.cols := by
                rw [hp0_c, Finset.insert_erase hjq]
              have hcond0 : p₀.rows = rowPrefixSet k ∧ j ∉ p₀.cols ∧
                  q.rows = insert rIdx p₀.rows ∧ q.cols = insert j p₀.cols :=
                ⟨hp0_r, hj_not, hq_r, hq_c⟩
              conv_lhs =>
                simp [hcond0]
                rw [hp0_c]
              refine Finset.sum_congr rfl fun f _ => ?_
              split_ifs with hf
              · rw [hf.2]; simp
              · rfl
            · intro p _ hpp
              by_cases hcond : p.rows = rowPrefixSet k ∧ j ∉ p.cols ∧
                  q.rows = insert rIdx p.rows ∧ q.cols = insert j p.cols
              · exfalso; apply hpp
                apply Subtype.ext; apply Prod.ext <;> apply (bitmaskSubsetEquiv n).injective
                · exact hcond.1.trans hp0_r.symm
                · have hpc : p.cols = q.cols.erase j := by
                    rw [hcond.2.2.2, Finset.erase_insert hcond.2.1]
                  exact hpc.trans hp0_c.symm
              · simp only [hcond, ↓reduceDIte]
            · intro hpn; exact absurd (Finset.mem_univ p₀) hpn
          · simp only [hjq, ↓reduceDIte]
            refine Finset.sum_eq_zero fun p _ => ?_
            have hnf : ¬ (p.rows = rowPrefixSet k ∧ j ∉ p.cols ∧
                q.rows = insert rIdx p.rows ∧ q.cols = insert j p.cols) := by
              rintro ⟨_, _, _, hqc⟩
              exact hjq (hqc ▸ Finset.mem_insert_self j p.cols)
            simp only [hnf, ↓reduceDIte]
        rw [Finset.sum_congr rfl fun j _ => hsum_j j]
        have heq_f : ∀ f' : Fin (k + 1) → Fin n,
            (Fin.snoc (fun a : Fin k => f' a.castSucc) (f' (Fin.last k))) = f' := fun f' => by
          ext b; cases b using Fin.lastCases <;> simp
        let eFn : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun f' => (fun a => f' a.castSucc, f' (Fin.last k))
            left_inv := fun p => by ext a <;> simp
            right_inv := heq_f }
        have hstep_match :
            (∑ j : Fin n, if hjq : j ∈ q.cols then
              ∑ f : Fin k → Fin n,
                if Function.Injective f ∧ Finset.univ.image f = q.cols.erase j then
                  MvPolynomial.C ((-1 : R) ^ (∑ a : Fin k,
                    (a.val + rankIn (f a) (prefixImage f a.val)) +
                    (rankIn rIdx (rowPrefixSet k) + rankIn j (Finset.univ.image f)))) *
                    ((∏ a : Fin k,
                      MvPolynomial.X (flatMatIdx ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ (f a))) *
                      MvPolynomial.X (flatMatIdx rIdx j))
                else 0
            else 0) =
            ∑ p : (Fin k → Fin n) × Fin n,
              (let f' := Fin.snoc p.1 p.2
               if Function.Injective f' ∧ Finset.univ.image f' = q.cols then
                 MvPolynomial.C ((-1 : R) ^ ∑ a : Fin (k + 1),
                   (a.val + rankIn (f' a) (prefixImage f' a.val))) *
                   ∏ a : Fin (k + 1),
                     MvPolynomial.X (flatMatIdx ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩ (f' a))
               else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjq : j ∈ q.cols
          · simp only [hjq, ↓reduceDIte]
            refine Finset.sum_congr rfl fun f _ => ?_
            let f' : Fin (k + 1) → Fin n := Fin.snoc (α := fun _ => Fin n) f j
            have himg_f' : Finset.univ.image f' = insert j (Finset.univ.image f) := by
              ext y
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨a, rfl⟩
                cases a using Fin.lastCases with
                | cast a => right; exact ⟨a, by simp only [f', Fin.snoc_castSucc]⟩
                | last => left; simp [f']
              · rintro (rfl | ⟨a, rfl⟩)
                · exact ⟨Fin.last k, by simp [f']⟩
                · exact ⟨a.castSucc, by simp only [f', Fin.snoc_castSucc]⟩
            have hinj_iff : Function.Injective f' ↔
                Function.Injective f ∧ j ∉ Finset.univ.image f := by
              constructor
              · intro hinj
                refine ⟨fun a₁ a₂ he => ?_, fun hm => ?_⟩
                · have := hinj (show f' a₁.castSucc = f' a₂.castSucc by simpa [f'] using he)
                  exact Fin.castSucc_injective k this
                · obtain ⟨a, ha⟩ := Finset.mem_image.mp hm
                  have he := hinj (show f' a.castSucc = f' (Fin.last k) by simpa [f'] using ha)
                  exact Fin.castSucc_ne_last a he
              · rintro ⟨hinj, hnot⟩ a₁ a₂ he
                cases a₁ using Fin.lastCases with
                | cast a₁ =>
                    cases a₂ using Fin.lastCases with
                    | cast a₂ =>
                        simp only [f', Fin.snoc_castSucc] at he
                        exact congrArg Fin.castSucc (hinj he)
                    | last =>
                        simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at he
                        exact False.elim (hnot (Finset.mem_image.mpr ⟨a₁, Finset.mem_univ _, he⟩))
                | last =>
                    cases a₂ using Fin.lastCases with
                    | cast a₂ =>
                        simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at he
                        exact False.elim (hnot (Finset.mem_image.mpr ⟨a₂, Finset.mem_univ _, he.symm⟩))
                    | last => rfl
            have hcond_eq : (Function.Injective f ∧ Finset.univ.image f = q.cols.erase j) ↔
                (Function.Injective f' ∧ Finset.univ.image f' = q.cols) := by
              constructor
              · rintro ⟨hinj, himg⟩
                have hnot : j ∉ Finset.univ.image f := himg ▸ Finset.notMem_erase j q.cols
                exact ⟨hinj_iff.mpr ⟨hinj, hnot⟩, by rw [himg_f', himg, Finset.insert_erase hjq]⟩
              · rintro ⟨hinj, himg⟩
                obtain ⟨hf, hnot⟩ := hinj_iff.mp hinj
                refine ⟨hf, ?_⟩
                rw [← himg, himg_f', Finset.erase_insert hnot]
            by_cases hc : Function.Injective f ∧ Finset.univ.image f = q.cols.erase j
            · have hc' : Function.Injective (Fin.snoc f j) ∧
                  Finset.univ.image (Fin.snoc f j) = q.cols := hcond_eq.mp hc
              simp [hc, hc']
              congr 1
              · congr 1
                rw [Fin.sum_univ_castSucc]
                congr 1
                · refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [Fin.val_castSucc, Fin.snoc_castSucc]
                  rw [prefixImage_snoc f j a.val (le_of_lt a.isLt)]
                  simp only [a.isLt, ↓reduceIte]
                · simp only [Fin.val_last, Fin.snoc_last]
                  rw [rankIn_rowPrefixSet k hk, prefixImage_snoc f j k (le_refl k)]
                  simp only [lt_irrefl k, ↓reduceIte]
                  rw [hc.2]
              · rw [Fin.prod_univ_castSucc]
                congr 1
                · refine Finset.prod_congr rfl fun a _ => ?_
                  simp
                · simp [rIdx]
            · have hc' : ¬ (Function.Injective (Fin.snoc f j) ∧
                  Finset.univ.image (Fin.snoc f j) = q.cols) :=
                fun h0 => hc (hcond_eq.mpr h0)
              simp [hc, hc']
          · simp only [hjq, ↓reduceDIte]
            symm
            refine Finset.sum_eq_zero fun f _ => ?_
            have hn : ¬ (Function.Injective (Fin.snoc f j) ∧
                Finset.univ.image (Fin.snoc f j) = q.cols) := by
              rintro ⟨_, himg⟩
              have hm : j ∈ Finset.univ.image (Fin.snoc f j) :=
                Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, by simp only [Fin.snoc_last]⟩
              exact hjq (himg ▸ hm)
            simp only [hn, ↓reduceIte]
        rw [hstep_match]
        exact Fintype.sum_equiv eFn _ _ fun _ => rfl
      · simp only [hq_rows, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ => ?_
        have hn : ¬ (p.rows = rowPrefixSet k ∧ j ∉ p.cols ∧
            q.rows = insert rIdx p.rows ∧ q.cols = insert j p.cols) := by
          rintro ⟨hpr, _, hqr, _⟩
          exact hq_rows (hqr.trans (hpr ▸ (rowPrefixSet_succ hk).symm))
        simp only [hn, ↓reduceDIte]

private theorem detRowLayerMat_prod_entry_eq_detPoly (R : Type) [CommRing R] (n : Nat) :
    (listMatProd ((List.finRange n).map (detRowLayerMat R n)))
        (emptyMinorPair n) (fullMinorPair n) =
      detPoly R n := by
  have hmain := prodMatList_detRowLayerMat_entry R n n (le_refl n) (fullMinorPair n)
  have hfin_eq : (List.map (fun a : Fin n => detRowLayerMat R n ⟨a.val, a.isLt⟩)
        (List.finRange n)) =
      (List.finRange n).map (detRowLayerMat R n) := by
    apply List.map_congr_left; intro a _; rfl
  rw [hfin_eq] at hmain
  rw [hmain]
  have hfr : (fullMinorPair n).rows = rowPrefixSet n := by
    rw [fullMinorPair_rows, rowPrefixSet_self]
  simp only [hfr, ↓reduceIte, fullMinorPair_cols]
  have hsub : (∑ f : Fin n → Fin n,
        if Function.Injective f ∧ Finset.univ.image f = Finset.univ then
          MvPolynomial.C ((-1 : R) ^ ∑ a : Fin n,
            (a.val + rankIn (f a) (prefixImage f a.val))) *
            ∏ a : Fin n, (MvPolynomial.X (flatMatIdx ⟨a.val, a.isLt⟩ (f a)) :
              MvPolynomial (Fin (n * n)) R)
        else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
          Function.Injective f ∧ Finset.univ.image f = Finset.univ),
        MvPolynomial.C ((-1 : R) ^ ∑ a : Fin n,
          (a.val + rankIn (f a) (prefixImage f a.val))) *
          ∏ a : Fin n, (MvPolynomial.X (flatMatIdx ⟨a.val, a.isLt⟩ (f a)) :
            MvPolynomial (Fin (n * n)) R) := by
    rw [Finset.sum_filter]
  have hfilt :
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
          Function.Injective f ∧ Finset.univ.image f = Finset.univ),
        MvPolynomial.C ((-1 : R) ^ ∑ a : Fin n,
          (a.val + rankIn (f a) (prefixImage f a.val))) *
          ∏ a : Fin n, (MvPolynomial.X (flatMatIdx ⟨a.val, a.isLt⟩ (f a)) :
            MvPolynomial (Fin (n * n)) R)) =
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C ((Equiv.Perm.sign σ : Int) : R) *
          ∏ a : Fin n, (MvPolynomial.X (flatMatIdx a (σ a)) : MvPolynomial (Fin (n * n)) R) := by
    refine Finset.sum_bij (fun f hf =>
      Equiv.ofBijective f ⟨(Finset.mem_filter.mp hf).2.1, fun y => by
        have hm := (Finset.mem_filter.mp hf).2.2 ▸ Finset.mem_univ y
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        exact ⟨x, hx⟩⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ heq
      funext a; exact congrArg (fun (σ : Equiv.Perm (Fin n)) => σ a) heq
    · intro σ _
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective, ?_⟩, ?_⟩
      · ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨σ.symm y, σ.apply_symm_apply y⟩
      · ext a; rfl
    · intro f hf
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨(Finset.mem_filter.mp hf).2.1, fun y => by
        have hm := (Finset.mem_filter.mp hf).2.2 ▸ Finset.mem_univ y
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        exact ⟨x, hx⟩⟩
      have hsign : ((-1 : R) ^ ∑ a : Fin n, (a.val + rankIn (f a) (prefixImage f a.val))) =
          ((Equiv.Perm.sign σ : Int) : R) := by
        have hexp_even :
            (∑ a : Fin n, (a.val + rankIn (σ a) (prefixImage σ a.val))) + invCount σ =
              2 * ∑ a : Fin n, ((Finset.univ.filter fun b : Fin n => b < a ∧ σ b < σ a).card +
                (Finset.univ.filter fun b : Fin n => b < a ∧ σ a < σ b).card) := by
          rw [invCount_eq_sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [invCount_add_rankIn_prefix σ a]
          ring
        have hs1 := neg_one_pow_eq_of_sum_even hexp_even
        have hs2 : (-1 : Int) ^ (∑ a : Fin n, (a.val + rankIn (σ a) (prefixImage σ a.val))) =
            (Equiv.Perm.sign σ : Int) :=
          hs1.trans (neg_one_pow_invCount_eq_sign σ)
        have hfun : (σ : Fin n → Fin n) = f := rfl
        rw [hfun] at hs2
        have hcast := congrArg (Int.cast : Int → R) hs2
        simpa using hcast
      congr 1
      exact congrArg MvPolynomial.C hsign
  rw [hsub, hfilt, ← weightedPermPoly_sign R n]
  rfl

/-- Parameterized exactness theorem for `detCommRowSMABPOfEquiv`. -/
theorem detCommRowSMABPOfEquiv_toMvPoly (R : Type) [CommRing R] (n w : Nat)
    (e : Fin w ≃ MinorPair n) :
    (detCommRowSMABPOfEquiv R n w e).toMvPoly = detPoly R n := by
  unfold SetMultilinABP.toMvPoly SetMultilinABP.evalHom
  have hlist : (detCommRowSMABPOfEquiv R n w e).evalLayerList MvPolynomial.C MvPolynomial.X
        (List.finRange n) =
      (listMatProd ((List.finRange n).map fun i : Fin n => detRowLayerMat R n i)).reindex
        e.symm e.symm := by
    unfold SetMultilinABP.evalLayerList
    have hmap : ((List.finRange n).map
          ((detCommRowSMABPOfEquiv R n w e).evalPartLayer MvPolynomial.C MvPolynomial.X)) =
        ((List.finRange n).map (detRowLayerMat R n)).map (fun M => M.reindex e.symm e.symm) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact detRowLayerMat_eq_reindex_evalPartLayer R n w e i
    rw [hmap, prodMatList_map_reindex_equiv]
  rw [hlist]
  have hdot :
      dotProduct (fun k => MvPolynomial.C ((detCommRowSMABPOfEquiv R n w e).init k))
        (((listMatProd ((List.finRange n).map fun i : Fin n => detRowLayerMat R n i)).reindex
          e.symm e.symm) *ᵥ
          (fun k => MvPolynomial.C ((detCommRowSMABPOfEquiv R n w e).final k))) =
      (listMatProd ((List.finRange n).map fun i : Fin n => detRowLayerMat R n i))
        (emptyMinorPair n) (fullMinorPair n) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, detCommRowSMABPOfEquiv]
    rw [Finset.sum_eq_single (e.symm (emptyMinorPair n))]
    · simp only [Equiv.apply_symm_apply, ite_true, map_one, one_mul]
      rw [Finset.sum_eq_single (e.symm (fullMinorPair n))]
      · simp
      · intro c _ hc
        have hne : e c ≠ fullMinorPair n := fun h => hc (e.symm_apply_eq.mpr h.symm).symm
        simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro r _ hr
      have hne : e r ≠ emptyMinorPair n := fun h => hr (e.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hdot, detRowLayerMat_prod_entry_eq_detPoly R n]

/-- **Row-Partitioned Width-`C(2n, n)` Commutative `SetMultilinABP` Computes `+detPoly R n`:**
Over **every** `[CommRing R]`, `(detCommRowSMABP R n).toMvPoly = detPoly R n`. -/
theorem detCommRowSMABP_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (detCommRowSMABP R n).toMvPoly = detPoly R n :=
  detCommRowSMABPOfEquiv_toMvPoly R n (Nat.choose (2 * n) n) (minorIdxEquiv n)

/-- Computable row-partitioned `SetMultilinABP` `detCommRowSMABPRaw R n` also computes
`+detPoly R n`. -/
theorem detCommRowSMABPRaw_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (detCommRowSMABPRaw R n).toMvPoly = detPoly R n :=
  detCommRowSMABPOfEquiv_toMvPoly R n (allMinorStates n).length (minorRawEquiv n)

private theorem detLaplaceMat_swap_entry (R : Type) [CommRing R] (n : Nat) (i j : Fin n)
    (p q : MinorPair n) :
    detLaplaceMat R n j i p.swap q.swap = detLaplaceMat R n i j p q := by
  rw [detLaplaceMat_apply, detLaplaceMat_apply]
  have h1 : p.swap.rows = p.cols := rfl
  have h2 : p.swap.cols = p.rows := rfl
  have h3 : q.swap.rows = q.cols := rfl
  have h4 : q.swap.cols = q.rows := rfl
  rw [h1, h2, h3, h4]
  by_cases hc : i ∉ p.rows ∧ j ∉ p.cols ∧ q.rows = insert i p.rows ∧ q.cols = insert j p.cols
  · have hc' : j ∉ p.cols ∧ i ∉ p.rows ∧ q.cols = insert j p.cols ∧ q.rows = insert i p.rows :=
      ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
    have hL : (if j ∉ p.cols ∧ i ∉ p.rows ∧ q.cols = insert j p.cols ∧ q.rows = insert i p.rows
        then ((lapSign j i p.cols p.rows : Int) : R) else 0) =
        ((lapSign j i p.cols p.rows : Int) : R) := by simp [hc']
    have hR : (if i ∉ p.rows ∧ j ∉ p.cols ∧ q.rows = insert i p.rows ∧ q.cols = insert j p.cols
        then ((lapSign i j p.rows p.cols : Int) : R) else 0) =
        ((lapSign i j p.rows p.cols : Int) : R) := by simp [hc]
    rw [hL, hR, lapSign, lapSign, add_comm]
  · have hc' : ¬ (j ∉ p.cols ∧ i ∉ p.rows ∧ q.cols = insert j p.cols ∧ q.rows = insert i p.rows) :=
      fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    simp only [hc, hc', ↓reduceIte]

/-- **Column-Partitioned Width-`C(2n, n)` Commutative `SetMultilinABP` Computes `+detPoly R n`:**
Over **every** `[CommRing R]`, `(detCommColSMABP R n).toMvPoly = detPoly R n`. -/
theorem detCommColSMABP_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (detCommColSMABP R n).toMvPoly = detPoly R n := by
  let σtr : MvPolynomial (Fin (n * n)) R →+* MvPolynomial (Fin (n * n)) R :=
    (MvPolynomial.aeval
      (fun idx => MvPolynomial.X (flatMatIdx (flatMatCol idx) (flatMatRow idx)))).toRingHom
  let swapEquiv : MinorPair n ≃ MinorPair n :=
    { toFun := MinorPair.swap
      invFun := MinorPair.swap
      left_inv := MinorPair.swap_swap
      right_inv := MinorPair.swap_swap }
  let eSwap : Fin (Nat.choose (2 * n) n) ≃ Fin (Nat.choose (2 * n) n) :=
    (minorIdxEquiv n).trans (swapEquiv.trans (minorIdxEquiv n).symm)
  have hdet_tr : σtr (detPoly R n) = detPoly R n := by
    unfold detPoly
    have hmap_det : σtr ((Matrix.of fun i j : Fin n =>
          (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R)).det) =
        (Matrix.of fun i j : Fin n =>
          σtr (MvPolynomial.X (flatMatIdx i j))).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap_det]
    have hmat_tr : (Matrix.of fun i j : Fin n => σtr (MvPolynomial.X (flatMatIdx i j))) =
        (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R))ᵀ := by
      ext i j
      simp [σtr, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx]
    rw [hmat_tr, Matrix.det_transpose]
  have hcol_layer : ∀ j : Fin n,
      (detCommColSMABP R n).evalPartLayer MvPolynomial.C MvPolynomial.X j =
        (((detCommRowSMABP R n).evalPartLayer MvPolynomial.C MvPolynomial.X j).map σtr).reindex
          eSwap eSwap := by
    intro j
    unfold SetMultilinABP.evalPartLayer SetMultilinABP.evalPartMat
    have hordC : (detCommColSMABP R n).order.posToVar j = j := rfl
    have hordR : (detCommRowSMABP R n).order.posToVar j = j := rfl
    rw [hordC, hordR]
    have hblockC : partBlock flatMatCol j = Finset.univ.image (fun i : Fin n => flatMatIdx i j) := by
      ext idx
      simp only [mem_partBlock_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hc; exact ⟨flatMatRow idx, by rw [← hc, flatMatIdx_row_col]⟩
      · rintro ⟨i, rfl⟩; exact flatMatCol_flatMatIdx i j
    have hblockR : partBlock flatMatRow j = Finset.univ.image (fun i : Fin n => flatMatIdx j i) := by
      ext idx
      simp only [mem_partBlock_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hr; exact ⟨flatMatCol idx, by rw [← hr, flatMatIdx_row_col]⟩
      · rintro ⟨i, rfl⟩; exact flatMatRow_flatMatIdx j i
    rw [hblockC, Finset.sum_image (fun i₁ _ i₂ _ h => (flatMatIdx_injective h).1),
      hblockR, Finset.sum_image (fun i₁ _ i₂ _ h => (flatMatIdx_injective h).2)]
    refine Matrix.ext fun r c => ?_
    simp only [detCommColSMABP, detCommRowSMABP, detCommRowSMABPOfEquiv, flatMatRow_flatMatIdx,
      flatMatCol_flatMatIdx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.map_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσX : σtr (MvPolynomial.X (flatMatIdx j i)) = MvPolynomial.X (flatMatIdx i j) := by
      simp [σtr, flatMatCol_flatMatIdx, flatMatRow_flatMatIdx]
    have hσC : ∀ a : R, σtr (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [σtr]
    rw [hσX, hσC]
    congr 1
    apply congrArg MvPolynomial.C
    have hs1 : minorIdxEquiv n (eSwap.symm r) = (minorIdxEquiv n r).swap := by
      simp [eSwap, swapEquiv]
    have hs2 : minorIdxEquiv n (eSwap.symm c) = (minorIdxEquiv n c).swap := by
      simp [eSwap, swapEquiv]
    simp only [Equiv.symm_symm, hs1, hs2]
    exact (detLaplaceMat_swap_entry R n i j (minorIdxEquiv n r) (minorIdxEquiv n c)).symm
  have hcol_mv : (detCommColSMABP R n).toMvPoly = σtr (detCommRowSMABP R n).toMvPoly := by
    unfold SetMultilinABP.toMvPoly SetMultilinABP.evalHom SetMultilinABP.evalLayerList
    have hlist : (detCommColSMABP R n).evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange n) =
        (((detCommRowSMABP R n).evalLayerList MvPolynomial.C MvPolynomial.X
          (List.finRange n)).map σtr).reindex eSwap eSwap := by
      unfold SetMultilinABP.evalLayerList
      have hm1 : (List.finRange n).map
            ((detCommColSMABP R n).evalPartLayer MvPolynomial.C MvPolynomial.X) =
          (((List.finRange n).map
            ((detCommRowSMABP R n).evalPartLayer MvPolynomial.C MvPolynomial.X)).map
              (Matrix.map · σtr)).map (fun M => M.reindex eSwap eSwap) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left; intro j _; exact hcol_layer j
      rw [hm1, prodMatList_map_reindex_fin]
      congr 1
      exact (map_prodMatList σtr _).symm
    change dotProduct (fun k => MvPolynomial.C ((detCommColSMABP R n).init k))
        ((detCommColSMABP R n).evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange n) *ᵥ
          (fun k => MvPolynomial.C ((detCommColSMABP R n).final k))) =
      σtr (dotProduct (fun k => MvPolynomial.C ((detCommRowSMABP R n).init k))
        ((detCommRowSMABP R n).evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange n) *ᵥ
          (fun k => MvPolynomial.C ((detCommRowSMABP R n).final k))))
    rw [hlist]
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.map_apply, map_sum, map_mul, detCommColSMABP, detCommRowSMABP, detCommRowSMABPOfEquiv]
    rw [← Equiv.sum_comp eSwap]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : minorIdxEquiv n (eSwap r) = (minorIdxEquiv n r).swap := by
      simp [eSwap, swapEquiv]
    have hinit : σtr (MvPolynomial.C (if minorIdxEquiv n r = emptyMinorPair n then (1 : R) else 0)) =
        MvPolynomial.C (if minorIdxEquiv n (eSwap r) = emptyMinorPair n then (1 : R) else 0) := by
      simp only [hr1, show ((minorIdxEquiv n r).swap = emptyMinorPair n) ↔
        (minorIdxEquiv n r = emptyMinorPair n) from by
        constructor <;> intro h <;> apply Subtype.ext <;> apply Prod.ext <;>
          first
          | exact (congrArg (fun q : MinorPair n => q.1.2) h)
          | exact (congrArg (fun q : MinorPair n => q.1.1) h)]
      split_ifs <;> simp [σtr]
    rw [hinit, Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp eSwap]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc1 : minorIdxEquiv n (eSwap c) = (minorIdxEquiv n c).swap := by
      simp [eSwap, swapEquiv]
    have hfin : σtr (MvPolynomial.C (if minorIdxEquiv n c = fullMinorPair n then (1 : R) else 0)) =
        MvPolynomial.C (if minorIdxEquiv n (eSwap c) = fullMinorPair n then (1 : R) else 0) := by
      simp only [hc1, show ((minorIdxEquiv n c).swap = fullMinorPair n) ↔
        (minorIdxEquiv n c = fullMinorPair n) from by
        constructor <;> intro h <;> apply Subtype.ext <;> apply Prod.ext <;>
          first
          | exact (congrArg (fun q : MinorPair n => q.1.2) h)
          | exact (congrArg (fun q : MinorPair n => q.1.1) h)]
      split_ifs <;> simp [σtr]
    rw [hfin]
    simp only [Equiv.symm_apply_apply]
  rw [hcol_mv, detCommRowSMABP_toMvPoly R n, hdet_tr]

/-- Parameterized commutative `ROABP` computing `+detPoly R n` for any state-space equivalence
`e : Fin w ≃ MinorPair n`. -/
def detCommROABPOfEquiv (R : Type) [CommRing R] (n w : Nat) (e : Fin w ≃ MinorPair n) :
    ROABP R (n * n) w where
  order := VarOrder.id (n * n)
  init k := if e k = emptyMinorPair n then 1 else 0
  layers idx := [1, (detLaplaceMat R n (flatMatRow idx) (flatMatCol idx)).reindex e.symm e.symm]
  final k := if e k = fullMinorPair n then 1 else 0

/-- Explicit `Nat.choose (2 * n) n`-width commutative `ROABP` computing `+detPoly R n` in row-major
order `VarOrder.id (n * n)` over **every** `[CommRing R]`. -/
noncomputable def detCommROABP (R : Type) [CommRing R] (n : Nat) :
    ROABP R (n * n) (Nat.choose (2 * n) n) :=
  detCommROABPOfEquiv R n (Nat.choose (2 * n) n) (minorIdxEquiv n)

/-- Computable `allMinorStates n`-width commutative `ROABP` computing `+detPoly R n` over **every**
`[CommRing R]` (enabling fast kernel `decide` evaluation). -/
def detCommROABPRaw (R : Type) [CommRing R] (n : Nat) :
    ROABP R (n * n) (allMinorStates n).length :=
  detCommROABPOfEquiv R n (allMinorStates n).length (minorRawEquiv n)

/-- Every `detCommROABPOfEquiv R n w e` is commutative (`IsCommutativeROABP`). -/
theorem detCommROABPOfEquiv_isCommutative (R : Type) [CommRing R] (n w : Nat)
    (e : Fin w ≃ MinorPair n) :
    IsCommutativeROABP (detCommROABPOfEquiv R n w e) := by
  intro k₁ k₂ A₁ A₂ h₁ h₂
  dsimp only [detCommROABPOfEquiv] at h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · simp
  · simp
  · rw [reindex_mul_self, reindex_mul_self, detLaplaceMat_comm]

/-- `detCommROABP R n` is a commutative `ROABP` (`IsCommutativeROABP`). -/
theorem detCommROABP_isCommutative (R : Type) [CommRing R] (n : Nat) :
    IsCommutativeROABP (detCommROABP R n) :=
  detCommROABPOfEquiv_isCommutative R n (Nat.choose (2 * n) n) (minorIdxEquiv n)

/-- `detCommROABPRaw R n` is a commutative `ROABP` (`IsCommutativeROABP`). -/
theorem detCommROABPRaw_isCommutative (R : Type) [CommRing R] (n : Nat) :
    IsCommutativeROABP (detCommROABPRaw R n) :=
  detCommROABPOfEquiv_isCommutative R n (allMinorStates n).length (minorRawEquiv n)

private theorem listMatProd_perm_eq {T α β : Type} [CommRing T] [Fintype β] [DecidableEq β]
    (M : α → Matrix β β T) (hcomm : ∀ a b, M a * M b = M b * M a) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → listMatProd (l₁.map M) = listMatProd (l₂.map M)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.map_cons, listMatProd, listMatProd_perm_eq M hcomm h]
  | _, _, .swap a b _ => by
      simp only [List.map_cons, listMatProd, ← Matrix.mul_assoc, hcomm b a]
  | _, _, .trans h₁ h₂ =>
      (listMatProd_perm_eq M hcomm h₁).trans (listMatProd_perm_eq M hcomm h₂)

private theorem mul_list_sum_zero {α β T : Type} [Fintype β] [DecidableEq β] [CommRing T]
    (A : Matrix β β T) (g : α → Matrix β β T) (hz : ∀ b, A * g b = 0) :
    ∀ tl : List α, A * (tl.map g).sum = 0
  | [] => by simp
  | b :: bs => by
      rw [List.map_cons, List.sum_cons, Matrix.mul_add, hz b,
        mul_list_sum_zero A g hz bs, add_zero]

private theorem listMatProd_one_add_smul_of_mul_zero {α β T : Type} [Fintype β] [DecidableEq β]
    [CommRing T] (x : α → T) (M : α → Matrix β β T) (hmul : ∀ a b, M a * M b = 0) :
    ∀ l : List α, listMatProd (l.map fun a => (1 : Matrix β β T) + x a • M a) =
      1 + (l.map fun a => x a • M a).sum
  | [] => by simp [listMatProd]
  | a :: tl => by
      rw [List.map_cons, listMatProd, listMatProd_one_add_smul_of_mul_zero x M hmul tl,
        List.map_cons, List.sum_cons, mul_add, mul_one, add_mul, one_mul]
      have hz : (x a • M a) * (tl.map fun b => x b • M b).sum = 0 :=
        mul_list_sum_zero (x a • M a) (fun b => x b • M b)
          (fun b => by rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_zero, smul_zero]) tl
      rw [hz, add_zero, add_assoc]

private theorem sum_map_finRange {M : Type*} [AddCommMonoid M] {m : Nat} (g : Fin m → M) :
    ((List.finRange m).map g).sum = ∑ i : Fin m, g i := by
  have hgen : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange k).map fun a : Fin k => g ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩).sum =
        ∑ a ∈ Finset.univ.filter (fun b : Fin m => b.val < k), g a := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hflt : (Finset.univ.filter fun b : Fin m => b.val < 0) = ∅ := by ext b; simp
        rw [hflt]; simp
    | succ k ih =>
        intro hk
        have hk' : k ≤ m := Nat.le_of_succ_le hk
        have hfin_app : List.finRange (k + 1) =
            (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
          apply List.ext_getElem (by simp)
          intro i h1 _
          have h1' : i < k + 1 := by simpa using h1
          by_cases hi : i < k
          · have hl : i < ((List.finRange k).map Fin.castSucc).length := by simp [hi]
            rw [List.getElem_append_left hl]; simp
          · have hl : ((List.finRange k).map Fin.castSucc).length ≤ i := by simp; omega
            rw [List.getElem_append_right hl]; apply Fin.ext; simp; omega
        rw [hfin_app, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hmp : (List.map (fun a : Fin (k + 1) => g ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩)
              ((List.finRange k).map Fin.castSucc)) =
            (List.finRange k).map fun a : Fin k => g ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ := by
          rw [List.map_map]; rfl
        rw [hmp, ih hk']
        have hflt : (Finset.univ.filter fun b : Fin m => b.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun b : Fin m => b.val < k) := by
          ext b; simp [Fin.ext_iff]; omega
        have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter fun b : Fin m => b.val < k := by
          simp
        rw [hflt, Finset.sum_insert hnot, add_comm]
        simp only [Fin.val_last]
  have h0 := hgen m (le_refl m)
  have hflt : (Finset.univ.filter fun b : Fin m => b.val < m) = Finset.univ := by
    ext b; simp
  have hmp : ((List.finRange m).map fun a : Fin m => g ⟨a.val, a.isLt⟩) =
      (List.finRange m).map g := by
    apply List.map_congr_left; intro a _; rfl
  rw [hmp, hflt] at h0
  exact h0

private theorem detRowLayerMat_comm (R : Type) [CommRing R] (n : Nat) (i₁ i₂ : Fin n) :
    detRowLayerMat R n i₁ * detRowLayerMat R n i₂ =
      detRowLayerMat R n i₂ * detRowLayerMat R n i₁ := by
  unfold detRowLayerMat
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
  rw [← Matrix.map_mul, ← Matrix.map_mul, detLaplaceMat_comm, mul_comm (MvPolynomial.X _)]

private noncomputable def subsetDetMatProd (R : Type) [CommRing R] (n : Nat) (U : Finset (Fin n)) :
    Matrix (MinorPair n) (MinorPair n) (MvPolynomial (Fin (n * n)) R) :=
  listMatProd (((List.finRange n).filter fun i => decide (i ∈ U)).map (detRowLayerMat R n))

private theorem subsetDetMatProd_empty (R : Type) [CommRing R] (n : Nat) :
    subsetDetMatProd R n ∅ = 1 := by
  simp [subsetDetMatProd, listMatProd]

private theorem subsetDetMatProd_insert (R : Type) [CommRing R] (n : Nat)
    (i : Fin n) (U : Finset (Fin n)) (hi : i ∉ U) :
    subsetDetMatProd R n (insert i U) = detRowLayerMat R n i * subsetDetMatProd R n U := by
  unfold subsetDetMatProd
  have hnd1 : ((List.finRange n).filter fun k => decide (k ∈ insert i U)).Nodup :=
    (List.nodup_finRange n).filter _
  have hnd2 : (i :: (List.finRange n).filter fun k => decide (k ∈ U)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hm => hi ?_, (List.nodup_finRange n).filter _⟩
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hperm : ((List.finRange n).filter fun k => decide (k ∈ insert i U)).Perm
      (i :: (List.finRange n).filter fun k => decide (k ∈ U)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
      List.mem_cons]
  rw [listMatProd_perm_eq (detRowLayerMat R n) (detRowLayerMat_comm R n) hperm,
    List.map_cons, listMatProd]

private theorem subsetDetMatProd_univ (R : Type) [CommRing R] (n : Nat) :
    subsetDetMatProd R n Finset.univ = listMatProd ((List.finRange n).map (detRowLayerMat R n)) := by
  unfold subsetDetMatProd
  have hflt : ((List.finRange n).filter fun i => decide (i ∈ (Finset.univ : Finset (Fin n)))) =
      List.finRange n := by
    simp
  rw [hflt]

private theorem prod_detRowLayerMat_rows_card (R : Type) [CommRing R] (n : Nat)
    (U : Finset (Fin n)) (p q : MinorPair n)
    (hne : subsetDetMatProd R n U p q ≠ 0) :
    q.rows.card = p.rows.card + U.card := by
  induction U using Finset.induction_on generalizing p q with
  | empty =>
      rw [subsetDetMatProd_empty, Matrix.one_apply] at hne
      split_ifs at hne with hpq
      · subst hpq; simp
      · exact absurd rfl hne
  | @insert i U hi ih =>
      rw [subsetDetMatProd_insert R n i U hi, Matrix.mul_apply] at hne
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : detRowLayerMat R n i p r ≠ 0 := left_ne_zero_of_mul hr
      have h2 : subsetDetMatProd R n U r q ≠ 0 := right_ne_zero_of_mul hr
      have hc2 := ih r q h2
      unfold detRowLayerMat at h1
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h1
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hlap := right_ne_zero_of_mul hj
      rw [detLaplaceMat_apply] at hlap
      split_ifs at hlap with hc
      · rw [hc2, hc.2.2.1, Finset.card_insert_of_notMem hc.1, Finset.card_insert_of_notMem hi]
        omega
      · simp at hlap

private theorem listMatProd_flatMap_eq {T α γ β : Type} [CommRing T] [Fintype β] [DecidableEq β]
    (f : γ → List α) (M : α → Matrix β β T) :
    ∀ l : List γ, listMatProd ((l.flatMap f).map M) = listMatProd (l.map fun c => listMatProd ((f c).map M))
  | [] => by simp [listMatProd]
  | c :: cs => by
      rw [List.flatMap_cons, List.map_append, listMatProd_append, List.map_cons, listMatProd,
        listMatProd_flatMap_eq f M cs]

private theorem listMatProd_one_add_detRowLayer (R : Type) [CommRing R] (n : Nat) :
    ∀ (l : List (Fin n)), l.Nodup →
      listMatProd (l.map fun i => (1 : Matrix (MinorPair n) (MinorPair n) _) + detRowLayerMat R n i) =
        ∑ U ∈ l.toFinset.powerset, subsetDetMatProd R n U
  | [], _ => by simp [listMatProd, subsetDetMatProd_empty]
  | i :: tl, hnd => by
      rw [List.nodup_cons] at hnd
      have hi_fin : i ∉ tl.toFinset := by simpa using hnd.1
      rw [List.map_cons, listMatProd, listMatProd_one_add_detRowLayer R n tl hnd.2,
        one_add_mul, Matrix.mul_sum, List.toFinset_cons, Finset.powerset_insert]
      have hdisj : Disjoint tl.toFinset.powerset (tl.toFinset.powerset.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro U h1 h2
        rw [Finset.mem_image] at h2
        obtain ⟨V, _, rfl⟩ := h2
        rw [Finset.mem_powerset] at h1
        exact hi_fin (h1 (Finset.mem_insert_self i V))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · refine congrArg (_ + ·) (Finset.sum_congr rfl fun U hU => ?_)
        have hiU : i ∉ U := fun hm => hi_fin ((Finset.mem_powerset.mp hU) hm)
        exact (subsetDetMatProd_insert R n i U hiU).symm
      · intro U₁ hU1 U₂ hU2 he
        have hi1 : i ∉ U₁ := fun hm => hi_fin ((Finset.mem_powerset.mp hU1) hm)
        have hi2 : i ∉ U₂ := fun hm => hi_fin ((Finset.mem_powerset.mp hU2) hm)
        rw [← Finset.erase_insert hi1, ← Finset.erase_insert hi2, he]

/-- Parameterized formal polynomial equality `(detCommROABPOfEquiv R n w e).toMvPoly = detPoly R n`
over **every** `[CommRing R]`. -/
theorem detCommROABPOfEquiv_toMvPoly (R : Type) [CommRing R] (n w : Nat)
    (e : Fin w ≃ MinorPair n) :
    (detCommROABPOfEquiv R n w e).toMvPoly = detPoly R n := by
  classical
  let term : Fin (n * n) → Matrix (MinorPair n) (MinorPair n) (MvPolynomial (Fin (n * n)) R) :=
    fun idx => 1 + (MvPolynomial.X idx : MvPolynomial (Fin (n * n)) R) •
      (detLaplaceMat R n (flatMatRow idx) (flatMatCol idx)).map MvPolynomial.C
  have hcomm_term : ∀ a b : Fin (n * n), term a * term b = term b * term a := by
    intro a b
    dsimp only [term]
    simp only [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.map_mul]
    rw [detLaplaceMat_comm R n (flatMatRow a) (flatMatCol a) (flatMatRow b) (flatMatCol b),
      mul_comm (MvPolynomial.X a) (MvPolynomial.X b)]
    abel
  have hlayer_list : (detCommROABPOfEquiv R n w e).evalLayerList MvPolynomial.C MvPolynomial.X
        (List.finRange (n * n)) =
      (listMatProd ((List.finRange (n * n)).map term)).reindex e.symm e.symm := by
    unfold ROABP.evalLayerList
    have hmap : ((List.finRange (n * n)).map fun k =>
          evalMatPoly MvPolynomial.C
            (MvPolynomial.X ((detCommROABPOfEquiv R n w e).order.posToVar k))
            ((detCommROABPOfEquiv R n w e).layers k)) =
        ((List.finRange (n * n)).map term).map (fun M => M.reindex e.symm e.symm) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro idx _
      have hord : (detCommROABPOfEquiv R n w e).order.posToVar idx = idx := rfl
      rw [hord]
      dsimp only [detCommROABPOfEquiv]
      rw [evalMatPoly_pair]
      refine Matrix.ext fun r c => ?_
      simp [term, Matrix.add_apply, Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Equiv.symm_symm]
    rw [hmap, prodMatList_map_reindex_equiv]
  have hdot : (detCommROABPOfEquiv R n w e).toMvPoly =
      (listMatProd ((List.finRange (n * n)).map term)) (emptyMinorPair n) (fullMinorPair n) := by
    unfold ROABP.toMvPoly ROABP.evalHom
    rw [hlayer_list]
    simp only [dotProduct, Matrix.vecMul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, detCommROABPOfEquiv]
    rw [Finset.sum_eq_single (e.symm (fullMinorPair n))]
    · rw [Finset.sum_eq_single (e.symm (emptyMinorPair n))]
      · simp
      · intro r _ hr
        have hne : e r ≠ emptyMinorPair n := fun h => hr (e.symm_apply_eq.mpr h.symm).symm
        simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro c _ hc
      have hne : e c ≠ fullMinorPair n := fun h => hc (e.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  let rowList (i : Fin n) : List (Fin (n * n)) :=
    (List.finRange n).map fun j => flatMatIdx i j
  let gridList : List (Fin (n * n)) := (List.finRange n).flatMap rowList
  have hgrid_nd : gridList.Nodup := by
    dsimp only [gridList]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange n).map (fun j₁ j₂ h => (flatMatIdx_injective h).2), ?_⟩
    refine (List.nodup_finRange n).imp ?_
    intro i₁ i₂ hne idx h1 h2
    rw [List.mem_map] at h1 h2
    obtain ⟨j₁, _, rfl⟩ := h1
    obtain ⟨j₂, _, he⟩ := h2
    exact hne (flatMatIdx_injective he).1.symm
  have hgrid_perm : (List.finRange (n * n)).Perm gridList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) hgrid_nd]
    intro idx
    constructor
    · intro _
      exact List.mem_flatMap.mpr ⟨flatMatRow idx, List.mem_finRange _,
        List.mem_map.mpr ⟨flatMatCol idx, List.mem_finRange _, flatMatIdx_row_col idx⟩⟩
    · intro _; exact List.mem_finRange _
  have hrow_eq : ∀ i : Fin n, listMatProd ((rowList i).map term) = 1 + detRowLayerMat R n i := by
    intro i
    have hmap_row : (rowList i).map term = (List.finRange n).map fun j : Fin n =>
        (1 : Matrix (MinorPair n) (MinorPair n) _) +
          (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R) •
            (detLaplaceMat R n i j).map MvPolynomial.C := by
      dsimp only [rowList]
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      dsimp only [Function.comp_apply, term]
      rw [flatMatRow_flatMatIdx, flatMatCol_flatMatIdx]
    have hsame : ∀ j₁ j₂ : Fin n,
        (detLaplaceMat R n i j₁).map (MvPolynomial.C (R := R) (σ := Fin (n * n))) *
          (detLaplaceMat R n i j₂).map MvPolynomial.C = 0 := fun j₁ j₂ => by
      rw [← Matrix.map_mul, detLaplaceMat_same_row_mul_zero]; ext p r; simp
    rw [hmap_row, listMatProd_one_add_smul_of_mul_zero _ _ hsame (List.finRange n),
      sum_map_finRange]
    rfl
  have hprod_grid : listMatProd ((List.finRange (n * n)).map term) =
      listMatProd ((List.finRange n).map fun i => 1 + detRowLayerMat R n i) := by
    rw [listMatProd_perm_eq term hcomm_term hgrid_perm, listMatProd_flatMap_eq rowList term]
    congr 1
    apply List.map_congr_left
    intro i _; exact hrow_eq i
  have hprod_expand : listMatProd ((List.finRange n).map fun i =>
        (1 : Matrix (MinorPair n) (MinorPair n) _) + detRowLayerMat R n i) =
      ∑ U : Finset (Fin n), subsetDetMatProd R n U := by
    rw [listMatProd_one_add_detRowLayer R n (List.finRange n) (List.nodup_finRange n)]
    have huniv : (List.finRange n).toFinset = Finset.univ := by
      ext i; simp
    rw [huniv, Finset.powerset_univ]
  have hsum_entry : (∑ U : Finset (Fin n), subsetDetMatProd R n U)
        (emptyMinorPair n) (fullMinorPair n) =
      subsetDetMatProd R n Finset.univ (emptyMinorPair n) (fullMinorPair n) := by
    rw [Matrix.sum_apply, Finset.sum_eq_single Finset.univ]
    · intro U _ hUu
      by_contra hne
      have hc := prod_detRowLayerMat_rows_card R n U (emptyMinorPair n) (fullMinorPair n) hne
      rw [fullMinorPair_rows, emptyMinorPair_rows, Finset.card_empty, zero_add,
        Finset.card_univ, Fintype.card_fin] at hc
      have hlt : U.card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hUu)
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hdot, hprod_grid, hprod_expand, hsum_entry, subsetDetMatProd_univ]
  exact detRowLayerMat_prod_entry_eq_detPoly R n

/-- **Explicit Width-`C(2n, n)` Commutative `ROABP` Computes `+detPoly R n`:**
Over **every** `[CommRing R]`, `(detCommROABP R n).toMvPoly = detPoly R n`. -/
theorem detCommROABP_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (detCommROABP R n).toMvPoly = detPoly R n :=
  detCommROABPOfEquiv_toMvPoly R n (Nat.choose (2 * n) n) (minorIdxEquiv n)

/-- Computable `detCommROABPRaw R n` also computes `+detPoly R n` identically over **every**
`[CommRing R]`. -/
theorem detCommROABPRaw_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (detCommROABPRaw R n).toMvPoly = detPoly R n :=
  detCommROABPOfEquiv_toMvPoly R n (allMinorStates n).length (minorRawEquiv n)

end SignedLaplaceConstruction

/-! ## Section 3: Exact `pdDimAll (detPoly F n) = C(2n, n)` & Structural Bridges -/

section DetPartialDerivAndBridges

/-- **Central Binomial Vandermonde Identity (`sum_range_choose_sq`):**
`∑ r ∈ Finset.range (n + 1), C(n, r)^2 = C(2n, n)`, proved directly from the minor-pair
cardinality `Fintype.card (MinorPair n) = Nat.choose (2 * n) n`. -/
theorem sum_range_choose_sq (n : Nat) :
    (∑ r ∈ Finset.range (n + 1), Nat.choose n r ^ 2) = Nat.choose (2 * n) n := by
  have huniv : (Finset.univ : Finset (MinorPair n)) =
      (Finset.range (n + 1)).biUnion
        (fun r => Finset.univ.filter fun p : MinorPair n => p.rows.card = r) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨p.rows.card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
      rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set Nat)
      (fun r => Finset.univ.filter fun p : MinorPair n => p.rows.card = r) := by
    intro r₁ _ r₂ _ hr
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hr (h1.2.symm.trans h2.2)
  have hc : (Finset.univ : Finset (MinorPair n)).card = Nat.choose (2 * n) n := by
    rw [Finset.card_univ, minorPair_card_eq n]
  rw [huniv, Finset.card_biUnion hdisj] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun r _ => ?_
  let P := (Finset.univ : Finset (Fin n)).powersetCard r
  have hsub : (Finset.univ.filter fun p : MinorPair n => p.rows.card = r).card = (P ×ˢ P).card := by
    refine Finset.card_bij (fun p _ => (p.rows, p.cols)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hp.2⟩, ⟨Finset.subset_univ _, p.rows_card_eq_cols.symm.trans hp.2⟩⟩
    · intro p₁ _ p₂ _ he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
      exact Subtype.ext (Prod.ext ((bitmaskSubsetEquiv n).injective h1)
        ((bitmaskSubsetEquiv n).injective h2))
    · rintro ⟨S, T⟩ hST
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hST
      have hS : bitmaskToSubset ((bitmaskSubsetEquiv n).symm S) = S :=
        (bitmaskSubsetEquiv n).right_inv S
      have hT : bitmaskToSubset ((bitmaskSubsetEquiv n).symm T) = T :=
        (bitmaskSubsetEquiv n).right_inv T
      refine ⟨⟨((bitmaskSubsetEquiv n).symm S, (bitmaskSubsetEquiv n).symm T), ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hS hT⟩
      · change (bitmaskToSubset ((bitmaskSubsetEquiv n).symm S)).card =
          (bitmaskToSubset ((bitmaskSubsetEquiv n).symm T)).card
        rw [hS, hT, hST.1.2, hST.2.2]
      · change (bitmaskToSubset ((bitmaskSubsetEquiv n).symm S)).card = r
        rw [hS, hST.1.2]
  exact (hsub.trans (by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq])).symm

/-- **Exact All-Orders Partial-Derivative Dimension of the Determinant (`detPoly_pdDimAll_eq`):**
Over **every** field `[Field F]` (arbitrary characteristic) and all `n : Nat`,
`pdDimAll F (detPoly F n) = Nat.choose (2 * n) n`. -/
theorem detPoly_pdDimAll_eq (F : Type) [Field F] (n : Nat) :
    pdDimAll F (detPoly F n) = Nat.choose (2 * n) n := by
  rw [pdDimAll_eq_sum_pdDimEq_of_isHomogeneous F (detPoly_isHomogeneous F n)]
  simp_rw [detPoly_pdDimEq_eq F n]
  exact sum_range_choose_sq n

/-- Over **every** `[CommRing R]`, `detPoly R n` has a commutative `ROABP` of width `C(2n, n)`. -/
theorem detPoly_hasCommROABPWidth (R : Type) [CommRing R] (n : Nat) :
    HasCommROABPWidth R (detPoly R n) (Nat.choose (2 * n) n) :=
  ⟨detCommROABP R n, detCommROABP_isCommutative R n, detCommROABP_toMvPoly R n⟩

/-- Over **every** `[CommRing R]`, `detPoly R n` has a width-`C(2n, n)` `ROABP` in **every**
variable ordering `σ : VarOrder (n * n)`. -/
theorem detPoly_hasAnyOrderROABPWidth (R : Type) [CommRing R] (n : Nat) :
    HasAnyOrderROABPWidth R (detPoly R n) (Nat.choose (2 * n) n) :=
  (detPoly_hasCommROABPWidth R n).toAnyOrder

/-- Over **every** `[CommRing R]`, `detPoly R n` has a commutative row-partitioned `SetMultilinABP`
of width `C(2n, n)` (and hence an any-order row `SetMultilinABP` of width `C(2n, n)`). -/
theorem detPoly_hasCommRowSMABPWidth (R : Type) [CommRing R] (n : Nat) :
    HasCommSMABPWidth R flatMatRow (detPoly R n) (Nat.choose (2 * n) n) ∧
      HasAnyOrderSMABPWidth R flatMatRow (detPoly R n) (Nat.choose (2 * n) n) :=
  let h : HasCommSMABPWidth R flatMatRow (detPoly R n) (Nat.choose (2 * n) n) :=
    ⟨detCommRowSMABP R n, detCommRowSMABP_isCommutative R n, detCommRowSMABP_toMvPoly R n⟩
  ⟨h, h.toAnyOrder⟩

/-- Over **every** `[CommRing R]`, `detPoly R n` has a commutative column-partitioned `SetMultilinABP`
of width `C(2n, n)` (and hence an any-order column `SetMultilinABP` of width `C(2n, n)`). -/
theorem detPoly_hasCommColSMABPWidth (R : Type) [CommRing R] (n : Nat) :
    HasCommSMABPWidth R flatMatCol (detPoly R n) (Nat.choose (2 * n) n) ∧
      HasAnyOrderSMABPWidth R flatMatCol (detPoly R n) (Nat.choose (2 * n) n) :=
  let h : HasCommSMABPWidth R flatMatCol (detPoly R n) (Nat.choose (2 * n) n) :=
    ⟨detCommColSMABP R n, detCommColSMABP_isCommutative R n, detCommColSMABP_toMvPoly R n⟩
  ⟨h, h.toAnyOrder⟩

/-- **Exact `commRO = pdDimAll = C(2n, n)` Matching Upper Bound for `Det_n` Over Every Field:**
Our explicit Laplace `detCommROABP F n` realizes `HasCommROABPWidth F (detPoly F n) (pdDimAll F (detPoly F n))`
over **every** field `F` (including `GF(2)` and small primes), with zero homogeneity loss. -/
theorem detPoly_commRO_width_eq_pdDimAll (F : Type) [Field F] (n : Nat) :
    HasCommROABPWidth F (detPoly F n) (pdDimAll F (detPoly F n)) ∧
    HasCommSMABPWidth F flatMatRow (detPoly F n) (pdDimAll F (detPoly F n)) ∧
    pdDimAll F (detPoly F n) = Nat.choose (2 * n) n := by
  rw [detPoly_pdDimAll_eq F n]
  exact ⟨detPoly_hasCommROABPWidth F n, (detPoly_hasCommRowSMABPWidth F n).1, rfl⟩

/-- **`birdDetDAG` + Commutative `ROABP`/`SMABP` + Ryser `Perm` Contrast Bridge:**
Unites:
1. Polynomial-size division-free `birdDetDAG F n` computing `detPoly F n`
   (`AlgebraicNaturalProofsCore.birdDetDAG_toMvPoly`, size `≤ 4 n^4 + 5 n^3 + n^2 + 2`);
2. Explicit width-`C(2n, n)` commutative `ROABP` and row/col `SetMultilinABP` for `detPoly R n`
   matching `pdDimAll F (detPoly F n) = C(2n, n)`;
3. Explicit width-`2^n` **diagonal** (hence commutative) `SetMultilinABP` `permRyserDiagSMABP`
   computing `permPoly R n` over every `[CommRing R]`. -/
theorem detPoly_birdDetDAG_and_commROABP_bridge (F : Type) [Field F] (n : Nat) :
    ((birdDetDAG F n).toMvPoly = detPoly F n ∧
      (birdDetDAG F n).size ≤ 4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) ∧
    (HasCommROABPWidth F (detPoly F n) (Nat.choose (2 * n) n) ∧
      HasCommSMABPWidth F flatMatRow (detPoly F n) (Nat.choose (2 * n) n) ∧
      HasCommSMABPWidth F flatMatCol (detPoly F n) (Nat.choose (2 * n) n) ∧
      pdDimAll F (detPoly F n) = Nat.choose (2 * n) n) ∧
    HasDiagSMABPWidth F flatMatRow (permPoly F n) (2 ^ n) :=
  ⟨⟨birdDetDAG_computes_detPoly F n, (birdDetDAG_spec F n).2.1⟩,
   ⟨detPoly_hasCommROABPWidth F n, (detPoly_hasCommRowSMABPWidth F n).1,
     (detPoly_hasCommColSMABPWidth F n).1, detPoly_pdDimAll_eq F n⟩,
   permPoly_hasDiagSMABPWidth F n⟩

end DetPartialDerivAndBridges

/-! ## Section 4: `BT24` `-Det_2` Glitch Witness & Concrete `+Det_2`/`+Det_3` `decide` Witnesses -/

section BT24SignRepairAndDecideWitnesses

/-- Integer base matrix `A_{1,1}` from `BT24` §4.2 (entries `(0,1) = 1`, `(4,5) = -1`). -/
def bt24A11 : Matrix (Fin 6) (Fin 6) Int :=
  !![0, 1, 0, 0, 0,  0;
     0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0,  0]

/-- Integer base matrix `A_{1,2}` from `BT24` §4.2 (entries `(0,2) = 1`, `(3,5) = 1`). -/
def bt24A12 : Matrix (Fin 6) (Fin 6) Int :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- Integer base matrix `A_{2,1}` from `BT24` §4.2 (entries `(0,3) = 1`, `(2,5) = 1`). -/
def bt24A21 : Matrix (Fin 6) (Fin 6) Int :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- Integer base matrix `A_{2,2}` from `BT24` §4.2 (entries `(0,4) = 1`, `(1,5) = -1`). -/
def bt24A22 : Matrix (Fin 6) (Fin 6) Int :=
  !![0, 0, 0, 0, 1,  0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 0,  0]

/-- Exact `6 × 6` symbolic matrix `M_{1,1}` from `BT24` §4.2 (`I + x_{1,1} A_{1,1}`). -/
noncomputable def bt24M11 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int) :=
  1 + (MvPolynomial.X (flatMatIdx (0 : Fin 2) 0) : MvPolynomial (Fin 4) Int) •
    bt24A11.map MvPolynomial.C

/-- Exact `6 × 6` symbolic matrix `M_{1,2}` from `BT24` §4.2 (`I + x_{1,2} A_{1,2}`). -/
noncomputable def bt24M12 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int) :=
  1 + (MvPolynomial.X (flatMatIdx (0 : Fin 2) 1) : MvPolynomial (Fin 4) Int) •
    bt24A12.map MvPolynomial.C

/-- Exact `6 × 6` symbolic matrix `M_{2,1}` from `BT24` §4.2 (`I + x_{2,1} A_{2,1}`). -/
noncomputable def bt24M21 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int) :=
  1 + (MvPolynomial.X (flatMatIdx (1 : Fin 2) 0) : MvPolynomial (Fin 4) Int) •
    bt24A21.map MvPolynomial.C

/-- Exact `6 × 6` symbolic matrix `M_{2,2}` from `BT24` §4.2 (`I + x_{2,2} A_{2,2}`). -/
noncomputable def bt24M22 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int) :=
  1 + (MvPolynomial.X (flatMatIdx (1 : Fin 2) 1) : MvPolynomial (Fin 4) Int) •
    bt24A22.map MvPolynomial.C

/-- Kernel-decidable pairwise commutativity of the four `BT24` `6 × 6` coefficient matrices. -/
theorem bt24A_pairwise_comm :
    ∀ A ∈ ([bt24A11, bt24A12, bt24A21, bt24A22] : List (Matrix (Fin 6) (Fin 6) Int)),
      ∀ B ∈ ([bt24A11, bt24A12, bt24A21, bt24A22] : List (Matrix (Fin 6) (Fin 6) Int)),
        A * B = B * A := by
  decide

private theorem bt24M_comm_of (x y : MvPolynomial (Fin 4) Int) (A B : Matrix (Fin 6) (Fin 6) Int)
    (hAB : A * B = B * A) :
    ((1 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int)) +
        x • A.map (MvPolynomial.C (σ := Fin 4))) *
      ((1 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int)) +
        y • B.map (MvPolynomial.C (σ := Fin 4))) =
      ((1 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int)) +
        y • B.map (MvPolynomial.C (σ := Fin 4))) *
      ((1 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 4) Int)) +
        x • A.map (MvPolynomial.C (σ := Fin 4))) := by
  simp only [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.map_mul, hAB, mul_comm x y]
  abel

/-- **`[BT24-E3]` `-Det_2` Glitch Witness:**
The four `6 × 6` matrices `(M_{1,1}, M_{1,2}, M_{2,1}, M_{2,2})` from `BT24` §4.2 pairwise commute,
yet their `(0, 5)` product entry equals **`-detPoly Int 2`** (`x_{1,2} x_{2,1} - x_{1,1} x_{2,2}`),
whereas our signed Laplace construction `detCommROABP Int 2` computes **`+detPoly Int 2`**. -/
theorem bt24_arxiv_negative_det2_glitch :
    (bt24M11 * bt24M12 = bt24M12 * bt24M11 ∧
      bt24M11 * bt24M21 = bt24M21 * bt24M11 ∧
      bt24M11 * bt24M22 = bt24M22 * bt24M11 ∧
      bt24M12 * bt24M21 = bt24M21 * bt24M12 ∧
      bt24M12 * bt24M22 = bt24M22 * bt24M12 ∧
      bt24M21 * bt24M22 = bt24M22 * bt24M21) ∧
    (bt24M11 * bt24M12 * bt24M21 * bt24M22) 0 5 = -detPoly Int 2 ∧
    (detCommROABP Int 2).toMvPoly = detPoly Int 2 := by
  have hcomm : bt24M11 * bt24M12 = bt24M12 * bt24M11 ∧
      bt24M11 * bt24M21 = bt24M21 * bt24M11 ∧
      bt24M11 * bt24M22 = bt24M22 * bt24M11 ∧
      bt24M12 * bt24M21 = bt24M21 * bt24M12 ∧
      bt24M12 * bt24M22 = bt24M22 * bt24M12 ∧
      bt24M21 * bt24M22 = bt24M22 * bt24M21 := by
    have ha := bt24A_pairwise_comm
    refine ⟨bt24M_comm_of _ _ _ _ (ha _ (by simp) _ (by simp)),
      bt24M_comm_of _ _ _ _ (ha _ (by simp) _ (by simp)),
      bt24M_comm_of _ _ _ _ (ha _ (by simp) _ (by simp)),
      bt24M_comm_of _ _ _ _ (ha _ (by simp) _ (by simp)),
      bt24M_comm_of _ _ _ _ (ha _ (by simp) _ (by simp)),
      bt24M_comm_of _ _ _ _ (ha _ (by simp) _ (by simp))⟩
  let x11 : MvPolynomial (Fin 4) Int := MvPolynomial.X (flatMatIdx (0 : Fin 2) 0)
  let x12 : MvPolynomial (Fin 4) Int := MvPolynomial.X (flatMatIdx (0 : Fin 2) 1)
  let x21 : MvPolynomial (Fin 4) Int := MvPolynomial.X (flatMatIdx (1 : Fin 2) 0)
  let x22 : MvPolynomial (Fin 4) Int := MvPolynomial.X (flatMatIdx (1 : Fin 2) 1)
  let e0 : Fin 6 → MvPolynomial (Fin 4) Int := ![1, 0, 0, 0, 0, 0]
  have hr1 : vecMul e0 bt24M11 = ![1, x11, 0, 0, 0, 0] := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    fin_cases j <;> simp [e0, bt24M11, bt24A11, x11]
  have hr2 : vecMul ![1, x11, 0, 0, 0, 0] bt24M12 = ![1, x11, x12, 0, 0, 0] := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    fin_cases j <;> simp [bt24M12, bt24A12, x12]
  have hr3 : vecMul ![1, x11, x12, 0, 0, 0] bt24M21 = ![1, x11, x12, x21, 0, x12 * x21] := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    fin_cases j <;> simp [bt24M21, bt24A21, x21]
  have hr4 : (vecMul ![1, x11, x12, x21, 0, x12 * x21] bt24M22) 5 =
      -(x11 * x22 - x12 * x21) := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    simp [bt24M22, bt24A22, x22]
    ring
  have hprod05 : (bt24M11 * bt24M12 * bt24M21 * bt24M22) 0 5 =
      (vecMul e0 (bt24M11 * bt24M12 * bt24M21 * bt24M22)) 5 := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    simp [e0]
  rw [hprod05, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    hr1, hr2, hr3, hr4]
  have hdet2 : detPoly Int 2 = x11 * x22 - x12 * x21 := by
    unfold detPoly
    rw [Matrix.det_fin_two]
    rfl
  exact ⟨hcomm, by rw [hdet2], detCommROABP_toMvPoly Int 2⟩

/-- Row-major flattening of an `n × n` matrix to `Fin (n * n) → R`. -/
def flattenMat {R : Type} {n : Nat} (A : Matrix (Fin n) (Fin n) R) : Fin (n * n) → R :=
  fun idx => A (flatMatRow idx) (flatMatCol idx)

/-- Evaluating `detCommROABPRaw R n` on `flattenMat A` equals `A.det` over every `[CommRing R]`. -/
theorem detCommROABPRaw_eval_flattenMat (R : Type) [CommRing R] (n : Nat)
    (A : Matrix (Fin n) (Fin n) R) :
    (detCommROABPRaw R n).eval (flattenMat A) = A.det := by
  rw [← ROABP.eval_toMvPoly, detCommROABPRaw_toMvPoly]
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [flattenMat, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx]

/-- Kernel-checked `decide` widths and concrete `+Det_2` / `+Det_3` evaluation witnesses over `ℤ`:
1. Exact computable widths: `(detCommROABPRaw Int 2).width = 6`, `(detCommROABPRaw Int 3).width = 20`,
   `(detCommROABPRaw Int 4).width = 70`;
2. Concrete `2 × 2` evaluation of `detCommROABPRaw Int 2` on `!![2, 5; 3, 11]` equals `+7 = A₂.det`
   (contrasting with `BT24` `6 × 6` product returning `-7`);
3. Concrete `3 × 3` evaluation of `detCommROABPRaw Int 3` on `!![2, 1, 3; 0, -1, 4; 5, 2, -2]`
   equals `+23 = A₃.det`. -/
theorem detCommROABPRaw_concrete_decide_witnesses :
    (detCommROABPRaw Int 2).width = 6 ∧
    (detCommROABPRaw Int 3).width = 20 ∧
    (detCommROABPRaw Int 4).width = 70 ∧
    (detCommROABPRaw Int 2).eval (flattenMat !![(2 : Int), 5; 3, 11]) = 7 ∧
    (!![(2 : Int), 5; 3, 11] : Matrix (Fin 2) (Fin 2) Int).det = 7 ∧
    (detCommROABPRaw Int 3).eval
      (flattenMat !![(2 : Int), 1, 3; 0, -1, 4; 5, 2, -2]) = 23 ∧
    (!![(2 : Int), 1, 3; 0, -1, 4; 5, 2, -2] : Matrix (Fin 3) (Fin 3) Int).det = 23 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  rw [detCommROABPRaw_eval_flattenMat]
  decide

end BT24SignRepairAndDecideWitnesses

end PNP.DetMinorCommROABPExplicit
