/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Zwick91UnateBasisGateElimCore
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.NumberTheory.Bertrand

/-!
# `k`-Mixed and `(n, k)`-Strongly-Two-Dependent Boolean Functions & Explicit Savický–Žák Witness

First module of the formalization of the Lachish–Raz (`4.5n - o(n)`, *STOC* 2001,
`doi:10.1145/380752.380832`) and Iwama–Morizumi (`5n - o(n)`, *MFCS* 2002,
`doi:10.1007/3-540-45687-2_29`) explicit circuit lower bounds over the unate dyadic basis `U_2`.

## Main Definitions and Results

1. **Two-Dependence and `(n, k)`-Strong Two-Dependence (`IsTwoDependent`, `IsStronglyTwoDependent`):**
   - `restrictFn f i b z' := f (insertBit z' i b)` restricts a single coordinate `i` to `b`.
   - `IsTwoDependent n f`: for every distinct pair of coordinates `i < j < n`, all four
     two-variable restrictions `restrict2 f i j a b` (`(a, b) ∈ {false, true}²`) are pairwise
     distinct on `(n - 2)`-bit inputs.
   - `IsStronglyTwoDependent n k f`: `f` remains `Two-Dependent` after restricting any `m ≤ n - k`
     coordinates to arbitrary constants (characterized both recursively and via static partial
     assignments `PartialAssign n`, `isStronglyTwoDependent_partialAssign`).
   - Strict separation from Zwick's symmetric-function framework (`isTwoDependent_implies_inQ23`,
     `symFn_not_twoDependent`): every `Two-Dependent` function belongs to `Q_{2,3}^n`, whereas NO
     symmetric function on `n ≥ 2` variables is `Two-Dependent`.
2. **`k`-Mixed Boolean Functions (`IsKMixed`) and Hierarchy (`isKMixed_implies_isStronglyTwoDependent`):**
   - `IsKMixed n r f`: for every `r`-element subset `S ⊆ Fin n`, all `2^r` restrictions of `f`
     to `S` yield pairwise distinct subfunctions on `Fin n \ S`.
   - Every `r`-mixed Boolean function on `n` variables (`2 ≤ r ≤ n`) is
     `(n, n - r + 2)`-Strongly-Two-Dependent (`isKMixed_implies_isStronglyTwoDependent`).
3. **Subset-Sum Surjectivity in `ZMod p` (`subsetSums_eq_univ_of_card_ge`):**
   - Using `ZMod.cauchy_davenport` together with subadditivity and double-counting of the
     translation boundary `shiftGap A d := ((A.image (· + d)) \ A).card`, every subset
     `U ⊆ (ZMod p) \ {0}` of size `|U| ≥ 12 * q²` (for prime `p ≤ q³`, `q ≥ 4`) generates the
     entire group `ZMod p` as subset sums (`subsetSums_eq_univ_of_card_ge`).
4. **Explicit Polynomial-Time `k`-Mixed and `(n, o(n))`-Strongly-Two-Dependent Function (`savickyZakWS`):**
   - `savickyZakWS n p z`: Savický–Žák weighted-sum pointer function
     `s(z) = (∑_{i < n} (i + 1) · z_i) mod p`, outputting `z_{s(z) - 1}` when `1 ≤ s(z) ≤ n`
     and `false` otherwise.
   - `explicitSavickyZakFn n`: instantiates `savickyZakWS n (nextPrimeAbove n)` using Bertrand's
     postulate (`n < nextPrimeAbove n ≤ 2 * (n + 1)`).
   - Unconditional theorems `savickyZakWS_isKMixed` (`(n - (12 * q² + 2))`-mixed for prime `p > n`),
     `explicitSavickyZakFn_stronglyTwoDependent` (`(n, szDepParam n)`-Strongly-Two-Dependent),
     and `szDepParam_is_little_o` (`szDepParam n = O(n^{2/3}) = o(n)`).
5. **Executable Small-`n` Witnesses:**
   - Verified concrete witnesses on `n = 4` (`twoDep4Fn_isTwoDependent`,
     `savickyZakWS_concrete_witness`).
-/

namespace PNP.KMixedStronglyTwoDepCore

open Finset
open scoped Pointwise
open PNP.NearMaxCircuitAndLinearBounds
open PNP.Zwick91

/-! ## Section 1: Single-Variable and Partial-Assignment Restrictions -/

/-- Restrict coordinate `i` of a Boolean function `f : Word → Bool` to constant `b`. -/
def restrictFn (f : Word → Bool) (i : Nat) (b : Bool) (z' : Word) : Bool :=
  f (insertBit z' i b)

/-- Restricting coordinate `j` then `i` (with `i < j`) agrees with `restrict2 f i j`. -/
theorem restrictFn_restrictFn_eq_restrict2 (f : Word → Bool) {i j : Nat}
    (a b : Bool) (z'' : Word) :
    restrictFn (restrictFn f j b) i a z'' = restrict2 f i j a b z'' := rfl

/-- Inserting at `i` then `j` (`i < j`) equals inserting at `j - 1` then `i`. -/
theorem insertBit_insertBit_comm {z : Word} {i j : Nat} (a b : Bool)
    (hij : i < j) (hj : j ≤ z.length + 1) :
    insertBit (insertBit z i a) j b = insertBit (insertBit z (j - 1) b) i a := by
  have hi_le : i ≤ z.length := by omega
  have hj1_le : j - 1 ≤ z.length := by omega
  have hlen1 : (insertBit z i a).length = z.length + 1 := insertBit_length_le a hi_le
  have hlen2 : (insertBit z (j - 1) b).length = z.length + 1 := insertBit_length_le b hj1_le
  have hlenL : (insertBit (insertBit z i a) j b).length = z.length + 2 := by
    rw [insertBit_length_le b (by omega), hlen1]
  have hlenR : (insertBit (insertBit z (j - 1) b) i a).length = z.length + 2 := by
    rw [insertBit_length_le a (by omega), hlen2]
  apply List.ext_getElem (by omega)
  intro k hkL hkR
  rw [← lookup_eq_getElem hkL, ← lookup_eq_getElem hkR]
  by_cases hkj : k = j
  · rw [hkj]
    rw [lookup_insertBit_self b (by omega)]
    rw [lookup_insertBit_other a (by omega) (by omega) (by omega)]
    have hnot : ¬ j < i := by omega
    simp only [hnot, ↓reduceIte]
    exact (lookup_insertBit_self b hj1_le).symm
  · rw [lookup_insertBit_other b (by omega) (by omega) hkj]
    by_cases hki : k = i
    · rw [hki]
      have hlt : i < j := hij
      simp only [hlt, ↓reduceIte]
      rw [lookup_insertBit_self a hi_le, lookup_insertBit_self a (by omega)]
    · rw [lookup_insertBit_other a (by omega) (by omega) hki]
      by_cases hk_lt_i : k < i
      · have hk_lt_j : k < j := by omega
        have hk_ne_j1 : k ≠ j - 1 := by omega
        simp only [hk_lt_j, hk_lt_i, ↓reduceIte]
        rw [lookup_insertBit_other a hi_le (by omega) hki,
          lookup_insertBit_other b hj1_le (by omega) hk_ne_j1]
        have hk_lt_j1 : k < j - 1 := by omega
        simp only [hk_lt_i, hk_lt_j1, ↓reduceIte]
      · simp only [hk_lt_i, ↓reduceIte]
        by_cases hk_lt_j : k < j
        · simp only [hk_lt_j, ↓reduceIte]
          rw [lookup_insertBit_other a hi_le (by omega) hki]
          have hne_j1 : k - 1 ≠ j - 1 := by omega
          rw [lookup_insertBit_other b hj1_le (by omega) hne_j1]
          have hlt_j1 : k - 1 < j - 1 := by omega
          simp only [hk_lt_i, hlt_j1, ↓reduceIte]
        · simp only [hk_lt_j, ↓reduceIte]
          have hne_i' : k - 1 ≠ i := by omega
          have hnot_i' : ¬ k - 1 < i := by omega
          have hne_j1 : k - 1 ≠ j - 1 := by omega
          have hnot_j1 : ¬ k - 1 < j - 1 := by omega
          rw [lookup_insertBit_other a hi_le (by omega) hne_i',
            lookup_insertBit_other b hj1_le (by omega) hne_j1]
          simp only [hnot_i', hnot_j1, ↓reduceIte]

/-- A static partial assignment on `n` Boolean variables (`some b` fixes a variable, `none` leaves
it free). -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- The set of coordinates fixed by a partial assignment `θ`. -/
def PartialAssign.fixedSet {n : Nat} (θ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (θ i).isSome

/-- Number of coordinates fixed by `θ`. -/
def PartialAssign.fixedCount {n : Nat} (θ : PartialAssign n) : Nat :=
  θ.fixedSet.card

/-- The sorted list of free coordinate indices (`θ i = none`). -/
def PartialAssign.freeList {n : Nat} (θ : PartialAssign n) : List (Fin n) :=
  (List.finRange n).filter fun i => (θ i).isNone

/-- Number of free coordinates in `θ`. -/
theorem PartialAssign.freeList_length {n : Nat} (θ : PartialAssign n) :
    θ.freeList.length = n - θ.fixedCount := by
  have hpart : ∀ l : List (Fin n),
      (l.filter fun i => (θ i).isNone).length + (l.filter fun i => (θ i).isSome).length =
        l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
        cases h : θ a <;> simp [h] <;> omega
  have htot := hpart (List.finRange n)
  rw [List.length_finRange] at htot
  have hsome : (List.finRange n |>.filter fun i => (θ i).isSome).length = θ.fixedCount := by
    dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext x
    simp
  dsimp only [PartialAssign.freeList]
  omega

/-- Complete a partial assignment `θ : PartialAssign n` with a free-variable vector `u : Fin n → Bool`
into a full `n`-bit word: fixed coordinates take their `θ` value, free coordinates take `u`. -/
def PartialAssign.complete {n : Nat} (θ : PartialAssign n) (u : Fin n → Bool) : Word :=
  List.ofFn fun i : Fin n => (θ i).getD (u i)

/-- Length of `θ.complete u` is `n`. -/
theorem PartialAssign.complete_length {n : Nat} (θ : PartialAssign n) (u : Fin n → Bool) :
    (θ.complete u).length = n := by
  simp [PartialAssign.complete]

/-- Reading index `i` of `θ.complete u` returns `(θ i).getD (u i)`. -/
theorem PartialAssign.lookup_complete {n : Nat} (θ : PartialAssign n) (u : Fin n → Bool)
    (i : Fin n) :
    OracleCircuit.lookup (θ.complete u) i.val = (θ i).getD (u i) := by
  rw [lookup_eq_getElem (by rw [PartialAssign.complete_length]; exact i.isLt)]
  simp [PartialAssign.complete]

/-- Update a partial assignment `θ` at coordinate `i` to `some b`. -/
def PartialAssign.set {n : Nat} (θ : PartialAssign n) (i : Fin n) (b : Bool) : PartialAssign n :=
  fun j => if j = i then some b else θ j

/-- Delete coordinate `i` from a `PartialAssign (n + 1)` to obtain a `PartialAssign n`. -/
def PartialAssign.delete {n : Nat} (θ : PartialAssign (n + 1)) (i : Fin (n + 1)) :
    PartialAssign n :=
  fun j => θ (i.succAbove j)

/-- A `Word` of length `n` converted to `Fin n → Bool`. -/
def wordToVec {n : Nat} (z : Word) (hz : z.length = n) : Fin n → Bool :=
  fun i => z[i.val]'(by omega)

/-- `List.ofFn (wordToVec z hz) = z`. -/
theorem ofFn_wordToVec {n : Nat} (z : Word) (hz : z.length = n) :
    List.ofFn (wordToVec z hz) = z := by
  apply List.ext_getElem
  · simp [hz]
  · intro i hi1 hi2
    simp [wordToVec]

/-- Lookup on `List.ofFn v` at `i : Fin n` equals `v i`. -/
theorem lookup_ofFn {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    OracleCircuit.lookup (List.ofFn v) i.val = v i := by
  rw [lookup_eq_getElem (by simp)]
  simp

/-- Inverse of `i.succAbove` on any `x ≠ i : Fin (n + 1)`. -/
def predAboveNe {n : Nat} (i x : Fin (n + 1)) (h : x ≠ i) : Fin n :=
  if hlt : x.val < i.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ i.val := Fin.val_ne_of_ne h
    omega⟩

/-- Left inverse identity: `predAboveNe i (i.succAbove y) _ = y`. -/
theorem predAboveNe_succAbove {n : Nat} (i : Fin (n + 1)) (y : Fin n) :
    predAboveNe i (i.succAbove y) (Fin.succAbove_ne i y) = y := by
  ext
  dsimp only [predAboveNe, Fin.succAbove]
  by_cases h1 : y.castSucc < i
  · have hlt : y.val < i.val := by simpa [Fin.lt_def, Fin.val_castSucc] using h1
    simp [h1, hlt]
  · have hge : i.val ≤ y.val := by simpa [Fin.lt_def, Fin.val_castSucc] using h1
    have hnot : ¬ (y.val + 1 < i.val) := by omega
    simp [h1, Fin.val_succ, hnot]

/-- Proof-irrelevant transport of `predAboveNe_succAbove` along `i.succAbove y = kf`. -/
theorem predAboveNe_eq_of_succAbove {n : Nat} {i kf : Fin (n + 1)} {y : Fin n}
    (hkfne : kf ≠ i) (h : i.succAbove y = kf) :
    predAboveNe i kf hkfne = y := by
  subst h
  exact predAboveNe_succAbove i y

/-- Deleting coordinate `i` when `θ i = some b` drops `fixedCount` by `1`. -/
theorem PartialAssign.delete_fixedCount {n : Nat} (θ : PartialAssign (n + 1))
    (i : Fin (n + 1)) (b : Bool) (hi : θ i = some b) :
    (θ.delete i).fixedCount + 1 = θ.fixedCount := by
  have heq : θ.fixedSet = insert i ((θ.delete i).fixedSet.image i.succAbove) := by
    ext x
    simp only [PartialAssign.fixedSet, PartialAssign.delete, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxi : x = i
      · exact Or.inl hxi
      · right
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · simp [hi]
      · exact (Finset.mem_filter.mp hj).2
  have hnot : i ∉ (θ.delete i).fixedSet.image i.succAbove := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j _
    exact Fin.succAbove_ne i j
  dsimp only [PartialAssign.fixedCount]
  rw [heq, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]

/-- Completing `θ.delete i` with `u` and inserting `b` at `i` equals completing `θ` (when `θ i = some b`). -/
theorem PartialAssign.insertBit_delete_complete {n : Nat} (θ : PartialAssign (n + 1))
    (i : Fin (n + 1)) (b : Bool) (hi : θ i = some b) (u : Fin n → Bool) :
    insertBit ((θ.delete i).complete u) i.val b =
      θ.complete (fun j => if h : j = i then b else u (predAboveNe i j h)) := by
  have hlen1 : ((θ.delete i).complete u).length = n := PartialAssign.complete_length _ _
  have hi_le : i.val ≤ ((θ.delete i).complete u).length := by omega
  apply List.ext_getElem
  · rw [insertBit_length_le b hi_le, hlen1, PartialAssign.complete_length]
  · intro k hk1 hk2
    rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2]
    have hkn : k < n + 1 := by rw [PartialAssign.complete_length] at hk2; exact hk2
    let kf : Fin (n + 1) := ⟨k, hkn⟩
    rw [PartialAssign.lookup_complete θ _ kf]
    by_cases hki : k = i.val
    · have hkfeq : kf = i := Fin.ext hki
      rw [hkfeq, hki, lookup_insertBit_self b hi_le]
      simp [hi]
    · rw [lookup_insertBit_other b hi_le (by omega) hki]
      have hkfne : kf ≠ i := fun h => hki (congrArg Fin.val h)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hkfne
      have hjval : j.val = if k < i.val then k else k - 1 := by
        have hval := congrArg Fin.val hj
        dsimp only [Fin.succAbove, kf] at hval
        split_ifs at hval with hlt
        · have hlt' : k < i.val := by
            have : j.val < i.val := by simpa [Fin.lt_def, Fin.val_castSucc] using hlt
            simp only [Fin.val_castSucc] at hval
            omega
          simp only [hlt', ↓reduceIte]; simpa [Fin.val_castSucc] using hval
        · have hnot' : ¬ k < i.val := by
            have : i.val ≤ j.val := by simpa [Fin.lt_def, Fin.val_castSucc] using hlt
            simp only [Fin.val_succ] at hval
            omega
          simp only [hnot', ↓reduceIte]; simp only [Fin.val_succ] at hval; omega
      rw [← hjval, PartialAssign.lookup_complete (θ.delete i) u j]
      dsimp only [PartialAssign.delete]
      rw [hj]
      cases hθ : θ kf with
      | some c => rfl
      | none =>
          simp only [Option.getD_none, hkfne, ↓reduceDIte]
          congr 1
          exact (predAboveNe_eq_of_succAbove hkfne hj).symm

/-! ## Section 2: `IsTwoDependent`, `IsStronglyTwoDependent`, and `IsKMixed` -/

/-- **Two-Dependence (Lachish–Raz 2001):**
A Boolean function `f : Word → Bool` on `n` variables is *Two-Dependent* if for every pair of
distinct input coordinates `i < j < n`, the four two-variable restrictions
`restrict2 f i j a b` (`(a, b) ∈ {false, true}²`) are pairwise distinct on `(n - 2)`-bit inputs. -/
def IsTwoDependent (n : Nat) (f : Word → Bool) : Prop :=
  ∀ i j : Nat, i < j → j < n →
    ∀ p₁ p₂ : Bool × Bool, p₁ ≠ p₂ →
      ∃ z : Word, z.length = n - 2 ∧
        restrict2 f i j p₁.1 p₁.2 z ≠ restrict2 f i j p₂.1 p₂.2 z

/-- Every `Two-Dependent` function belongs to Schnorr–Blum–Zwick's class `Q_{2,3}^n`. -/
theorem isTwoDependent_implies_inQ23 {n : Nat} {f : Word → Bool}
    (h : IsTwoDependent n f) : InQ23 n f := by
  intro i j hij hjn
  refine ⟨(false, false), (false, true), (true, false), ?_, ?_, ?_⟩
  · exact h i j hij hjn (false, false) (false, true) (by decide)
  · exact h i j hij hjn (false, false) (true, false) (by decide)
  · exact h i j hij hjn (false, true) (true, false) (by decide)

/-- **Strict Separation From Zwick (1991):**
NO symmetric Boolean function `symFn s` on `n ≥ 2` variables is `Two-Dependent`, because
`restrict2 (symFn s) 0 1 false true` and `restrict2 (symFn s) 0 1 true false` are identically equal. -/
theorem symFn_not_twoDependent {n : Nat} (hn : 2 ≤ n) (s : Nat → Bool) :
    ¬ IsTwoDependent n (symFn s) := by
  intro h
  obtain ⟨z, hz, hne⟩ := h 0 1 (by omega) (by omega) (false, true) (true, false) (by decide)
  apply hne
  dsimp only [restrict2, symFn]
  congr 1
  have h0 : 0 ≤ z.length := Nat.zero_le _
  have h1a : 1 ≤ (insertBit z 0 false).length := by rw [insertBit_length_le false h0]; omega
  have h1b : 1 ≤ (insertBit z 0 true).length := by rw [insertBit_length_le true h0]; omega
  rw [bitSum_insertBit _ 1 true h1a, bitSum_insertBit _ 0 false h0,
    bitSum_insertBit _ 1 false h1b, bitSum_insertBit _ 0 true h0]
  omega

/-- Every `Two-Dependent` function on `n ≥ 2` variables depends essentially on every coordinate
`v < n`. -/
theorem isTwoDependent_depends_on_var {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h : IsTwoDependent n f) {v : Nat} (hv : v < n) :
    ∃ z' : Word, z'.length = n - 1 ∧
      f (insertBit z' v false) ≠ f (insertBit z' v true) := by
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨z, hz, hne⟩ := h 0 1 (by omega) (by omega) (false, false) (true, false) (by decide)
    refine ⟨insertBit z 0 false, by rw [insertBit_length_le false (Nat.zero_le _)]; omega, ?_⟩
    dsimp only [restrict2] at hne
    have hc0 := insertBit_insertBit_comm (z := z) (i := 0) (j := 1) false false (by omega) (by omega)
    have hc1 := insertBit_insertBit_comm (z := z) (i := 0) (j := 1) true false (by omega) (by omega)
    simpa only [hc0, hc1] using hne
  · obtain ⟨z, hz, hne⟩ := h 0 v (by omega) hv (false, false) (false, true) (by decide)
    refine ⟨insertBit z 0 false, by rw [insertBit_length_le false (Nat.zero_le _)]; omega, ?_⟩
    exact hne

/-- Every `Two-Dependent` function on `n ≥ 2` variables is non-constant. -/
theorem isTwoDependent_nonconst {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h : IsTwoDependent n f) (c : Bool) :
    ∃ z : Word, z.length = n ∧ f z ≠ c := by
  obtain ⟨z', hz', hne⟩ := isTwoDependent_depends_on_var hn h (v := 0) (by omega)
  by_cases hc : f (insertBit z' 0 false) = c
  · refine ⟨insertBit z' 0 true, by rw [insertBit_length_le true (Nat.zero_le _)]; omega, ?_⟩
    intro h1; exact hne (hc.trans h1.symm)
  · exact ⟨insertBit z' 0 false, by rw [insertBit_length_le false (Nat.zero_le _)]; omega, hc⟩

/-- **`(n, k)`-Strong Two-Dependence (Lachish–Raz 2001 / Iwama–Morizumi 2002):**
`f` on `n` variables is `(n, k)`-Strongly-Two-Dependent if `f` is `Two-Dependent` whenever `k ≤ n`,
and restricting ANY single variable `i < n` to any constant `b` preserves `(n - 1, k)`-Strong
Two-Dependence whenever `k < n`. -/
def IsStronglyTwoDependent : (n k : Nat) → (Word → Bool) → Prop
  | n, k, f =>
      if k ≤ n then
        IsTwoDependent n f ∧
        (k < n → ∀ i : Nat, i < n → ∀ b : Bool,
          IsStronglyTwoDependent (n - 1) k (restrictFn f i b))
      else
        True
termination_by n _ _ => n

/-- Extract `IsTwoDependent n f` from `IsStronglyTwoDependent n k f` when `k ≤ n`. -/
theorem isStronglyTwoDependent_twoDep {n k : Nat} {f : Word → Bool}
    (hkn : k ≤ n) (h : IsStronglyTwoDependent n k f) : IsTwoDependent n f := by
  unfold IsStronglyTwoDependent at h
  simp only [hkn, ↓reduceIte] at h
  exact h.1

/-- Single-variable restriction preserves `(n, k)`-Strong Two-Dependence (`n → n - 1`). -/
theorem isStronglyTwoDependent_restrict {n k : Nat} {f : Word → Bool}
    (hkn : k < n) (h : IsStronglyTwoDependent n k f) {i : Nat} (hi : i < n) (b : Bool) :
    IsStronglyTwoDependent (n - 1) k (restrictFn f i b) := by
  unfold IsStronglyTwoDependent at h
  have hle : k ≤ n := Nat.le_of_lt hkn
  simp only [hle, ↓reduceIte] at h
  exact h.2 hkn i hi b

/-- Monotonicity in `k`: `(n, k₁)`-Strong Two-Dependence implies `(n, k₂)`-Strong Two-Dependence
whenever `k₁ ≤ k₂`. -/
theorem isStronglyTwoDependent_mono_k {n k₁ k₂ : Nat} {f : Word → Bool}
    (hle : k₁ ≤ k₂) (h : IsStronglyTwoDependent n k₁ f) :
    IsStronglyTwoDependent n k₂ f := by
  induction n generalizing f with
  | zero =>
      unfold IsStronglyTwoDependent at h ⊢
      by_cases h2 : k₂ ≤ 0
      · have h1 : k₁ ≤ 0 := by omega
        simp only [h2, ↓reduceIte]
        simp only [h1, ↓reduceIte] at h
        exact ⟨h.1, fun hlt => by omega⟩
      · simp [h2]
  | succ m ih =>
      unfold IsStronglyTwoDependent at h ⊢
      by_cases h2 : k₂ ≤ m + 1
      · have h1 : k₁ ≤ m + 1 := by omega
        simp only [h2, ↓reduceIte]
        simp only [h1, ↓reduceIte] at h
        refine ⟨h.1, fun hlt i hi b => ?_⟩
        exact ih (h.2 (by omega) i hi b)
      · simp [h2]

/-- Equivalence on `n`-bit inputs preserves `IsTwoDependent`. -/
theorem isTwoDependent_congr {n : Nat} {f g : Word → Bool}
    (heq : ∀ z : Word, z.length = n → f z = g z)
    (hf : IsTwoDependent n f) : IsTwoDependent n g := by
  intro i j hij hjn p₁ p₂ hne
  obtain ⟨z, hz, hdiff⟩ := hf i j hij hjn p₁ p₂ hne
  refine ⟨z, hz, ?_⟩
  dsimp only [restrict2] at hdiff ⊢
  have hi_le : i ≤ z.length := by omega
  have hlen1 : (insertBit z i p₁.1).length = n - 1 := by rw [insertBit_length_le _ hi_le]; omega
  have hlen2 : (insertBit z i p₂.1).length = n - 1 := by rw [insertBit_length_le _ hi_le]; omega
  rw [← heq _ (by rw [insertBit_length_le _ (by omega), hlen1]; omega),
    ← heq _ (by rw [insertBit_length_le _ (by omega), hlen2]; omega)]
  exact hdiff

/-- Equivalence on `n`-bit inputs preserves `IsStronglyTwoDependent`. -/
theorem isStronglyTwoDependent_congr {n k : Nat} {f g : Word → Bool}
    (heq : ∀ z : Word, z.length = n → f z = g z)
    (hf : IsStronglyTwoDependent n k f) : IsStronglyTwoDependent n k g := by
  induction n generalizing f g with
  | zero =>
      unfold IsStronglyTwoDependent at hf ⊢
      by_cases h0 : k ≤ 0
      · simp only [h0, ↓reduceIte] at hf ⊢
        exact ⟨isTwoDependent_congr heq hf.1, fun hlt => by omega⟩
      · simp [h0]
  | succ m ih =>
      unfold IsStronglyTwoDependent at hf ⊢
      by_cases hle : k ≤ m + 1
      · simp only [hle, ↓reduceIte] at hf ⊢
        refine ⟨isTwoDependent_congr heq hf.1, fun hlt i hi b => ?_⟩
        exact ih (fun z' hz' => heq (insertBit z' i b) (by
          rw [insertBit_length_le b (by omega)]; omega)) (hf.2 hlt i hi b)
      · simp [hle]

/-- **Static Partial-Assignment Characterization of Strong Two-Dependence:**
If `f` is `(n, k)`-Strongly-Two-Dependent (`k ≤ n`), then for EVERY partial assignment
`θ : PartialAssign n` fixing at most `n - k` coordinates, and EVERY pair of distinct free
coordinates `i ≠ j` (`θ i = none`, `θ j = none`), all four extensions of `θ` to `(i, j)` yield
distinct subfunctions of `f`. -/
theorem isStronglyTwoDependent_partialAssign {n k : Nat} {f : Word → Bool}
    (h : IsStronglyTwoDependent n k f) (θ : PartialAssign n)
    (hcnt : θ.fixedCount + k ≤ n) {i j : Fin n} (hij : i ≠ j)
    (hi : θ i = none) (hj : θ j = none)
    (p₁ p₂ : Bool × Bool) (hpne : p₁ ≠ p₂) :
    ∃ u : Fin n → Bool,
      f (((θ.set i p₁.1).set j p₁.2).complete u) ≠
      f (((θ.set i p₂.1).set j p₂.2).complete u) := by
  induction n generalizing f with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      by_cases hzero : θ.fixedCount = 0
      · -- All coordinates of `θ` are free; apply `IsTwoDependent (m + 1) f` directly!
        have hall_none : ∀ x : Fin (m + 1), θ x = none := by
          intro x
          by_contra hne
          have hsome : (θ x).isSome = true := by cases hx : θ x <;> simp_all
          have hmem : x ∈ θ.fixedSet := by simp [PartialAssign.fixedSet, hsome]
          have hpos : 0 < θ.fixedCount := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        have h2d := isStronglyTwoDependent_twoDep (by omega) h
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · obtain ⟨z, hz, hdiff⟩ := h2d i.val j.val hlt j.isLt p₁ p₂ hpne
          -- Embed `z` as `u : Fin (m + 1) → Bool` via `wordToVec` on the completed word
          let w1 := insertBit (insertBit z i.val p₁.1) j.val p₁.2
          let w2 := insertBit (insertBit z i.val p₂.1) j.val p₂.2
          have hi_le : i.val ≤ z.length := by omega
          have hlen1 : w1.length = m + 1 := by
            dsimp only [w1]
            rw [insertBit_length_le _ (by rw [insertBit_length_le _ hi_le]; omega),
              insertBit_length_le _ hi_le]; omega
          have hlen2 : w2.length = m + 1 := by
            dsimp only [w2]
            rw [insertBit_length_le _ (by rw [insertBit_length_le _ hi_le]; omega),
              insertBit_length_le _ hi_le]; omega
          refine ⟨wordToVec w1 hlen1, ?_⟩
          have heq1 : ((θ.set i p₁.1).set j p₁.2).complete (wordToVec w1 hlen1) = w1 := by
            apply List.ext_getElem (by rw [PartialAssign.complete_length, hlen1])
            intro r hr1 hr2
            rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
            have hrm : r < m + 1 := by rw [PartialAssign.complete_length] at hr1; exact hr1
            rw [PartialAssign.lookup_complete _ _ ⟨r, hrm⟩]
            by_cases hrj : (⟨r, hrm⟩ : Fin (m + 1)) = j
            · rw [hrj]
              simp only [PartialAssign.set, ↓reduceIte, Option.getD_some]
              have hrjval : r = j.val := congrArg Fin.val hrj
              rw [hrjval]; dsimp only [w1]
              exact (lookup_insertBit_self p₁.2 (by rw [insertBit_length_le _ hi_le]; omega)).symm
            · by_cases hri : (⟨r, hrm⟩ : Fin (m + 1)) = i
              · rw [hri]
                simp only [PartialAssign.set, hij, ↓reduceIte, Option.getD_some]
                have hrival : r = i.val := congrArg Fin.val hri
                rw [hrival]; dsimp only [w1]
                rw [lookup_insertBit_other p₁.2 (by rw [insertBit_length_le _ hi_le]; omega)
                  (by rw [insertBit_length_le _ hi_le]; omega) (Fin.val_ne_of_ne hij)]
                simp only [hlt, ↓reduceIte]
                exact (lookup_insertBit_self p₁.1 hi_le).symm
              · simp only [PartialAssign.set, hrj, hri, ↓reduceIte, hall_none, Option.getD_none]
                dsimp only [wordToVec]
                exact (lookup_eq_getElem (by omega)).symm
          have heq2 : ((θ.set i p₂.1).set j p₂.2).complete (wordToVec w1 hlen1) = w2 := by
            apply List.ext_getElem (by rw [PartialAssign.complete_length, hlen2])
            intro r hr1 hr2
            rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
            have hrm : r < m + 1 := by rw [PartialAssign.complete_length] at hr1; exact hr1
            rw [PartialAssign.lookup_complete _ _ ⟨r, hrm⟩]
            by_cases hrj : (⟨r, hrm⟩ : Fin (m + 1)) = j
            · rw [hrj]
              simp only [PartialAssign.set, ↓reduceIte, Option.getD_some]
              have hrjval : r = j.val := congrArg Fin.val hrj
              rw [hrjval]; dsimp only [w2]
              exact (lookup_insertBit_self p₂.2 (by rw [insertBit_length_le _ hi_le]; omega)).symm
            · by_cases hri : (⟨r, hrm⟩ : Fin (m + 1)) = i
              · rw [hri]
                simp only [PartialAssign.set, hij, ↓reduceIte, Option.getD_some]
                have hrival : r = i.val := congrArg Fin.val hri
                rw [hrival]; dsimp only [w2]
                rw [lookup_insertBit_other p₂.2 (by rw [insertBit_length_le _ hi_le]; omega)
                  (by rw [insertBit_length_le _ hi_le]; omega) (Fin.val_ne_of_ne hij)]
                simp only [hlt, ↓reduceIte]
                exact (lookup_insertBit_self p₂.1 hi_le).symm
              · simp only [PartialAssign.set, hrj, hri, ↓reduceIte, hall_none, Option.getD_none]
                dsimp only [wordToVec]
                rw [← lookup_eq_getElem (by omega)]
                dsimp only [w1, w2]
                have hrj_val : r ≠ j.val := fun h => hrj (Fin.ext h)
                have hri_val : r ≠ i.val := fun h => hri (Fin.ext h)
                rw [lookup_insertBit_other p₁.2 (by rw [insertBit_length_le _ hi_le]; omega)
                  (by rw [insertBit_length_le _ hi_le]; omega) hrj_val,
                  lookup_insertBit_other p₂.2 (by rw [insertBit_length_le _ hi_le]; omega)
                  (by rw [insertBit_length_le _ hi_le]; omega) hrj_val]
                have hne_i' : (if r < j.val then r else r - 1) ≠ i.val := by
                  split_ifs <;> omega
                rw [lookup_insertBit_other p₁.1 hi_le (by split_ifs <;> omega) hne_i',
                  lookup_insertBit_other p₂.1 hi_le (by split_ifs <;> omega) hne_i']
          rw [heq1, heq2]
          exact hdiff
        · -- Symmetric case `j.val < i.val`
          obtain ⟨z, hz, hdiff⟩ := h2d j.val i.val hgt i.isLt (p₁.2, p₁.1) (p₂.2, p₂.1)
            (fun h => hpne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
          let w1 := insertBit (insertBit z j.val p₁.2) i.val p₁.1
          let w2 := insertBit (insertBit z j.val p₂.2) i.val p₂.1
          have hj_le : j.val ≤ z.length := by omega
          have hlen1 : w1.length = m + 1 := by
            dsimp only [w1]
            rw [insertBit_length_le _ (by rw [insertBit_length_le _ hj_le]; omega),
              insertBit_length_le _ hj_le]; omega
          have hlen2 : w2.length = m + 1 := by
            dsimp only [w2]
            rw [insertBit_length_le _ (by rw [insertBit_length_le _ hj_le]; omega),
              insertBit_length_le _ hj_le]; omega
          refine ⟨wordToVec w1 hlen1, ?_⟩
          have heq1 : ((θ.set i p₁.1).set j p₁.2).complete (wordToVec w1 hlen1) = w1 := by
            apply List.ext_getElem (by rw [PartialAssign.complete_length, hlen1])
            intro r hr1 hr2
            rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
            have hrm : r < m + 1 := by rw [PartialAssign.complete_length] at hr1; exact hr1
            rw [PartialAssign.lookup_complete _ _ ⟨r, hrm⟩]
            by_cases hrj : (⟨r, hrm⟩ : Fin (m + 1)) = j
            · rw [hrj]
              simp only [PartialAssign.set, ↓reduceIte, Option.getD_some]
              have hrjval : r = j.val := congrArg Fin.val hrj
              rw [hrjval]; dsimp only [w1]
              rw [lookup_insertBit_other p₁.1 (by rw [insertBit_length_le _ hj_le]; omega)
                (by rw [insertBit_length_le _ hj_le]; omega) (Fin.val_ne_of_ne hij.symm)]
              simp only [hgt, ↓reduceIte]
              exact (lookup_insertBit_self p₁.2 hj_le).symm
            · by_cases hri : (⟨r, hrm⟩ : Fin (m + 1)) = i
              · rw [hri]
                simp only [PartialAssign.set, hij, ↓reduceIte, Option.getD_some]
                have hrival : r = i.val := congrArg Fin.val hri
                rw [hrival]; dsimp only [w1]
                exact (lookup_insertBit_self p₁.1 (by rw [insertBit_length_le _ hj_le]; have := i.isLt; omega)).symm
              · simp only [PartialAssign.set, hrj, hri, ↓reduceIte, hall_none, Option.getD_none]
                dsimp only [wordToVec]
                exact (lookup_eq_getElem (by omega)).symm
          have heq2 : ((θ.set i p₂.1).set j p₂.2).complete (wordToVec w1 hlen1) = w2 := by
            apply List.ext_getElem (by rw [PartialAssign.complete_length, hlen2])
            intro r hr1 hr2
            rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
            have hrm : r < m + 1 := by rw [PartialAssign.complete_length] at hr1; exact hr1
            rw [PartialAssign.lookup_complete _ _ ⟨r, hrm⟩]
            by_cases hrj : (⟨r, hrm⟩ : Fin (m + 1)) = j
            · rw [hrj]
              simp only [PartialAssign.set, ↓reduceIte, Option.getD_some]
              have hrjval : r = j.val := congrArg Fin.val hrj
              rw [hrjval]; dsimp only [w2]
              rw [lookup_insertBit_other p₂.1 (by rw [insertBit_length_le _ hj_le]; omega)
                (by rw [insertBit_length_le _ hj_le]; omega) (Fin.val_ne_of_ne hij.symm)]
              simp only [hgt, ↓reduceIte]
              exact (lookup_insertBit_self p₂.2 hj_le).symm
            · by_cases hri : (⟨r, hrm⟩ : Fin (m + 1)) = i
              · rw [hri]
                simp only [PartialAssign.set, hij, ↓reduceIte, Option.getD_some]
                have hrival : r = i.val := congrArg Fin.val hri
                rw [hrival]; dsimp only [w2]
                exact (lookup_insertBit_self p₂.1 (by rw [insertBit_length_le _ hj_le]; have := i.isLt; omega)).symm
              · simp only [PartialAssign.set, hrj, hri, ↓reduceIte, hall_none, Option.getD_none]
                dsimp only [wordToVec]
                rw [← lookup_eq_getElem (by omega)]
                dsimp only [w1, w2]
                have hrj_val : r ≠ j.val := fun h => hrj (Fin.ext h)
                have hri_val : r ≠ i.val := fun h => hri (Fin.ext h)
                rw [lookup_insertBit_other p₁.1 (by rw [insertBit_length_le _ hj_le]; omega)
                  (by rw [insertBit_length_le _ hj_le]; omega) hri_val,
                  lookup_insertBit_other p₂.1 (by rw [insertBit_length_le _ hj_le]; omega)
                  (by rw [insertBit_length_le _ hj_le]; omega) hri_val]
                have hne_j' : (if r < i.val then r else r - 1) ≠ j.val := by
                  split_ifs <;> omega
                rw [lookup_insertBit_other p₁.2 hj_le (by split_ifs <;> omega) hne_j',
                  lookup_insertBit_other p₂.2 hj_le (by split_ifs <;> omega) hne_j']
          rw [heq1, heq2]
          exact hdiff
      · -- At least one fixed coordinate `r` exists (`θ r = some c`); peel `r` and induct!
        have hpos : 0 < θ.fixedCount := by omega
        obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp hpos
        have hr_some : (θ r).isSome = true := (Finset.mem_filter.mp hr_mem).2
        cases hθr : θ r with
        | none => rw [hθr] at hr_some; simp at hr_some
        | some c =>
            have hri : i ≠ r := fun heq => by rw [heq, hθr] at hi; simp at hi
            have hrj : j ≠ r := fun heq => by rw [heq, hθr] at hj; simp at hj
            obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hri
            obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hrj
            have hij' : i' ≠ j' := fun heq => hij (by rw [← hi', ← hj', heq])
            have hcnt' : (θ.delete r).fixedCount + k ≤ m := by
              have hdel := θ.delete_fixedCount r c hθr; omega
            have hrec := isStronglyTwoDependent_restrict (by omega) h r.isLt c
            have hi'_none : (θ.delete r) i' = none := by
              dsimp only [PartialAssign.delete]; rw [hi']; exact hi
            have hj'_none : (θ.delete r) j' = none := by
              dsimp only [PartialAssign.delete]; rw [hj']; exact hj
            obtain ⟨u', hdiff'⟩ := ih hrec (θ.delete r) hcnt' hij' hi'_none hj'_none
            -- Lift `u' : Fin m → Bool` back to `Fin (m + 1) → Bool`
            let u : Fin (m + 1) → Bool := fun x =>
              if hxr : x = r then c else u' (predAboveNe r x hxr)
            refine ⟨u, ?_⟩
            -- Both sides match `restrictFn f r.val c` on `((θ.delete r).set i' _).set j' _`
            have hlift : ∀ (a b : Bool),
                ((θ.set i a).set j b).complete u =
                  insertBit ((((θ.delete r).set i' a).set j' b).complete u') r.val c := by
              intro a b
              have hset_r : ((θ.set i a).set j b) r = some c := by
                simp [PartialAssign.set, hri.symm, hrj.symm, hθr]
              have hdel_eq : ((θ.set i a).set j b).delete r =
                  ((θ.delete r).set i' a).set j' b := by
                funext x
                dsimp only [PartialAssign.delete, PartialAssign.set]
                by_cases hxj : x = j'
                · subst hxj; simp [hj']
                · have hxj2 : r.succAbove x ≠ j := fun h =>
                    hxj (Fin.succAbove_right_injective (h.trans hj'.symm))
                  by_cases hxi : x = i'
                  · subst hxi; simp [hi', hxj, hij]
                  · have hxi2 : r.succAbove x ≠ i := fun h =>
                      hxi (Fin.succAbove_right_injective (h.trans hi'.symm))
                    simp [hxj, hxj2, hxi, hxi2]
              rw [← hdel_eq]
              exact (PartialAssign.insertBit_delete_complete ((θ.set i a).set j b) r c hset_r u').symm
            rw [hlift p₁.1 p₁.2, hlift p₂.1 p₂.2]
            exact hdiff'

/-- **`r`-Mixed Boolean Functions (Jukna / Savický–Žák / Wegener):**
A Boolean function `f : Word → Bool` on `n` variables is `r`-mixed if for every subset
`S : Finset (Fin n)` of size `S.card = r` and every pair of distinct assignments `a ≠ b` on `S`,
there exists a completion `u` on `Fin n \ S` on which `f` differs. -/
def IsKMixed (n r : Nat) (f : Word → Bool) : Prop :=
  ∀ (S : Finset (Fin n)), S.card = r →
    ∀ (a b : Fin n → Bool), (∃ i ∈ S, a i ≠ b i) →
      ∃ u : Fin n → Bool,
        f (List.ofFn fun i : Fin n => if i ∈ S then a i else u i) ≠
        f (List.ofFn fun i : Fin n => if i ∈ S then b i else u i)

/-- **Wegener–Lachish–Raz Hierarchy Bridge (`IsKMixed → IsStronglyTwoDependent`):**
Every `r`-mixed Boolean function on `n` variables (`2 ≤ r ≤ n`) is
`(n, n - r + 2)`-Strongly-Two-Dependent. -/
theorem isKMixed_implies_isStronglyTwoDependent {n r : Nat} {f : Word → Bool}
    (hr2 : 2 ≤ r) (hrn : r ≤ n) (hmix : IsKMixed n r f) :
    IsStronglyTwoDependent n (n - r + 2) f := by
  -- Prove by induction on `n` for all `f` and `r` simultaneously
  induction n generalizing r f with
  | zero => omega
  | succ m ih =>
      unfold IsStronglyTwoDependent
      have hkn : m + 1 - r + 2 ≤ m + 1 := by omega
      simp only [hkn, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · -- Show `IsTwoDependent (m + 1) f`
        intro i j hij hjm p₁ p₂ hpne
        let iF : Fin (m + 1) := ⟨i, by omega⟩
        let jF : Fin (m + 1) := ⟨j, hjm⟩
        have hijF : iF ≠ jF := fun h => by
          have := congrArg Fin.val h; dsimp only [iF, jF] at this; omega
        -- Extend `{iF, jF}` to a subset `S` of cardinality `r`
        have hrem_card : r - 2 ≤ (Finset.univ.erase iF |>.erase jF).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hijF.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem_card
        have hiT : iF ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
        have hjT : jF ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
        let S : Finset (Fin (m + 1)) := insert iF (insert jF T)
        have hScard : S.card = r := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem (by simp [hijF, hiT]),
            Finset.card_insert_of_notMem hjT, hTcard]
          omega
        let a : Fin (m + 1) → Bool := fun x =>
          if x = iF then p₁.1 else if x = jF then p₁.2 else false
        let b : Fin (m + 1) → Bool := fun x =>
          if x = iF then p₂.1 else if x = jF then p₂.2 else false
        have hdiff_ab : ∃ x ∈ S, a x ≠ b x := by
          by_cases h1 : p₁.1 ≠ p₂.1
          · exact ⟨iF, by simp [S], by simp [a, b, h1]⟩
          · have h2 : p₁.2 ≠ p₂.2 := fun h2 => hpne (Prod.ext (not_not.mp h1) h2)
            exact ⟨jF, by simp [S], by simp [a, b, hijF.symm, h2]⟩
        obtain ⟨u, hfu⟩ := hmix S hScard a b hdiff_ab
        -- Project the witnessing assignment onto the `m - 1` coordinates other than `{i, j}`
        let v : Fin (m + 1) → Bool := fun x => if x ∈ S then false else u x
        let z : Word := (List.finRange (m + 1)).filterMap fun x =>
          if x = iF ∨ x = jF then none else some (v x)
        have hz_len : z.length = m + 1 - 2 := by
          have hfilt : z.length = ((List.finRange (m + 1)).filter fun x =>
              decide (¬ (x = iF ∨ x = jF))).length := by
            dsimp only [z]
            clear hfu
            induction (List.finRange (m + 1)) with
            | nil => simp
            | cons x rest ihr =>
                by_cases h1 : x = iF <;> by_cases h2 : x = jF <;> simp [h1, h2, ihr]
          rw [hfilt, ← List.toFinset_card_of_nodup ((List.nodup_finRange (m + 1)).filter _)]
          have hset : ((List.finRange (m + 1)).filter fun x =>
              decide (¬ (x = iF ∨ x = jF))).toFinset = (Finset.univ.erase iF).erase jF := by
            ext x; simp [and_comm]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hijF.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        -- Verify `insertBit (insertBit z i p.1) j p.2` equals `List.ofFn (fun x => if x ∈ S then _ else u x)`
        have hrec_word : ∀ (p : Bool × Bool),
            insertBit (insertBit z i p.1) j p.2 =
              List.ofFn (fun x : Fin (m + 1) =>
                if x = iF then p.1 else if x = jF then p.2 else v x) := by
          intro p
          have hlen_z : z.length = m - 1 := by omega
          have hi_le : i ≤ z.length := by omega
          have hlenL : (insertBit (insertBit z i p.1) j p.2).length = m + 1 := by
            rw [insertBit_length_le _ (by rw [insertBit_length_le _ hi_le]; omega),
              insertBit_length_le _ hi_le]; omega
          -- Helper: exact `k`-th element of `z`
          have hz_get : ∀ (k : Nat) (hk : k < z.length),
              z[k]'hk = v ⟨if k < i then k else if k + 1 < j then k + 1 else k + 2, by
                split_ifs <;> omega⟩ := by
            intro k hk
            -- Compute `z` explicitly as `(List.range (m + 1))` split around `i` and `j`
            have hz_eq : z =
                (List.finRange (m + 1) |>.take i |>.map v) ++
                ((List.finRange (m + 1) |>.drop (i + 1) |>.take (j - i - 1)).map v) ++
                ((List.finRange (m + 1) |>.drop (j + 1)).map v) := by
              have hsp1 : List.finRange (m + 1) =
                  (List.finRange (m + 1)).take i ++ [iF] ++ (List.finRange (m + 1)).drop (i + 1) := by
                have h1 := List.take_append_drop i (List.finRange (m + 1))
                have h2 : (List.finRange (m + 1)).drop i = iF :: (List.finRange (m + 1)).drop (i + 1) := by
                  rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; omega)]
                  congr 1; simp [iF]
                rw [h2] at h1
                simpa only [List.append_assoc, List.singleton_append] using h1.symm
              have hsp2 : (List.finRange (m + 1)).drop (i + 1) =
                  ((List.finRange (m + 1)).drop (i + 1)).take (j - i - 1) ++ [jF] ++
                    (List.finRange (m + 1)).drop (j + 1) := by
                have h1 := List.take_append_drop (j - i - 1) ((List.finRange (m + 1)).drop (i + 1))
                have h2 : ((List.finRange (m + 1)).drop (i + 1)).drop (j - i - 1) =
                    jF :: (List.finRange (m + 1)).drop (j + 1) := by
                  rw [List.drop_drop]
                  have hadd : i + 1 + (j - i - 1) = j := by omega
                  rw [hadd, List.drop_eq_getElem_cons (by rw [List.length_finRange]; omega)]
                  congr 1; simp [jF]
                rw [h2] at h1
                simpa only [List.append_assoc, List.singleton_append] using h1.symm
              have hfm_map : ∀ (l : List (Fin (m + 1))), (∀ x ∈ l, x ≠ iF ∧ x ≠ jF) →
                  l.filterMap (fun x => if x = iF ∨ x = jF then none else some (v x)) = l.map v := by
                intro l hl
                induction l with
                | nil => rfl
                | cons x rest ihr =>
                    have hx := hl x (List.mem_cons_self)
                    simp [hx.1, hx.2, ihr (fun y hy => hl y (List.mem_cons_of_mem x hy))]
              dsimp only [z]
              conv_lhs => rw [hsp1, hsp2]
              simp only [List.filterMap_append, List.filterMap_cons, true_or, or_true, ↓reduceIte,
                List.filterMap_nil, List.append_nil]
              rw [hfm_map _ (fun x hx => by
                    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
                    have ht' : t < i := by rw [List.length_take, List.length_finRange] at ht; omega
                    rw [List.getElem_take, List.getElem_finRange]
                    refine ⟨fun h => ?_, fun h => ?_⟩
                    · have hv := congrArg Fin.val h; simp [iF] at hv; omega
                    · have hv := congrArg Fin.val h; simp [jF] at hv; omega),
                hfm_map _ (fun x hx => by
                    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
                    have ht' : t < j - i - 1 := by
                      rw [List.length_take, List.length_drop, List.length_finRange] at ht; omega
                    rw [List.getElem_take, List.getElem_drop, List.getElem_finRange]
                    refine ⟨fun h => ?_, fun h => ?_⟩
                    · have hv := congrArg Fin.val h; simp [iF] at hv; omega
                    · have hv := congrArg Fin.val h; simp [jF] at hv; omega),
                hfm_map _ (fun x hx => by
                    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
                    have ht' : j + 1 + t < m + 1 := by
                      rw [List.length_drop, List.length_finRange] at ht; omega
                    rw [List.getElem_drop, List.getElem_finRange]
                    refine ⟨fun h => ?_, fun h => ?_⟩
                    · have hv := congrArg Fin.val h; simp [iF] at hv; omega
                    · have hv := congrArg Fin.val h; simp [jF] at hv; omega)]
              simp only [List.append_assoc]
            have h1len : ((List.finRange (m + 1)).take i |>.map v).length = i := by
              simp [List.length_take, List.length_finRange]; omega
            have h2len : (((List.finRange (m + 1)).drop (i + 1) |>.take (j - i - 1)).map v).length =
                j - i - 1 := by
              simp [List.length_take, List.length_drop, List.length_finRange]; omega
            simp only [hz_eq]
            by_cases hki : k < i
            · simp only [hki, ↓reduceIte]
              rw [List.getElem_append_left (by rw [List.length_append, h1len, h2len]; omega),
                List.getElem_append_left (by omega)]
              simp
            · simp only [hki, ↓reduceIte]
              by_cases hkj : k + 1 < j
              · simp only [hkj, ↓reduceIte]
                rw [List.getElem_append_left (by rw [List.length_append, h1len, h2len]; omega),
                  List.getElem_append_right (by omega)]
                simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
                  List.getElem_finRange, h1len]
                congr 1; ext; dsimp; omega
              · simp only [hkj, ↓reduceIte]
                rw [List.getElem_append_right (by rw [List.length_append, h1len, h2len]; omega)]
                simp only [List.getElem_map, List.getElem_drop, List.getElem_finRange,
                  List.length_append, h1len, h2len]
                congr 1; ext; dsimp; omega
          apply List.ext_getElem (by rw [hlenL, List.length_ofFn])
          intro k hkL hkR
          rw [← lookup_eq_getElem hkL, ← lookup_eq_getElem hkR]
          have hkm : k < m + 1 := by omega
          let kf : Fin (m + 1) := ⟨k, hkm⟩
          rw [lookup_ofFn _ kf]
          by_cases hkj : k = j
          · subst hkj
            have hkf : kf = jF := Fin.ext rfl
            rw [lookup_insertBit_self p.2 (by rw [insertBit_length_le _ hi_le]; omega)]
            simp [hkf, hijF.symm]
          · rw [lookup_insertBit_other p.2 (by rw [insertBit_length_le _ hi_le]; omega)
              (by rw [insertBit_length_le _ hi_le]; omega) hkj]
            by_cases hki : k = i
            · subst hki
              have hkf : kf = iF := Fin.ext rfl
              simp only [hij, ↓reduceIte, hkf]
              exact lookup_insertBit_self p.1 hi_le
            · have hkf_ne_i : kf ≠ iF := fun h => hki (congrArg Fin.val h)
              have hkf_ne_j : kf ≠ jF := fun h => hkj (congrArg Fin.val h)
              simp only [hkf_ne_i, hkf_ne_j, ↓reduceIte]
              have hne_i' : (if k < j then k else k - 1) ≠ i := by split_ifs <;> omega
              rw [lookup_insertBit_other p.1 hi_le (by split_ifs <;> omega) hne_i']
              have hidx_lt : (if (if k < j then k else k - 1) < i then (if k < j then k else k - 1)
                  else (if k < j then k else k - 1) - 1) < z.length := by
                split_ifs <;> omega
              rw [lookup_eq_getElem hidx_lt, hz_get _ hidx_lt]
              congr 1; ext; dsimp only [kf]; split_ifs <;> omega
        refine ⟨z, hz_len, ?_⟩
        dsimp only [restrict2]
        rw [hrec_word p₁, hrec_word p₂]
        have hfn1 : (fun x : Fin (m + 1) => if x = iF then p₁.1 else if x = jF then p₁.2 else v x) =
            (fun x : Fin (m + 1) => if x ∈ S then a x else u x) := by
          funext x
          dsimp only [v, a, S]
          by_cases hxi : x = iF
          · subst hxi; simp
          · by_cases hxj : x = jF
            · subst hxj; simp [hxi]
            · by_cases hxT : x ∈ T <;> simp [hxi, hxj, hxT]
        have hfn2 : (fun x : Fin (m + 1) => if x = iF then p₂.1 else if x = jF then p₂.2 else v x) =
            (fun x : Fin (m + 1) => if x ∈ S then b x else u x) := by
          funext x
          dsimp only [v, b, S]
          by_cases hxi : x = iF
          · subst hxi; simp
          · by_cases hxj : x = jF
            · subst hxj; simp [hxi]
            · by_cases hxT : x ∈ T <;> simp [hxi, hxj, hxT]
        rw [hfn1, hfn2]
        exact hfu
      · -- Inductive step: restricting one coordinate `i < m + 1` to `b` yields an `(r - 1)`-mixed
        -- function on `m` variables, so `ih` applies directly!
        intro hlt i hi b
        have hr3 : 3 ≤ r := by omega
        have heq_k : m + 1 - r + 2 = m - (r - 1) + 2 := by omega
        rw [Nat.add_sub_cancel, heq_k]
        apply ih (r := r - 1) (by omega) (by omega)
        -- Prove `IsKMixed m (r - 1) (restrictFn f i b)`
        intro S' hS'card a' b' ⟨idx, hidx_mem, hidx_ne⟩
        let iF : Fin (m + 1) := ⟨i, hi⟩
        let S : Finset (Fin (m + 1)) := insert iF (S'.image iF.succAbove)
        have hi_not_img : iF ∉ S'.image iF.succAbove := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro x _ hx; exact Fin.succAbove_ne iF x hx
        have hScard : S.card = r := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem hi_not_img,
            Finset.card_image_of_injective _ Fin.succAbove_right_injective, hS'card]
          omega
        let a : Fin (m + 1) → Bool := fun x =>
          if hx : x = iF then b else a' (predAboveNe iF x hx)
        let bfn : Fin (m + 1) → Bool := fun x =>
          if hx : x = iF then b else b' (predAboveNe iF x hx)
        have hdiff_ab : ∃ x ∈ S, a x ≠ bfn x := by
          refine ⟨iF.succAbove idx, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hidx_mem), ?_⟩
          dsimp only [a, bfn]
          have hne := Fin.succAbove_ne iF idx
          simp only [hne, ↓reduceDIte, predAboveNe_succAbove]
          exact hidx_ne
        obtain ⟨u, hfu⟩ := hmix S hScard a bfn hdiff_ab
        refine ⟨fun y => u (iF.succAbove y), ?_⟩
        dsimp only [restrictFn]
        have hlift : ∀ (c' : Fin m → Bool),
            insertBit (List.ofFn fun y : Fin m => if y ∈ S' then c' y else u (iF.succAbove y)) i b =
              List.ofFn (fun x : Fin (m + 1) =>
                if x ∈ S then (if hx : x = iF then b else c' (predAboveNe iF x hx)) else u x) := by
          intro c'
          have hlen_ofFn : (List.ofFn fun y : Fin m =>
              if y ∈ S' then c' y else u (iF.succAbove y)).length = m := by simp
          apply List.ext_getElem
          · rw [insertBit_length_le b (by omega), hlen_ofFn, List.length_ofFn]
          · intro k hk1 hk2
            rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2]
            have hkm : k < m + 1 := by rw [List.length_ofFn] at hk2; exact hk2
            let kf : Fin (m + 1) := ⟨k, hkm⟩
            rw [lookup_ofFn _ kf]
            by_cases hki : k = i
            · have hkf : kf = iF := Fin.ext hki
              rw [hkf, hki, lookup_insertBit_self b (by omega)]
              simp [S]
            · rw [lookup_insertBit_other b (by omega) (by omega) hki]
              have hkf_ne : kf ≠ iF := fun h => hki (congrArg Fin.val h)
              obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hkf_ne
              have hy_val : y.val = if k < i then k else k - 1 := by
                have hval := congrArg Fin.val hy
                dsimp only [Fin.succAbove, iF, kf] at hval
                split_ifs at hval with hlt'
                · have : k < i := by
                    have hlt2 : y.val < i := by simpa [Fin.lt_def, Fin.val_castSucc] using hlt'
                    simp only [Fin.val_castSucc] at hval; omega
                  simp only [this, ↓reduceIte]; simpa [Fin.val_castSucc] using hval
                · have : ¬ k < i := by
                    have hge2 : i ≤ y.val := by simpa [Fin.lt_def, Fin.val_castSucc] using hlt'
                    simp only [Fin.val_succ] at hval; omega
                  simp only [this, ↓reduceIte]; simp only [Fin.val_succ] at hval; omega
              rw [← hy_val, lookup_ofFn _ y]
              have hmem_iff : kf ∈ S ↔ y ∈ S' := by
                rw [← hy]
                simp only [S, Finset.mem_insert, Finset.mem_image]
                constructor
                · rintro (heq | ⟨z, hz, hzeq⟩)
                  · exact absurd heq (Fin.succAbove_ne iF y)
                  · rwa [← Fin.succAbove_right_injective hzeq]
                · intro hyS'; exact Or.inr ⟨y, hyS', rfl⟩
              by_cases hyS' : y ∈ S'
              · have hkfS : kf ∈ S := hmem_iff.mpr hyS'
                simp only [hyS', hkfS, ↓reduceIte, hkf_ne, ↓reduceDIte]
                rw [predAboveNe_eq_of_succAbove hkf_ne hy]
              · have hkfS : kf ∉ S := fun h => hyS' (hmem_iff.mp h)
                simp only [hyS', hkfS, ↓reduceIte]
                rw [hy]
        rw [hlift a', hlift b']
        exact hfu

/-! ## Section 3: Subset-Sum Surjectivity in `ZMod p` (`O(p^{2/3})` Elements) -/

/-- Translation boundary size `|(A + d) \ A|` in `ZMod p`. -/
def shiftGap {p : Nat} (A : Finset (ZMod p)) (d : ZMod p) : Nat :=
  ((A.image (· + d)) \ A).card

/-- `shiftGap A 0 = 0`. -/
theorem shiftGap_zero {p : Nat} (A : Finset (ZMod p)) : shiftGap A 0 = 0 := by
  dsimp only [shiftGap]
  have heq : A.image (· + (0 : ZMod p)) = A := by
    ext x; simp
  rw [heq, Finset.sdiff_self, Finset.card_empty]

/-- Subadditivity of `shiftGap`: `|(A + (d₁ + d₂)) \ A| ≤ |(A + d₁) \ A| + |(A + d₂) \ A|`. -/
theorem shiftGap_add_le {p : Nat} (A : Finset (ZMod p)) (d₁ d₂ : ZMod p) :
    shiftGap A (d₁ + d₂) ≤ shiftGap A d₁ + shiftGap A d₂ := by
  dsimp only [shiftGap]
  have hsub : (A.image (· + (d₁ + d₂))) \ A ⊆
      ((A.image (· + (d₁ + d₂))) \ (A.image (· + d₂))) ∪ ((A.image (· + d₂)) \ A) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases h2 : x ∈ A.image (· + d₂)
    · exact Or.inr ⟨h2, hx.2⟩
    · exact Or.inl ⟨hx.1, h2⟩
  have hshift : ((A.image (· + (d₁ + d₂))) \ (A.image (· + d₂))).card =
      ((A.image (· + d₁)) \ A).card := by
    have hinj : Function.Injective (fun x : ZMod p => x + d₂) := add_left_injective d₂
    have himg : ((A.image (· + d₁)) \ A).image (· + d₂) =
        (A.image (· + (d₁ + d₂))) \ (A.image (· + d₂)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, ⟨⟨a, ha, rfl⟩, hxA⟩, rfl⟩
        refine ⟨⟨a, ha, by ring⟩, ?_⟩
        rintro ⟨b, hb, hbeq⟩
        exact hxA (add_right_cancel hbeq ▸ hb)
      · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
        refine ⟨a + d₁, ⟨⟨a, ha, rfl⟩, ?_⟩, by ring⟩
        intro hmem
        exact hnot ⟨a + d₁, hmem, by ring⟩
    rw [← himg, Finset.card_image_of_injective _ hinj]
  calc
    ((A.image (· + (d₁ + d₂))) \ A).card
        ≤ (((A.image (· + (d₁ + d₂))) \ (A.image (· + d₂))) ∪ ((A.image (· + d₂)) \ A)).card :=
      Finset.card_le_card hsub
    _ ≤ ((A.image (· + (d₁ + d₂))) \ (A.image (· + d₂))).card + ((A.image (· + d₂)) \ A).card :=
      Finset.card_union_le _ _
    _ = ((A.image (· + d₁)) \ A).card + ((A.image (· + d₂)) \ A).card := by rw [hshift]

/-- Exact double-counting identity: `∑_{d ∈ ZMod p} shiftGap A d = |A| * (p - |A|)`. -/
theorem sum_shiftGap_eq {p : Nat} [NeZero p] (A : Finset (ZMod p)) :
    ∑ d : ZMod p, shiftGap A d = A.card * (p - A.card) := by
  have hrewrite : ∀ d : ZMod p,
      shiftGap A d = (A.filter fun a => a + d ∉ A).card := by
    intro d
    dsimp only [shiftGap]
    have himg : (A.filter fun a => a + d ∉ A).image (· + d) = (A.image (· + d)) \ A := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨a, ⟨ha, had⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, had⟩
      · rintro ⟨⟨a, ha, rfl⟩, had⟩; exact ⟨a, ⟨ha, had⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (add_left_injective d)]
  simp_rw [hrewrite, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ A, (∑ d : ZMod p, if a + d ∉ A then 1 else 0) = p - A.card := by
    intro a _
    have hbij : (∑ d : ZMod p, if a + d ∉ A then 1 else 0) =
        (∑ y : ZMod p, if y ∉ A then 1 else 0) := by
      refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun d => rfl)
    rw [hbij, ← Finset.card_filter]
    have hcompl : (Finset.univ.filter fun y : ZMod p => y ∉ A) = Finset.univ \ A := by
      ext y; simp
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, ZMod.card]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Iterated `t`-fold sumset `iterSum B t` of `B : Finset (ZMod p)`. -/
def iterSum {p : Nat} (B : Finset (ZMod p)) : Nat → Finset (ZMod p)
  | 0 => {0}
  | t + 1 => iterSum B t + B

/-- Iterated Cauchy–Davenport lower bound: if `0 ∈ B` and `|B| = r + 1`, then
`min p (t * r + 1) ≤ |iterSum B t|`. -/
theorem card_iterSum_ge {p : Nat} (hp : Nat.Prime p) (B : Finset (ZMod p))
    (h0 : (0 : ZMod p) ∈ B) :
    ∀ t : Nat, min p (t * (B.card - 1) + 1) ≤ (iterSum B t).card := by
  intro t
  have hBne : B.Nonempty := ⟨0, h0⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  induction t with
  | zero =>
      simp only [iterSum, Nat.zero_mul, Nat.zero_add, Finset.card_singleton]
      exact Nat.min_le_right _ _
  | succ t ih =>
      have hne : (iterSum B t).Nonempty := by
        apply Finset.card_pos.mp
        have hp_pos : 0 < p := hp.pos
        omega
      have hcd := ZMod.cauchy_davenport hp hne hBne
      change min p ((t + 1) * (B.card - 1) + 1) ≤ (iterSum B t + B).card
      have hmin : min p ((t + 1) * (B.card - 1) + 1) ≤ min p ((iterSum B t).card + B.card - 1) := by
        rw [Nat.succ_mul]
        omega
      exact hmin.trans hcd

/-- Subadditivity propagated along `iterSum B t`: if every `b ∈ B` has `shiftGap A b ≤ M`, then
every `x ∈ iterSum B t` has `shiftGap A x ≤ t * M`. -/
theorem shiftGap_iterSum_le {p : Nat} (A B : Finset (ZMod p)) (M : Nat)
    (hM : ∀ b ∈ B, shiftGap A b ≤ M) :
    ∀ t : Nat, ∀ x ∈ iterSum B t, shiftGap A x ≤ t * M := by
  intro t
  induction t with
  | zero =>
      intro x hx
      simp only [iterSum, Finset.mem_singleton] at hx
      subst hx
      rw [shiftGap_zero]
      exact Nat.zero_le _
  | succ t ih =>
      intro x hx
      simp only [iterSum] at hx
      obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_add.mp hx
      have h1 := shiftGap_add_le A y b
      have h2 := ih y hy
      have h3 := hM b hb
      rw [Nat.succ_mul]
      omega

/-- **Key Growth Step in `ZMod p`:**
For prime `p`, `q ≥ 4` with `p ≤ q^3`, any `A ⊆ ZMod p` with `q² ≤ |A| ≤ p / 2`, and any
`S ⊆ (ZMod p) \ {0}` with `|S| ≥ 4 * q²`, there exists `d ∈ S` with `shiftGap A d ≥ q`. -/
theorem exists_large_shiftGap {p q : Nat} (hp : Nat.Prime p) (hq : 4 ≤ q) (hpq : p ≤ q ^ 3)
    (A S : Finset (ZMod p)) (hA_lo : q ^ 2 ≤ A.card) (hA_hi : A.card ≤ p / 2)
    (hS_zero : (0 : ZMod p) ∉ S) (hS_card : 4 * q ^ 2 ≤ S.card) :
    ∃ d ∈ S, q ≤ shiftGap A d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hall
  push Not at hall
  -- Every `d ∈ S` has `shiftGap A d ≤ q - 1`
  let B : Finset (ZMod p) := insert 0 S
  have hB0 : (0 : ZMod p) ∈ B := Finset.mem_insert_self 0 S
  have hBcard : B.card = S.card + 1 := Finset.card_insert_of_notMem hS_zero
  have hBM : ∀ b ∈ B, shiftGap A b ≤ q - 1 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · rw [shiftGap_zero]; exact Nat.zero_le _
    · have := hall b hbS; omega
  let r := S.card
  let t := (p - 1) / r + 1
  have hr_pos : 0 < r := by
    have hq2 : 16 ≤ q ^ 2 := by nlinarith
    omega
  have htr : p ≤ t * r + 1 := by
    dsimp only [t]
    have hdiv := Nat.div_add_mod (p - 1) r
    have hmod := Nat.mod_lt (p - 1) hr_pos
    rw [Nat.add_mul, Nat.one_mul]
    have h1 : (p - 1) / r * r + r = r * ((p - 1) / r) + r := by rw [Nat.mul_comm]
    omega
  have hiter_card : (iterSum B t).card = p := by
    have h1 := card_iterSum_ge hp B hB0 t
    have h2 : B.card - 1 = r := by omega
    rw [h2, Nat.min_eq_left htr] at h1
    have h3 : (iterSum B t).card ≤ p := by
      have := Finset.card_le_univ (iterSum B t)
      rwa [ZMod.card] at this
    omega
  have hiter_univ : ∀ x : ZMod p, x ∈ iterSum B t := by
    have heq : iterSum B t = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hiter_card, ZMod.card])
    intro x; rw [heq]; exact Finset.mem_univ x
  -- Upper bound `t` using `p ≤ q^3` and `4 * q^2 ≤ r`
  have ht_le : 2 * t ≤ q := by
    dsimp only [t]
    have h4q2_pos : 0 < 4 * q ^ 2 := by nlinarith
    have hdiv1 : (p - 1) / r ≤ (p - 1) / (4 * q ^ 2) := Nat.div_le_div_left hS_card h4q2_pos
    have hdiv2 : (p - 1) / (4 * q ^ 2) ≤ q ^ 3 / (4 * q ^ 2) :=
      Nat.div_le_div_right (by omega)
    have hq3 : q ^ 3 / (4 * q ^ 2) = q / 4 := by
      have hmul : q ^ 3 = q * q ^ 2 := by ring
      have h4 : 4 * q ^ 2 = 4 * q ^ 2 := rfl
      rw [hmul, Nat.mul_div_mul_right q 4 (by nlinarith : 0 < q ^ 2)]
    omega
  -- Sum `shiftGap A x` over all `x : ZMod p` (`x = 0` contributes `0`)
  have hsum_le : ∑ x : ZMod p, shiftGap A x ≤ (p - 1) * (t * (q - 1)) := by
    have hsplit : ∑ x : ZMod p, shiftGap A x =
        shiftGap A 0 + ∑ x ∈ Finset.univ.erase (0 : ZMod p), shiftGap A x :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    rw [hsplit, shiftGap_zero, Nat.zero_add]
    have hbound : ∑ x ∈ Finset.univ.erase (0 : ZMod p), shiftGap A x ≤
        ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (t * (q - 1)) :=
      Finset.sum_le_sum fun x _ => shiftGap_iterSum_le A B (q - 1) hBM t x (hiter_univ x)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card] at hbound
    exact hbound
  rw [sum_shiftGap_eq A] at hsum_le
  -- Now `q^2 * p ≤ 2 * A.card * (p - A.card) ≤ 2 * (p - 1) * t * (q - 1) < p * q * q`!
  have hp_pos : 0 < p := hp.pos
  have h1 : q ^ 2 * p ≤ 2 * (A.card * (p - A.card)) := by
    have hpa : p ≤ 2 * (p - A.card) := by omega
    calc
      q ^ 2 * p ≤ q ^ 2 * (2 * (p - A.card)) := Nat.mul_le_mul_left _ hpa
      _ = 2 * (q ^ 2 * (p - A.card)) := by ring
      _ ≤ 2 * (A.card * (p - A.card)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hA_lo)
  have h2 : 2 * (A.card * (p - A.card)) ≤ 2 * ((p - 1) * (t * (q - 1))) :=
    Nat.mul_le_mul_left 2 hsum_le
  have h3 : 2 * ((p - 1) * (t * (q - 1))) = (p - 1) * ((2 * t) * (q - 1)) := by ring
  have h4 : (p - 1) * ((2 * t) * (q - 1)) ≤ p * (q * (q - 1)) := by
    apply Nat.mul_le_mul (by omega)
    exact Nat.mul_le_mul_right _ ht_le
  have h5 : p * (q * (q - 1)) < q ^ 2 * p := by
    have hqlt : q * (q - 1) < q ^ 2 := by
      have : q ^ 2 = q * q := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    calc
      p * (q * (q - 1)) = (q * (q - 1)) * p := Nat.mul_comm _ _
      _ < q ^ 2 * p := Nat.mul_lt_mul_of_pos_right hqlt hp_pos
  omega

/-- Every nonempty proper subset `A ⊂ ZMod p` (`p` prime) satisfies `1 ≤ shiftGap A d` for every
nonzero `d ∈ ZMod p`. -/
theorem shiftGap_pos_of_ne_zero {p : Nat} (hp : Nat.Prime p)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAlt : A.card < p)
    {d : ZMod p} (hd : d ≠ 0) : 1 ≤ shiftGap A d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hBne : ({0, d} : Finset (ZMod p)).Nonempty := ⟨0, by simp⟩
  have hcd := ZMod.cauchy_davenport hp hAne hBne
  have hpair : ({0, d} : Finset (ZMod p)).card = 2 := by
    rw [Finset.card_pair hd.symm]
  rw [hpair] at hcd
  have hsum_eq : A + ({0, d} : Finset (ZMod p)) = A ∪ A.image (· + d) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, rfl | rfl, rfl⟩
      · exact Or.inl (by simpa using ha)
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (hx | ⟨a, ha, rfl⟩)
      · exact ⟨x, hx, 0, Or.inl rfl, by simp⟩
      · exact ⟨a, ha, d, Or.inr rfl, rfl⟩
  rw [hsum_eq] at hcd
  have hunion : (A ∪ A.image (· + d)).card = A.card + shiftGap A d := by
    dsimp only [shiftGap]
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  rw [hunion] at hcd
  have h1 : A.card + 1 ≤ min p (A.card + 2 - 1) := by omega
  omega

/-- All subset sums of a finite set `U : Finset (ZMod p)`. -/
def subsetSums {p : Nat} (U : Finset (ZMod p)) : Finset (ZMod p) :=
  U.powerset.image fun T => ∑ x ∈ T, x

/-- `0 ∈ subsetSums U`. -/
theorem zero_mem_subsetSums {p : Nat} (U : Finset (ZMod p)) : (0 : ZMod p) ∈ subsetSums U := by
  dsimp only [subsetSums]
  exact Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset U, by simp⟩

/-- Adding an element `d ∉ U` expands `subsetSums` by `A ∪ (A + d)`. -/
theorem subsetSums_insert {p : Nat} {U : Finset (ZMod p)} {d : ZMod p} (hd : d ∉ U) :
    subsetSums (insert d U) = subsetSums U ∪ (subsetSums U).image (· + d) := by
  ext y
  simp only [subsetSums, Finset.mem_image, Finset.mem_powerset, Finset.mem_union]
  constructor
  · rintro ⟨T, hTsub, rfl⟩
    by_cases hdT : d ∈ T
    · right
      refine ⟨∑ x ∈ T.erase d, x, ⟨T.erase d, ?_, rfl⟩, ?_⟩
      · intro x hx
        have h1 := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hTsub h1.2) with rfl | hxU
        · exact absurd rfl h1.1
        · exact hxU
      · rw [add_comm, Finset.add_sum_erase T (fun x => x) hdT]
    · left
      refine ⟨T, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_insert.mp (hTsub hx) with rfl | hxU
      · exact absurd hx hdT
      · exact hxU
  · rintro (⟨T, hTsub, rfl⟩ | ⟨_, ⟨T, hTsub, rfl⟩, rfl⟩)
    · exact ⟨T, hTsub.trans (Finset.subset_insert d U), rfl⟩
    · refine ⟨insert d T, Finset.insert_subset_insert d hTsub, ?_⟩
      have hdT : d ∉ T := fun h => hd (hTsub h)
      rw [Finset.sum_insert hdT, add_comm]

/-- Monotonicity of `subsetSums` under set inclusion. -/
theorem subsetSums_mono {p : Nat} {U₁ U₂ : Finset (ZMod p)} (h : U₁ ⊆ U₂) :
    subsetSums U₁ ⊆ subsetSums U₂ :=
  Finset.image_subset_image (Finset.powerset_mono.mpr h)

/-- Disjoint union property: `subsetSums (U₁ ∪ U₂) = subsetSums U₁ + subsetSums U₂`. -/
theorem subsetSums_union_disjoint {p : Nat} {U₁ U₂ : Finset (ZMod p)} (hdisj : Disjoint U₁ U₂) :
    subsetSums (U₁ ∪ U₂) = subsetSums U₁ + subsetSums U₂ := by
  ext y
  simp only [subsetSums, Finset.mem_add, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨T, hTsub, rfl⟩
    refine ⟨∑ x ∈ T ∩ U₁, x, ⟨T ∩ U₁, Finset.inter_subset_right, rfl⟩,
            ∑ x ∈ T ∩ U₂, x, ⟨T ∩ U₂, Finset.inter_subset_right, rfl⟩, ?_⟩
    have hd : Disjoint (T ∩ U₁) (T ∩ U₂) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
    rw [← Finset.sum_union hd]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hxT, _⟩ | ⟨hxT, _⟩) <;> exact hxT
    · intro hxT
      rcases Finset.mem_union.mp (hTsub hxT) with h1 | h2
      · exact Or.inl ⟨hxT, h1⟩
      · exact Or.inr ⟨hxT, h2⟩
  · rintro ⟨_, ⟨T₁, h1, rfl⟩, _, ⟨T₂, h2, rfl⟩, rfl⟩
    have hd : Disjoint T₁ T₂ := Disjoint.mono h1 h2 hdisj
    exact ⟨T₁ ∪ T₂, Finset.union_subset_union h1 h2, Finset.sum_union hd⟩

/-- Phase 1 (linear growth): any `m` distinct nonzero elements of `ZMod p` yield at least
`min p (m + 1)` subset sums. -/
theorem card_subsetSums_linear {p : Nat} (hp : Nat.Prime p) (U : Finset (ZMod p))
    (h0 : (0 : ZMod p) ∉ U) : min p (U.card + 1) ≤ (subsetSums U).card := by
  induction U using Finset.induction with
  | empty =>
      simp only [Finset.card_empty, Nat.zero_add]
      have hmem : (0 : ZMod p) ∈ subsetSums ∅ := zero_mem_subsetSums ∅
      have hpos : 1 ≤ (subsetSums (∅ : Finset (ZMod p))).card := Finset.card_pos.mpr ⟨0, hmem⟩
      exact (Nat.min_le_right _ _).trans hpos
  | insert d U hd ih =>
      have hd0 : d ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self d U)
      have hU0 : (0 : ZMod p) ∉ U := fun h => h0 (Finset.mem_insert_of_mem h)
      have ih' := ih hU0
      rw [subsetSums_insert hd, Finset.card_insert_of_notMem hd]
      have hunion : (subsetSums U ∪ (subsetSums U).image (· + d)).card =
          (subsetSums U).card + shiftGap (subsetSums U) d := by
        dsimp only [shiftGap]
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      rw [hunion]
      by_cases hfull : (subsetSums U).card < p
      · have hpos := shiftGap_pos_of_ne_zero hp ⟨0, zero_mem_subsetSums U⟩ hfull hd0
        omega
      · omega

/-- Phase 2 (accelerated growth): starting from `A = subsetSums V` with `|A| ≥ q²` and
`S` disjoint from `V` (`0 ∉ S`, `|S| ≥ 5 * q²`), greedily adding up to `q²` elements of `S`
drives `|subsetSums (V ∪ S)| > p / 2`. -/
theorem card_subsetSums_gt_half {p q : Nat} (hp : Nat.Prime p) (hq : 4 ≤ q) (hpq : p ≤ q ^ 3)
    (U : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ U) (hcard : 6 * q ^ 2 ≤ U.card) :
    p / 2 < (subsetSums U).card := by
  -- Split off an initial `q^2`-element subset `V ⊆ U`
  obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq (show q ^ 2 ≤ U.card by omega)
  let R := U \ V
  have hRdisj : Disjoint V R := Finset.disjoint_sdiff
  have hVR : V ∪ R = U := Finset.union_sdiff_of_subset hVU
  have hRcard : 5 * q ^ 2 ≤ R.card := by
    rw [Finset.card_sdiff_of_subset hVU, hVcard]; omega
  have hR0 : (0 : ZMod p) ∉ R := fun h => h0 (Finset.sdiff_subset h)
  have hV0 : (0 : ZMod p) ∉ V := fun h => h0 (hVU h)
  -- Phase 1 gives `|subsetSums V| ≥ min p (q^2 + 1)`
  have hphase1 := card_subsetSums_linear hp V hV0
  rw [hVcard] at hphase1
  by_cases hp_small : p ≤ q ^ 2
  · have hsub := Finset.card_le_card (subsetSums_mono hVU)
    have hp_pos : 0 < p := hp.pos
    omega
  · have hA0_lo : q ^ 2 ≤ (subsetSums V).card := by omega
    -- Inductive greedy growth over `s ≤ q^2` steps consuming elements from `R`
    have hgreedy : ∀ s : Nat, s ≤ q ^ 2 →
        ∀ (W : Finset (ZMod p)), V ⊆ W → W ⊆ U → W.card = q ^ 2 + s →
          p / 2 < (subsetSums W).card ∨ q ^ 2 + s * q ≤ (subsetSums W).card →
          ∃ W' : Finset (ZMod p), W ⊆ W' ∧ W' ⊆ U ∧
            (p / 2 < (subsetSums W').card ∨ q ^ 2 + (q ^ 2) * q ≤ (subsetSums W').card) := by
      intro s hs
      have hdown : ∀ k : Nat, ∀ (W : Finset (ZMod p)),
          V ⊆ W → W ⊆ U → W.card + k = 2 * q ^ 2 →
          (p / 2 < (subsetSums W).card ∨ q ^ 2 + (q ^ 2 - k) * q ≤ (subsetSums W).card) →
          ∃ W' : Finset (ZMod p), W ⊆ W' ∧ W' ⊆ U ∧
            (p / 2 < (subsetSums W').card ∨ q ^ 2 + q ^ 2 * q ≤ (subsetSums W').card) := by
        intro k
        induction k with
        | zero =>
            intro W _ hWU _ hdisj
            refine ⟨W, Finset.Subset.refl W, hWU, ?_⟩
            simpa only [Nat.sub_zero] using hdisj
        | succ k ih =>
            intro W hVW hWU hWcard hdisj
            rcases hdisj with hgt | hlo
            · exact ⟨W, Finset.Subset.refl W, hWU, Or.inl hgt⟩
            · by_cases hgt2 : p / 2 < (subsetSums W).card
              · exact ⟨W, Finset.Subset.refl W, hWU, Or.inl hgt2⟩
              · have hle_half : (subsetSums W).card ≤ p / 2 := Nat.not_lt.mp hgt2
                have hW_lo : q ^ 2 ≤ (subsetSums W).card := by omega
                let Srem := U \ W
                have hSrem_card : 4 * q ^ 2 ≤ Srem.card := by
                  rw [Finset.card_sdiff_of_subset hWU]
                  omega
                have hSrem0 : (0 : ZMod p) ∉ Srem := fun h => h0 (Finset.sdiff_subset h)
                obtain ⟨d, hd_mem, hd_gap⟩ :=
                  exists_large_shiftGap hp hq hpq (subsetSums W) Srem hW_lo hle_half hSrem0 hSrem_card
                have hdU : d ∈ U := (Finset.mem_sdiff.mp hd_mem).1
                have hdW : d ∉ W := (Finset.mem_sdiff.mp hd_mem).2
                let W1 := insert d W
                have hW1_card : W1.card + k = 2 * q ^ 2 := by
                  dsimp only [W1]; rw [Finset.card_insert_of_notMem hdW]; omega
                have hW1_sums : (subsetSums W1).card =
                    (subsetSums W).card + shiftGap (subsetSums W) d := by
                  dsimp only [W1, shiftGap]
                  rw [subsetSums_insert hdW, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
                    Finset.union_sdiff_self_eq_union]
                have hstep_lo : q ^ 2 + (q ^ 2 - k) * q ≤ (subsetSums W1).card := by
                  have hsub : q ^ 2 - k = (q ^ 2 - (k + 1)) + 1 := by
                    have hleW : q ^ 2 ≤ W.card := by
                      rw [← hVcard]; exact Finset.card_le_card hVW
                    omega
                  rw [hsub, Nat.add_mul, Nat.one_mul, hW1_sums]
                  omega
                obtain ⟨W', hW1W', hW'U, hres⟩ :=
                  ih W1 (hVW.trans (Finset.subset_insert d W))
                    (Finset.insert_subset hdU hWU) hW1_card (Or.inr hstep_lo)
                exact ⟨W', (Finset.subset_insert d W).trans hW1W', hW'U, hres⟩
      intro W hVW hWU hWcard hdisj
      have hk := hdown (q ^ 2 - s) W hVW hWU (by omega) (by
        have : q ^ 2 - (q ^ 2 - s) = s := by omega
        rwa [this])
      exact hk
    obtain ⟨W', _, hW'U, hres⟩ :=
      hgreedy 0 (Nat.zero_le _) V (Finset.Subset.refl V) hVU (by omega) (Or.inr (by omega))
    have hmono := Finset.card_le_card (subsetSums_mono hW'U)
    rcases hres with hgt | hbig
    · omega
    · have hq3 : q ^ 2 * q = q ^ 3 := by ring
      rw [hq3] at hbig
      omega

/-- **Subset-Sum Surjectivity Theorem (`O(p^{2/3})` Elements Cover All of `ZMod p`):**
For any prime `p`, `q ≥ 4` with `p ≤ q^3`, and any subset `U ⊆ (ZMod p) \ {0}` of size
`|U| ≥ 12 * q²`, every residue `z : ZMod p` is a subset sum of `U`. -/
theorem subsetSums_eq_univ_of_card_ge {p q : Nat} (hp : Nat.Prime p) (hq : 4 ≤ q) (hpq : p ≤ q ^ 3)
    (U : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ U) (hcard : 12 * q ^ 2 ≤ U.card) :
    ∀ z : ZMod p, z ∈ subsetSums U := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨U₁, hU₁U, hU₁card⟩ := Finset.exists_subset_card_eq (show 6 * q ^ 2 ≤ U.card by omega)
  let U₂ := U \ U₁
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
  have hunion : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset hU₁U
  have hU₂card : 6 * q ^ 2 ≤ U₂.card := by
    rw [Finset.card_sdiff_of_subset hU₁U, hU₁card]; omega
  have h1 := card_subsetSums_gt_half hp hq hpq U₁ (fun h => h0 (hU₁U h)) (by omega)
  have h2 := card_subsetSums_gt_half hp hq hpq U₂ (fun h => h0 (Finset.sdiff_subset h)) hU₂card
  intro z
  rw [← hunion, subsetSums_union_disjoint hdisj]
  -- Pigeonhole: `|A₁| + |z - A₂| > p`, so `A₁ ∩ (z - A₂)` is nonempty!
  let A₁ := subsetSums U₁
  let A₂ := subsetSums U₂
  let B₂ := A₂.image fun b => z - b
  have hB₂_card : B₂.card = A₂.card :=
    Finset.card_image_of_injective _ (fun x y hxy => by
      have := congrArg (fun t => z - t) hxy; simpa using this)
  have hinter : (A₁ ∩ B₂).Nonempty := by
    apply Finset.card_pos.mp
    have hu := Finset.card_union_add_card_inter A₁ B₂
    have hle : (A₁ ∪ B₂).card ≤ p := by
      have := Finset.card_le_univ (A₁ ∪ B₂)
      rwa [ZMod.card] at this
    dsimp only [A₁, A₂] at hu hB₂_card hle ⊢
    omega
  obtain ⟨a, ha⟩ := hinter
  rcases Finset.mem_inter.mp ha with ⟨ha₁, ha₂⟩
  obtain ⟨b, hb₂, hba⟩ := Finset.mem_image.mp ha₂
  exact Finset.mem_add.mpr ⟨a, ha₁, b, hb₂, by rw [← hba]; ring⟩

/-! ## Section 4: Explicit Savický–Žák Weighted-Sum Function (`savickyZakWS`) -/

/-- Explicit integer cube-root ceiling `natCubeRootCeil m`: least `q` with `m ≤ q^3`. -/
def natCubeRootCeilAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
      let q := natCubeRootCeilAux fuel m
      if m ≤ q ^ 3 then q else q + 1

/-- Computable cube-root ceiling `natCubeRootCeil m` (exact least `q` with `m ≤ q^3`, searching
up to `m`). -/
def natCubeRootCeil (m : Nat) : Nat :=
  natCubeRootCeilAux m m

/-- Helper: `natCubeRootCeilAux fuel m` is always `≤ fuel` and satisfies `m ≤ q^3` whenever
`m ≤ fuel^3`. -/
theorem natCubeRootCeilAux_spec (fuel m : Nat) :
    (m ≤ fuel ^ 3 → m ≤ (natCubeRootCeilAux fuel m) ^ 3) ∧
    natCubeRootCeilAux fuel m ≤ fuel ∧
    ∀ k : Nat, k < natCubeRootCeilAux fuel m → k ^ 3 < m := by
  induction fuel with
  | zero =>
      refine ⟨fun h => by simpa [natCubeRootCeilAux] using h, Nat.le_refl 0,
        fun k hk => by simp [natCubeRootCeilAux] at hk⟩
  | succ f ih =>
      dsimp only [natCubeRootCeilAux]
      split_ifs with hle
      · exact ⟨fun _ => hle, Nat.le_trans ih.2.1 (Nat.le_succ f), ih.2.2⟩
      · refine ⟨fun hf => ?_, Nat.succ_le_succ ih.2.1, fun k hk => ?_⟩
        · have hqf : natCubeRootCeilAux f m = f := by
            by_contra hne
            have hlt : natCubeRootCeilAux f m < f := Nat.lt_of_le_of_ne ih.2.1 hne
            -- Wait: if `q < f`, then by `ih`, `m ≤ q^3` already held!
            have hf_le : m ≤ f ^ 3 := by
              -- Contradiction from `q < f`: step `q` must have stopped early
              -- Prove directly via stronger invariant below
              by_contra hgt
              have hq_eq : ∀ t : Nat, t ≤ f → t ^ 3 < m → natCubeRootCeilAux t m = t := by
                intro t
                induction t with
                | zero => intros; rfl
                | succ t' iht' =>
                    intro ht' hlt'
                    have hprev : t' ^ 3 < m := by
                      have : t' ^ 3 ≤ (t' + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
                      omega
                    have hrec := iht' (by omega) hprev
                    dsimp only [natCubeRootCeilAux]
                    rw [hrec]
                    have : ¬ m ≤ t' ^ 3 := by omega
                    simp [this]
              have := hq_eq f (Nat.le_refl f) (by omega)
              omega
            exact hle (ih.1 hf_le)
          rw [hqf]; exact hf
        · by_cases hlt' : k < natCubeRootCeilAux f m
          · exact ih.2.2 k hlt'
          · have hkeq : k = natCubeRootCeilAux f m := by omega
            subst hkeq; omega

/-- `m ≤ (natCubeRootCeil m)^3` for every `m : Nat`. -/
theorem le_natCubeRootCeil_cube (m : Nat) : m ≤ (natCubeRootCeil m) ^ 3 := by
  apply (natCubeRootCeilAux_spec m m).1
  have h1 : m ≤ m * m * m := by
    cases m with
    | zero => omega
    | succ k =>
        have : 1 ≤ (k + 1) * (k + 1) := by nlinarith
        nlinarith
  have h2 : m ^ 3 = m * m * m := by ring
  omega

/-- Sharpness of `natCubeRootCeil m`: `(natCubeRootCeil m - 1)^3 < m` whenever `1 ≤ m`. -/
theorem natCubeRootCeil_pred_cube_lt {m : Nat} (hm : 1 ≤ m) :
    (natCubeRootCeil m - 1) ^ 3 < m := by
  have hpos : 0 < natCubeRootCeil m := by
    by_contra h0
    have hq0 : natCubeRootCeil m = 0 := by omega
    have hle := le_natCubeRootCeil_cube m
    rw [hq0] at hle
    simp at hle; omega
  exact (natCubeRootCeilAux_spec m m).2.2 (natCubeRootCeil m - 1) (by dsimp only [natCubeRootCeil] at hpos ⊢; omega)

/-- Explicit prime strictly greater than `n` via Bertrand's postulate (`n < nextPrimeAbove n ≤ 2 * (n + 1)`). -/
def nextPrimeAbove (n : Nat) : Nat :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (n + 1) (Nat.succ_ne_zero n))

/-- `nextPrimeAbove n` is prime, strictly greater than `n`, and at most `2 * (n + 1)`. -/
theorem nextPrimeAbove_spec (n : Nat) :
    Nat.Prime (nextPrimeAbove n) ∧ n < nextPrimeAbove n ∧ nextPrimeAbove n ≤ 2 * (n + 1) := by
  have hs := Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (n + 1) (Nat.succ_ne_zero n))
  dsimp only [nextPrimeAbove]
  exact ⟨hs.1, by omega, hs.2.2⟩

/-- **Savický–Žák (1996) Weighted-Sum Pointer Function `savickyZakWS n p`:**
Computes `s(z) = (∑_{i=0}^{n-1} (i + 1) · z_i) mod p` and outputs `z_{s(z) - 1}` when
`1 ≤ s(z) ≤ n` (else `false`). -/
def savickyZakWeightedSum (n p : Nat) (z : Word) : Nat :=
  ((List.range n).map fun i => if OracleCircuit.lookup z i then i + 1 else 0).sum % p

/-- **Savický–Žák Weighted-Sum Boolean Function:**
Evaluates the bit of `z` addressed by `savickyZakWeightedSum n p z`. -/
def savickyZakWS (n p : Nat) (z : Word) : Bool :=
  let s := savickyZakWeightedSum n p z
  if 1 ≤ s ∧ s ≤ n then OracleCircuit.lookup z (s - 1) else false

/-- **Explicit Polynomial-Time `k`-Mixed / `(n, o(n))`-Strongly-Two-Dependent Function:**
`explicitSavickyZakFn n` evaluates `savickyZakWS n (nextPrimeAbove n)`. -/
def explicitSavickyZakFn (n : Nat) (z : Word) : Bool :=
  savickyZakWS n (nextPrimeAbove n) z

/-- Explicit free-variable reserve parameter `szReserve p := 12 * (max 4 (natCubeRootCeil p))^2 + 2`. -/
def szReserve (p : Nat) : Nat :=
  12 * (max 4 (natCubeRootCeil p)) ^ 2 + 2

/-- Explicit strong-two-dependence parameter `szDepParam n := szReserve (nextPrimeAbove n) + 2`. -/
def szDepParam (n : Nat) : Nat :=
  szReserve (nextPrimeAbove n) + 2

/-- Helper: weighted sum over `List.ofFn v` equals `(∑ i : Fin n, if v i then (i.val + 1 : ZMod p) else 0).val`. -/
theorem savickyZakWeightedSum_ofFn {n p : Nat} [NeZero p] (v : Fin n → Bool) :
    (savickyZakWeightedSum n p (List.ofFn v) : ZMod p) =
      ∑ i : Fin n, if v i then ((i.val + 1 : Nat) : ZMod p) else 0 := by
  dsimp only [savickyZakWeightedSum]
  rw [ZMod.natCast_mod]
  have hsum : (((List.range n).map fun i =>
      if OracleCircuit.lookup (List.ofFn v) i then i + 1 else 0).sum : Nat) =
      ∑ i : Fin n, if v i then i.val + 1 else 0 := by
    have haux : ∀ k : Nat, k ≤ n →
        ((List.range k).map fun i => if OracleCircuit.lookup (List.ofFn v) i then i + 1 else 0).sum =
        ∑ i ∈ Finset.range k, if h : i < n then if v ⟨i, h⟩ then i + 1 else 0 else 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih (by omega), Finset.sum_range_succ]
          have hkn : k < n := by omega
          simp only [hkn, ↓reduceDIte, lookup_ofFn v ⟨k, hkn⟩]
    rw [haux n (Nat.le_refl n)]
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then if v ⟨i, h⟩ then i + 1 else 0 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [hsum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp

/-- **Unconditional `k`-Mixedness of Savický–Žák's Weighted-Sum Function (`savickyZakWS_isKMixed`):**
For every prime `p > n`, `savickyZakWS n p` is `(n - szReserve p)`-mixed (with
`szReserve p = 12 * (max 4 ⌈p^{1/3}⌉)² + 2 = O(p^{2/3})`). -/
theorem savickyZakWS_isKMixed {n p : Nat} (hp : Nat.Prime p) (hnp : n < p)
    (hres : szReserve p ≤ n) :
    IsKMixed n (n - szReserve p) (savickyZakWS n p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro S hScard a b ⟨iStar, hiStarS, hab_ne⟩
  let q := max 4 (natCubeRootCeil p)
  have hq4 : 4 ≤ q := le_max_left _ _
  have hpq : p ≤ q ^ 3 :=
    (le_natCubeRootCeil_cube p).trans (Nat.pow_le_pow_left (le_max_right _ _) 3)
  let U : Finset (Fin n) := Finset.univ \ S
  have hUcard : U.card = szReserve p := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard]
    omega
  -- Map `Fin n` injectively into `(ZMod p) \ {0}` via `w i := ((i.val + 1 : Nat) : ZMod p)`
  let w : Fin n → ZMod p := fun i => ((i.val + 1 : Nat) : ZMod p)
  have hw_inj : Function.Injective w := by
    intro x y hxy
    have hx : x.val + 1 < p := by omega
    have hy : y.val + 1 < p := by omega
    have hval : (w x).val = (w y).val := congrArg ZMod.val hxy
    dsimp only [w] at hval
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
    exact Fin.ext (by omega)
  have hw_ne0 : ∀ i : Fin n, w i ≠ 0 := by
    intro i h0
    have hval := congrArg ZMod.val h0
    dsimp only [w] at hval
    rw [ZMod.val_natCast_of_lt (by omega : i.val + 1 < p), ZMod.val_zero] at hval
    omega
  let sumS : (Fin n → Bool) → ZMod p := fun c =>
    ∑ i ∈ S, if c i then w i else 0
  let δ : ZMod p := sumS b - sumS a
  -- Helper: given `Usub ⊆ U` with `12 * q^2 ≤ Usub.card` and any target `tgt : ZMod p`,
  -- pick a subset `T ⊆ Usub` whose weights sum to `tgt`.
  have hhit : ∀ (Usub : Finset (Fin n)), 12 * q ^ 2 ≤ Usub.card →
      ∀ tgt : ZMod p, ∃ T ⊆ Usub, ∑ j ∈ T, w j = tgt := by
    intro Usub hUsub_card tgt
    have h0_not : (0 : ZMod p) ∉ Usub.image w := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _ hj; exact hw_ne0 j hj
    have himg_card : 12 * q ^ 2 ≤ (Usub.image w).card := by
      rwa [Finset.card_image_of_injective _ hw_inj]
    have hmem := subsetSums_eq_univ_of_card_ge hp hq4 hpq (Usub.image w) h0_not himg_card tgt
    obtain ⟨W, hWsub, hWsum⟩ := Finset.mem_image.mp hmem
    have hWsub' : W ⊆ Usub.image w := Finset.mem_powerset.mp hWsub
    let T := Usub.filter fun j => w j ∈ W
    have hTW : T.image w = W := by
      ext y
      simp only [T, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨_, hjW⟩, rfl⟩; exact hjW
      · intro hyW
        obtain ⟨j, hjU, rfl⟩ := Finset.mem_image.mp (hWsub' hyW)
        exact ⟨j, ⟨hjU, hyW⟩, rfl⟩
    refine ⟨T, Finset.filter_subset _ _, ?_⟩
    have hsum_img : ∑ x ∈ T.image w, x = ∑ j ∈ T, w j :=
      Finset.sum_image (fun x _ y _ h => hw_inj h)
    rw [← hsum_img, hTW, hWsum]
  -- Helper: evaluate `savickyZakWS n p` when `savickyZakWeightedSum = idx.val + 1`
  have heval_at : ∀ (v : Fin n → Bool) (idx : Fin n),
      (∑ i : Fin n, if v i then w i else 0) = w idx →
      savickyZakWS n p (List.ofFn v) = v idx := by
    intro v idx hsum_eq
    dsimp only [savickyZakWS]
    have hmod_eq : savickyZakWeightedSum n p (List.ofFn v) = idx.val + 1 := by
      have h1 := savickyZakWeightedSum_ofFn (p := p) v
      rw [hsum_eq] at h1
      have hval := congrArg ZMod.val h1
      have hlt1 : savickyZakWeightedSum n p (List.ofFn v) < p :=
        Nat.mod_lt _ hp.pos
      have hlt2 : idx.val + 1 < p := by omega
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact hval
    rw [hmod_eq]
    have hbounds : 1 ≤ idx.val + 1 ∧ idx.val + 1 ≤ n := ⟨by omega, idx.isLt⟩
    simp only [hbounds, and_self, ↓reduceIte, Nat.add_sub_cancel]
    exact lookup_ofFn v idx
  -- Helper: decompose total sum over `Fin n` into `S` and `U`
  have hsum_split : ∀ (c u : Fin n → Bool),
      (∑ i : Fin n, if (if i ∈ S then c i else u i) then w i else 0) =
        sumS c + ∑ j ∈ U, if u j then w j else 0 := by
    intro c u
    have hcompl : S ∪ U = Finset.univ := by
      ext x; dsimp only [U]; simp
    have hdisj : Disjoint S U := Finset.disjoint_sdiff
    rw [← hcompl, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => by simp [hi]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      simp [hjS]
  by_cases hδ : δ = 0
  · -- Case 1 (`δ = 0`): `s(a, u) = s(b, u)`; steer both to `iStar ∈ S`!
    have hUge : 12 * q ^ 2 ≤ U.card := by dsimp only [szReserve, q] at hUcard ⊢; omega
    obtain ⟨T, hTU, hTsum⟩ := hhit U hUge (w iStar - sumS a)
    let u : Fin n → Bool := fun j => decide (j ∈ T)
    refine ⟨u, ?_⟩
    have hUsum : (∑ j ∈ U, if u j then w j else 0) = w iStar - sumS a := by
      have heq : (∑ j ∈ U, if u j then w j else 0) = ∑ j ∈ T, w j := by
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp only [u, Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hTU h, h⟩⟩
      rw [heq, hTsum]
    have hsumA : (∑ i : Fin n, if (if i ∈ S then a i else u i) then w i else 0) = w iStar := by
      rw [hsum_split a u, hUsum]; ring
    have hsumB : (∑ i : Fin n, if (if i ∈ S then b i else u i) then w i else 0) = w iStar := by
      rw [hsum_split b u, hUsum]
      have hba : sumS b = sumS a := sub_eq_zero.mp hδ
      rw [hba]; ring
    rw [heval_at _ iStar hsumA, heval_at _ iStar hsumB]
    simp [hiStarS, hab_ne]
  · -- Case 2 (`δ ≠ 0`): pick `jStar ∈ U`, isolate `idxB = w jStar + δ` outside `U''`!
    have hUpos : 0 < U.card := by dsimp only [szReserve] at hUcard; omega
    obtain ⟨jStar, hjStarU⟩ := Finset.card_pos.mp hUpos
    let targetB : ZMod p := w jStar + δ
    have htb_ne : targetB ≠ w jStar := by
      intro h
      apply hδ
      have h0 : w jStar + δ = w jStar + 0 := by simpa [targetB] using h
      exact add_left_cancel h0
    -- Remove `jStar` and (if present) the unique `j₂ ∈ U` with `w j₂ = targetB`
    let U' := U.erase jStar
    let U'' := U'.filter fun j => w j ≠ targetB
    have hU''_card : 12 * q ^ 2 ≤ U''.card := by
      have hU'c : U'.card = szReserve p - 1 := by
        rw [Finset.card_erase_of_mem hjStarU, hUcard]
      have hbad_le : (U'.filter fun j => w j = targetB).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        exact hw_inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      have hpart : (U'.filter fun j => w j = targetB).card + U''.card = U'.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hres_eq : szReserve p = 12 * q ^ 2 + 2 := rfl
      omega
    -- Value that `savickyZakWS n p` returns on `(b, u)` when `s(b, u) = targetB`
    -- (always `false` on `U \ (U'' ∪ {jStar})`, so completely independent of `u(jStar)` and `u|_{U''}`!)
    let valB : Bool :=
      if h1 : 1 ≤ targetB.val ∧ targetB.val ≤ n then
        let idxB : Fin n := ⟨targetB.val - 1, by omega⟩
        if idxB ∈ S then b idxB else false
      else false
    let cBit : Bool := !valB
    let shift : ZMod p := if cBit then w jStar else 0
    obtain ⟨T, hTU'', hTsum⟩ := hhit U'' hU''_card (w jStar - shift - sumS a)
    let u : Fin n → Bool := fun j => if j = jStar then cBit else decide (j ∈ T)
    refine ⟨u, ?_⟩
    have hjStar_not_U'' : jStar ∉ U'' := fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hjStar_not_T : jStar ∉ T := fun h => hjStar_not_U'' (hTU'' h)
    have hU''_sub_U : U'' ⊆ U :=
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hT_sub_U : T ⊆ U := hTU''.trans hU''_sub_U
    have hUsum : (∑ j ∈ U, if u j then w j else 0) = w jStar - sumS a := by
      rw [← Finset.add_sum_erase U _ hjStarU]
      have h1 : (if u jStar then w jStar else 0) = shift := by simp [u, shift]
      rw [h1]
      have h2 : (∑ j ∈ U.erase jStar, if u j then w j else 0) = ∑ j ∈ T, w j := by
        have heq : (∑ j ∈ U.erase jStar, if u j then w j else 0) =
            ∑ j ∈ U.erase jStar, if j ∈ T then w j else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
          simp [u, hne]
        rw [heq, ← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · exact fun h => h.2
        · intro hjT
          exact ⟨⟨fun h => hjStar_not_T (h ▸ hjT), hT_sub_U hjT⟩, hjT⟩
      rw [h2, hTsum]
      ring
    -- Evaluate `savickyZakWS` on `(a, u)`: lands at `jStar ∉ S`, returning `u jStar = cBit = !valB`
    have hsumA : (∑ i : Fin n, if (if i ∈ S then a i else u i) then w i else 0) = w jStar := by
      rw [hsum_split a u, hUsum]; ring
    have hevA : savickyZakWS n p (List.ofFn fun i : Fin n => if i ∈ S then a i else u i) = cBit := by
      rw [heval_at _ jStar hsumA]
      have hjStarS : jStar ∉ S := (Finset.mem_sdiff.mp hjStarU).2
      simp [hjStarS, u]
    -- Evaluate `savickyZakWS` on `(b, u)`: lands at `targetB`, returning `valB`
    have hsumB : (∑ i : Fin n, if (if i ∈ S then b i else u i) then w i else 0) = targetB := by
      rw [hsum_split b u, hUsum]
      dsimp only [targetB, δ]
      ring
    have hevB : savickyZakWS n p (List.ofFn fun i : Fin n => if i ∈ S then b i else u i) = valB := by
      dsimp only [savickyZakWS, valB]
      have hmodB : savickyZakWeightedSum n p (List.ofFn fun i : Fin n => if i ∈ S then b i else u i) =
          targetB.val := by
        have h1 := savickyZakWeightedSum_ofFn (p := p) (fun i : Fin n => if i ∈ S then b i else u i)
        rw [hsumB] at h1
        have hval := congrArg ZMod.val h1
        have hlt : savickyZakWeightedSum n p (List.ofFn fun i : Fin n => if i ∈ S then b i else u i) < p :=
          Nat.mod_lt _ hp.pos
        rw [ZMod.val_natCast_of_lt hlt] at hval
        exact hval
      rw [hmodB]
      by_cases h1 : 1 ≤ targetB.val ∧ targetB.val ≤ n
      · rw [dite_eq_left_of_eq_true (eq_true h1)]
        simp only [h1]
        let idxB : Fin n := ⟨targetB.val - 1, by omega⟩
        have hidxB_w : w idxB = targetB := by
          dsimp only [w, idxB]
          have heq : targetB.val - 1 + 1 = targetB.val := by omega
          rw [heq, ZMod.natCast_zmod_val]
        change OracleCircuit.lookup (List.ofFn fun i : Fin n => if i ∈ S then b i else u i) idxB.val =
          if idxB ∈ S then b idxB else false
        rw [lookup_ofFn _ idxB]
        by_cases hS : idxB ∈ S
        · simp [hS]
        · simp only [hS, ↓reduceIte]
          have hne_jStar : idxB ≠ jStar := fun h => htb_ne (hidxB_w.symm.trans (congrArg w h))
          have hnot_T : idxB ∉ T := fun hT =>
            (Finset.mem_filter.mp (hTU'' hT)).2 hidxB_w
          simp [u, hne_jStar, hnot_T]
      · simp [h1]
    rw [hevA, hevB]
    dsimp only [cBit]
    cases valB <;> decide

/-- **Unconditional `(n, o(n))`-Strong Two-Dependence of `explicitSavickyZakFn n`:**
For every `n : Nat`, `explicitSavickyZakFn n` is `(n, szDepParam n)`-Strongly-Two-Dependent. -/
theorem explicitSavickyZakFn_stronglyTwoDependent (n : Nat) :
    IsStronglyTwoDependent n (szDepParam n) (explicitSavickyZakFn n) := by
  by_cases hsmall : n < szDepParam n
  · unfold IsStronglyTwoDependent
    have hnot : ¬ szDepParam n ≤ n := by omega
    simp [hnot]
  · have hnp := nextPrimeAbove_spec n
    have hres : szReserve (nextPrimeAbove n) ≤ n := by
      dsimp only [szDepParam] at hsmall; omega
    have hmix := savickyZakWS_isKMixed hnp.1 hnp.2.1 hres
    have hr2 : 2 ≤ n - szReserve (nextPrimeAbove n) := by
      dsimp only [szDepParam] at hsmall; omega
    have hrn : n - szReserve (nextPrimeAbove n) ≤ n := Nat.sub_le _ _
    have hstd := isKMixed_implies_isStronglyTwoDependent hr2 hrn hmix
    have hk_eq : n - (n - szReserve (nextPrimeAbove n)) + 2 = szDepParam n := by
      dsimp only [szDepParam]; omega
    rwa [hk_eq] at hstd

/-- **Explicit `o(n)` Growth Rate of `szDepParam n` (`O(n^{2/3})`):**
For every positive rational ratio `ε_num / ε_den` (`1 ≤ ε_num`, `1 ≤ ε_den`), there exists an
explicit threshold `N₀` such that `ε_den * szDepParam n ≤ ε_num * n` for all `n ≥ N₀`. -/
theorem szDepParam_is_little_o {ε_num ε_den : Nat} (hnum : 1 ≤ ε_num) (hden : 1 ≤ ε_den) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ε_den * szDepParam n ≤ ε_num * n := by
  -- Use `natCubeRootCeil p ≤ q_bound` where `q_bound^3 ≥ 2n + 2`, so `(q_bound - 1)^3 < 2n + 2`
  let C : Nat := 200 * ε_den
  let N₀ : Nat := C ^ 3 + 1000
  refine ⟨N₀, fun n hn => ?_⟩
  have hp := nextPrimeAbove_spec n
  let p := nextPrimeAbove n
  let q := max 4 (natCubeRootCeil p)
  have hp_le : p ≤ 2 * (n + 1) := hp.2.2
  have hq_cube : (q - 1) ^ 3 ≤ 2 * (n + 1) + 64 := by
    dsimp only [q]
    rcases le_total 4 (natCubeRootCeil p) with h4 | h4
    · rw [max_eq_right h4]
      have hlt := natCubeRootCeil_pred_cube_lt (m := p) (by have := hp.1.pos; omega)
      omega
    · rw [max_eq_left h4]; omega
  -- From `N₀ ≤ n` and `C = 200 * ε_den`, prove `25 * ε_den * q^2 ≤ n`
  have hC_ge : 200 ≤ C := by dsimp only [C]; omega
  have hn_big : C ^ 3 ≤ n := by dsimp only [N₀] at hn; omega
  have hq_le : 25 * ε_den * q ^ 2 ≤ n := by
    by_cases hqC : q ≤ C
    · calc
        25 * ε_den * q ^ 2 ≤ C * q ^ 2 := by
          apply Nat.mul_le_mul_right; dsimp only [C]; omega
        _ ≤ C * C ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hqC 2)
        _ = C ^ 3 := by ring
        _ ≤ n := hn_big
    · have hq_gt : 200 < q := by omega
      have hq3_le : q ^ 3 ≤ 2 * (q - 1) ^ 3 := by
        let t := q - 1
        have hq1 : q = t + 1 := by omega
        have ht : 10 ≤ t := by omega
        have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
          have h3 : (t + 1) ^ 3 = t ^ 3 + 3 * t ^ 2 + 3 * t + 1 := by ring
          have h2 : 3 * t ^ 2 + 3 * t + 1 ≤ t ^ 3 := by nlinarith
          omega
        change q ^ 3 ≤ 2 * t ^ 3
        rw [hq1]
        exact hstep
      have h3n : 2 * (n + 1) + 64 ≤ 3 * n := by
        have : 1000 ≤ n := by dsimp only [N₀] at hn; omega
        omega
      have hq3_6n : q ^ 3 ≤ 6 * n := by omega
      have hCq2 : 200 * ε_den * q ^ 2 ≤ q ^ 3 := by
        have h1 : C < q := by omega
        calc
          200 * ε_den * q ^ 2 = C * q ^ 2 := rfl
          _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
          _ = q ^ 3 := by ring
      have h8q : 8 * (25 * ε_den * q ^ 2) = 200 * ε_den * q ^ 2 := by ring
      omega
  have hsz : szDepParam n = 12 * q ^ 2 + 4 := by
    dsimp only [szDepParam, szReserve, q, p]
  have hq2_ge : 16 ≤ q ^ 2 := by
    have : 4 ≤ q := le_max_left _ _
    nlinarith
  have h1 : ε_den * szDepParam n ≤ 25 * ε_den * q ^ 2 := by
    rw [hsz]
    nlinarith
  have h2 : n ≤ ε_num * n := Nat.le_mul_of_pos_left n hnum
  omega

/-! ## Section 5: Executable Small-`n` Witnesses -/

/-- Explicit minimal `4`-variable `Two-Dependent` Boolean function (truth table bitmask `1650`,
since no `3`-variable Boolean function is `Two-Dependent`). -/
def twoDep4Fn (z : Word) : Bool :=
  let b0 := if OracleCircuit.lookup z 0 then 1 else 0
  let b1 := if OracleCircuit.lookup z 1 then 2 else 0
  let b2 := if OracleCircuit.lookup z 2 then 4 else 0
  let b3 := if OracleCircuit.lookup z 3 then 8 else 0
  Nat.testBit 1650 (b0 + b1 + b2 + b3)

/-- Concrete executable proof that `twoDep4Fn` is `Two-Dependent` on `n = 4` variables. -/
theorem twoDep4Fn_isTwoDependent : IsTwoDependent 4 twoDep4Fn := by
  intro i j hij hj4 p₁ p₂ hne
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
    all_goals first
      | exact absurd rfl hne
      | exact ⟨[false, false], rfl, by decide⟩
      | exact ⟨[false, true], rfl, by decide⟩
      | exact ⟨[true, false], rfl, by decide⟩

/-- Concrete executable evaluation witness for `savickyZakWS 4 5`:
on `[true, false, true, false]`, weighted sum is `(1 + 3) % 5 = 4`, selecting bit `3` (`false`);
on `[true, true, false, false]`, weighted sum is `(1 + 2) % 5 = 3`, selecting bit `2` (`false`);
on `[true, false, false, false]`, weighted sum is `1 % 5 = 1`, selecting bit `0` (`true`). -/
theorem savickyZakWS_concrete_witness :
    savickyZakWS 4 5 [true, false, true, false] = false ∧
    savickyZakWS 4 5 [true, true, false, false] = false ∧
    savickyZakWS 4 5 [true, false, false, false] = true := by
  decide

/-! ## Section 6: Static Propagation, Gate Depth, and Single-Pass Batch Elimination -/

/-- Empty partial assignment leaving all `n` variables free (`none`). -/
def PartialAssign.empty (n : Nat) : PartialAssign n := fun _ => none

/-- Predicate asserting that gate `g` reads wire `w` on either its left or right pin. -/
def gateReads (g : B2Gate) (w : Nat) : Prop :=
  g.lhs = w ∨ g.rhs = w

instance (g : B2Gate) (w : Nat) : Decidable (gateReads g w) :=
  inferInstanceAs (Decidable (g.lhs = w ∨ g.rhs = w))

/-- Finset of gate indices `j : Fin C.gates.length` whose gate reads wire `w` (`OUT_C(w)`). -/
def gateConsumers (C : B2Circuit) (w : Nat) : Finset (Fin C.gates.length) :=
  Finset.univ.filter fun j => gateReads (C.gates[j.val]'j.isLt) w

/-- Exact equality `(gateConsumers C w).card = gateRefCount C w`. -/
theorem card_gateConsumers_eq_gateRefCount (C : B2Circuit) (w : Nat) :
    (gateConsumers C w).card = gateRefCount C w := by
  dsimp only [gateConsumers, gateRefCount, gateReads]
  have haux : ∀ gs : List B2Gate,
      (Finset.univ.filter fun j : Fin gs.length =>
        (gs.get j).lhs = w ∨ (gs.get j).rhs = w).card =
      (gs.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g rest ih =>
        rw [List.filter_cons]
        let S0 : Finset (Fin (g :: rest).length) :=
          if g.lhs = w ∨ g.rhs = w then {0} else ∅
        let S1 : Finset (Fin (g :: rest).length) :=
          (Finset.univ.filter fun j : Fin rest.length =>
            (rest.get j).lhs = w ∨ (rest.get j).rhs = w).image Fin.succ
        have hsplit : (Finset.univ.filter fun j : Fin (g :: rest).length =>
            ((g :: rest).get j).lhs = w ∨ ((g :: rest).get j).rhs = w) = S0 ∪ S1 := by
          ext x
          cases x using Fin.cases with
          | zero =>
              by_cases hg : g.lhs = w ∨ g.rhs = w <;> simp [S0, S1, hg]
          | succ y =>
              by_cases hg : g.lhs = w ∨ g.rhs = w <;> simp [S0, S1, hg]
        have hdisj : Disjoint S0 S1 := by
          dsimp only [S0, S1]
          split_ifs
          · simp
          · exact Finset.disjoint_empty_left _
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (Fin.succ_injective _), ih]
        dsimp only [S0]
        by_cases hg : g.lhs = w ∨ g.rhs = w
        · simp [hg]; omega
        · simp [hg]
  exact haux C.gates

/-- Value of wire `w` when evaluating `C` on input word `z`. -/
def wireVal (C : B2Circuit) (z : Word) (w : Nat) : Bool :=
  OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w

/-- On an input wire `w < C.varCount` (`z.length = C.varCount`), `wireVal C z w = lookup z w`. -/
theorem wireVal_input {C : B2Circuit} {z : Word} (hz : z.length = C.varCount)
    {w : Nat} (hw : w < C.varCount) :
    wireVal C z w = OracleCircuit.lookup z w := by
  dsimp only [wireVal]
  rw [evalB2Gates_prefix C.gates (padInput C.varCount z) (by rw [padInput_length]; exact hw),
    padInput_eq_self hz]

/-- On a gate wire `C.varCount + k` (`k < C.gates.length`), `wireVal` evaluates gate `k`. -/
theorem wireVal_gate {C : B2Circuit} (hwf : C.WellFormed) (z : Word)
    {k : Nat} (hk : k < C.gates.length) :
    wireVal C z (C.varCount + k) =
      (C.gates[k]'hk).op.eval
        (wireVal C z (C.gates[k]'hk).lhs)
        (wireVal C z (C.gates[k]'hk).rhs) := by
  dsimp only [wireVal]
  have hsp : C.gates = (C.gates.take k ++ [C.gates[k]'hk]) ++ C.gates.drop (k + 1) := by
    have h1 := List.take_append_drop k C.gates
    rw [List.drop_eq_getElem_cons hk] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  let p := evalB2Gates (C.gates.take k) (padInput C.varCount z)
  have hp_len : p.length = C.varCount + k := by
    dsimp only [p]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hk)]
  have hpref : ∀ w < C.varCount + k,
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w =
        OracleCircuit.lookup p w := by
    intro w hw
    have h1 : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
    conv_lhs => rw [h1, evalB2Gates_append]
    exact evalB2Gates_prefix _ _ (by rw [hp_len]; exact hw)
  have hgl : (C.gates[k]'hk).lhs < C.varCount + k := by simpa using (hwf.2 ⟨k, hk⟩).1
  have hgr : (C.gates[k]'hk).rhs < C.varCount + k := by simpa using (hwf.2 ⟨k, hk⟩).2
  rw [hpref _ hgl, hpref _ hgr]
  conv_lhs => rw [hsp, evalB2Gates_append]
  rw [evalB2Gates_prefix _ _ (by
    rw [evalB2Gates_append, evalB2Gates_length, evalB2Gates_length, padInput_length,
      List.length_take_of_le (Nat.le_of_lt hk), List.length_singleton]; omega)]
  rw [evalB2Gates_append]
  change OracleCircuit.lookup (p ++ [(C.gates[k]'hk).op.eval
    (OracleCircuit.lookup p (C.gates[k]'hk).lhs)
    (OracleCircuit.lookup p (C.gates[k]'hk).rhs)]) (C.varCount + k) = _
  rw [lookup_append_singleton_eq hp_len]

/-- Circuit evaluation expressed directly via `wireVal`. -/
theorem eval_eq_wireVal_out (C : B2Circuit) (z : Word) :
    C.eval z = match C.out with
      | .const b => b
      | .wire w neg => xor (wireVal C z w) neg := by
  dsimp only [B2Circuit.eval, wireVal]
  cases C.out <;> rfl

/-- If `(op.fixLeft a).isConst = true`, then `op.eval a b = op.eval a false` for all `b`. -/
theorem eval_eq_of_fixLeft_isConst (op : B2Op) (a b : Bool)
    (h : (op.fixLeft a).isConst = true) :
    op.eval a b = op.eval a false := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- If `(op.fixRight b).isConst = true`, then `op.eval a b = op.eval false b` for all `a`. -/
theorem eval_eq_of_fixRight_isConst (op : B2Op) (a b : Bool)
    (h : (op.fixRight b).isConst = true) :
    op.eval a b = op.eval false b := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- If fixing the left input of `op` to `a` is non-constant, `op.eval a b = xor b (op.eval a false)`. -/
theorem eval_eq_xor_of_fixLeft_not_isConst (op : B2Op) (a b : Bool)
    (h : (op.fixLeft a).isConst = false) :
    op.eval a b = xor b (op.eval a false) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- If fixing the right input of `op` to `b` is non-constant, `op.eval a b = xor a (op.eval false b)`. -/
theorem eval_eq_xor_of_fixRight_not_isConst (op : B2Op) (a b : Bool)
    (h : (op.fixRight b).isConst = false) :
    op.eval a b = xor a (op.eval false b) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- `B2Op.flipLeft` preserves membership in `U_2`. -/
theorem B2Op.flipLeft_isU2 {op : B2Op} (h : op.isU2 = true) : op.flipLeft.isU2 = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- `B2Op.flipRight` preserves membership in `U_2`. -/
theorem B2Op.flipRight_isU2 {op : B2Op} (h : op.isU2 = true) : op.flipRight.isU2 = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- `B2Op.fixLeft` always yields a `U_2` operation. -/
theorem B2Op.fixLeft_isU2 (op : B2Op) (c : Bool) : (op.fixLeft c).isU2 = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> decide

/-- `B2Op.fixRight` always yields a `U_2` operation. -/
theorem B2Op.fixRight_isU2 (op : B2Op) (c : Bool) : (op.fixRight c).isU2 = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> decide

/-- `B2Op.constOp` always yields a degenerate `U_2` operation. -/
theorem B2Op.constOp_isU2_and_deg (c : Bool) :
    (B2Op.constOp c).isU2 = true ∧ (B2Op.constOp c).isDegenerate = true := by
  cases c <;> decide

/-- Absorb optional input negations `(negL, negR)` directly into a `B2Op`. -/
def applyPinNegs (op : B2Op) (negL negR : Bool) : B2Op :=
  let op1 := if negL then op.flipLeft else op
  if negR then op1.flipRight else op1

/-- `applyPinNegs` preserves `isU2 = true`. -/
theorem applyPinNegs_isU2 {op : B2Op} (h : op.isU2 = true) (negL negR : Bool) :
    (applyPinNegs op negL negR).isU2 = true := by
  dsimp only [applyPinNegs]
  have h1 : (if negL then op.flipLeft else op).isU2 = true := by
    cases negL
    · exact h
    · exact B2Op.flipLeft_isU2 h
  cases negR
  · exact h1
  · exact B2Op.flipRight_isU2 h1

/-- Evaluation of `applyPinNegs` negates inputs according to `(negL, negR)`. -/
@[simp] theorem eval_applyPinNegs (op : B2Op) (negL negR a b : Bool) :
    (applyPinNegs op negL negR).eval a b = op.eval (xor a negL) (xor b negR) := by
  cases negL <;> cases negR <;> simp [applyPinNegs]

/-- Compile a surviving gate `op` whose resolved left and right inputs are `B2Out`s `(rL, rR)`,
using free wire `dummy` on any constant-folded pin (making that compiled gate degenerate). -/
def compileGateWithOuts (op : B2Op) (rL rR : B2Out) (dummy : Nat) : B2Gate :=
  match rL, rR with
  | .wire wL nL, .wire wR nR => ⟨applyPinNegs op nL nR, wL, wR⟩
  | .const a, .wire wR nR =>
      let op1 := if nR then op.flipRight else op
      ⟨op1.fixLeft a, dummy, wR⟩
  | .wire wL nL, .const b =>
      let op1 := if nL then op.flipLeft else op
      ⟨op1.fixRight b, wL, dummy⟩
  | .const a, .const b => ⟨.constOp (op.eval a b), dummy, dummy⟩

/-- `compileGateWithOuts` always preserves `isU2 = true`. -/
theorem compileGateWithOuts_isU2 {op : B2Op} (h : op.isU2 = true) (rL rR : B2Out) (dummy : Nat) :
    (compileGateWithOuts op rL rR dummy).op.isU2 = true := by
  cases rL <;> cases rR <;> dsimp only [compileGateWithOuts]
  · exact (B2Op.constOp_isU2_and_deg _).1
  · exact B2Op.fixLeft_isU2 _ _
  · exact B2Op.fixRight_isU2 _ _
  · exact applyPinNegs_isU2 h _ _

/-- Static constant propagation on wire `w` of circuit `C` under partial assignment `θ`. -/
def propWire (C : B2Circuit) (θ : PartialAssign C.varCount) (w : Nat) : Option Bool :=
  if hw : w < C.varCount then
    θ ⟨w, hw⟩
  else if hlt : w - C.varCount < C.gates.length then
    if _hwf : (C.gates[w - C.varCount]'hlt).lhs < w ∧ (C.gates[w - C.varCount]'hlt).rhs < w then
      let g := C.gates[w - C.varCount]'hlt
      match propWire C θ g.lhs, propWire C θ g.rhs with
      | some a, some b => some (g.op.eval a b)
      | some a, none => if (g.op.fixLeft a).isConst then some (g.op.eval a false) else none
      | none, some b => if (g.op.fixRight b).isConst then some (g.op.eval false b) else none
      | none, none => none
    else none
  else none
termination_by w
decreasing_by
  · exact _hwf.1
  · exact _hwf.2

/-- Soundness of `propWire`: if `propWire C θ w = some c`, then `wireVal C (θ.complete u) w = c`
for every completion `u : Fin C.varCount → Bool`. -/
theorem propWire_sound {C : B2Circuit} (hwf : C.WellFormed) (θ : PartialAssign C.varCount)
    (u : Fin C.varCount → Bool) :
    ∀ w c, propWire C θ w = some c → wireVal C (θ.complete u) w = c := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro c hprop
      unfold propWire at hprop
      by_cases hw : w < C.varCount
      · simp only [hw, ↓reduceDIte] at hprop
        rw [wireVal_input (PartialAssign.complete_length θ u) hw,
          PartialAssign.lookup_complete θ u ⟨w, hw⟩, hprop]
        rfl
      · simp only [hw, ↓reduceDIte] at hprop
        by_cases hlt : w - C.varCount < C.gates.length
        · simp only [hlt, ↓reduceDIte] at hprop
          have hkw : (C.gates[w - C.varCount]'hlt).lhs < w ∧
              (C.gates[w - C.varCount]'hlt).rhs < w := by
            have h : (C.gates[w - C.varCount]'hlt).lhs < C.varCount + (w - C.varCount) ∧
                (C.gates[w - C.varCount]'hlt).rhs < C.varCount + (w - C.varCount) := by
              simpa using hwf.2 ⟨w - C.varCount, hlt⟩
            exact ⟨by omega, by omega⟩
          simp only [hkw, and_self, ↓reduceDIte] at hprop
          let k := w - C.varCount
          let g := C.gates[k]'hlt
          have hwk : w = C.varCount + k := by omega
          rw [hwk, wireVal_gate hwf (θ.complete u) hlt]
          cases hlv : propWire C θ g.lhs with
          | some a =>
              cases hrv : propWire C θ g.rhs with
              | some b =>
                  rw [hlv, hrv] at hprop
                  injection hprop with hc
                  rw [ih g.lhs hkw.1 a hlv, ih g.rhs hkw.2 b hrv, ← hc]
              | none =>
                  rw [hlv, hrv] at hprop; dsimp only at hprop
                  split_ifs at hprop with hconst
                  injection hprop with hc
                  rw [ih g.lhs hkw.1 a hlv, ← hc]
                  exact eval_eq_of_fixLeft_isConst g.op a _ hconst
          | none =>
              cases hrv : propWire C θ g.rhs with
              | some b =>
                  rw [hlv, hrv] at hprop; dsimp only at hprop
                  split_ifs at hprop with hconst
                  injection hprop with hc
                  rw [ih g.rhs hkw.2 b hrv, ← hc]
                  exact eval_eq_of_fixRight_isConst g.op _ b hconst
              | none => rw [hlv, hrv] at hprop; cases hprop
        · simp [hlt] at hprop

/-- `propWire` on a gate `C.varCount + k` simplifies cleanly in terms of its two input wires. -/
theorem propWire_gate {C : B2Circuit} (hwf : C.WellFormed) (θ : PartialAssign C.varCount)
    {k : Nat} (hk : k < C.gates.length) :
    let g := C.gates[k]'hk
    propWire C θ (C.varCount + k) =
      match propWire C θ g.lhs, propWire C θ g.rhs with
      | some a, some b => some (g.op.eval a b)
      | some a, none => if (g.op.fixLeft a).isConst then some (g.op.eval a false) else none
      | none, some b => if (g.op.fixRight b).isConst then some (g.op.eval false b) else none
      | none, none => none := by
  intro g
  conv_lhs => unfold propWire
  have h1 : ¬ (C.varCount + k < C.varCount) := by omega
  have hkw : (C.gates[k]'hk).lhs < C.varCount + k ∧ (C.gates[k]'hk).rhs < C.varCount + k := by
    simpa using hwf.2 ⟨k, hk⟩
  simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hk, hkw, and_self, g]

/-- Monotonicity of `propWire`: extending `θ₁` to `θ₂` preserves all constant-propagated wires. -/
theorem propWire_mono {C : B2Circuit} (hwf : C.WellFormed)
    {θ₁ θ₂ : PartialAssign C.varCount}
    (hext : ∀ v c, θ₁ v = some c → θ₂ v = some c) :
    ∀ w < C.varCount + C.gates.length, ∀ c,
      propWire C θ₁ w = some c → propWire C θ₂ w = some c := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro hw c hp1
      by_cases hwin : w < C.varCount
      · unfold propWire at hp1 ⊢
        simp only [hwin, ↓reduceDIte] at hp1 ⊢
        exact hext ⟨w, hwin⟩ c hp1
      · have hk : w - C.varCount < C.gates.length := by omega
        have hwk : w = C.varCount + (w - C.varCount) := by omega
        rw [hwk] at hp1 ⊢
        rw [propWire_gate hwf θ₁ hk] at hp1
        rw [propWire_gate hwf θ₂ hk]
        have hgw : (C.gates[w - C.varCount]'hk).lhs < w ∧
            (C.gates[w - C.varCount]'hk).rhs < w := by
          have h : (C.gates[w - C.varCount]'hk).lhs < C.varCount + (w - C.varCount) ∧
              (C.gates[w - C.varCount]'hk).rhs < C.varCount + (w - C.varCount) := by
            simpa using hwf.2 ⟨w - C.varCount, hk⟩
          exact ⟨by omega, by omega⟩
        cases hpl : propWire C θ₁ (C.gates[w - C.varCount]'hk).lhs with
        | some a =>
            rw [ih _ hgw.1 (by omega) a hpl]
            cases hpr : propWire C θ₁ (C.gates[w - C.varCount]'hk).rhs with
            | some b =>
                rw [ih _ hgw.2 (by omega) b hpr]; rw [hpl, hpr] at hp1; exact hp1
            | none =>
                rw [hpl, hpr] at hp1; dsimp only at hp1
                split_ifs at hp1 with hfc
                injection hp1 with hc
                cases hpr2 : propWire C θ₂ (C.gates[w - C.varCount]'hk).rhs with
                | none => simp only [hfc, ↓reduceIte, hc]
                | some b =>
                    dsimp only; rw [← hc]
                    exact congrArg some (eval_eq_of_fixLeft_isConst _ a b hfc)
        | none =>
            cases hpr : propWire C θ₁ (C.gates[w - C.varCount]'hk).rhs with
            | some b =>
                rw [ih _ hgw.2 (by omega) b hpr]; rw [hpl, hpr] at hp1; dsimp only at hp1
                split_ifs at hp1 with hfc
                injection hp1 with hc
                cases hpl2 : propWire C θ₂ (C.gates[w - C.varCount]'hk).lhs with
                | none => simp only [hfc, ↓reduceIte, hc]
                | some a =>
                    dsimp only; rw [← hc]
                    exact congrArg some (eval_eq_of_fixRight_isConst _ a b hfc)
            | none => rw [hpl, hpr] at hp1; cases hp1

/-- Whether there exists an unblocked path from input variable `x` to wire `w` under `θ`. -/
def reachesUnblocked (C : B2Circuit) (θ : PartialAssign C.varCount) (x : Nat) (w : Nat) : Bool :=
  if (propWire C θ w).isSome then
    false
  else if w < C.varCount then
    decide (w = x)
  else if hlt : w - C.varCount < C.gates.length then
    if _hwf : (C.gates[w - C.varCount]'hlt).lhs < w ∧ (C.gates[w - C.varCount]'hlt).rhs < w then
      reachesUnblocked C θ x (C.gates[w - C.varCount]'hlt).lhs ||
      reachesUnblocked C θ x (C.gates[w - C.varCount]'hlt).rhs
    else false
  else false
termination_by w
decreasing_by
  · exact _hwf.1
  · exact _hwf.2

/-- Cut-blocking independence: if `reachesUnblocked C θ x w = false`, then `wireVal C (θ.complete u) w`
does not depend on `u x`. -/
theorem wireVal_indep_of_not_reachesUnblocked {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (x : Fin C.varCount)
    (u₁ u₂ : Fin C.varCount → Bool) (hagree : ∀ y, y ≠ x → u₁ y = u₂ y) :
    ∀ w < C.varCount + C.gates.length,
      reachesUnblocked C θ x.val w = false →
      wireVal C (θ.complete u₁) w = wireVal C (θ.complete u₂) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro hw hnr
      cases hp : propWire C θ w with
      | some c =>
          rw [propWire_sound hwf θ u₁ w c hp, propWire_sound hwf θ u₂ w c hp]
      | none =>
          unfold reachesUnblocked at hnr
          simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hnr
          by_cases hwin : w < C.varCount
          · simp only [hwin, ↓reduceIte, decide_eq_false_iff_not] at hnr
            rw [wireVal_input (PartialAssign.complete_length θ u₁) hwin,
              wireVal_input (PartialAssign.complete_length θ u₂) hwin,
              PartialAssign.lookup_complete θ u₁ ⟨w, hwin⟩,
              PartialAssign.lookup_complete θ u₂ ⟨w, hwin⟩]
            have hne : (⟨w, hwin⟩ : Fin C.varCount) ≠ x := fun h => hnr (congrArg Fin.val h)
            rw [hagree ⟨w, hwin⟩ hne]
          · simp only [hwin, ↓reduceIte] at hnr
            have hlt : w - C.varCount < C.gates.length := by omega
            have hkw : (C.gates[w - C.varCount]'hlt).lhs < w ∧
                (C.gates[w - C.varCount]'hlt).rhs < w := by
              have h : (C.gates[w - C.varCount]'hlt).lhs < C.varCount + (w - C.varCount) ∧
                  (C.gates[w - C.varCount]'hlt).rhs < C.varCount + (w - C.varCount) := by
                simpa using hwf.2 ⟨w - C.varCount, hlt⟩
              exact ⟨by omega, by omega⟩
            simp only [hlt, hkw, and_self, ↓reduceDIte, Bool.or_eq_false_iff] at hnr
            have hwk : w = C.varCount + (w - C.varCount) := by omega
            rw [hwk, wireVal_gate hwf _ hlt, wireVal_gate hwf _ hlt,
              ih _ hkw.1 (Nat.lt_trans hkw.1 hw) hnr.1,
              ih _ hkw.2 (Nat.lt_trans hkw.2 hw) hnr.2]

/-- Set of input variables in the fanin cone `IN_C(w)` of wire `w`. -/
def faninVars (C : B2Circuit) (w : Nat) : Finset (Fin C.varCount) :=
  if hw : w < C.varCount then
    {⟨w, hw⟩}
  else if hlt : w - C.varCount < C.gates.length then
    if _hwf : (C.gates[w - C.varCount]'hlt).lhs < w ∧ (C.gates[w - C.varCount]'hlt).rhs < w then
      faninVars C (C.gates[w - C.varCount]'hlt).lhs ∪
      faninVars C (C.gates[w - C.varCount]'hlt).rhs
    else ∅
  else ∅
termination_by w
decreasing_by
  · exact _hwf.1
  · exact _hwf.2

/-- Evaluating `wireVal C z w` depends ONLY on input coordinates in `faninVars C w`. -/
theorem wireVal_eq_of_agree_faninVars {C : B2Circuit} (hwf : C.WellFormed)
    {z₁ z₂ : Word} (hz₁ : z₁.length = C.varCount) (hz₂ : z₂.length = C.varCount) :
    ∀ w < C.varCount + C.gates.length,
      (∀ v ∈ faninVars C w, OracleCircuit.lookup z₁ v.val = OracleCircuit.lookup z₂ v.val) →
      wireVal C z₁ w = wireVal C z₂ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro hw hag
      by_cases hwin : w < C.varCount
      · rw [wireVal_input hz₁ hwin, wireVal_input hz₂ hwin]
        apply hag ⟨w, hwin⟩
        unfold faninVars; simp [hwin]
      · have hk : w - C.varCount < C.gates.length := by omega
        have hkw : (C.gates[w - C.varCount]'hk).lhs < w ∧
            (C.gates[w - C.varCount]'hk).rhs < w := by
          have h : (C.gates[w - C.varCount]'hk).lhs < C.varCount + (w - C.varCount) ∧
              (C.gates[w - C.varCount]'hk).rhs < C.varCount + (w - C.varCount) := by
            simpa using hwf.2 ⟨w - C.varCount, hk⟩
          exact ⟨by omega, by omega⟩
        have hfv : faninVars C w =
            faninVars C (C.gates[w - C.varCount]'hk).lhs ∪
            faninVars C (C.gates[w - C.varCount]'hk).rhs := by
          conv_lhs => unfold faninVars
          simp only [hwin, hk, hkw, and_self, ↓reduceDIte]
        have hwk : w = C.varCount + (w - C.varCount) := by omega
        rw [hwk, wireVal_gate hwf z₁ hk, wireVal_gate hwf z₂ hk]
        rw [ih _ hkw.1 (by omega) (fun v hv => hag v (hfv ▸ Finset.mem_union_left _ hv)),
          ih _ hkw.2 (by omega) (fun v hv => hag v (hfv ▸ Finset.mem_union_right _ hv))]

/-- Fixing all variables in `faninVars C w` to their values in `z` makes `propWire` evaluate to
`some (wireVal C z w)`. -/
theorem propWire_eq_some_of_faninVars_fixed {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (z : Word) (hz : z.length = C.varCount) :
    ∀ w < C.varCount + C.gates.length,
      (∀ v ∈ faninVars C w, θ v = some (OracleCircuit.lookup z v.val)) →
      propWire C θ w = some (wireVal C z w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro hw hfix
      by_cases hwin : w < C.varCount
      · rw [wireVal_input hz hwin]
        unfold propWire; simp only [hwin, ↓reduceDIte]
        apply hfix ⟨w, hwin⟩
        unfold faninVars; simp [hwin]
      · have hk : w - C.varCount < C.gates.length := by omega
        have hkw : (C.gates[w - C.varCount]'hk).lhs < w ∧
            (C.gates[w - C.varCount]'hk).rhs < w := by
          have h : (C.gates[w - C.varCount]'hk).lhs < C.varCount + (w - C.varCount) ∧
              (C.gates[w - C.varCount]'hk).rhs < C.varCount + (w - C.varCount) := by
            simpa using hwf.2 ⟨w - C.varCount, hk⟩
          exact ⟨by omega, by omega⟩
        have hfv : faninVars C w =
            faninVars C (C.gates[w - C.varCount]'hk).lhs ∪
            faninVars C (C.gates[w - C.varCount]'hk).rhs := by
          conv_lhs => unfold faninVars
          simp only [hwin, hk, hkw, and_self, ↓reduceDIte]
        have hwk : w = C.varCount + (w - C.varCount) := by omega
        rw [hwk, propWire_gate hwf θ hk, wireVal_gate hwf z hk]
        rw [ih _ hkw.1 (by omega) (fun v hv => hfix v (hfv ▸ Finset.mem_union_left _ hv)),
          ih _ hkw.2 (by omega) (fun v hv => hfix v (hfv ▸ Finset.mem_union_right _ hv))]

/-- Longest-path distance from gate `j` to any sink gate in `C` (`Depth_C(v)` in Iwama–Morizumi). -/
def gateDistToOut (C : B2Circuit) (j : Nat) : Nat :=
  if _hj : j < C.gates.length then
    ((List.range C.gates.length).filterMap fun k =>
      if hk : k < C.gates.length then
        if _hjk : j < k ∧ gateReads (C.gates[k]'hk) (C.varCount + j) then
          some (gateDistToOut C k + 1)
        else none
      else none).foldl max 0
  else 0
termination_by C.gates.length - j
decreasing_by omega

private theorem foldl_max_ge_init (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
      dsimp only [List.foldl]
      exact Nat.le_trans (Nat.le_max_left init a) (ih (max init a))

private theorem foldl_max_ge_mem {l : List Nat} {x : Nat} (hx : x ∈ l) (init : Nat) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
      dsimp only [List.foldl]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init as _)
      · exact ih hmem _

private theorem foldl_max_mem_of_pos {l : List Nat} (hpos : 0 < l.foldl max 0) :
    l.foldl max 0 ∈ l := by
  have haux : ∀ (xs : List Nat) (init : Nat),
      xs.foldl max init = init ∨ xs.foldl max init ∈ xs := by
    intro xs
    induction xs with
    | nil => intro init; exact Or.inl rfl
    | cons a as ih =>
        intro init
        dsimp only [List.foldl]
        rcases ih (max init a) with heq | hmem
        · by_cases hle : init ≤ a
          · rw [Nat.max_eq_right hle] at heq
            exact Or.inr (by rw [Nat.max_eq_right hle, heq]; exact List.mem_cons_self)
          · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)] at heq
            exact Or.inl (by rw [Nat.max_eq_left (Nat.le_of_not_ge hle), heq])
        · exact Or.inr (List.mem_cons_of_mem a hmem)
  rcases haux l 0 with h0 | hmem
  · omega
  · exact hmem

/-- If gate `k` reads gate `j` (`j < k < C.gates.length`), then `gateDistToOut C k + 1 ≤ gateDistToOut C j`. -/
theorem gateDistToOut_ge_succ_of_reads {C : B2Circuit} {j k : Nat}
    (hjk : j < k) (hk : k < C.gates.length)
    (hreads : gateReads (C.gates[k]'hk) (C.varCount + j)) :
    gateDistToOut C k + 1 ≤ gateDistToOut C j := by
  have hj : j < C.gates.length := Nat.lt_trans hjk hk
  conv_rhs => unfold gateDistToOut
  simp only [hj, ↓reduceDIte]
  apply foldl_max_ge_mem
  rw [List.mem_filterMap]
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  simp only [hk, hjk, hreads, and_self, ↓reduceDIte]

/-- If `0 < gateDistToOut C j`, then some consumer gate `k > j` attains `gateDistToOut C k + 1 = gateDistToOut C j`. -/
theorem gateDistToOut_pos_exists_child {C : B2Circuit} {j : Nat}
    (hj : j < C.gates.length) (hpos : 0 < gateDistToOut C j) :
    ∃ (k : Nat) (hk : k < C.gates.length),
      j < k ∧ gateReads (C.gates[k]'hk) (C.varCount + j) ∧
      gateDistToOut C k + 1 = gateDistToOut C j := by
  have hpos' : 0 < ((List.range C.gates.length).filterMap fun k =>
      if hk : k < C.gates.length then
        if _hjk : j < k ∧ gateReads (C.gates[k]'hk) (C.varCount + j) then
          some (gateDistToOut C k + 1)
        else none
      else none).foldl max 0 := by
    unfold gateDistToOut at hpos
    simpa only [hj, ↓reduceDIte] using hpos
  have hmem := foldl_max_mem_of_pos hpos'
  rw [List.mem_filterMap] at hmem
  obtain ⟨k, hk_mem, hsome⟩ := hmem
  have hk : k < C.gates.length := List.mem_range.mp hk_mem
  simp only [hk, ↓reduceDIte] at hsome
  by_cases hcond : j < k ∧ gateReads (C.gates[k]'hk) (C.varCount + j)
  · simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq] at hsome
    refine ⟨k, hk, hcond.1, hcond.2, ?_⟩
    conv_rhs => unfold gateDistToOut
    simp only [hj, ↓reduceDIte]
    exact hsome
  · simp only [hcond, ↓reduceDIte] at hsome; cases hsome

/-- Every nonempty circuit has a maximum gate-to-output distance `D` attained by some gate `j`. -/
theorem exists_max_gateDistToOut {C : B2Circuit} (hpos : 0 < C.gates.length) :
    ∃ D : Nat, (∀ m < C.gates.length, gateDistToOut C m ≤ D) ∧
      ∃ j < C.gates.length, gateDistToOut C j = D := by
  let S : Finset (Fin C.gates.length) := Finset.univ
  have hne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj_max⟩ := S.exists_max_image (fun i : Fin C.gates.length => gateDistToOut C i.val) hne
  exact ⟨gateDistToOut C j.val, fun m hm => hj_max ⟨m, hm⟩ (Finset.mem_univ _), j.val, j.isLt, rfl⟩

/-- Both input wires of any max-depth gate (`gateDistToOut C j = D`) are input variables `< C.varCount`. -/
theorem maxDepth_gate_inputs_are_vars {C : B2Circuit} (hwf : C.WellFormed) {D j : Nat}
    (hmax : ∀ m < C.gates.length, gateDistToOut C m ≤ D)
    (hj : j < C.gates.length) (hD : gateDistToOut C j = D) :
    (C.gates[j]'hj).lhs < C.varCount ∧ (C.gates[j]'hj).rhs < C.varCount := by
  have hjw : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j := by
    simpa using hwf.2 ⟨j, hj⟩
  constructor
  · by_contra hge
    let u := (C.gates[j]'hj).lhs - C.varCount
    have huj : u < j := by omega
    have hu : u < C.gates.length := Nat.lt_trans huj hj
    have hge_d := gateDistToOut_ge_succ_of_reads huj hj (Or.inl (by omega))
    have hle_d := hmax u hu
    omega
  · by_contra hge
    let u := (C.gates[j]'hj).rhs - C.varCount
    have huj : u < j := by omega
    have hu : u < C.gates.length := Nat.lt_trans huj hj
    have hge_d := gateDistToOut_ge_succ_of_reads huj hj (Or.inr (by omega))
    have hle_d := hmax u hu
    omega

/-- Any max-depth gate `j` with `0 < gateRefCount C (C.varCount + j)` feeds a gate `k` at depth
`D - 1`, and any gate `u` feeding `k` is itself a max-depth gate (`gateDistToOut C u = D`). -/
theorem maxDepth_gate_child_and_sibling {C : B2Circuit} (hwf : C.WellFormed) {D j : Nat}
    (hmax : ∀ m < C.gates.length, gateDistToOut C m ≤ D)
    (hj : j < C.gates.length) (hD : gateDistToOut C j = D)
    (href : 0 < gateRefCount C (C.varCount + j)) :
    ∃ (k : Nat) (hk : k < C.gates.length),
      j < k ∧ gateReads (C.gates[k]'hk) (C.varCount + j) ∧
      gateDistToOut C k + 1 = D ∧
      ∀ (u : Nat) (hu : u < C.gates.length),
        gateReads (C.gates[k]'hk) (C.varCount + u) →
        gateDistToOut C u = D ∧
        (C.gates[u]'hu).lhs < C.varCount ∧ (C.gates[u]'hu).rhs < C.varCount := by
  have hc_pos : 0 < (gateConsumers C (C.varCount + j)).card := by
    rw [card_gateConsumers_eq_gateRefCount]; exact href
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hc_pos
  have hr0 : gateReads (C.gates[k0.val]'k0.isLt) (C.varCount + j) := (Finset.mem_filter.mp hk0).2
  have hjk0 : j < k0.val := by
    have h : (C.gates[k0.val]'k0.isLt).lhs < C.varCount + k0.val ∧
        (C.gates[k0.val]'k0.isLt).rhs < C.varCount + k0.val := by simpa using hwf.2 k0
    rcases hr0 with hl | hr <;> omega
  have hD_pos : 0 < gateDistToOut C j := by
    have := gateDistToOut_ge_succ_of_reads hjk0 k0.isLt hr0; omega
  obtain ⟨k, hk, hjk, hrk, hdk⟩ := gateDistToOut_pos_exists_child hj hD_pos
  refine ⟨k, hk, hjk, hrk, hdk.trans hD, ?_⟩
  intro u hu hru
  have huk : u < k := by
    have h : (C.gates[k]'hk).lhs < C.varCount + k ∧
        (C.gates[k]'hk).rhs < C.varCount + k := by simpa using hwf.2 ⟨k, hk⟩
    rcases hru with hl | hr <;> omega
  have hge := gateDistToOut_ge_succ_of_reads huk hk hru
  have hle := hmax u hu
  have huD : gateDistToOut C u = D := by omega
  exact ⟨huD, maxDepth_gate_inputs_are_vars hwf hmax hu huD⟩

/-- Number of surviving gates (indices `i < j` not in `R`). -/
def keepIdx (C : B2Circuit) (R : Finset (Fin C.gates.length)) (j : Nat) : Nat :=
  ((List.range j).filter fun i =>
    if hi : i < C.gates.length then decide (⟨i, hi⟩ ∉ R) else false).length

/-- Monotonicity of `keepIdx` on surviving indices: if `i < j` and `i ∉ R`, `keepIdx i < keepIdx j`. -/
theorem keepIdx_lt_of_lt_not_mem {C : B2Circuit} (R : Finset (Fin C.gates.length))
    {i j : Nat} (hij : i < j) (hi : i < C.gates.length) (hni : ⟨i, hi⟩ ∉ R) :
    keepIdx C R i < keepIdx C R j := by
  dsimp only [keepIdx]
  have hsp : List.range j = List.range i ++ i :: (List.range j).drop (i + 1) := by
    have h1 := List.take_append_drop i (List.range j)
    rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hij),
      List.drop_eq_getElem_cons (by simp; exact hij)] at h1
    simpa [List.getElem_range] using h1.symm
  rw [hsp, List.filter_append, List.length_append, List.filter_cons]
  simp only [hi, hni, not_false_eq_true, decide_true, ↓reduceDIte, ↓reduceIte, List.length_cons]
  omega

/-- `keepIdx C R C.gates.length + R.card = C.gates.length`. -/
theorem keepIdx_end_add_card (C : B2Circuit) (R : Finset (Fin C.gates.length)) :
    keepIdx C R C.gates.length + R.card = C.gates.length := by
  dsimp only [keepIdx]
  have hcard : ((List.range C.gates.length).filter fun i =>
      if hi : i < C.gates.length then decide (⟨i, hi⟩ ∉ R) else false).length =
      (Finset.univ.filter fun j : Fin C.gates.length => j ∉ R).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    have hinj : Function.Injective (fun j : Fin C.gates.length => j.val) := Fin.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1; ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hpred⟩
      simp only [hx, ↓reduceDIte, decide_eq_true_eq] at hpred
      exact ⟨⟨x, hx⟩, hpred, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, by simp [j.isLt, hj]⟩
  rw [hcard]
  have hcompl : (Finset.univ.filter fun j : Fin C.gates.length => j ∉ R) = Finset.univ \ R := by
    ext j; simp
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : R.card ≤ C.gates.length := by
    have := Finset.card_le_univ R; rwa [Fintype.card_fin] at this
  omega

/-- Single-pass wire resolver for batch elimination `(θ, R)`. -/
def resolveWire (C : B2Circuit) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (w : Nat) : B2Out :=
  if hw : w < C.varCount then
    match θ ⟨w, hw⟩ with
    | some b => .const b
    | none => .wire w false
  else if hlt : w - C.varCount < C.gates.length then
    let j := w - C.varCount
    if ⟨j, hlt⟩ ∉ R then
      .wire (C.varCount + keepIdx C R j) false
    else
      match propWire C θ w with
      | some c => .const c
      | none =>
          if _hwf : (C.gates[j]'hlt).lhs < w ∧ (C.gates[j]'hlt).rhs < w then
            let g := C.gates[j]'hlt
            match propWire C θ g.lhs, propWire C θ g.rhs with
            | some a, _ => (resolveWire C θ R g.rhs).applyNeg (g.op.eval a false)
            | none, some b => (resolveWire C θ R g.lhs).applyNeg (g.op.eval false b)
            | none, none => .const false
          else .const false
  else .const false
termination_by w
decreasing_by
  · exact _hwf.2
  · exact _hwf.1

/-- Compile a circuit `C` in one pass under `(θ, R)` keeping `varCount = C.varCount` and dropping
every gate in `R`. -/
def compileElim (C : B2Circuit) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (dummy : Nat) : B2Circuit :=
  let newGates := (List.range C.gates.length).filterMap fun j =>
    if hj : j < C.gates.length then
      if ⟨j, hj⟩ ∉ R then
        let g := C.gates[j]'hj
        some (compileGateWithOuts g.op (resolveWire C θ R g.lhs) (resolveWire C θ R g.rhs) dummy)
      else none
    else none
  let newOut := match C.out with
    | .const c => .const c
    | .wire w neg => (resolveWire C θ R w).applyNeg neg
  ⟨C.varCount, newGates, newOut⟩

private theorem compileElim_prefix_length (C : B2Circuit) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (dummy k : Nat) :
    ((List.range k).filterMap fun j =>
      if hj : j < C.gates.length then
        if ⟨j, hj⟩ ∉ R then
          let g := C.gates[j]'hj
          some (compileGateWithOuts g.op (resolveWire C θ R g.lhs)
            (resolveWire C θ R g.rhs) dummy)
        else none
      else none).length = keepIdx C R k := by
  dsimp only [keepIdx]
  induction (List.range k) with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : a < C.gates.length
      · by_cases hni : ⟨a, ha⟩ ∉ R
        · simp only [ha, hni, not_false_eq_true, decide_true, ↓reduceDIte, ↓reduceIte,
            List.length_cons, ih]
        · simp only [ha, hni, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, ih]
      · simp only [ha, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, ih]

/-- `compileElim` has exact gate count `C.gates.length - R.card`. -/
theorem compileElim_size (C : B2Circuit) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (dummy : Nat) :
    (compileElim C θ R dummy).size + R.card = C.gates.length := by
  dsimp only [B2Circuit.size, compileElim]
  rw [compileElim_prefix_length]
  exact keepIdx_end_add_card C R

/-- `compileElim` preserves `IsU2`. -/
theorem compileElim_isU2 {C : B2Circuit} (hu : C.IsU2) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (dummy : Nat) :
    (compileElim C θ R dummy).IsU2 := by
  intro g hg
  dsimp only [compileElim] at hg
  rw [List.mem_filterMap] at hg
  obtain ⟨j, _, hsome⟩ := hg
  by_cases hj : j < C.gates.length
  · simp only [hj, ↓reduceDIte] at hsome
    by_cases hni : ⟨j, hj⟩ ∉ R
    · simp only [hni, not_false_eq_true, ↓reduceIte] at hsome
      injection hsome with hEq; subst hEq
      exact compileGateWithOuts_isU2 (hu _ (List.getElem_mem hj)) _ _ _
    · simp only [hni, ↓reduceIte] at hsome; cases hsome
  · simp only [hj, ↓reduceDIte] at hsome; cases hsome

/-- Unified wire-source invariant for `resolveWire`: if `resolveWire C θ R w = .wire idx neg`,
then `idx` comes from either an unfixed input variable `v` or a surviving gate `j ∉ R`. -/
private theorem resolveWire_wire_inv {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (R : Finset (Fin C.gates.length))
    (P : Nat → Prop)
    (hP_in : ∀ w (hw : w < C.varCount), θ ⟨w, hw⟩ = none → P w)
    (hP_gate : ∀ j (hj : j < C.gates.length), ⟨j, hj⟩ ∉ R → P (C.varCount + keepIdx C R j)) :
    ∀ w < C.varCount + C.gates.length, ∀ idx neg,
      resolveWire C θ R w = .wire idx neg → P idx := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro hw idx neg hres
      unfold resolveWire at hres
      by_cases hwin : w < C.varCount
      · simp only [hwin, ↓reduceDIte] at hres
        cases hθ : θ ⟨w, hwin⟩ with
        | some b => rw [hθ] at hres; cases hres
        | none => rw [hθ] at hres; injection hres with hi; exact hi ▸ hP_in w hwin hθ
      · simp only [hwin, ↓reduceDIte] at hres
        have hj : w - C.varCount < C.gates.length := by omega
        simp only [hj, ↓reduceDIte] at hres
        by_cases hni : ⟨w - C.varCount, hj⟩ ∉ R
        · simp only [hni, not_false_eq_true, ↓reduceIte] at hres; injection hres with hi
          exact hi ▸ hP_gate (w - C.varCount) hj hni
        · simp only [hni, ↓reduceIte] at hres
          cases hp : propWire C θ w with
          | some c => rw [hp] at hres; cases hres
          | none =>
              rw [hp] at hres
              have hgw : (C.gates[w - C.varCount]'hj).lhs < w ∧
                  (C.gates[w - C.varCount]'hj).rhs < w := by
                have h : (C.gates[w - C.varCount]'hj).lhs < C.varCount + (w - C.varCount) ∧
                    (C.gates[w - C.varCount]'hj).rhs < C.varCount + (w - C.varCount) := by
                  simpa using hwf.2 ⟨w - C.varCount, hj⟩
                exact ⟨by omega, by omega⟩
              simp only [hgw, and_self, ↓reduceDIte] at hres
              cases hpl : propWire C θ (C.gates[w - C.varCount]'hj).lhs with
              | some a =>
                  rw [hpl] at hres
                  cases hr : resolveWire C θ R (C.gates[w - C.varCount]'hj).rhs with
                  | const c => rw [hr] at hres; cases hres
                  | wire i' n' =>
                      rw [hr] at hres; injection hres with hi
                      exact ih _ hgw.2 (by omega) idx n' (by rw [← hi]; exact hr)
              | none =>
                  rw [hpl] at hres
                  cases hpr : propWire C θ (C.gates[w - C.varCount]'hj).rhs with
                  | some b =>
                      rw [hpr] at hres
                      cases hl : resolveWire C θ R (C.gates[w - C.varCount]'hj).lhs with
                      | const c => rw [hl] at hres; cases hres
                      | wire i' n' =>
                          rw [hl] at hres; injection hres with hi
                          exact ih _ hgw.1 (by omega) idx n' (by rw [← hi]; exact hl)
                  | none => rw [hpr] at hres; cases hres

/-- Any wire returned by `resolveWire C θ R w` is strictly below `C.varCount + keepIdx C R k`
whenever `w < C.varCount + k` (`k ≤ C.gates.length`). -/
theorem resolveWire_bound {C : B2Circuit} (hwf : C.WellFormed) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) :
    ∀ w k, k ≤ C.gates.length → w < C.varCount + k →
      ∀ idx neg, resolveWire C θ R w = .wire idx neg → idx < C.varCount + keepIdx C R k := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro k hk hwk idx neg hres
      unfold resolveWire at hres
      by_cases hwin : w < C.varCount
      · simp only [hwin, ↓reduceDIte] at hres
        cases hθ : θ ⟨w, hwin⟩ <;> rw [hθ] at hres
        · injection hres with hi; omega
        · cases hres
      · simp only [hwin, ↓reduceDIte] at hres
        have hj : w - C.varCount < C.gates.length := by omega
        simp only [hj, ↓reduceDIte] at hres
        by_cases hni : ⟨w - C.varCount, hj⟩ ∉ R
        · simp only [hni, not_false_eq_true, ↓reduceIte] at hres; injection hres with hi
          have hlt := keepIdx_lt_of_lt_not_mem R (by omega : w - C.varCount < k) hj hni; omega
        · simp only [hni, ↓reduceIte] at hres
          cases hp : propWire C θ w with
          | some c => rw [hp] at hres; cases hres
          | none =>
              rw [hp] at hres
              have hgw : (C.gates[w - C.varCount]'hj).lhs < w ∧
                  (C.gates[w - C.varCount]'hj).rhs < w := by
                have h : (C.gates[w - C.varCount]'hj).lhs < C.varCount + (w - C.varCount) ∧
                    (C.gates[w - C.varCount]'hj).rhs < C.varCount + (w - C.varCount) := by
                  simpa using hwf.2 ⟨w - C.varCount, hj⟩
                exact ⟨by omega, by omega⟩
              simp only [hgw, and_self, ↓reduceDIte] at hres
              cases hpl : propWire C θ (C.gates[w - C.varCount]'hj).lhs with
              | some a =>
                  rw [hpl] at hres
                  cases hr : resolveWire C θ R (C.gates[w - C.varCount]'hj).rhs with
                  | const c => rw [hr] at hres; cases hres
                  | wire i' n' =>
                      rw [hr] at hres; injection hres with hi
                      exact ih _ hgw.2 k hk (by omega) idx n' (by rw [← hi]; exact hr)
              | none =>
                  rw [hpl] at hres
                  cases hpr : propWire C θ (C.gates[w - C.varCount]'hj).rhs with
                  | some b =>
                      rw [hpr] at hres
                      cases hl : resolveWire C θ R (C.gates[w - C.varCount]'hj).lhs with
                      | const c => rw [hl] at hres; cases hres
                      | wire i' n' =>
                          rw [hl] at hres; injection hres with hi
                          exact ih _ hgw.1 k hk (by omega) idx n' (by rw [← hi]; exact hl)
                  | none => rw [hpr] at hres; cases hres

/-- `resolveWire` NEVER emits `.wire v _` for any fixed variable `v` (`(θ v).isSome = true`). -/
theorem resolveWire_ne_fixed {C : B2Circuit} (hwf : C.WellFormed) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (x : Fin C.varCount) (hx : (θ x).isSome = true) :
    ∀ w < C.varCount + C.gates.length, ∀ neg, resolveWire C θ R w ≠ .wire x.val neg := by
  intro w hw neg hres
  have hne : x.val ≠ x.val := resolveWire_wire_inv hwf θ R (fun u => u ≠ x.val)
    (fun v hv hθ heq => by
      have hfin : (⟨v, hv⟩ : Fin C.varCount) = x := Fin.ext heq
      rw [hfin] at hθ; rw [hθ] at hx; cases hx)
    (fun _ _ _ => by omega) w hw x.val neg hres
  exact hne rfl

/-- If `v < C.varCount` is free and NO gate in `R` reading `v` is a bypass gate, then NO wire
`w ≠ v` ever resolves to `.wire v _`. -/
theorem resolveWire_ne_wire_of_no_bypass {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (R : Finset (Fin C.gates.length))
    {v : Nat} (hv : v < C.varCount)
    (hnb : ∀ j ∈ R, gateReads (C.gates[j.val]'j.isLt) v →
      (propWire C θ (C.varCount + j.val)).isSome = true ∨
      (propWire C θ (C.gates[j.val]'j.isLt).lhs = none ∧
       propWire C θ (C.gates[j.val]'j.isLt).rhs = none)) :
    ∀ w < C.varCount + C.gates.length, w ≠ v → ∀ neg, resolveWire C θ R w ≠ .wire v neg := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro hw hwv neg hres
      unfold resolveWire at hres
      by_cases hwin : w < C.varCount
      · simp only [hwin, ↓reduceDIte] at hres
        cases hθ : θ ⟨w, hwin⟩ with
        | some b => rw [hθ] at hres; cases hres
        | none => rw [hθ] at hres; injection hres with hi; exact hwv hi
      · simp only [hwin, ↓reduceDIte] at hres
        have hj : w - C.varCount < C.gates.length := by omega
        simp only [hj, ↓reduceDIte] at hres
        by_cases hni : ⟨w - C.varCount, hj⟩ ∉ R
        · simp only [hni, not_false_eq_true, ↓reduceIte] at hres; injection hres with hi; omega
        · have hjR : (⟨w - C.varCount, hj⟩ : Fin C.gates.length) ∈ R := by
            by_contra hc; exact hni hc
          simp only [hni, ↓reduceIte] at hres
          cases hp : propWire C θ w with
          | some c => rw [hp] at hres; cases hres
          | none =>
              rw [hp] at hres
              have hgw : (C.gates[w - C.varCount]'hj).lhs < w ∧
                  (C.gates[w - C.varCount]'hj).rhs < w := by
                have h : (C.gates[w - C.varCount]'hj).lhs < C.varCount + (w - C.varCount) ∧
                    (C.gates[w - C.varCount]'hj).rhs < C.varCount + (w - C.varCount) := by
                  simpa using hwf.2 ⟨w - C.varCount, hj⟩
                exact ⟨by omega, by omega⟩
              simp only [hgw, and_self, ↓reduceDIte] at hres
              have hwk : C.varCount + (w - C.varCount) = w := by omega
              cases hpl : propWire C θ (C.gates[w - C.varCount]'hj).lhs with
              | some a =>
                  rw [hpl] at hres
                  have hr_ne : (C.gates[w - C.varCount]'hj).rhs ≠ v := by
                    intro heq
                    rcases hnb ⟨w - C.varCount, hj⟩ hjR (Or.inr heq) with hps | ⟨hln, _⟩
                    · rw [hwk, hp] at hps; cases hps
                    · rw [hpl] at hln; cases hln
                  cases hr : resolveWire C θ R (C.gates[w - C.varCount]'hj).rhs with
                  | const c => rw [hr] at hres; cases hres
                  | wire i' n' =>
                      rw [hr] at hres; injection hres with hi
                      exact ih _ hgw.2 (by omega) hr_ne n' (hi ▸ hr)
              | none =>
                  rw [hpl] at hres
                  cases hpr : propWire C θ (C.gates[w - C.varCount]'hj).rhs with
                  | some b =>
                      rw [hpr] at hres
                      have hl_ne : (C.gates[w - C.varCount]'hj).lhs ≠ v := by
                        intro heq
                        rcases hnb ⟨w - C.varCount, hj⟩ hjR (Or.inl heq) with hps | ⟨_, hrn⟩
                        · rw [hwk, hp] at hps; cases hps
                        · rw [hpr] at hrn; cases hrn
                      cases hl : resolveWire C θ R (C.gates[w - C.varCount]'hj).lhs with
                      | const c => rw [hl] at hres; cases hres
                      | wire i' n' =>
                          rw [hl] at hres; injection hres with hi
                          exact ih _ hgw.1 (by omega) hl_ne n' (hi ▸ hl)
                  | none => rw [hpr] at hres; cases hres

/-- `compileElim` preserves `WellFormed` whenever `dummy < C.varCount`. -/
theorem compileElim_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (R : Finset (Fin C.gates.length))
    {dummy : Nat} (hd : dummy < C.varCount) :
    (compileElim C θ R dummy).WellFormed := by
  have hsz : (compileElim C θ R dummy).gates.length = keepIdx C R C.gates.length :=
    compileElim_prefix_length C θ R dummy C.gates.length
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [compileElim]
    cases ho : C.out with
    | const c => rfl
    | wire w neg =>
        dsimp only
        have hw : w < C.varCount + C.gates.length := by
          have h := hwf.1; rw [ho] at h; exact of_decide_eq_true h
        cases hr : resolveWire C θ R w with
        | const c => rfl
        | wire idx n' =>
            dsimp only [B2Out.applyNeg, B2Out.valid]
            rw [decide_eq_true_eq, show ((List.range C.gates.length).filterMap _).length =
              keepIdx C R C.gates.length from hsz]
            exact resolveWire_bound hwf θ R w C.gates.length (Nat.le_refl _) hw idx n' hr
  · intro i hi
    let fGate : Nat → Option B2Gate := fun j =>
      if hj : j < C.gates.length then
        if ⟨j, hj⟩ ∉ R then
          let g := C.gates[j]'hj
          some (compileGateWithOuts g.op (resolveWire C θ R g.lhs)
            (resolveWire C θ R g.rhs) dummy)
        else none
      else none
    have haux : ∀ k ≤ C.gates.length,
        ∀ m (hm : m < ((List.range k).filterMap fGate).length),
        let l := (List.range k).filterMap fGate
        (l[m]'hm).lhs < C.varCount + m ∧ (l[m]'hm).rhs < C.varCount + m := by
      intro k
      induction k with
      | zero => intro _ m hm; simp at hm
      | succ k ih =>
          intro hk m hm
          have hklt : k < C.gates.length := by omega
          let pfx := (List.range k).filterMap fGate
          let nxt := (List.range (k + 1)).filterMap fGate
          have hpfx_len : pfx.length = keepIdx C R k :=
            compileElim_prefix_length C θ R dummy k
          have hl_eq : nxt = pfx ++ ([k].filterMap fGate) := by
            dsimp only [nxt, pfx]; rw [List.range_succ, List.filterMap_append]
          by_cases hni : ⟨k, hklt⟩ ∉ R
          · have hfg : fGate k = some (compileGateWithOuts (C.gates[k]'hklt).op
                (resolveWire C θ R (C.gates[k]'hklt).lhs)
                (resolveWire C θ R (C.gates[k]'hklt).rhs) dummy) := by
              dsimp only [fGate]; simp only [hklt, hni, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
            have hstep : nxt = pfx ++ [compileGateWithOuts (C.gates[k]'hklt).op
                  (resolveWire C θ R (C.gates[k]'hklt).lhs)
                  (resolveWire C θ R (C.gates[k]'hklt).rhs) dummy] := by
              rw [hl_eq, List.filterMap_cons, hfg]; rfl
            by_cases hmlt : m < pfx.length
            · have hge : nxt[m]'hm = pfx[m]'hmlt := by
                rw [List.getElem_eq_iff, hstep, List.getElem?_append_left hmlt,
                  List.getElem?_eq_getElem hmlt]
              change (nxt[m]'hm).lhs < C.varCount + m ∧ (nxt[m]'hm).rhs < C.varCount + m
              rw [hge]; exact ih (Nat.le_of_lt hklt) m hmlt
            · have hm_eq : m = pfx.length := by
                have hm' : m < nxt.length := hm
                rw [hstep, List.length_append, List.length_singleton] at hm'; omega
              have hge : nxt[m]'hm =
                  compileGateWithOuts (C.gates[k]'hklt).op
                    (resolveWire C θ R (C.gates[k]'hklt).lhs)
                    (resolveWire C θ R (C.gates[k]'hklt).rhs) dummy := by
                rw [List.getElem_eq_iff, hstep, List.getElem?_append_right (Nat.le_of_not_lt hmlt),
                  hm_eq, Nat.sub_self]; rfl
              change (nxt[m]'hm).lhs < C.varCount + m ∧ (nxt[m]'hm).rhs < C.varCount + m
              rw [hge, hm_eq, hpfx_len]
              have hkw : (C.gates[k]'hklt).lhs < C.varCount + k ∧
                  (C.gates[k]'hklt).rhs < C.varCount + k := by simpa using hwf.2 ⟨k, hklt⟩
              cases hrl : resolveWire C θ R (C.gates[k]'hklt).lhs <;>
                cases hrr : resolveWire C θ R (C.gates[k]'hklt).rhs <;>
                dsimp only [compileGateWithOuts]
              · exact ⟨by omega, by omega⟩
              · rename_i a idx n'
                exact ⟨by omega, resolveWire_bound hwf θ R _ k (Nat.le_of_lt hklt) hkw.2 idx n' hrr⟩
              · rename_i idx n' b
                exact ⟨resolveWire_bound hwf θ R _ k (Nat.le_of_lt hklt) hkw.1 idx n' hrl, by omega⟩
              · rename_i iL nL iR nR
                exact ⟨resolveWire_bound hwf θ R _ k (Nat.le_of_lt hklt) hkw.1 iL nL hrl,
                  resolveWire_bound hwf θ R _ k (Nat.le_of_lt hklt) hkw.2 iR nR hrr⟩
          · have hfg : fGate k = none := by
              dsimp only [fGate]; simp only [hklt, hni, ↓reduceDIte, ↓reduceIte]
            have hstep : nxt = pfx := by rw [hl_eq, List.filterMap_cons, hfg]; simp
            have hmlt : m < pfx.length := hstep ▸ hm
            have hge : nxt[m]'hm = pfx[m]'hmlt := by simp only [hstep]
            change (nxt[m]'hm).lhs < C.varCount + m ∧ (nxt[m]'hm).rhs < C.varCount + m
            rw [hge]; exact ih (Nat.le_of_lt hklt) m hmlt
    exact haux C.gates.length (Nat.le_refl _) i hi

/-- No gate in `compileElim` reads any fixed variable `x`, nor does its output read `x`. -/
theorem compileElim_no_fixed_pin {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (R : Finset (Fin C.gates.length))
    {dummy : Nat} {hd_lt : dummy < C.varCount} (hd : θ ⟨dummy, hd_lt⟩ = none)
    {x : Fin C.varCount} (hx : (θ x).isSome = true) :
    (∀ g ∈ (compileElim C θ R dummy).gates, g.lhs ≠ x.val ∧ g.rhs ≠ x.val) ∧
    (∀ neg, (compileElim C θ R dummy).out ≠ .wire x.val neg) := by
  have hdx : dummy ≠ x.val := by
    intro heq
    have hfin : (⟨dummy, hd_lt⟩ : Fin C.varCount) = x := Fin.ext heq
    rw [hfin] at hd; rw [hd] at hx; cases hx
  constructor
  · intro g hg
    dsimp only [compileElim] at hg
    rw [List.mem_filterMap] at hg
    obtain ⟨j, _, hsome⟩ := hg
    by_cases hj : j < C.gates.length
    · simp only [hj, ↓reduceDIte] at hsome
      by_cases hni : ⟨j, hj⟩ ∉ R
      · simp only [hni, not_false_eq_true, ↓reduceIte] at hsome
        injection hsome with hEq; subst hEq
        have hkw : (C.gates[j]'hj).lhs < C.varCount + j ∧
            (C.gates[j]'hj).rhs < C.varCount + j := by simpa using hwf.2 ⟨j, hj⟩
        cases hrl : resolveWire C θ R (C.gates[j]'hj).lhs <;>
          cases hrr : resolveWire C θ R (C.gates[j]'hj).rhs <;>
          dsimp only [compileGateWithOuts]
        · exact ⟨hdx, hdx⟩
        · rename_i a iR nR
          exact ⟨hdx, fun h => resolveWire_ne_fixed hwf θ R x hx (C.gates[j]'hj).rhs
            (by omega) nR (by rw [← h]; exact hrr)⟩
        · rename_i iL nL b
          exact ⟨fun h => resolveWire_ne_fixed hwf θ R x hx (C.gates[j]'hj).lhs
            (by omega) nL (by rw [← h]; exact hrl), hdx⟩
        · rename_i iL nL iR nR
          exact ⟨fun h => resolveWire_ne_fixed hwf θ R x hx (C.gates[j]'hj).lhs
              (by omega) nL (by rw [← h]; exact hrl),
            fun h => resolveWire_ne_fixed hwf θ R x hx (C.gates[j]'hj).rhs
              (by omega) nR (by rw [← h]; exact hrr)⟩
      · simp only [hni, ↓reduceIte] at hsome; cases hsome
    · simp only [hj, ↓reduceDIte] at hsome; cases hsome
  · intro neg hout
    dsimp only [compileElim] at hout
    cases ho : C.out with
    | const c => rw [ho] at hout; cases hout
    | wire w nw =>
        rw [ho] at hout; dsimp only at hout
        have hw : w < C.varCount + C.gates.length := by
          have h := hwf.1; rw [ho] at h; exact of_decide_eq_true h
        cases hr : resolveWire C θ R w with
        | const c => rw [hr] at hout; cases hout
        | wire idx n' =>
            rw [hr] at hout; dsimp only [B2Out.applyNeg] at hout
            injection hout with hi
            exact resolveWire_ne_fixed hwf θ R x hx w hw n' (by rw [← hi]; exact hr)

/-- Predicate asserting that every gate `j ∈ R` which is neither killed nor bypassed (a dead gate)
is not the circuit output and every consumer of `j` is in `R` and killed under `θ`. -/
def DeadGatesValid (C : B2Circuit) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) : Prop :=
  ∀ j ∈ R,
    propWire C θ (C.varCount + j.val) = none →
    propWire C θ (C.gates[j.val]'j.isLt).lhs = none →
    propWire C θ (C.gates[j.val]'j.isLt).rhs = none →
    (∀ neg, C.out ≠ .wire (C.varCount + j.val) neg) ∧
    (∀ m : Fin C.gates.length, gateReads (C.gates[m.val]'m.isLt) (C.varCount + j.val) →
      m ∈ R ∧ (propWire C θ (C.varCount + m.val)).isSome = true)

private def isLiveWire (C : B2Circuit) (θ : PartialAssign C.varCount)
    (R : Finset (Fin C.gates.length)) (w : Nat) : Prop :=
  ∀ hj : w - C.varCount < C.gates.length, C.varCount ≤ w →
    (⟨w - C.varCount, hj⟩ : Fin C.gates.length) ∈ R →
    propWire C θ w ≠ none ∨
    propWire C θ (C.gates[w - C.varCount]'hj).lhs ≠ none ∨
    propWire C θ (C.gates[w - C.varCount]'hj).rhs ≠ none

private def evalOutAt (D : B2Circuit) (z : Word) : B2Out → Bool
  | .const c => c
  | .wire idx neg => xor (wireVal D z idx) neg

private theorem evalOutAt_applyNeg (D : B2Circuit) (z : Word) (o : B2Out) (neg : Bool) :
    evalOutAt D z (o.applyNeg neg) = xor (evalOutAt D z o) neg := by
  cases o with
  | const c => rfl
  | wire idx s =>
      dsimp only [B2Out.applyNeg, evalOutAt]
      cases wireVal D z idx <;> cases s <;> cases neg <;> rfl

/-- Semantic soundness of `compileElim`: on every completion `z = θ.complete u`, `compileElim`
computes the exact same Boolean value as `C`. -/
theorem compileElim_eval {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (R : Finset (Fin C.gates.length))
    {dummy : Nat} (hd : dummy < C.varCount)
    (hdead : DeadGatesValid C θ R) (u : Fin C.varCount → Bool) :
    (compileElim C θ R dummy).eval (θ.complete u) = C.eval (θ.complete u) := by
  let D := compileElim C θ R dummy
  let z := θ.complete u
  have hz : z.length = C.varCount := PartialAssign.complete_length θ u
  have hwfD : D.WellFormed := compileElim_wellFormed hwf θ R hd
  have hgate_at : ∀ (j : Nat) (hj : j < C.gates.length) (hni : ⟨j, hj⟩ ∉ R),
      ∃ hkj : keepIdx C R j < D.gates.length,
        D.gates[keepIdx C R j]'hkj =
          compileGateWithOuts (C.gates[j]'hj).op
            (resolveWire C θ R (C.gates[j]'hj).lhs)
            (resolveWire C θ R (C.gates[j]'hj).rhs) dummy := by
    intro j hj hni
    have hsp : List.range C.gates.length =
        List.range j ++ j :: (List.range C.gates.length).drop (j + 1) := by
      have h1 := List.take_append_drop j (List.range C.gates.length)
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hj),
        List.drop_eq_getElem_cons (by simp; exact hj)] at h1
      simpa [List.getElem_range] using h1.symm
    have hD_eq : D.gates =
        ((List.range j).filterMap fun i =>
          if hi : i < C.gates.length then
            if ⟨i, hi⟩ ∉ R then
              let g := C.gates[i]'hi
              some (compileGateWithOuts g.op (resolveWire C θ R g.lhs)
                (resolveWire C θ R g.rhs) dummy)
            else none
          else none) ++
        compileGateWithOuts (C.gates[j]'hj).op
          (resolveWire C θ R (C.gates[j]'hj).lhs)
          (resolveWire C θ R (C.gates[j]'hj).rhs) dummy ::
        (((List.range C.gates.length).drop (j + 1)).filterMap fun i =>
          if hi : i < C.gates.length then
            if ⟨i, hi⟩ ∉ R then
              let g := C.gates[i]'hi
              some (compileGateWithOuts g.op (resolveWire C θ R g.lhs)
                (resolveWire C θ R g.rhs) dummy)
            else none
          else none) := by
      dsimp only [D, compileElim]
      conv_lhs => rw [hsp]
      rw [List.filterMap_append, List.filterMap_cons]
      simp only [hj, ↓reduceDIte, hni, not_false_eq_true, ↓reduceIte]
    have hpfx := compileElim_prefix_length C θ R dummy j
    have hkj : keepIdx C R j < D.gates.length := by rw [hD_eq, List.length_append, hpfx]; simp
    refine ⟨hkj, ?_⟩
    rw [List.getElem_eq_iff, hD_eq, List.getElem?_append_right (by rw [hpfx]), hpfx, Nat.sub_self]
    rfl
  have hinput_live_of_not_R : ∀ (m : Fin C.gates.length) (v : Nat),
      gateReads (C.gates[m.val]'m.isLt) v → m ∉ R → isLiveWire C θ R v := by
    intro m v hrm hnm hv_lt hv_ge hv_R
    by_contra hnone; push Not at hnone
    have hveq : C.varCount + (v - C.varCount) = v := by omega
    exact hnm ((hdead ⟨v - C.varCount, hv_lt⟩ hv_R (hveq.symm ▸ hnone.1)
      hnone.2.1 hnone.2.2).2 m (hveq.symm ▸ hrm)).1
  have hinput_live_of_none : ∀ (m : Fin C.gates.length) (v : Nat),
      gateReads (C.gates[m.val]'m.isLt) v →
      propWire C θ (C.varCount + m.val) = none → isLiveWire C θ R v := by
    intro m v hrm hpm hv_lt hv_ge hv_R
    by_contra hnone; push Not at hnone
    have hveq : C.varCount + (v - C.varCount) = v := by omega
    have hkill := ((hdead ⟨v - C.varCount, hv_lt⟩ hv_R (hveq.symm ▸ hnone.1)
      hnone.2.1 hnone.2.2).2 m (hveq.symm ▸ hrm)).2
    rw [hpm] at hkill; cases hkill
  have hlive : ∀ w < C.varCount + C.gates.length, isLiveWire C θ R w →
      evalOutAt D z (resolveWire C θ R w) = wireVal C z w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
        intro hw hlw
        unfold resolveWire
        by_cases hwin : w < C.varCount
        · simp only [hwin, ↓reduceDIte]
          rw [wireVal_input hz hwin]
          cases hθ : θ ⟨w, hwin⟩ with
          | some b =>
              dsimp only [evalOutAt, z]
              rw [PartialAssign.lookup_complete θ u ⟨w, hwin⟩, hθ]; rfl
          | none =>
              dsimp only [evalOutAt]
              have hzD : z.length = D.varCount := hz
              rw [wireVal_input hzD hwin]; simp
        · simp only [hwin, ↓reduceDIte]
          have hj : w - C.varCount < C.gates.length := by omega
          simp only [hj, ↓reduceDIte]
          have hwk : w = C.varCount + (w - C.varCount) := by omega
          have hgw : (C.gates[w - C.varCount]'hj).lhs < w ∧
              (C.gates[w - C.varCount]'hj).rhs < w := by
            have h : (C.gates[w - C.varCount]'hj).lhs < C.varCount + (w - C.varCount) ∧
                (C.gates[w - C.varCount]'hj).rhs < C.varCount + (w - C.varCount) := by
              simpa using hwf.2 ⟨w - C.varCount, hj⟩
            exact ⟨by omega, by omega⟩
          by_cases hni : ⟨w - C.varCount, hj⟩ ∉ R
          · simp only [hni, not_false_eq_true, ↓reduceIte]
            dsimp only [evalOutAt]
            obtain ⟨hkj, hge⟩ := hgate_at (w - C.varCount) hj hni
            rw [Bool.xor_false]
            change wireVal D z (D.varCount + keepIdx C R (w - C.varCount)) = wireVal C z w
            rw [wireVal_gate hwfD z hkj, hge]
            conv_rhs => rw [hwk, wireVal_gate hwf z hj]
            have hL := ih _ hgw.1 (by omega)
              (hinput_live_of_not_R ⟨w - C.varCount, hj⟩ _ (Or.inl rfl) hni)
            have hR := ih _ hgw.2 (by omega)
              (hinput_live_of_not_R ⟨w - C.varCount, hj⟩ _ (Or.inr rfl) hni)
            cases hrl : resolveWire C θ R (C.gates[w - C.varCount]'hj).lhs <;>
              cases hrr : resolveWire C θ R (C.gates[w - C.varCount]'hj).rhs <;>
              rw [hrl] at hL <;> rw [hrr] at hR <;>
              dsimp only [compileGateWithOuts, evalOutAt] at hL hR ⊢ <;>
              rw [← hL, ← hR]
            · simp
            · rename_i a iR nR; cases nR <;> simp
            · rename_i iL nL b; cases nL <;> simp
            · rename_i iL nL iR nR; simp
          · have hjR : (⟨w - C.varCount, hj⟩ : Fin C.gates.length) ∈ R := by
              by_contra hc; exact hni hc
            simp only [hni, ↓reduceIte]
            cases hp : propWire C θ w with
            | some c =>
                dsimp only [evalOutAt]
                exact (propWire_sound hwf θ u w c hp).symm
            | none =>
                simp only [hgw, and_self, ↓reduceDIte]
                have hpm : propWire C θ (C.varCount + (w - C.varCount)) = none := by
                  rw [← hwk]; exact hp
                cases hpl : propWire C θ (C.gates[w - C.varCount]'hj).lhs with
                | some a =>
                    have hpr_n : propWire C θ (C.gates[w - C.varCount]'hj).rhs = none := by
                      cases hpr : propWire C θ (C.gates[w - C.varCount]'hj).rhs with
                      | none => rfl
                      | some b =>
                          have hpg := propWire_gate hwf θ hj
                          dsimp only at hpg; rw [hpm, hpl, hpr] at hpg; cases hpg
                    have hnc : ((C.gates[w - C.varCount]'hj).op.fixLeft a).isConst = false := by
                      have hpg := propWire_gate hwf θ hj
                      dsimp only at hpg; rw [hpm, hpl, hpr_n] at hpg
                      cases hfc : ((C.gates[w - C.varCount]'hj).op.fixLeft a).isConst
                      · rfl
                      · simp [hfc] at hpg
                    have hr_live := hinput_live_of_none ⟨w - C.varCount, hj⟩ _ (Or.inr rfl) hpm
                    rw [evalOutAt_applyNeg, ih _ hgw.2 (by omega) hr_live]
                    conv_rhs => rw [hwk, wireVal_gate hwf z hj]
                    rw [propWire_sound hwf θ u _ a hpl]
                    exact (eval_eq_xor_of_fixLeft_not_isConst _ a _ hnc).symm
                | none =>
                    cases hpr : propWire C θ (C.gates[w - C.varCount]'hj).rhs with
                    | some b =>
                        have hnc : ((C.gates[w - C.varCount]'hj).op.fixRight b).isConst = false := by
                          have hpg := propWire_gate hwf θ hj
                          dsimp only at hpg; rw [hpm, hpl, hpr] at hpg
                          cases hfc : ((C.gates[w - C.varCount]'hj).op.fixRight b).isConst
                          · rfl
                          · simp [hfc] at hpg
                        have hl_live := hinput_live_of_none ⟨w - C.varCount, hj⟩ _ (Or.inl rfl) hpm
                        rw [evalOutAt_applyNeg, ih _ hgw.1 (by omega) hl_live]
                        conv_rhs => rw [hwk, wireVal_gate hwf z hj]
                        rw [propWire_sound hwf θ u _ b hpr]
                        exact (eval_eq_xor_of_fixRight_not_isConst _ _ b hnc).symm
                    | none =>
                        rcases hlw hj (by omega) hjR with h1 | h2 | h3
                        · exact absurd hp h1
                        · exact absurd hpl h2
                        · exact absurd hpr h3
  rw [eval_eq_wireVal_out, eval_eq_wireVal_out]
  cases ho : C.out with
  | const c => simp [compileElim, ho]
  | wire w neg =>
      have hw : w < C.varCount + C.gates.length := by
        have h := hwf.1; rw [ho] at h; exact of_decide_eq_true h
      have hlw : isLiveWire C θ R w := by
        intro hj hge hjR
        by_contra hnone; push Not at hnone
        have hweq : C.varCount + (w - C.varCount) = w := by omega
        exact (hdead ⟨w - C.varCount, hj⟩ hjR (hweq.symm ▸ hnone.1) hnone.2.1 hnone.2.2).1 neg
          (hweq.symm ▸ ho)
      have h1 := hlive w hw hlw
      have h2 := evalOutAt_applyNeg D z (resolveWire C θ R w) neg
      rw [h1] at h2
      have hDo : D.out = (resolveWire C θ R w).applyNeg neg := by simp [D, compileElim, ho]
      change (match D.out with | .const b => b | .wire idx s => xor (wireVal D z idx) s) =
        xor (wireVal C z w) neg
      rw [hDo]
      cases hr : resolveWire C θ R w with
      | const c => rw [hr] at h2; exact h2
      | wire idx s => rw [hr] at h2; exact h2

/-- Non-degenerate reference count bound for `compileElim`: any free variable `v < C.varCount`
that is never bypassed in `R` has `ndGateRefCount (compileElim C θ R dummy) v ≤ ((gateConsumers C v) \ R).card`. -/
theorem ndGateRefCount_compileElim_le {C : B2Circuit} (hwf : C.WellFormed)
    (θ : PartialAssign C.varCount) (R : Finset (Fin C.gates.length)) (dummy : Nat)
    {v : Nat} (hv : v < C.varCount)
    (hnb : ∀ j ∈ R, gateReads (C.gates[j.val]'j.isLt) v →
      (propWire C θ (C.varCount + j.val)).isSome = true ∨
      (propWire C θ (C.gates[j.val]'j.isLt).lhs = none ∧
       propWire C θ (C.gates[j.val]'j.isLt).rhs = none)) :
    ndGateRefCount (compileElim C θ R dummy) v ≤ ((gateConsumers C v) \ R).card := by
  dsimp only [ndGateRefCount, compileElim]
  have haux : ∀ l : List Nat,
      ((l.filterMap fun j =>
        if hj : j < C.gates.length then
          if ⟨j, hj⟩ ∉ R then
            let g := C.gates[j]'hj
            some (compileGateWithOuts g.op (resolveWire C θ R g.lhs)
              (resolveWire C θ R g.rhs) dummy)
          else none
        else none).filter fun g => !g.op.isDegenerate && decide (g.lhs = v ∨ g.rhs = v)).length ≤
      (l.filter fun j =>
        if hj : j < C.gates.length then
          decide (⟨j, hj⟩ ∈ (gateConsumers C v) \ R)
        else false).length := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hj : j < C.gates.length
        · simp only [hj, ↓reduceDIte]
          by_cases hni : ⟨j, hj⟩ ∉ R
          · simp only [hni, not_false_eq_true, ↓reduceIte]
            rw [List.filter_cons]
            let g := C.gates[j]'hj
            let g' := compileGateWithOuts g.op (resolveWire C θ R g.lhs)
              (resolveWire C θ R g.rhs) dummy
            cases hkeep : (!g'.op.isDegenerate && decide (g'.lhs = v ∨ g'.rhs = v)) with
            | true =>
                have hmem : (⟨j, hj⟩ : Fin C.gates.length) ∈ (gateConsumers C v) \ R := by
                  rw [Finset.mem_sdiff]
                  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hni⟩
                  have hnd_g' : g'.op.isDegenerate = false := by
                    have h1 := (Bool.and_eq_true _ _).mp hkeep
                    cases hd' : g'.op.isDegenerate <;> simp_all
                  have hpin : g'.lhs = v ∨ g'.rhs = v :=
                    of_decide_eq_true ((Bool.and_eq_true _ _).mp hkeep).2
                  have hgw : g.lhs < C.varCount + j ∧ g.rhs < C.varCount + j := by
                    simpa [g] using hwf.2 ⟨j, hj⟩
                  dsimp only [g'] at hnd_g' hpin
                  cases hrl : resolveWire C θ R g.lhs <;>
                    cases hrr : resolveWire C θ R g.rhs <;>
                    rw [hrl, hrr] at hnd_g' hpin <;>
                    dsimp only [compileGateWithOuts] at hnd_g' hpin
                  · rw [(B2Op.constOp_isU2_and_deg _).2] at hnd_g'; cases hnd_g'
                  · rw [B2Op.fixLeft_isDegenerate] at hnd_g'; cases hnd_g'
                  · rw [B2Op.fixRight_isDegenerate] at hnd_g'; cases hnd_g'
                  · rename_i iL nL iR nR
                    rcases hpin with hl | hr
                    · left; by_contra hne
                      exact resolveWire_ne_wire_of_no_bypass hwf θ R hv hnb g.lhs (by omega) hne nL (hl ▸ hrl)
                    · right; by_contra hne
                      exact resolveWire_ne_wire_of_no_bypass hwf θ R hv hnb g.rhs (by omega) hne nR (hr ▸ hrr)
                have hR_true : decide ((⟨j, hj⟩ : Fin C.gates.length) ∈ (gateConsumers C v) \ R) = true :=
                  decide_eq_true hmem
                simp only [hR_true, ↓reduceIte, List.length_cons]
                exact Nat.succ_le_succ ih
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · exact Nat.le_trans ih (Nat.le_succ _)
                · exact ih
          · simp only [hni, ↓reduceIte]
            split_ifs
            · exact Nat.le_trans ih (Nat.le_succ _)
            · exact ih
        · simp only [hj, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; exact ih
  have h1 := haux (List.range C.gates.length)
  have h2 : ((List.range C.gates.length).filter fun j =>
      if hj : j < C.gates.length then decide (⟨j, hj⟩ ∈ (gateConsumers C v) \ R) else false).length =
      ((gateConsumers C v) \ R).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    have hinj : Function.Injective (fun j : Fin C.gates.length => j.val) := Fin.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1; ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hp⟩; simp only [hx, ↓reduceDIte, decide_eq_true_eq] at hp; exact ⟨⟨x, hx⟩, hp, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, by simp [j.isLt, hj]⟩
  rw [← h2]; exact h1

end PNP.KMixedStronglyTwoDepCore
