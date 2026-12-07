/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CCGH94RandomOracleIPCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Query-Hiding, Planted-Block Coupling, and Exponential Decay (CCGH 1994, Part 2)

This module proves the core probabilistic and combinatorial engine of Chang, Chor, Goldreich,
Hartmanis, Håstad, Ranjan, and Rohatgi (1994), *"The random oracle hypothesis is false"*,
*JCSS* 49(1):24–39, `doi:10.1016/s0022-0000(05)80084-4`: for every fixed polynomial-time
interactive proof verifier `V : OracleIPVerifier`, the set of oracles `A` on which `V` decides
`L_ROH(A)` has constructive dyadic outer measure `0` (and Cantor product measure `0`).

## Proof Architecture

1. **Elementary Binomial Density Bound (`pow_le_four_mul_pred_pow`):**
   - For every `M ≥ 2`, `M ^ M ≤ 4 * (M - 1) ^ M`, proved purely via the finite binomial
     expansion `(1 + 1 / k) ^ k ≤ 3` in `ℚ`. This guarantees that the `Yes` slices (zero empty
     blocks) carry constant density `≥ 1 / 4` at every length `n ≥ 1`.
2. **Finite Slice Bijection & Exact `(M - 1)`-to-`1` Bipartite Coupling:**
   - Identifies slice-`n` oracle assignments with `SliceAssign n := Fin (2 ^ n) → Fin (2 ^ n)`
     via `Nat.testBit` and its exact inverse `bitsToNatRec`.
   - Proves exact counts `card_yesSlices` (`(M - 1) ^ M`), `card_uniqueZeroSlices`
     (`M * (M - 1) ^ (M - 1)`), and exact `(M - 1)`-to-`1` preimage multiplicity
     `card_plant_preimage` for planting a single all-zero block `plantZero`.
3. **Query-Hiding & Planted-Block Coupling (`planted_block_soundness_violation_count`):**
   - For any verifier `V`, oracle `A`, and honest prover `P₀`, planting an all-zero block at `y*`
     cannot change `V`'s execution on random tape `r` unless `y* ∈ queriedBlocks V A n r P₀`.
   - Exact `Nat` double-counting over `(r, y*)` proves that whenever `6 * q(n) ≤ 2 ^ n` and `V`
     accepts `1^n ∈ L_ROH(A)` with probability `≥ 2 / 3`, at least `2 ^ n / 4` planted blocks `y*`
     force `V` to violate `(1 / 3)`-soundness on `zeroOutBlock A n y*`.
4. **Uniform Single-Slice Fooling Bound (`single_slice_fooling_count`):**
   - Double-counting across the `(M - 1)`-to-`1` bipartite graph between `Yes` and `No₁` slices
     proves that for **every** fixed external oracle `A_ext` (outside `sliceCoords n n`), at most
     `15 / 16` of the `(2 ^ n) ^ (2 ^ n)` slice assignments allow `V` to succeed at `1^n`.
5. **Independent Sparse Slice Schedule & Single-Verifier Null Theorem:**
   - Constructs a computable sparse schedule `(sliceSeq V k, cutoffSeq V k)` where slice `k` lies
     strictly above all prior slices and query-address ranges `cutoffSeq V k`.
   - Proves by induction `16 ^ k * (goodPrefixes V k).card ≤ 15 ^ k * 2 ^ (cutoffSeq V k)`,
     yielding constructive dyadic-cylinder covers of total weight `< ε` for every `ε > 0`
     (`single_verifier_decides_lROH_null`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.CCGH94

open scoped BigOperators

/-! ## Section 1: Elementary Binomial Density Bound -/

/-- For every `j ≥ 1`, `2 ^ (j - 1) ≤ j !`. -/
theorem two_pow_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub, pow_succ', Nat.factorial_succ]
    have h2 : 2 ≤ k + 2 := by omega
    exact Nat.mul_le_mul h2 ih

/-- For `k ≥ 1` and `j ≥ 1`, `(k.choose j : Rat) * (1 / k) ^ j ≤ (1 / 2) ^ (j - 1)`. -/
theorem choose_mul_inv_pow_le_half_pow {k j : Nat} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (Nat.choose k j : Rat) * (1 / (k : Rat)) ^ j ≤ (1 / 2 : Rat) ^ (j - 1) := by
  have hdesc : Nat.choose k j * Nat.factorial j ≤ k ^ j := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k j
  have hfac : 2 ^ (j - 1) ≤ Nat.factorial j := two_pow_pred_le_factorial j hj
  have hnat : Nat.choose k j * 2 ^ (j - 1) ≤ k ^ j :=
    le_trans (Nat.mul_le_mul_left _ hfac) hdesc
  have hrat : (Nat.choose k j : Rat) * (2 : Rat) ^ (j - 1) ≤ (k : Rat) ^ j := by
    exact_mod_cast hnat
  have hkpos : (0 : Rat) < (k : Rat) ^ j := by positivity
  have h2pos : (0 : Rat) < (2 : Rat) ^ (j - 1) := by positivity
  have hleft : (Nat.choose k j : Rat) * (1 / (k : Rat)) ^ j =
      (Nat.choose k j : Rat) / (k : Rat) ^ j := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hright : (1 / 2 : Rat) ^ (j - 1) = 1 / (2 : Rat) ^ (j - 1) := by
    rw [one_div, inv_pow, one_div]
  rw [hleft, hright, div_le_div_iff₀ hkpos h2pos]
  linarith

/-- Finite geometric sum `∑ j ∈ range k, (1 / 2 : Rat) ^ j ≤ 2`. -/
theorem sum_half_pow_le_two (k : Nat) :
    ∑ j ∈ Finset.range k, ((1 / 2 : Rat) ^ j) ≤ 2 := by
  have h : ∀ m : Nat, ∑ j ∈ Finset.range m, ((1 / 2 : Rat) ^ j) = 2 - 2 * (1 / 2 : Rat) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h k]
  have hpos : (0 : Rat) ≤ 2 * (1 / 2 : Rat) ^ k := by positivity
  linarith

/-- Elementary Euler bound in `ℚ`: `(1 + 1 / k) ^ k ≤ 3` for every `k ≥ 1`. -/
theorem one_add_inv_pow_le_three {k : Nat} (hk : 1 ≤ k) :
    (1 + 1 / (k : Rat)) ^ k ≤ 3 := by
  rw [add_comm, add_pow]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsum : ∑ i ∈ Finset.range k,
      (1 / (k : Rat)) ^ (i + 1) * (Nat.choose k (i + 1) : Rat) ≤
      ∑ i ∈ Finset.range k, ((1 / 2 : Rat) ^ i) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := choose_mul_inv_pow_le_half_pow hk (Nat.succ_pos i)
    have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
    rw [hsub] at h1
    rw [mul_comm]
    exact h1
  have h2 := sum_half_pow_le_two k
  linarith

/-- **Constant `Yes`-Slice Density Bound:** For every `M ≥ 2`, `M ^ M ≤ 4 * (M - 1) ^ M`. -/
theorem pow_le_four_mul_pred_pow {M : Nat} (hM : 2 ≤ M) : M ^ M ≤ 4 * (M - 1) ^ M := by
  match M with
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    let m : Nat := k + 3
    have hm1 : 1 ≤ m := by omega
    have hm3 : (3 : Rat) ≤ (m : Rat) := by exact_mod_cast (show 3 ≤ m by omega)
    have hmpos : (0 : Rat) < (m : Rat) := by positivity
    have h1 : (1 + 1 / (m : Rat)) ^ m ≤ 3 := one_add_inv_pow_le_three hm1
    have h2 : 1 + 1 / (m : Rat) ≤ 4 / 3 := by
      have hinv : 1 / (m : Rat) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hmpos (by norm_num : (0 : Rat) < 3)]
        linarith
      linarith
    have h3 : (1 + 1 / (m : Rat)) ^ (m + 1) ≤ 4 := by
      rw [pow_succ']
      have hnonneg : (0 : Rat) ≤ (1 + 1 / (m : Rat)) ^ m := by positivity
      nlinarith
    have hfrac : 1 + 1 / (m : Rat) = ((m + 1 : Nat) : Rat) / (m : Rat) := by
      push_cast
      field_simp
    rw [hfrac, div_pow] at h3
    have hmpow_pos : (0 : Rat) < (m : Rat) ^ (m + 1) := by positivity
    have h4 : ((m + 1 : Nat) : Rat) ^ (m + 1) ≤ 4 * (m : Rat) ^ (m + 1) := by
      rwa [div_le_iff₀ hmpow_pos] at h3
    have h5 : (m + 1) ^ (m + 1) ≤ 4 * m ^ (m + 1) := by exact_mod_cast h4
    simpa [m] using h5

/-- Pure-`Nat` exponential decay for `(15 / 16) ^ k`: for any rational `ε > 0`, some `k` satisfies
`(15 / 16 : Rat) ^ k < ε`. -/
theorem exists_fifteen_sixteenth_pow_lt {ε : Rat} (hε : 0 < ε) :
    ∃ k : Nat, (15 / 16 : Rat) ^ k < ε := by
  -- Use Bernoulli: (16 / 15) ^ k ≥ 1 + k / 15
  have hbern : ∀ k : Nat, 1 + (k : Rat) / 15 ≤ (16 / 15 : Rat) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      push_cast
      have hr : (0 : Rat) ≤ (r : Rat) := by positivity
      nlinarith
  obtain ⟨m, hm⟩ := exists_half_pow_lt hε
  let k : Nat := 15 * 2 ^ m
  refine ⟨k, ?_⟩
  have h1 : 1 + (k : Rat) / 15 ≤ (16 / 15 : Rat) ^ k := hbern k
  have hk_val : (k : Rat) / 15 = ((2 ^ m : Nat) : Rat) := by
    dsimp [k]; push_cast; ring
  rw [hk_val] at h1
  have hpos1 : (0 : Rat) < ((2 ^ m : Nat) : Rat) := by positivity
  have hpos2 : (0 : Rat) < (16 / 15 : Rat) ^ k := by positivity
  have hinv : (15 / 16 : Rat) ^ k = 1 / (16 / 15 : Rat) ^ k := by
    rw [one_div, ← inv_pow]; norm_num
  have hinv2 : (1 / 2 : Rat) ^ m = 1 / ((2 ^ m : Nat) : Rat) := by
    rw [one_div, inv_pow, one_div]; push_cast; rfl
  rw [hinv]
  have hlt : 1 / (16 / 15 : Rat) ^ k < 1 / ((2 ^ m : Nat) : Rat) := by
    rw [div_lt_div_iff₀ hpos2 hpos1]
    linarith
  linarith

/-! ## Section 2: Finite Slice Assignments and Exact `(M - 1)`-to-`1` Bipartite Coupling -/

/-- A slice-`n` oracle assignment maps each of the `2 ^ n` blocks to an `n`-bit value in
`Fin (2 ^ n)` (`0` denoting the all-zero block `0^n`). -/
abbrev SliceAssign (n : Nat) := Fin (2 ^ n) → Fin (2 ^ n)

/-- Reconstructs a natural number `< 2 ^ k` from its `k` little-endian bits `f 0, ..., f (k - 1)`. -/
def bitsToNatRec : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNatRec k (fun i => f (i + 1))

/-- `bitsToNatRec k f` is strictly less than `2 ^ k`. -/
theorem bitsToNatRec_lt_pow (k : Nat) (f : Nat → Bool) : bitsToNatRec k f < 2 ^ k := by
  induction k generalizing f with
  | zero => simp [bitsToNatRec]
  | succ m ih =>
    have h := ih (fun i => f (i + 1))
    cases hf : f 0 <;> simp [bitsToNatRec, hf, pow_succ] <;> omega

/-- `Nat.testBit` reads back every bit `i < k` of `bitsToNatRec k f`. -/
theorem testBit_bitsToNatRec (k : Nat) (f : Nat → Bool) {i : Nat} (hi : i < k) :
    Nat.testBit (bitsToNatRec k f) i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      cases hf : f 0 <;> simp [bitsToNatRec, hf, Nat.testBit_zero]
    | succ j =>
      have hsub : Nat.testBit (bitsToNatRec (m + 1) f) (j + 1) =
          Nat.testBit ((bitsToNatRec (m + 1) f) / 2) j := by
        rw [Nat.testBit_succ]
      rw [hsub]
      have hdiv : bitsToNatRec (m + 1) f / 2 = bitsToNatRec m (fun t => f (t + 1)) := by
        cases hf : f 0 <;> simp [bitsToNatRec, hf]
        omega
      rw [hdiv]
      exact ih (fun t => f (t + 1)) (by omega)

/-- `bitsToNatRec k (Nat.testBit v)` recovers any `v < 2 ^ k`. -/
theorem bitsToNatRec_testBit (k : Nat) {v : Nat} (hv : v < 2 ^ k) :
    bitsToNatRec k (Nat.testBit v) = v := by
  induction k generalizing v with
  | zero => simp [bitsToNatRec]; omega
  | succ m ih =>
    have hdiv_lt : v / 2 < 2 ^ m := by rw [pow_succ] at hv; omega
    have hfun : (fun i => Nat.testBit v (i + 1)) = Nat.testBit (v / 2) := by
      funext i; exact Nat.testBit_succ v i
    simp only [bitsToNatRec, hfun, ih hdiv_lt, Nat.testBit_zero]
    cases hmod : decide (v % 2 = 1) with
    | false =>
      have : v % 2 = 0 := by simp at hmod; omega
      simp; omega
    | true =>
      have : v % 2 = 1 := by simpa using hmod
      simp; omega

/-- A value `v < 2 ^ k` equals `0` iff all its bits `i < k` are `false`. -/
theorem eq_zero_iff_forall_testBit_false {k v : Nat} (hv : v < 2 ^ k) :
    v = 0 ↔ ∀ i < k, Nat.testBit v i = false := by
  constructor
  · rintro rfl i _; simp
  · intro hall
    have hrec := bitsToNatRec_testBit k hv
    have hzero : bitsToNatRec k (Nat.testBit v) = bitsToNatRec k (fun _ => false) := by
      clear hrec hv
      have hgen : ∀ (m : Nat) (f g : Nat → Bool), (∀ i < m, f i = g i) →
          bitsToNatRec m f = bitsToNatRec m g := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ r ih =>
          intro f g hfg
          simp only [bitsToNatRec, hfg 0 (Nat.succ_pos r)]
          congr 2
          exact ih _ _ (fun i hi => hfg (i + 1) (by omega))
      exact hgen k (Nat.testBit v) (fun _ => false) hall
    have hconst : ∀ m, bitsToNatRec m (fun _ => false) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ r ih => simp [bitsToNatRec, ih]
    rw [hconst] at hzero
    omega

/-- Patches an external oracle `A_ext` on `sliceCoords n n` using a slice assignment `σ`. -/
def patchSlice (A_ext : Oracle) (n : Nat) (σ : SliceAssign n) : Oracle :=
  fun q =>
    let p := Nat.unpair q
    let r := Nat.unpair p.2
    if h : p.1 = n ∧ r.1 < 2 ^ n ∧ r.2 < n then
      Nat.testBit (σ ⟨r.1, h.2.1⟩).val r.2
    else
      A_ext q

/-- Evaluating `patchSlice A_ext n σ` at `sliceBit n y i` (`y < 2 ^ n`, `i < n`) returns bit `i`
of `σ y`. -/
theorem patchSlice_sliceBit (A_ext : Oracle) {n y i : Nat} (σ : SliceAssign n)
    (hy : y < 2 ^ n) (hi : i < n) :
    patchSlice A_ext n σ (sliceBit n y i) = Nat.testBit (σ ⟨y, hy⟩).val i := by
  unfold patchSlice sliceBit
  simp [hy, hi]

/-- Outside `sliceCoords n n`, `patchSlice A_ext n σ` coincides with `A_ext`. -/
theorem patchSlice_of_not_mem (A_ext : Oracle) (n : Nat) (σ : SliceAssign n)
    {q : Nat} (hq : q ∉ sliceCoords n n) :
    patchSlice A_ext n σ q = A_ext q := by
  dsimp only [patchSlice]
  split_ifs with h
  · exfalso
    apply hq
    simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨((Nat.unpair (Nat.unpair q).2).1, (Nat.unpair (Nat.unpair q).2).2), ⟨h.2.1, h.2.2⟩, ?_⟩
    simp only [sliceBit, Nat.pair_unpair, ← h.1]
  · rfl

/-- Zeroes out all `n` bits of block `y` at slice `n` in oracle `A`, leaving all other bits
unchanged. -/
def zeroOutBlock (A : Oracle) (n y : Nat) : Oracle :=
  fun q =>
    let p := Nat.unpair q
    let r := Nat.unpair p.2
    if p.1 = n ∧ r.1 = y ∧ r.2 < n then false else A q

/-- Planting `0` at block `y*` inside `σ` produces the exact same oracle as `zeroOutBlock`. -/
theorem patchSlice_update_zero (A_ext : Oracle) (n : Nat) (σ : SliceAssign n)
    (y : Fin (2 ^ n)) :
    patchSlice A_ext n (Function.update σ y ⟨0, Nat.two_pow_pos n⟩) =
      zeroOutBlock (patchSlice A_ext n σ) n y.val := by
  funext q
  unfold patchSlice zeroOutBlock
  by_cases h1 : (Nat.unpair q).1 = n ∧ (Nat.unpair (Nat.unpair q).2).1 < 2 ^ n ∧
      (Nat.unpair (Nat.unpair q).2).2 < n
  · by_cases hy : (Nat.unpair (Nat.unpair q).2).1 = y.val
    · have hfin : (⟨(Nat.unpair (Nat.unpair q).2).1, h1.2.1⟩ : Fin (2 ^ n)) = y :=
        Fin.ext hy
      simp [h1, hy, hfin]
    · have hfin : (⟨(Nat.unpair (Nat.unpair q).2).1, h1.2.1⟩ : Fin (2 ^ n)) ≠ y :=
        fun heq => hy (congrArg Fin.val heq)
      simp [h1, hy, hfin]
  · have h2 : ¬ ((Nat.unpair q).1 = n ∧ (Nat.unpair (Nat.unpair q).2).1 = y.val ∧
        (Nat.unpair (Nat.unpair q).2).2 < n) := by
      rintro ⟨ha, hb, hc⟩
      exact h1 ⟨ha, by rw [hb]; exact y.isLt, hc⟩
    simp [h1, h2]

/-- Block `y` of `patchSlice A_ext n σ` is all-zero iff `(σ ⟨y, hy⟩).val = 0`. -/
theorem isZeroBlock_patchSlice_iff (A_ext : Oracle) {n y : Nat} (σ : SliceAssign n)
    (hy : y < 2 ^ n) :
    isZeroBlock (patchSlice A_ext n σ) n n y = true ↔ (σ ⟨y, hy⟩).val = 0 := by
  rw [isZeroBlock_eq_true_iff, eq_zero_iff_forall_testBit_false (σ ⟨y, hy⟩).isLt]
  constructor
  · intro h i hi; simpa [patchSlice_sliceBit A_ext σ hy hi] using h i hi
  · intro h i hi; simpa [patchSlice_sliceBit A_ext σ hy hi] using h i hi

/-- `patchSlice A_ext n σ` belongs to `L_ROH` at `unary n` (`1 ≤ n`) iff `σ` has no zero block. -/
theorem lROH_patchSlice_unary_iff (A_ext : Oracle) {n : Nat} (hn : 1 ≤ n) (σ : SliceAssign n) :
    L_ROH (patchSlice A_ext n σ) (unary n) = true ↔ ∀ y : Fin (2 ^ n), (σ y).val ≠ 0 := by
  rw [lROH_unary _ hn, hasNoZeroBlock_eq_true_iff]
  constructor
  · intro hall y h0
    obtain ⟨i, hi, htrue⟩ := hall y.val y.isLt
    rw [patchSlice_sliceBit A_ext σ y.isLt hi, h0] at htrue
    simp at htrue
  · intro hnz y hy
    have hnotzero : isZeroBlock (patchSlice A_ext n σ) n n y = false := by
      rw [← Bool.not_eq_true, isZeroBlock_patchSlice_iff A_ext σ hy]
      exact hnz ⟨y, hy⟩
    exact (isZeroBlock_eq_false_iff _ _ _ _).mp hnotzero

/-- Set of `Yes` slice assignments (no block equals `0`). -/
def yesSlices (M : Nat) : Finset (Fin M → Fin M) :=
  Finset.univ.filter (fun σ => ∀ y : Fin M, (σ y).val ≠ 0)

/-- Set of `No₁` slice assignments (uniquely one block equals `0`), defined computably via
filter cardinality `= 1`. -/
def uniqueZeroSlices (M : Nat) : Finset (Fin M → Fin M) :=
  Finset.univ.filter (fun τ => ((Finset.univ : Finset (Fin M)).filter (fun y => (τ y).val = 0)).card = 1)

/-- Characterization of `uniqueZeroSlices M` via unique existence `∃! y, (τ y).val = 0`. -/
theorem mem_uniqueZeroSlices_iff {M : Nat} {τ : Fin M → Fin M} :
    τ ∈ uniqueZeroSlices M ↔ ∃! y : Fin M, (τ y).val = 0 := by
  simp only [uniqueZeroSlices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, ?_⟩
    · have : y ∈ (Finset.univ : Finset (Fin M)).filter (fun z => (τ z).val = 0) := by
        rw [hy]; exact Finset.mem_singleton_self y
      exact (Finset.mem_filter.mp this).2
    · intro z hz
      have : z ∈ (Finset.univ : Finset (Fin M)).filter (fun z => (τ z).val = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
      rw [hy, Finset.mem_singleton] at this
      exact this
  · rintro ⟨y, hy, huniq⟩
    refine ⟨y, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => huniq z hz, fun hz => hz ▸ hy⟩

/-- Plants `0` at coordinate `y` of a slice assignment `σ`. -/
def plantZero {M : Nat} (hM : 0 < M) (σ : Fin M → Fin M) (y : Fin M) : Fin M → Fin M :=
  Function.update σ y ⟨0, hM⟩

/-- `yesSlices M` and `uniqueZeroSlices M` are disjoint. -/
theorem disjoint_yesSlices_uniqueZeroSlices (M : Nat) :
    Disjoint (yesSlices M) (uniqueZeroSlices M) := by
  rw [Finset.disjoint_left]
  intro σ hY hN
  rw [mem_uniqueZeroSlices_iff] at hN
  simp only [yesSlices, Finset.mem_filter, Finset.mem_univ, true_and] at hY
  obtain ⟨y, hy, _⟩ := hN
  exact hY y hy

/-- Planting `0` at any coordinate of a `Yes` slice produces a `No₁` slice. -/
theorem plantZero_mem_uniqueZeroSlices {M : Nat} (hM : 0 < M) {σ : Fin M → Fin M}
    (hσ : σ ∈ yesSlices M) (y : Fin M) :
    plantZero hM σ y ∈ uniqueZeroSlices M := by
  rw [mem_uniqueZeroSlices_iff]
  simp only [yesSlices, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  refine ⟨y, by simp [plantZero], ?_⟩
  intro z hz
  by_contra hne
  simp only [plantZero, Function.update_of_ne hne] at hz
  exact hσ z hz

/-- Exact cardinality of `yesSlices M`: `(M - 1) ^ M` for `M ≥ 1`. -/
theorem card_yesSlices {M : Nat} (hM : 1 ≤ M) : (yesSlices M).card = (M - 1) ^ M := by
  let f : (Fin M → Fin (M - 1)) → (Fin M → Fin M) :=
    fun g y => ⟨(g y).val + 1, by omega⟩
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    funext y
    have hy := congrArg (fun k => (k y).val) h
    dsimp [f] at hy
    exact Fin.ext (by omega)
  have himg : Finset.univ.image f = yesSlices M := by
    ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, yesSlices, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩ y
      dsimp [f]; omega
    · intro hnz
      refine ⟨fun y => ⟨(σ y).val - 1, by have := (σ y).isLt; have := hnz y; omega⟩, ?_⟩
      funext y
      have := hnz y
      exact Fin.ext (by dsimp [f]; omega)
  rw [← himg, Finset.card_image_of_injective _ hinj]
  simp

/-- Exact `(M - 1)`-to-`1` preimage multiplicity: every `τ ∈ uniqueZeroSlices M` has exactly
`M - 1` preimages `(σ, y) ∈ yesSlices M ×ˢ Finset.univ` under `plantZero`. -/
theorem card_plant_preimage {M : Nat} (hM : 1 ≤ M) {τ : Fin M → Fin M}
    (hτ : τ ∈ uniqueZeroSlices M) :
    ((yesSlices M ×ˢ (Finset.univ : Finset (Fin M))).filter
      (fun p => plantZero (by omega : 0 < M) p.1 p.2 = τ)).card = M - 1 := by
  have hM0 : 0 < M := by omega
  rw [mem_uniqueZeroSlices_iff] at hτ
  obtain ⟨y₀, hy₀, huniq⟩ := hτ
  let emb : Fin (M - 1) → (Fin M → Fin M) × Fin M :=
    fun v => (Function.update τ y₀ ⟨v.val + 1, by omega⟩, y₀)
  have hinj : Function.Injective emb := by
    intro v₁ v₂ h
    have h1 := congrArg (fun p => (p.1 y₀).val) h
    simp [emb] at h1
    exact Fin.ext h1
  have himg : Finset.univ.image emb =
      (yesSlices M ×ˢ (Finset.univ : Finset (Fin M))).filter
        (fun p => plantZero hM0 p.1 p.2 = τ) := by
    ext ⟨σ, y⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_product, yesSlices, and_true]
    constructor
    · rintro ⟨v, hpair⟩
      injection hpair with hσ hy
      subst hσ hy
      refine ⟨?_, ?_⟩
      · intro z
        by_cases hz : z = y₀
        · subst hz; simp
        · rw [Function.update_of_ne hz]
          intro h0; exact hz (huniq z h0)
      · funext z
        by_cases hz : z = y₀
        · subst hz; simp [plantZero]; exact Fin.ext hy₀.symm
        · simp [plantZero, Function.update_of_ne hz]
    · rintro ⟨hσ, hplant⟩
      have hy_eq : y = y₀ := by
        apply huniq y
        rw [← hplant]
        simp [plantZero]
      subst hy_eq
      have hnz : (σ y).val ≠ 0 := hσ y
      refine ⟨⟨(σ y).val - 1, by have := (σ y).isLt; omega⟩, ?_⟩
      dsimp only [emb]
      refine Prod.ext ?_ rfl
      funext z
      dsimp only
      by_cases hz : z = y
      · subst hz
        simp only [Function.update_self]
        exact Fin.ext (by dsimp only; omega)
      · rw [Function.update_of_ne hz, ← hplant]
        simp [plantZero, Function.update_of_ne hz]
  rw [← himg, Finset.card_image_of_injective _ hinj]
  simp

/-- Exact bipartite double-counting identity:
`(yesSlices M).card * M = (uniqueZeroSlices M).card * (M - 1)`. -/
theorem yes_no1_double_count {M : Nat} (hM : 1 ≤ M) :
    (yesSlices M).card * M = (uniqueZeroSlices M).card * (M - 1) := by
  have hM0 : 0 < M := by omega
  let S := yesSlices M ×ˢ (Finset.univ : Finset (Fin M))
  have hmaps : ∀ p ∈ S, plantZero hM0 p.1 p.2 ∈ uniqueZeroSlices M := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_univ, and_true] at hp
    exact plantZero_mem_uniqueZeroSlices hM0 hp p.2
  have hcard : S.card = ∑ τ ∈ uniqueZeroSlices M,
      (S.filter (fun p => plantZero hM0 p.1 p.2 = τ)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨plantZero hM0 p.1 p.2, hmaps p hp, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  have hsum : ∑ τ ∈ uniqueZeroSlices M,
      (S.filter (fun p => plantZero hM0 p.1 p.2 = τ)).card =
      (uniqueZeroSlices M).card * (M - 1) := by
    calc ∑ τ ∈ uniqueZeroSlices M, (S.filter (fun p => plantZero hM0 p.1 p.2 = τ)).card
        = ∑ _τ ∈ uniqueZeroSlices M, (M - 1) :=
            Finset.sum_congr rfl (fun τ hτ => card_plant_preimage hM hτ)
      _ = (uniqueZeroSlices M).card * (M - 1) := by simp
  have hScard : S.card = (yesSlices M).card * M := by simp [S]
  omega

/-- Exact cardinality of `uniqueZeroSlices M`: `M * (M - 1) ^ (M - 1)` for `M ≥ 2`. -/
theorem card_uniqueZeroSlices {M : Nat} (hM : 2 ≤ M) :
    (uniqueZeroSlices M).card = M * (M - 1) ^ (M - 1) := by
  have hdc := yes_no1_double_count (by omega : 1 ≤ M)
  rw [card_yesSlices (by omega : 1 ≤ M)] at hdc
  have hpow : (M - 1) ^ M = (M - 1) * (M - 1) ^ (M - 1) := by
    have hM1 : M = (M - 1) + 1 := by omega
    nth_rw 2 [hM1]
    rw [pow_succ']
  rw [hpow] at hdc
  have hpos : 0 < M - 1 := by omega
  have hmul : (uniqueZeroSlices M).card * (M - 1) = (M * (M - 1) ^ (M - 1)) * (M - 1) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- **Abstract Bipartite Fooling Inequality:** If every `σ ∈ G ⊆ yesSlices M` maps at least
`M / 4` planted blocks into `B ⊆ uniqueZeroSlices M`, then `G.card ≤ 4 * B.card`. -/
theorem bipartite_good_yes_le_four_bad_no1 {M : Nat} (hM : 2 ≤ M)
    (G B : Finset (Fin M → Fin M))
    (hG : G ⊆ yesSlices M) (hB : B ⊆ uniqueZeroSlices M)
    (hdeg : ∀ σ ∈ G, M ≤ 4 * ((Finset.univ : Finset (Fin M)).filter
      (fun y => plantZero (by omega : 0 < M) σ y ∈ B)).card) :
    G.card ≤ 4 * B.card := by
  have hM0 : 0 < M := by omega
  let E := (G ×ˢ (Finset.univ : Finset (Fin M))).filter (fun p => plantZero hM0 p.1 p.2 ∈ B)
  -- Lower bound: G.card * M ≤ 4 * E.card
  have hE_eq_left : E.card = ∑ σ ∈ G, ((Finset.univ : Finset (Fin M)).filter
      (fun y => plantZero hM0 σ y ∈ B)).card := by
    have hunion : E = G.biUnion (fun σ =>
        ((Finset.univ : Finset (Fin M)).filter (fun y => plantZero hM0 σ y ∈ B)).image
          (fun y => (σ, y))) := by
      ext ⟨σ, y⟩
      simp [E]
    rw [hunion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.card_image_of_injective]
      intro y₁ y₂ h; exact (Prod.mk.inj h).2
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  have hlow : G.card * M ≤ 4 * E.card := by
    rw [hE_eq_left, Finset.mul_sum]
    calc G.card * M = ∑ _σ ∈ G, M := by simp
      _ ≤ ∑ σ ∈ G, 4 * ((Finset.univ : Finset (Fin M)).filter
            (fun y => plantZero hM0 σ y ∈ B)).card := Finset.sum_le_sum hdeg
  -- Upper bound: E.card ≤ B.card * (M - 1) ≤ B.card * M
  have hE_eq_right : E.card = ∑ τ ∈ B, (E.filter (fun p => plantZero hM0 p.1 p.2 = τ)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hp
        have hmemB : plantZero hM0 p.1 p.2 ∈ B := (Finset.mem_filter.mp hp).2
        exact ⟨plantZero hM0 p.1 p.2, hmemB, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  have hup : E.card ≤ B.card * M := by
    rw [hE_eq_right]
    calc ∑ τ ∈ B, (E.filter (fun p => plantZero hM0 p.1 p.2 = τ)).card
        ≤ ∑ τ ∈ B, ((yesSlices M ×ˢ (Finset.univ : Finset (Fin M))).filter
            (fun p => plantZero hM0 p.1 p.2 = τ)).card := by
          apply Finset.sum_le_sum
          intro τ _
          apply Finset.card_le_card
          intro p hp
          simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
          exact ⟨hG hp.1.1, hp.2⟩
      _ = ∑ _τ ∈ B, (M - 1) :=
          Finset.sum_congr rfl (fun τ hτ => card_plant_preimage (by omega) (hB hτ))
      _ = B.card * (M - 1) := by simp
      _ ≤ B.card * M := Nat.mul_le_mul_left _ (Nat.sub_le M 1)
  have hcomb : G.card * M ≤ (4 * B.card) * M := by linarith
  exact Nat.le_of_mul_le_mul_right hcomb hM0

/-! ## Section 3: Query-Hiding & Planted-Block Coupling for `OracleIPVerifier` -/

/-- Set of block indices `y : Fin (2 ^ n)` at slice `n` queried during the run of `V` on
`(A, unary n, r, P)`. -/
def queriedBlocks (V : OracleIPVerifier) (A : Oracle) (n r : Nat) (P : Prover) :
    Finset (Fin (2 ^ n)) :=
  ((V.run A (unary n) r P).queries.filterMap fun q =>
    let p := Nat.unpair q
    let u := Nat.unpair p.2
    if h : p.1 = n ∧ u.1 < 2 ^ n ∧ u.2 < n then some ⟨u.1, h.2.1⟩ else none).toFinset

/-- The number of distinct slice-`n` blocks queried on any single random tape `r` is at most
`V.timePoly.eval n`. -/
theorem queriedBlocks_card_le (V : OracleIPVerifier) (A : Oracle) (n r : Nat) (P : Prover) :
    (queriedBlocks V A n r P).card ≤ V.timePoly.eval n := by
  unfold queriedBlocks
  calc _ ≤ ((V.run A (unary n) r P).queries.filterMap _).length := List.toFinset_card_le _
    _ ≤ (V.run A (unary n) r P).queries.length := List.length_filterMap_le _ _
    _ ≤ 0 + V.timePoly.eval n := by
        simpa [OracleIPVerifier.run, initState, unary_length] using
          runSteps_queries_length_le A P (2 ^ V.spacePoly.eval n) (V.timePoly.eval n)
            (initState (unary n) 0 r (2 ^ V.spacePoly.eval n) V.stmt)
    _ = V.timePoly.eval n := Nat.zero_add _

/-- **Block Query-Hiding Lemma:** If `y ∉ queriedBlocks V A n r P`, then zeroing out block `y`
at slice `n` leaves `V.accepts` unchanged on `(unary n, r, P)`. -/
theorem accepts_zeroOutBlock_eq_of_not_mem (V : OracleIPVerifier) (A : Oracle) (n r : Nat)
    (P : Prover) {y : Fin (2 ^ n)} (hy : y ∉ queriedBlocks V A n r P) :
    V.accepts (zeroOutBlock A n y.val) (unary n) r P = V.accepts A (unary n) r P := by
  unfold OracleIPVerifier.accepts OracleIPVerifier.run
  have hagree : ∀ q ∈ (V.run A (unary n) r P).queries, A q = zeroOutBlock A n y.val q := by
    intro q hq
    dsimp only [zeroOutBlock]
    split_ifs with h
    · exfalso
      apply hy
      simp only [queriedBlocks, List.mem_toFinset, List.mem_filterMap]
      refine ⟨q, hq, ?_⟩
      have hcond : (Nat.unpair q).1 = n ∧ (Nat.unpair (Nat.unpair q).2).1 < 2 ^ n ∧
          (Nat.unpair (Nat.unpair q).2).2 < n :=
        ⟨h.1, by rw [h.2.1]; exact y.isLt, h.2.2⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp [Fin.ext_iff, h.2.1]
    · rfl
  have hrun := runSteps_agree_of_oracle_eq A (zeroOutBlock A n y.val) P
    (2 ^ V.spacePoly.eval (unary n).length) (V.timePoly.eval (unary n).length)
    (initState (unary n) 0 r (2 ^ V.spacePoly.eval (unary n).length) V.stmt) hagree
  rw [hrun]

/-- **Planted-Block Acceptance-Count Coupling:** Summing acceptance counts of a fixed prover `P`
across all `2 ^ n` single-block zeroings loses at most `V.timePoly.eval n * 2 ^ randBits` total
accepting `(y*, r)` pairs. -/
theorem planted_block_accCount_sum_bound (V : OracleIPVerifier) (A : Oracle) (n : Nat)
    (P : Prover) :
    2 ^ n * V.accCount A (unary n) P ≤
      (∑ y : Fin (2 ^ n), V.accCount (zeroOutBlock A n y.val) (unary n) P) +
        V.timePoly.eval n * 2 ^ V.randPoly.eval n := by
  let R := 2 ^ V.randPoly.eval n
  let Rset := Finset.range R
  let Sacc := Rset.filter (fun r => V.accepts A (unary n) r P = true)
  have hSacc_card : Sacc.card = V.accCount A (unary n) P := by
    simp [Sacc, Rset, R, OracleIPVerifier.accCount]
  have hSacc_le : Sacc.card ≤ R := by
    calc Sacc.card ≤ Rset.card := Finset.card_filter_le _ _
      _ = R := Finset.card_range R
  -- For each accepting random tape r ∈ Sacc, at least 2^n - q(n) blocks y keep V accepting
  have hper_r : ∀ r ∈ Sacc,
      2 ^ n ≤ ((Finset.univ : Finset (Fin (2 ^ n))).filter
          (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card +
        V.timePoly.eval n := by
    intro r hr
    have hacc_r : V.accepts A (unary n) r P = true := (Finset.mem_filter.mp hr).2
    have hsub : (Finset.univ : Finset (Fin (2 ^ n))) \ queriedBlocks V A n r P ⊆
        (Finset.univ : Finset (Fin (2 ^ n))).filter
          (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true) := by
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hy ⊢
      rw [accepts_zeroOutBlock_eq_of_not_mem V A n r P hy]
      exact hacc_r
    have hcard1 : ((Finset.univ : Finset (Fin (2 ^ n))) \ queriedBlocks V A n r P).card ≤
        ((Finset.univ : Finset (Fin (2 ^ n))).filter
          (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card :=
      Finset.card_le_card hsub
    have hsdiff : ((Finset.univ : Finset (Fin (2 ^ n))) \ queriedBlocks V A n r P).card +
        (queriedBlocks V A n r P).card = 2 ^ n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      simp
    have hq := queriedBlocks_card_le V A n r P
    omega
  have hsum_r : 2 ^ n * Sacc.card ≤
      (∑ r ∈ Sacc, ((Finset.univ : Finset (Fin (2 ^ n))).filter
        (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card) +
      V.timePoly.eval n * Sacc.card := by
    calc 2 ^ n * Sacc.card
        = ∑ _r ∈ Sacc, 2 ^ n := by simp [Nat.mul_comm]
      _ ≤ ∑ r ∈ Sacc, (((Finset.univ : Finset (Fin (2 ^ n))).filter
            (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card +
            V.timePoly.eval n) := Finset.sum_le_sum hper_r
      _ = (∑ r ∈ Sacc, ((Finset.univ : Finset (Fin (2 ^ n))).filter
            (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card) +
          V.timePoly.eval n * Sacc.card := by
        rw [Finset.sum_add_distrib]
        simp [Nat.mul_comm]
  have hsum_le_all :
      (∑ r ∈ Sacc, ((Finset.univ : Finset (Fin (2 ^ n))).filter
        (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card) ≤
      (∑ r ∈ Rset, ((Finset.univ : Finset (Fin (2 ^ n))).filter
        (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hswap :
      (∑ r ∈ Rset, ((Finset.univ : Finset (Fin (2 ^ n))).filter
        (fun y => V.accepts (zeroOutBlock A n y.val) (unary n) r P = true)).card) =
      ∑ y : Fin (2 ^ n), V.accCount (zeroOutBlock A n y.val) (unary n) P := by
    simp only [Finset.card_filter, OracleIPVerifier.accCount, unary_length, Rset, R]
    rw [Finset.sum_comm]
  have hqR : V.timePoly.eval n * Sacc.card ≤ V.timePoly.eval n * R :=
    Nat.mul_le_mul_left _ hSacc_le
  dsimp only [R] at hqR
  rw [← hSacc_card]
  omega

section ClassicalMeasure

open Classical

/-- **Planted-Block Soundness Violation Count:** Whenever `6 * V.timePoly.eval n ≤ 2 ^ n` and
`V.succeedsAt A (unary n) true`, at least `2 ^ n / 4` planted blocks `y : Fin (2 ^ n)` cause `V`
to violate `(1 / 3)`-soundness on `zeroOutBlock A n y.val`. -/
theorem planted_block_soundness_violation_count (V : OracleIPVerifier) (A : Oracle) (n : Nat)
    (hq : 6 * V.timePoly.eval n ≤ 2 ^ n)
    (hsuc : V.succeedsAt A (unary n) true) :
    2 ^ n ≤ 4 * ((Finset.univ : Finset (Fin (2 ^ n))).filter
      (fun y => ¬ V.succeedsAt (zeroOutBlock A n y.val) (unary n) false)).card := by
  let R := 2 ^ V.randPoly.eval n
  have hRpos : 0 < R := Nat.two_pow_pos _
  simp only [OracleIPVerifier.succeedsAt, ↓reduceIte, unary_length] at hsuc
  obtain ⟨P₀, hP₀⟩ := hsuc
  let F := (Finset.univ : Finset (Fin (2 ^ n))).filter
    (fun y => ¬ V.succeedsAt (zeroOutBlock A n y.val) (unary n) false)
  have hcouple := planted_block_accCount_sum_bound V A n P₀
  -- Upper bound 3 * ∑ y, accCount (zeroOutBlock y) P₀
  have hper_y : ∀ y : Fin (2 ^ n),
      3 * V.accCount (zeroOutBlock A n y.val) (unary n) P₀ ≤
        if y ∈ F then 3 * R else R := by
    intro y
    by_cases hy : y ∈ F
    · simp only [hy, ↓reduceIte]
      have hle : V.accCount (zeroOutBlock A n y.val) (unary n) P₀ ≤ R := by
        unfold OracleIPVerifier.accCount
        calc _ ≤ (Finset.range (2 ^ V.randPoly.eval (unary n).length)).card :=
              Finset.card_filter_le _ _
          _ = R := by simp [R]
      omega
    · simp only [hy, ↓reduceIte]
      have hs : V.succeedsAt (zeroOutBlock A n y.val) (unary n) false := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
        exact hy
      simp only [OracleIPVerifier.succeedsAt, Bool.false_eq_true, ↓reduceIte, unary_length] at hs
      exact hs P₀
  have hsum_up :
      3 * (∑ y : Fin (2 ^ n), V.accCount (zeroOutBlock A n y.val) (unary n) P₀) ≤
        R * 2 ^ n + 2 * R * F.card := by
    rw [Finset.mul_sum]
    calc ∑ y : Fin (2 ^ n), 3 * V.accCount (zeroOutBlock A n y.val) (unary n) P₀
        ≤ ∑ y : Fin (2 ^ n), (if y ∈ F then 3 * R else R) :=
          Finset.sum_le_sum (fun y _ => hper_y y)
      _ = ∑ y : Fin (2 ^ n), (R + if y ∈ F then 2 * R else 0) := by
          apply Finset.sum_congr rfl
          intro y _; split_ifs <;> omega
      _ = (∑ _y : Fin (2 ^ n), R) + ∑ y : Fin (2 ^ n), (if y ∈ F then 2 * R else 0) :=
          Finset.sum_add_distrib
      _ = R * 2 ^ n + 2 * R * F.card := by
          simp [Finset.sum_ite, Finset.filter_mem_eq_inter, Nat.mul_comm]
  have hlow : 2 * 2 ^ n * R ≤
      3 * (∑ y : Fin (2 ^ n), V.accCount (zeroOutBlock A n y.val) (unary n) P₀) +
        3 * V.timePoly.eval n * R := by
    have h1 : 2 * 2 ^ n * R ≤ 3 * (2 ^ n * V.accCount A (unary n) P₀) := by
      have : 2 ^ n * (2 * R) ≤ 2 ^ n * (3 * V.accCount A (unary n) P₀) :=
        Nat.mul_le_mul_left (2 ^ n) hP₀
      linarith
    have h2 : 3 * (2 ^ n * V.accCount A (unary n) P₀) ≤
        3 * ((∑ y : Fin (2 ^ n), V.accCount (zeroOutBlock A n y.val) (unary n) P₀) +
          V.timePoly.eval n * R) := Nat.mul_le_mul_left 3 hcouple
    linarith
  have hR_comb : 2 ^ n * R ≤ (2 * F.card + 3 * V.timePoly.eval n) * R := by nlinarith
  have hcancel : 2 ^ n ≤ 2 * F.card + 3 * V.timePoly.eval n :=
    Nat.le_of_mul_le_mul_right hR_comb hRpos
  change 2 ^ n ≤ 4 * F.card
  omega

/-! ## Section 4: Uniform Single-Slice Fooling Bound -/

/-- **Uniform Single-Slice Fooling Theorem:** For every interactive verifier `V`, every external
oracle `A_ext` (arbitrary outside `sliceCoords n n`), and every length `n ≥ 2` with
`6 * V.timePoly.eval n ≤ 2 ^ n`, at most `15 / 16` of the `(2 ^ n) ^ (2 ^ n)` slice-`n`
assignments allow `V` to succeed on `L_ROH` at `unary n`. -/
theorem single_slice_fooling_count (V : OracleIPVerifier) (A_ext : Oracle) {n : Nat}
    (hn : 2 ≤ n) (hq : 6 * V.timePoly.eval n ≤ 2 ^ n) :
    16 * ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
      V.succeedsAt (patchSlice A_ext n σ) (unary n)
        (L_ROH (patchSlice A_ext n σ) (unary n)))).card ≤
      15 * (2 ^ n) ^ (2 ^ n) := by
  let M := 2 ^ n
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM0 : 0 < M := by omega
  have hn1 : 1 ≤ n := by omega
  let Good := (Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
    V.succeedsAt (patchSlice A_ext n σ) (unary n) (L_ROH (patchSlice A_ext n σ) (unary n)))
  let Bad := (Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
    ¬ V.succeedsAt (patchSlice A_ext n σ) (unary n) (L_ROH (patchSlice A_ext n σ) (unary n)))
  let GoodYes := (yesSlices M).filter (fun σ =>
    V.succeedsAt (patchSlice A_ext n σ) (unary n) (L_ROH (patchSlice A_ext n σ) (unary n)))
  let BadYes := (yesSlices M).filter (fun σ =>
    ¬ V.succeedsAt (patchSlice A_ext n σ) (unary n) (L_ROH (patchSlice A_ext n σ) (unary n)))
  let BadNo1 := (uniqueZeroSlices M).filter (fun τ =>
    ¬ V.succeedsAt (patchSlice A_ext n τ) (unary n) (L_ROH (patchSlice A_ext n τ) (unary n)))
  -- Apply bipartite double-counting between GoodYes and BadNo1
  have hdeg : ∀ σ ∈ GoodYes, M ≤ 4 * ((Finset.univ : Finset (Fin M)).filter
      (fun y => plantZero hM0 σ y ∈ BadNo1)).card := by
    intro σ hσ
    simp only [GoodYes, Finset.mem_filter] at hσ
    have hY : σ ∈ yesSlices M := hσ.1
    have hLtrue : L_ROH (patchSlice A_ext n σ) (unary n) = true := by
      rw [lROH_patchSlice_unary_iff A_ext hn1 σ]
      exact (Finset.mem_filter.mp hY).2
    have hsuc : V.succeedsAt (patchSlice A_ext n σ) (unary n) true := by
      simpa [hLtrue] using hσ.2
    have hviol := planted_block_soundness_violation_count V (patchSlice A_ext n σ) n hq hsuc
    have hsub : (Finset.univ : Finset (Fin M)).filter
        (fun y => ¬ V.succeedsAt (zeroOutBlock (patchSlice A_ext n σ) n y.val) (unary n) false) ⊆
        (Finset.univ : Finset (Fin M)).filter (fun y => plantZero hM0 σ y ∈ BadNo1) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hmemNo1 : plantZero hM0 σ y ∈ uniqueZeroSlices M :=
        plantZero_mem_uniqueZeroSlices hM0 hY y
      have hpatch : patchSlice A_ext n (plantZero hM0 σ y) =
          zeroOutBlock (patchSlice A_ext n σ) n y.val :=
        patchSlice_update_zero A_ext n σ y
      have hLfalse : L_ROH (patchSlice A_ext n (plantZero hM0 σ y)) (unary n) = false := by
        rw [← Bool.not_eq_true, lROH_patchSlice_unary_iff A_ext hn1]
        intro hall
        have := hall y
        simp [plantZero] at this
      simp only [BadNo1, Finset.mem_filter, hmemNo1, true_and]
      rw [hLfalse, hpatch]
      exact hy
    have hle := Finset.card_le_card hsub
    have hviol' : M ≤ 4 * ((Finset.univ : Finset (Fin M)).filter
        (fun y => ¬ V.succeedsAt (zeroOutBlock (patchSlice A_ext n σ) n y.val)
          (unary n) false)).card := hviol
    omega
  have hbip : GoodYes.card ≤ 4 * BadNo1.card :=
    bipartite_good_yes_le_four_bad_no1 hM2 GoodYes BadNo1
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdeg
  have hyes_split : GoodYes.card + BadYes.card = (yesSlices M).card :=
    Finset.card_filter_add_card_filter_not _
  have hdisj_bad : Disjoint BadYes BadNo1 :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (disjoint_yesSlices_uniqueZeroSlices M)
  have hbad_sub : BadYes ∪ BadNo1 ⊆ Bad := by
    intro σ hσ
    simp only [Finset.mem_union, BadYes, BadNo1, Bad, Finset.mem_filter, Finset.mem_univ,
      true_and] at hσ ⊢
    rcases hσ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hbad_ge : BadYes.card + BadNo1.card ≤ Bad.card := by
    rw [← Finset.card_union_of_disjoint hdisj_bad]
    exact Finset.card_le_card hbad_sub
  have hyes_card : (yesSlices M).card = (M - 1) ^ M := card_yesSlices (by omega)
  have hdens : M ^ M ≤ 4 * (M - 1) ^ M := pow_le_four_mul_pred_pow hM2
  have htot : Good.card + Bad.card = M ^ M := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (SliceAssign n)))
      (p := fun σ => V.succeedsAt (patchSlice A_ext n σ) (unary n)
        (L_ROH (patchSlice A_ext n σ) (unary n)))
    have huniv : (Finset.univ : Finset (SliceAssign n)).card = M ^ M := by
      simp [SliceAssign, M]
    simpa [Good, Bad, huniv] using h
  change 16 * Good.card ≤ 15 * M ^ M
  omega

/-! ## Section 5: Sparse Independent Slice Schedule & Single-Verifier Measure Zero -/

/-- A finite prefix assignment prescribing oracle values on `0, 1, ..., K - 1`. -/
abbrev PrefixTable (K : Nat) := Fin K → Bool

/-- Extends a length-`K` prefix table to an infinite oracle by `false` above `K`. -/
def extendPrefix {K : Nat} (p : PrefixTable K) : Oracle :=
  fun q => if h : q < K then p ⟨q, h⟩ else false

/-- `extendPrefix p` agrees with `p` below `K`. -/
@[simp] theorem extendPrefix_lt {K q : Nat} (p : PrefixTable K) (hq : q < K) :
    extendPrefix p q = p ⟨q, hq⟩ := by
  simp [extendPrefix, hq]

/-- Threshold length `thresh V ≥ 2` above which `6 * V.timePoly.eval m ≤ 2 ^ m`. -/
noncomputable def thresh (V : OracleIPVerifier) : Nat :=
  Classical.choose (exists_exp_dominates_poly 6 V.timePoly)

/-- `2 ≤ thresh V`. -/
theorem two_le_thresh (V : OracleIPVerifier) : 2 ≤ thresh V :=
  (Classical.choose_spec (exists_exp_dominates_poly 6 V.timePoly)).1

/-- For every `m ≥ thresh V`, `6 * V.timePoly.eval m ≤ 2 ^ m`. -/
theorem six_mul_timePoly_le_pow_of_ge_thresh (V : OracleIPVerifier) {m : Nat}
    (hm : thresh V ≤ m) : 6 * V.timePoly.eval m ≤ 2 ^ m :=
  (Classical.choose_spec (exists_exp_dominates_poly 6 V.timePoly)).2 m hm

/-- Mutually defined sparse cutoff sequence `cutoffSeq V k` (strictly exceeding all prior slices
and query ranges). -/
noncomputable def cutoffSeq (V : OracleIPVerifier) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let n := max (thresh V) (cutoffSeq V k)
    max (cutoffSeq V k) (max (2 ^ V.spacePoly.eval n) (2 ^ (4 * n)))

/-- Sparse slice length `sliceSeq V k := max (thresh V) (cutoffSeq V k)`. -/
noncomputable def sliceSeq (V : OracleIPVerifier) (k : Nat) : Nat :=
  max (thresh V) (cutoffSeq V k)

/-- `2 ≤ sliceSeq V k` for every `k`. -/
theorem two_le_sliceSeq (V : OracleIPVerifier) (k : Nat) : 2 ≤ sliceSeq V k :=
  le_trans (two_le_thresh V) (le_max_left _ _)

/-- `6 * V.timePoly.eval (sliceSeq V k) ≤ 2 ^ (sliceSeq V k)` for every `k`. -/
theorem six_mul_timePoly_sliceSeq (V : OracleIPVerifier) (k : Nat) :
    6 * V.timePoly.eval (sliceSeq V k) ≤ 2 ^ (sliceSeq V k) :=
  six_mul_timePoly_le_pow_of_ge_thresh V (le_max_left _ _)

/-- `cutoffSeq V k ≤ sliceSeq V k`. -/
theorem cutoffSeq_le_sliceSeq (V : OracleIPVerifier) (k : Nat) :
    cutoffSeq V k ≤ sliceSeq V k :=
  le_max_right _ _

/-- `cutoffSeq V` is monotone (`cutoffSeq V k ≤ cutoffSeq V (k + 1)`). -/
theorem cutoffSeq_mono_step (V : OracleIPVerifier) (k : Nat) :
    cutoffSeq V k ≤ cutoffSeq V (k + 1) :=
  le_max_left _ _

/-- `cutoffSeq V` is monotone across arbitrary indices `i ≤ j`. -/
theorem cutoffSeq_mono (V : OracleIPVerifier) {i j : Nat} (hij : i ≤ j) :
    cutoffSeq V i ≤ cutoffSeq V j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact le_rfl
  | succ m ih => exact le_trans ih (cutoffSeq_mono_step V (i + m))

/-- `2 ^ V.spacePoly.eval (sliceSeq V k) ≤ cutoffSeq V (k + 1)`. -/
theorem queryBound_le_cutoffSeq_succ (V : OracleIPVerifier) (k : Nat) :
    2 ^ V.spacePoly.eval (sliceSeq V k) ≤ cutoffSeq V (k + 1) :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- `2 ^ (4 * sliceSeq V k) ≤ cutoffSeq V (k + 1)`. -/
theorem sliceMax_le_cutoffSeq_succ (V : OracleIPVerifier) (k : Nat) :
    2 ^ (4 * sliceSeq V k) ≤ cutoffSeq V (k + 1) :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Every coordinate in `sliceCoords (sliceSeq V k) (sliceSeq V k)` lies in the half-open band
`[cutoffSeq V k, cutoffSeq V (k + 1))`. -/
theorem mem_sliceCoords_band (V : OracleIPVerifier) (k : Nat)
    {q : Nat} (hq : q ∈ sliceCoords (sliceSeq V k) (sliceSeq V k)) :
    cutoffSeq V k ≤ q ∧ q < cutoffSeq V (k + 1) := by
  have h1 : sliceSeq V k ≤ q := le_of_mem_sliceCoords hq
  have h2 : q < 2 ^ (4 * sliceSeq V k) :=
    lt_pow_of_mem_sliceCoords (by have := two_le_sliceSeq V k; omega) hq
  exact ⟨le_trans (cutoffSeq_le_sliceSeq V k) h1,
    lt_of_lt_of_le h2 (sliceMax_le_cutoffSeq_succ V k)⟩

/-- Locality Lemma: `V.succeedsAt A (unary (sliceSeq V i)) (L_ROH A (unary (sliceSeq V i)))`
depends ONLY on oracle coordinates `< cutoffSeq V (i + 1)`. -/
theorem succeedsAt_sliceSeq_dependsBelow (V : OracleIPVerifier) (i : Nat)
    {A A' : Oracle} (h : ∀ q < cutoffSeq V (i + 1), A q = A' q) :
    V.succeedsAt A (unary (sliceSeq V i)) (L_ROH A (unary (sliceSeq V i))) ↔
      V.succeedsAt A' (unary (sliceSeq V i)) (L_ROH A' (unary (sliceSeq V i))) := by
  let n := sliceSeq V i
  have hn1 : 1 ≤ n := by have := two_le_sliceSeq V i; omega
  have hL : L_ROH A (unary n) = L_ROH A' (unary n) := by
    apply Bool.eq_iff_iff.mpr
    rw [lROH_unary A hn1, lROH_unary A' hn1, hasNoZeroBlock_eq_true_iff,
      hasNoZeroBlock_eq_true_iff]
    constructor <;> intro hall y hy <;> obtain ⟨j, hj, hbit⟩ := hall y hy
    · refine ⟨j, hj, ?_⟩
      have hlt : sliceBit n y j < cutoffSeq V (i + 1) :=
        lt_of_lt_of_le (sliceBit_lt_pow hn1 hy hj) (sliceMax_le_cutoffSeq_succ V i)
      rw [← h _ hlt]; exact hbit
    · refine ⟨j, hj, ?_⟩
      have hlt : sliceBit n y j < cutoffSeq V (i + 1) :=
        lt_of_lt_of_le (sliceBit_lt_pow hn1 hy hj) (sliceMax_le_cutoffSeq_succ V i)
      rw [h _ hlt]; exact hbit
  have hacc : ∀ (r : Nat) (P : Prover),
      V.accepts A (unary n) r P = V.accepts A' (unary n) r P := by
    intro r P
    unfold OracleIPVerifier.accepts OracleIPVerifier.run
    have hrun := runSteps_agree_of_oracle_eq A A' P
      (2 ^ V.spacePoly.eval (unary n).length) (V.timePoly.eval (unary n).length)
      (initState (unary n) 0 r (2 ^ V.spacePoly.eval (unary n).length) V.stmt)
      (by
        intro q hq
        have hlt_cap := runSteps_queries_lt A P (Nat.two_pow_pos _)
          (V.timePoly.eval (unary n).length) _ (by simp [initState]) q hq
        simp only [unary_length] at hlt_cap
        exact h q (lt_of_lt_of_le hlt_cap (queryBound_le_cutoffSeq_succ V i)))
    rw [hrun]
  have hcnt : ∀ P : Prover, V.accCount A (unary n) P = V.accCount A' (unary n) P := by
    intro P; unfold OracleIPVerifier.accCount
    congr 1; ext r; simp [hacc r P]
  rw [hL]
  unfold OracleIPVerifier.succeedsAt
  simp [hcnt, n]

/-- Set of length-`cutoffSeq V k` prefix tables on which `V` succeeds at all slices `0, ..., k - 1`. -/
noncomputable def goodPrefixes (V : OracleIPVerifier) (k : Nat) :
    Finset (PrefixTable (cutoffSeq V k)) :=
  Finset.univ.filter (fun p =>
    ∀ i < k, V.succeedsAt (extendPrefix p) (unary (sliceSeq V i))
      (L_ROH (extendPrefix p) (unary (sliceSeq V i))))

/-- Explicit bijection between `PrefixTable K₁` (`Fin K₁ → Bool`) and
`({q : Fin K₁ // q.val ∉ sliceCoords n n} → Bool) × SliceAssign n` whenever
`sliceCoords n n ⊆ Finset.range K₁`. -/
def equivPrefixRestSlice (n K₁ : Nat)
    (hsub : ∀ q ∈ sliceCoords n n, q < K₁) :
    PrefixTable K₁ ≃ ({ q : Fin K₁ // q.val ∉ sliceCoords n n } → Bool) × SliceAssign n where
  toFun p :=
    (fun q => p q.val,
     fun y => ⟨bitsToNatRec n (fun i =>
        if hi : i < n then
          p ⟨sliceBit n y.val i, hsub _ (by
            simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range]
            exact ⟨(y.val, i), ⟨y.isLt, hi⟩, rfl⟩)⟩
        else false), bitsToNatRec_lt_pow n _⟩)
  invFun rs q :=
    if h : q.val ∈ sliceCoords n n then
      let u := Nat.unpair (Nat.unpair q.val).2
      if hu : u.1 < 2 ^ n then Nat.testBit (rs.2 ⟨u.1, hu⟩).val u.2 else false
    else
      rs.1 ⟨q, h⟩
  left_inv p := by
    funext q
    dsimp only
    by_cases h : q.val ∈ sliceCoords n n
    · simp only [h, ↓reduceDIte]
      have hmem := h
      simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hmem
      obtain ⟨⟨y, i⟩, ⟨hy, hi⟩, heq⟩ := hmem
      have hu1 : (Nat.unpair (Nat.unpair q.val).2).1 = y := by
        rw [← heq, sliceBit, Nat.unpair_pair, Nat.unpair_pair]
      have hu2 : (Nat.unpair (Nat.unpair q.val).2).2 = i := by
        rw [← heq, sliceBit, Nat.unpair_pair, Nat.unpair_pair]
      have hlt : (Nat.unpair (Nat.unpair q.val).2).1 < 2 ^ n := by rw [hu1]; exact hy
      simp only [hlt, ↓reduceDIte]
      rw [testBit_bitsToNatRec n _ (by rw [hu2]; exact hi)]
      have hhi : (Nat.unpair (Nat.unpair q.val).2).2 < n := by rw [hu2]; exact hi
      simp only [hhi, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp only [hu1, hu2, heq]
    · simp [h]
  right_inv rs := by
    apply Prod.ext
    · funext ⟨q, hq⟩
      simp [hq]
    · funext y
      apply Fin.ext
      dsimp only
      have hbits : ∀ i < n,
          (if hi : i < n then
            (if h : sliceBit n y.val i ∈ sliceCoords n n then
              let u := Nat.unpair (Nat.unpair (sliceBit n y.val i)).2
              if hu : u.1 < 2 ^ n then Nat.testBit (rs.2 ⟨u.1, hu⟩).val u.2 else false
            else rs.1 ⟨⟨sliceBit n y.val i, hsub _ (by
              simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range]
              exact ⟨(y.val, i), ⟨y.isLt, hi⟩, rfl⟩)⟩, h⟩)
          else false) = Nat.testBit (rs.2 y).val i := by
        intro i hi
        have hmem : sliceBit n y.val i ∈ sliceCoords n n := by
          simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range]
          exact ⟨(y.val, i), ⟨y.isLt, hi⟩, rfl⟩
        simp only [hi, ↓reduceDIte, hmem]
        simp only [sliceBit, Nat.unpair_pair, y.isLt, ↓reduceDIte, Fin.eta]
      have hrec_eq : ∀ (m : Nat) (f g : Nat → Bool), (∀ i < m, f i = g i) →
          bitsToNatRec m f = bitsToNatRec m g := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ t ih =>
          intro f g hfg
          simp only [bitsToNatRec, hfg 0 (Nat.succ_pos t)]
          congr 2
          exact ih _ _ (fun i hi => hfg (i + 1) (by omega))
      rw [hrec_eq n _ (Nat.testBit (rs.2 y).val) hbits]
      exact bitsToNatRec_testBit n (rs.2 y).isLt

/-- **Multi-Slice Inductive Step:** Extending from `k` slices to `k + 1` slices shrinks the good
prefix fraction by at least a factor of `15 / 16`:
`16 * card(good(k+1)) * 2^(K_k) ≤ 15 * card(good(k)) * 2^(K_{k+1})`. -/
theorem goodPrefixes_card_step (V : OracleIPVerifier) (k : Nat) :
    16 * (goodPrefixes V (k + 1)).card * 2 ^ (cutoffSeq V k) ≤
      15 * (goodPrefixes V k).card * 2 ^ (cutoffSeq V (k + 1)) := by
  let K₀ := cutoffSeq V k
  let K₁ := cutoffSeq V (k + 1)
  let n := sliceSeq V k
  have hK01 : K₀ ≤ K₁ := cutoffSeq_mono_step V k
  have hsub : ∀ q ∈ sliceCoords n n, q < K₁ := fun q hq => (mem_sliceCoords_band V k hq).2
  have hdisj : ∀ q < K₀, q ∉ sliceCoords n n := fun q hq hm => by
    have := (mem_sliceCoords_band V k hm).1; omega
  let RestType := { q : Fin K₁ // q.val ∉ sliceCoords n n } → Bool
  let MidType := { q : Fin K₁ // K₀ ≤ q.val ∧ q.val ∉ sliceCoords n n } → Bool
  let e1 := equivPrefixRestSlice n K₁ hsub
  -- RestType splits cleanly into PrefixTable K₀ × MidType
  let eRest : RestType ≃ PrefixTable K₀ × MidType :=
    { toFun := fun r =>
        (fun i => r ⟨⟨i.val, lt_of_lt_of_le i.isLt hK01⟩, hdisj i.val i.isLt⟩,
         fun j => r ⟨j.val, j.property.2⟩)
      invFun := fun pm q =>
        if h : q.val.val < K₀ then pm.1 ⟨q.val.val, h⟩
        else pm.2 ⟨q.val, ⟨by omega, q.property⟩⟩
      left_inv := fun r => by
        funext ⟨q, hq⟩
        dsimp only
        split_ifs <;> rfl
      right_inv := fun ⟨p, m⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨q, hq1, hq2⟩
          have hnot : ¬ q.val < K₀ := by omega
          simp [hnot] }
  -- Helper: oracle built from (r, σ) agrees with patchSlice (extendRest r) n σ below K₁
  let extendRest : RestType → Oracle := fun r q =>
    if h : q < K₁ then
      if hS : q ∈ sliceCoords n n then false else r ⟨⟨q, h⟩, hS⟩
    else false
  have hext_eq : ∀ (r : RestType) (σ : SliceAssign n) (q : Nat), q < K₁ →
      extendPrefix (e1.symm (r, σ)) q = patchSlice (extendRest r) n σ q := by
    intro r σ q hq
    rw [extendPrefix_lt _ hq]
    dsimp only [e1, equivPrefixRestSlice, Equiv.coe_fn_symm_mk]
    by_cases hS : q ∈ sliceCoords n n
    · simp only [hS, ↓reduceDIte]
      have hmem := hS
      simp only [sliceCoords, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hmem
      obtain ⟨⟨y, i⟩, ⟨hy, hi⟩, heq⟩ := hmem
      subst heq
      have hlt : (Nat.unpair (Nat.unpair (sliceBit n y i)).2).1 < 2 ^ n := by
        simpa [sliceBit] using hy
      simp only [hlt, ↓reduceDIte]
      rw [patchSlice_sliceBit (extendRest r) σ hy hi]
      simp [sliceBit]
    · simp only [hS, ↓reduceDIte]
      rw [patchSlice_of_not_mem (extendRest r) n σ hS]
      simp [extendRest, hq, hS]
  -- Prefix agreement below K₀ between extendPrefix (e1.symm (r, σ)) and extendPrefix (eRest r).1
  have hpre_eq : ∀ (r : RestType) (σ : SliceAssign n) (q : Nat), q < K₀ →
      extendPrefix (e1.symm (r, σ)) q = extendPrefix (eRest r).1 q := by
    intro r σ q hq
    rw [extendPrefix_lt _ (lt_of_lt_of_le hq hK01), extendPrefix_lt _ hq]
    dsimp only [e1, equivPrefixRestSlice, Equiv.coe_fn_symm_mk, eRest, Equiv.coe_fn_mk]
    simp [hdisj q hq]
  -- Rewrite (goodPrefixes V (k + 1)).card by summing over r : RestType and σ : SliceAssign n
  let GoodRest : Finset RestType :=
    Finset.univ.filter (fun r => (eRest r).1 ∈ goodPrefixes V k)
  have hcard_good : (goodPrefixes V (k + 1)).card ≤
      ∑ r ∈ GoodRest, ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
        V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
          (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).card := by
    have hbij : (goodPrefixes V (k + 1)).card =
        ((Finset.univ : Finset (RestType × SliceAssign n)).filter (fun rs =>
          e1.symm rs ∈ goodPrefixes V (k + 1))).card := by
      let S := (Finset.univ : Finset (RestType × SliceAssign n)).filter
        (fun rs => e1.symm rs ∈ goodPrefixes V (k + 1))
      have himg : S.image e1.symm = goodPrefixes V (k + 1) := by
        ext p
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rs, hrs, rfl⟩; exact hrs
        · intro hp; exact ⟨e1 p, by simpa using hp, e1.symm_apply_apply p⟩
      calc (goodPrefixes V (k + 1)).card = (S.image e1.symm).card := by rw [himg]
        _ = S.card := Finset.card_image_of_injective S e1.symm.injective
    rw [hbij]
    have hsub_prod :
        ((Finset.univ : Finset (RestType × SliceAssign n)).filter
          (fun rs => e1.symm rs ∈ goodPrefixes V (k + 1))) ⊆
        GoodRest.biUnion (fun r =>
          ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
            V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
              (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).image (fun σ => (r, σ))) := by
      intro ⟨r, σ⟩ hrs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodPrefixes] at hrs
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.mk.injEq, exists_eq_right_right, exists_eq_left]
      refine ⟨?_, ?_⟩
      · simp only [GoodRest, Finset.mem_filter, Finset.mem_univ, true_and, goodPrefixes]
        intro i hi
        have hi_lt : cutoffSeq V (i + 1) ≤ K₀ := cutoffSeq_mono V (by omega)
        have hloc := succeedsAt_sliceSeq_dependsBelow V i
          (A := extendPrefix (e1.symm (r, σ))) (A' := extendPrefix (eRest r).1)
          (fun q hq => hpre_eq r σ q (lt_of_lt_of_le hq hi_lt))
        exact hloc.mp (hrs i (by omega))
      · have hloc := succeedsAt_sliceSeq_dependsBelow V k
          (A := extendPrefix (e1.symm (r, σ))) (A' := patchSlice (extendRest r) n σ)
          (fun q hq => hext_eq r σ q hq)
        exact hloc.mp (hrs k (Nat.lt_succ_self k))
    calc _ ≤ (GoodRest.biUnion (fun r =>
          ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
            V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
              (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).image (fun σ => (r, σ)))).card :=
          Finset.card_le_card hsub_prod
      _ ≤ ∑ r ∈ GoodRest, (((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
            V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
              (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).image (fun σ => (r, σ))).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ GoodRest, ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
            V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
              (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).card := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.card_image_of_injective]
          intro σ₁ σ₂ h; exact (Prod.mk.inj h).2
  -- Apply single_slice_fooling_count to every r ∈ GoodRest
  have h16 : 16 * (goodPrefixes V (k + 1)).card ≤
      15 * GoodRest.card * (2 ^ n) ^ (2 ^ n) := by
    calc 16 * (goodPrefixes V (k + 1)).card
        ≤ 16 * ∑ r ∈ GoodRest, ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
            V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
              (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).card :=
          Nat.mul_le_mul_left 16 hcard_good
      _ = ∑ r ∈ GoodRest, 16 * ((Finset.univ : Finset (SliceAssign n)).filter (fun σ =>
            V.succeedsAt (patchSlice (extendRest r) n σ) (unary n)
              (L_ROH (patchSlice (extendRest r) n σ) (unary n)))).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _r ∈ GoodRest, 15 * (2 ^ n) ^ (2 ^ n) :=
          Finset.sum_le_sum (fun r _ =>
            single_slice_fooling_count V (extendRest r) (two_le_sliceSeq V k)
              (six_mul_timePoly_sliceSeq V k))
      _ = 15 * GoodRest.card * (2 ^ n) ^ (2 ^ n) := by simp; ring
  -- Compute GoodRest.card = (goodPrefixes V k).card * Fintype.card MidType
  have hGoodRest_card : GoodRest.card = (goodPrefixes V k).card * Fintype.card MidType := by
    have himg : (goodPrefixes V k ×ˢ (Finset.univ : Finset MidType)).image eRest.symm =
        GoodRest := by
      ext r
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, GoodRest,
        Finset.mem_filter]
      constructor
      · rintro ⟨pm, hpm, rfl⟩
        rw [eRest.apply_symm_apply]
        exact ⟨trivial, hpm⟩
      · intro hr; exact ⟨eRest r, hr.2, eRest.symm_apply_apply r⟩
    rw [← himg, Finset.card_image_of_injective _ eRest.symm.injective, Finset.card_product,
      Finset.card_univ]
  -- Total cardinality identity: 2 ^ K₀ * Fintype.card MidType * (2 ^ n) ^ (2 ^ n) = 2 ^ K₁
  have htot_card : 2 ^ K₀ * Fintype.card MidType * (2 ^ n) ^ (2 ^ n) = 2 ^ K₁ := by
    have h1 : Fintype.card (PrefixTable K₁) = Fintype.card RestType * Fintype.card (SliceAssign n) := by
      rw [Fintype.card_congr e1, Fintype.card_prod]
    have h2 : Fintype.card RestType = Fintype.card (PrefixTable K₀) * Fintype.card MidType := by
      rw [Fintype.card_congr eRest, Fintype.card_prod]
    have hP0 : Fintype.card (PrefixTable K₀) = 2 ^ K₀ := by
      simp only [PrefixTable, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hP1 : Fintype.card (PrefixTable K₁) = 2 ^ K₁ := by
      simp only [PrefixTable, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hSl : Fintype.card (SliceAssign n) = (2 ^ n) ^ (2 ^ n) := by
      simp only [SliceAssign, Fintype.card_fun, Fintype.card_fin]
    rw [h2, hP0, hP1, hSl] at h1
    exact h1.symm
  -- Combine into the final product inequality
  have hmul : 16 * (goodPrefixes V (k + 1)).card * 2 ^ K₀ ≤
      15 * (goodPrefixes V k).card * (2 ^ K₀ * Fintype.card MidType * (2 ^ n) ^ (2 ^ n)) := by
    have h1 := Nat.mul_le_mul_right (2 ^ K₀) h16
    rw [hGoodRest_card] at h1
    linarith
  rwa [htot_card] at hmul

/-- **Multi-Slice Exponential Decay Bound:** After `k` sparse slices, the fraction of surviving
prefixes is at most `(15 / 16) ^ k`:
`16 ^ k * (goodPrefixes V k).card ≤ 15 ^ k * 2 ^ (cutoffSeq V k)`. -/
theorem multi_slice_goodPrefixes_bound (V : OracleIPVerifier) (k : Nat) :
    16 ^ k * (goodPrefixes V k).card ≤ 15 ^ k * 2 ^ (cutoffSeq V k) := by
  induction k with
  | zero =>
    have hcard : (goodPrefixes V 0).card ≤ (Finset.univ : Finset (PrefixTable (cutoffSeq V 0))).card :=
      Finset.card_filter_le _ _
    have huniv : (Finset.univ : Finset (PrefixTable (cutoffSeq V 0))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun]; simp [cutoffSeq]
      exact Fintype.card_fin 0
    simpa [cutoffSeq] using le_trans hcard (le_of_eq huniv)
  | succ m ih =>
    have hstep := goodPrefixes_card_step V m
    have hpos : 0 < 2 ^ (cutoffSeq V m) := Nat.two_pow_pos _
    have h1 : 16 ^ (m + 1) * (goodPrefixes V (m + 1)).card * 2 ^ (cutoffSeq V m) ≤
        15 ^ (m + 1) * 2 ^ (cutoffSeq V (m + 1)) * 2 ^ (cutoffSeq V m) := by
      calc 16 ^ (m + 1) * (goodPrefixes V (m + 1)).card * 2 ^ (cutoffSeq V m)
          = 16 ^ m * (16 * (goodPrefixes V (m + 1)).card * 2 ^ (cutoffSeq V m)) := by
            rw [pow_succ]; ring
        _ ≤ 16 ^ m * (15 * (goodPrefixes V m).card * 2 ^ (cutoffSeq V (m + 1))) :=
            Nat.mul_le_mul_left _ hstep
        _ = 15 * (16 ^ m * (goodPrefixes V m).card) * 2 ^ (cutoffSeq V (m + 1)) := by ring
        _ ≤ 15 * (15 ^ m * 2 ^ (cutoffSeq V m)) * 2 ^ (cutoffSeq V (m + 1)) := by
            have := Nat.mul_le_mul_left 15 ih
            exact Nat.mul_le_mul_right _ this
        _ = 15 ^ (m + 1) * 2 ^ (cutoffSeq V (m + 1)) * 2 ^ (cutoffSeq V m) := by
            rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h1 hpos

/-- Rational form of the multi-slice exponential decay bound. -/
theorem multi_slice_goodPrefixes_rat_bound (V : OracleIPVerifier) (k : Nat) :
    ((goodPrefixes V k).card : Rat) * (1 / 2 : Rat) ^ (cutoffSeq V k) ≤ (15 / 16 : Rat) ^ k := by
  have hnat := multi_slice_goodPrefixes_bound V k
  have hrat : (16 : Rat) ^ k * ((goodPrefixes V k).card : Rat) ≤
      (15 : Rat) ^ k * (2 : Rat) ^ (cutoffSeq V k) := by exact_mod_cast hnat
  have h16pos : (0 : Rat) < (16 : Rat) ^ k := by positivity
  have h2pos : (0 : Rat) < (2 : Rat) ^ (cutoffSeq V k) := by positivity
  have hl : ((goodPrefixes V k).card : Rat) * (1 / 2 : Rat) ^ (cutoffSeq V k) =
      ((goodPrefixes V k).card : Rat) / (2 : Rat) ^ (cutoffSeq V k) := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hr : (15 / 16 : Rat) ^ k = (15 : Rat) ^ k / (16 : Rat) ^ k := div_pow _ _ _
  rw [hl, hr, div_le_div_iff₀ h2pos h16pos]
  linarith

/-- **Single-Verifier Null Theorem:** For every concrete interactive proof verifier
`V : OracleIPVerifier`, the set of oracles on which `V` decides `L_ROH(A)` has constructive
dyadic outer measure zero (`IsDyadicNull`). -/
theorem single_verifier_decides_lROH_null (V : OracleIPVerifier) :
    IsDyadicNull {A : Oracle | V.decides A (L_ROH A)} := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨k, hk⟩ := exists_fifteen_sixteenth_pow_lt hε2
  obtain ⟨k₀, hk₀⟩ := exists_half_pow_lt hε2
  let K := cutoffSeq V k
  let L : List (PrefixTable K) := (goodPrefixes V k).toList
  have hLlen : L.length = (goodPrefixes V k).card := Finset.length_toList _
  let C : Nat → Cylinder := fun m =>
    if hm : m < L.length then
      ⟨Finset.range K, extendPrefix (L.get ⟨m, hm⟩)⟩
    else
      ⟨Finset.range (k₀ + m + 1), fun _ => false⟩
  refine ⟨C, ?_, ?_⟩
  · intro A hA
    let pA : PrefixTable K := fun i => A i.val
    have hpA : pA ∈ goodPrefixes V k := by
      classical
      simp only [goodPrefixes, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      have hi_le : cutoffSeq V (i + 1) ≤ K := cutoffSeq_mono V (by omega)
      have hloc := succeedsAt_sliceSeq_dependsBelow V i (A := A) (A' := extendPrefix pA)
        (fun q hq => by
          have hqK : q < K := lt_of_lt_of_le hq hi_le
          simp [pA, extendPrefix_lt _ hqK])
      exact hloc.mp (hA (unary (sliceSeq V i)))
    have hmemL : pA ∈ L := Finset.mem_toList.mpr hpA
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmemL
    refine ⟨idx.val, ?_⟩
    simp only [C, idx.isLt, ↓reduceDIte, Cylinder.mem, Finset.mem_range]
    intro q hq
    rw [extendPrefix_lt _ hq, hidx]
  · intro N
    have hle : ∑ m ∈ Finset.range N, (C m).weight ≤
        (∑ m ∈ Finset.range L.length, ((1 / 2 : Rat) ^ K)) +
        ∑ m ∈ Finset.range N, ((1 / 2 : Rat) ^ (k₀ + m + 1)) := by
      have hterm : ∀ m ∈ Finset.range N, (C m).weight ≤
          (if m < L.length then (1 / 2 : Rat) ^ K else 0) + (1 / 2 : Rat) ^ (k₀ + m + 1) := by
        intro m _
        by_cases hm : m < L.length
        · simp only [C, hm, ↓reduceDIte, ↓reduceIte, Cylinder.weight, Finset.card_range]
          have : (0 : Rat) ≤ (1 / 2 : Rat) ^ (k₀ + m + 1) := by positivity
          linarith
        · simp only [C, hm, ↓reduceDIte, ↓reduceIte, Cylinder.weight, Finset.card_range, zero_add]
          exact le_rfl
      calc ∑ m ∈ Finset.range N, (C m).weight
          ≤ ∑ m ∈ Finset.range N,
              ((if m < L.length then (1 / 2 : Rat) ^ K else 0) + (1 / 2 : Rat) ^ (k₀ + m + 1)) :=
            Finset.sum_le_sum hterm
        _ = (∑ m ∈ Finset.range N, if m < L.length then (1 / 2 : Rat) ^ K else 0) +
              ∑ m ∈ Finset.range N, (1 / 2 : Rat) ^ (k₀ + m + 1) := Finset.sum_add_distrib
        _ ≤ (∑ m ∈ Finset.range L.length, (1 / 2 : Rat) ^ K) +
              ∑ m ∈ Finset.range N, (1 / 2 : Rat) ^ (k₀ + m + 1) := by
            have hpart : (∑ m ∈ Finset.range N, if m < L.length then (1 / 2 : Rat) ^ K else 0) ≤
                ∑ m ∈ Finset.range L.length, (1 / 2 : Rat) ^ K := by
              rw [← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm
                simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
                exact hm.2
              · intro m _ _; positivity
            linarith
    have hpart1 : ∑ _m ∈ Finset.range L.length, ((1 / 2 : Rat) ^ K) ≤ (15 / 16 : Rat) ^ k := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hLlen]
      exact multi_slice_goodPrefixes_rat_bound V k
    have hpart2 : ∑ m ∈ Finset.range N, ((1 / 2 : Rat) ^ (k₀ + m + 1)) < ε / 2 := by
      have hfac : ∑ m ∈ Finset.range N, ((1 / 2 : Rat) ^ (k₀ + m + 1)) =
          (1 / 2 : Rat) ^ k₀ * ∑ m ∈ Finset.range N, (1 / 2 : Rat) ^ (m + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        have heq : k₀ + m + 1 = k₀ + (m + 1) := by omega
        rw [heq, pow_add]
      rw [hfac]
      have hpos : (0 : Rat) < (1 / 2 : Rat) ^ k₀ := by positivity
      have hlt1 := sum_half_pow_succ_lt_one N
      nlinarith
    linarith

/-- Single-verifier Cantor-measure zero corollary. -/
theorem single_verifier_decides_lROH_cantorMeasure_zero (V : OracleIPVerifier) :
    cantorMeasure {A : Oracle | V.decides A (L_ROH A)} = 0 :=
  isDyadicNull_imp_cantorMeasure_zero (single_verifier_decides_lROH_null V)

end ClassicalMeasure

end PNP.CCGH94
