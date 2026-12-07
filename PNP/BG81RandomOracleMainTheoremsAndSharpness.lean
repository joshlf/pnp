/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BG81RandomOracleMeasureCore
import PNP.BG81RandomOracleBPPCollapseCore

/-!
# Bennett & Gill (1981): Main Random-Oracle Separation, Collapse, and Sharpness Theorems

This module proves all three headline measure-1 theorems of Charles H. Bennett and John Gill (1981),
*"Relative to a Random Oracle `A`, `P^A ≠ NP^A ≠ co-NP^A` with Probability `1`"* (*SIAM Journal on
Computing*, Vol. 10, Issue 1, pp. 96–113, `doi:10.1137/0210008`), over the exact dyadic Cantor outer
measure `IsMeasureZero` defined in `PNP.BG81RandomOracleMeasureCore`, together with exception-oracle
sharpness, query-budget sharpness, and kernel-checked finite witnesses:

1. **Section 1 — Finite-Slice Counting and Unified `7/8` Bipartite Fooling Lemma**:
   Proves the elementary rational bound `m^m ≤ 4 * (m - 1)^m` for `m ≥ 2` without transcendental
   analysis, characterizes the zero-free slice `BlockSlice n := Fin (2^n) → Fin n → Bool` of size
   `(2^n)^(2^n)` with `(2^n - 1)^(2^n)` zero-free configurations, and establishes the unified
   bipartite double-counting lemma `bipartite_correct_card_le`: any nondeterministic verifier making
   at most `q` queries with `2 * q ≤ 2^n` agrees with `isZeroFree` on at most `7/8` of all slices.
2. **Section 2 — Sparsified-Slice Prefix-Cube Tower and `Pr_A[P^A ≠ NP^A] = Pr_A[NP^A ≠ co-NP^A] = 1`**:
   Constructs a rapidly growing sequence of input lengths `nSeq k` whose query horizons are strictly
   disjoint, proves by prefix-cube induction that every fixed `NPOracleProg` agrees with `coL_block`
   across slices `0, ..., k` on fraction at most `(7/8)^(k + 1)` of prefixes, and concludes via
   countable union over `npProgEquiv` that both `{A | InNP A (coL_block A)}` and
   `{A | InP A (L_block A)}` have Cantor measure zero.
3. **Section 3 — `Pr_A[P^A = BPP^A] = Pr_A[P^A = RP^A] = 1`, Joint Witness, and Cylinder Density**:
   Combines the separation theorems with `PNP.BG81RandomOracleBPPCollapseCore.isMeasureZero_BPP_ne_P`
   and `isMeasureZero_RP_ne_P` to obtain a joint measure-1 event and an explicit nonempty existence
   witness inside every nonempty dyadic cylinder.
4. **Section 4 — Sharpness and Kernel-Checked Finite Witnesses**:
   Demonstrates that neither the measure-0 exception set (`allFalseOracle`, `allTrueOracle`) nor the
   subexponential query bound (`exactSliceDetProg n` deciding `L_block A` on `1^n` with `n * 2^n`
   queries and zero error on every oracle) can be dropped, and provides `decide`-checked witnesses at
   `n = 2` for zero-free/unique-zero counts, single-query error counts, fooling plants, and disjoint
   coin addresses.
-/

namespace PNP.BG81RandomOracleMainTheoremsAndSharpness

open PNP.BG81RandomOracleMeasureCore
open PNP.BG81RandomOracleBPPCollapseCore

/-! ## Section 1: Finite-Slice Counting and Unified Bipartite Fooling Lemma -/

/-- Elementary factorial lower bound `2^(j - 1) ≤ j!` for all `j ≥ 1`. -/
theorem two_pow_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | j + 2, _ => by
    have ih := two_pow_pred_le_factorial (j + 1) (by omega)
    have hstep : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hfac : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
    have h2le : 2 ≤ j + 2 := by omega
    calc
      2 ^ (j + 2 - 1) = 2 * 2 ^ (j + 1 - 1) := by simpa using hstep
      _ ≤ (j + 2) * (j + 1).factorial := Nat.mul_le_mul h2le ih
      _ = (j + 2).factorial := hfac.symm

/-- Descending-factorial bound `Nat.choose k j * j! ≤ k^j` for all `k, j : Nat`. -/
theorem choose_mul_factorial_le_pow (k j : Nat) : k.choose j * j.factorial ≤ k ^ j := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow k j

/-- Rational binomial upper bound `(1 + 1 / k)^k ≤ 3` for every `k ≥ 1`, using the geometric tail
sum `geom_half_sum_lt_one` from `BG81RandomOracleMeasureCore`. -/
theorem one_add_inv_pow_le_three {k : Nat} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℚ)) ^ k ≤ 3 := by
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hcomm : (1 + 1 / (k : ℚ)) ^ k = (1 / (k : ℚ) + 1) ^ k := by ring
  rw [hcomm, add_pow]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  have hterm : ∀ j : Nat,
      (1 / (k : ℚ)) ^ (j + 1) * 1 ^ (k - (j + 1)) * (k.choose (j + 1) : ℚ) ≤
        (1 / 2 : ℚ) ^ j := by
    intro j
    rw [one_pow, mul_one, one_div, inv_pow]
    have hch : k.choose (j + 1) * 2 ^ j ≤ k ^ (j + 1) := by
      have hfac := two_pow_pred_le_factorial (j + 1) (by omega)
      have hdesc := choose_mul_factorial_le_pow k (j + 1)
      have hmul : k.choose (j + 1) * 2 ^ j ≤ k.choose (j + 1) * (j + 1).factorial :=
        Nat.mul_le_mul_left _ (by simpa using hfac)
      exact le_trans hmul hdesc
    have hchq : (k.choose (j + 1) : ℚ) * (2 : ℚ) ^ j ≤ (k : ℚ) ^ (j + 1) := by
      exact_mod_cast hch
    have hkp : (0 : ℚ) < (k : ℚ) ^ (j + 1) := pow_pos hkpos _
    have h2p : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
    rw [one_div, inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hkp]
    calc
      (k.choose (j + 1) : ℚ)
          = ((k.choose (j + 1) : ℚ) * (2 : ℚ) ^ j) * ((2 : ℚ) ^ j)⁻¹ := by
              field_simp [h2p.ne']
      _ ≤ (k : ℚ) ^ (j + 1) * ((2 : ℚ) ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right hchq (by positivity)
      _ = ((2 : ℚ) ^ j)⁻¹ * (k : ℚ) ^ (j + 1) := by ring
  have hsum_le :
      (Finset.range k).sum
          (fun j => (1 / (k : ℚ)) ^ (j + 1) * 1 ^ (k - (j + 1)) * (k.choose (j + 1) : ℚ)) ≤
        (Finset.range k).sum (fun j => (1 / 2 : ℚ) ^ j) :=
    Finset.sum_le_sum (fun j _ => hterm j)
  have hgeom : (Finset.range k).sum (fun j => (1 / 2 : ℚ) ^ j) < 2 := by
    have hdouble :
        (Finset.range k).sum (fun j => (1 / 2 : ℚ) ^ j) =
          2 * (Finset.range k).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ]; ring
    rw [hdouble]
    have hlt := geom_half_sum_lt_one k
    linarith
  simp only [one_pow, mul_one] at hsum_le
  linarith

/-- Elementary Bernoulli density bound `m^m ≤ 4 * (m - 1)^m` for all `m ≥ 2`. -/
theorem pow_le_four_mul_pred_pow {m : Nat} (hm : 2 ≤ m) :
    m ^ m ≤ 4 * (m - 1) ^ m := by
  by_cases h2 : m = 2
  · subst h2; decide
  by_cases h3 : m = 3
  · subst h3; decide
  have hm4 : 4 ≤ m := by omega
  set k := m - 1
  have hk3 : 3 ≤ k := by omega
  have hmk : m = k + 1 := by omega
  rw [hmk]
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hstep : 1 + 1 / (k : ℚ) ≤ 4 / 3 := by
    have hk3q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
    have hinv : 1 / (k : ℚ) ≤ 1 / 3 := by
      rw [one_div_le_one_div hkpos (by norm_num : (0 : ℚ) < 3)]
      exact hk3q
    linarith
  have hpow3 : (1 + 1 / (k : ℚ)) ^ k ≤ 3 := one_add_inv_pow_le_three (by omega)
  have hpow4 : (1 + 1 / (k : ℚ)) ^ (k + 1) ≤ 4 := by
    rw [pow_succ]
    calc
      (1 + 1 / (k : ℚ)) ^ k * (1 + 1 / (k : ℚ))
          ≤ 3 * (4 / 3) := mul_le_mul hpow3 hstep (by positivity) (by norm_num)
      _ = 4 := by norm_num
  have hmul : ((k + 1 : ℚ) ^ (k + 1)) ≤ 4 * ((k : ℚ) ^ (k + 1)) := by
    have hrew : (1 + 1 / (k : ℚ)) ^ (k + 1) * (k : ℚ) ^ (k + 1) = ((k + 1 : ℚ) ^ (k + 1)) := by
      rw [← mul_pow]
      congr 1
      field_simp [hkpos.ne']
    rw [← hrew]
    exact mul_le_mul_of_nonneg_right hpow4 (by positivity)
  exact_mod_cast hmul

/-- Finite truth table of the `2^n` length-`n` oracle blocks at input length `n`. -/
abbrev BlockSlice (n : Nat) : Type := Fin (2 ^ n) → Fin n → Bool

/-- Predicate asserting that block `y` in slice `s` is the all-zero block `0^n`. -/
def isZeroBlock {n : Nat} (s : BlockSlice n) (y : Fin (2 ^ n)) : Prop :=
  ∀ j : Fin n, s y j = false

/-- Decidability of `isZeroBlock`. -/
instance instDecidableIsZeroBlock {n : Nat} (s : BlockSlice n) (y : Fin (2 ^ n)) :
    Decidable (isZeroBlock s y) :=
  inferInstanceAs (Decidable (∀ j : Fin n, s y j = false))

/-- Predicate asserting that slice `s` contains no all-zero block (corresponding to `1^n ∈ coL_block`). -/
def isZeroFree {n : Nat} (s : BlockSlice n) : Prop :=
  ∀ y : Fin (2 ^ n), ¬ isZeroBlock s y

/-- Decidability of `isZeroFree`. -/
instance instDecidableIsZeroFree {n : Nat} (s : BlockSlice n) :
    Decidable (isZeroFree s) :=
  inferInstanceAs (Decidable (∀ y : Fin (2 ^ n), ¬ isZeroBlock s y))

/-- Predicate asserting that `y` is the unique all-zero block in slice `s`. -/
def isUniqueZero {n : Nat} (s : BlockSlice n) (y : Fin (2 ^ n)) : Prop :=
  isZeroBlock s y ∧ ∀ y' : Fin (2 ^ n), y' ≠ y → ¬ isZeroBlock s y'

/-- Decidability of `isUniqueZero`. -/
instance instDecidableIsUniqueZero {n : Nat} (s : BlockSlice n) (y : Fin (2 ^ n)) :
    Decidable (isUniqueZero s y) :=
  inferInstanceAs (Decidable (isZeroBlock s y ∧ ∀ y' : Fin (2 ^ n), y' ≠ y → ¬ isZeroBlock s y'))

/-- Overwrites block `y` of slice `s` with the all-zero block `0^n`, leaving all other blocks unchanged. -/
def plantZero {n : Nat} (s : BlockSlice n) (y : Fin (2 ^ n)) : BlockSlice n :=
  fun y' j => if y' = y then false else s y' j

/-- Planting an all-zero block at `y` inside a zero-free slice `s` creates a unique all-zero block at `y`. -/
theorem isUniqueZero_plantZero {n : Nat} {s : BlockSlice n} (hs : isZeroFree s)
    (y : Fin (2 ^ n)) : isUniqueZero (plantZero s y) y := by
  refine ⟨fun j => by simp [plantZero], fun y' hne hzb => hs y' (fun j => ?_)⟩
  have h := hzb j
  simpa [plantZero, hne] using h

/-- Planting an all-zero block always destroys `isZeroFree`. -/
theorem not_isZeroFree_plantZero {n : Nat} (s : BlockSlice n) (y : Fin (2 ^ n)) :
    ¬ isZeroFree (plantZero s y) := by
  intro hzf
  exact hzf y (fun j => by simp [plantZero])

/-- Two planted zero-free slices `plantZero s₁ y₁ = plantZero s₂ y₂` must have planted the same index
`y₁ = y₂` and agree on all other blocks `y' ≠ y₁`. -/
theorem plantZero_eq_iff {n : Nat} {s₁ s₂ : BlockSlice n} (h₁ : isZeroFree s₁) (h₂ : isZeroFree s₂)
    {y₁ y₂ : Fin (2 ^ n)} (heq : plantZero s₁ y₁ = plantZero s₂ y₂) :
    y₁ = y₂ ∧ ∀ y' : Fin (2 ^ n), y' ≠ y₁ → s₁ y' = s₂ y' := by
  have hu1 := isUniqueZero_plantZero h₁ y₁
  have hu2 := isUniqueZero_plantZero h₂ y₂
  have hy : y₁ = y₂ := by
    by_contra hne
    rw [heq] at hu1
    exact hu2.2 y₁ hne hu1.1
  subst hy
  refine ⟨rfl, fun y' hne => ?_⟩
  funext j
  have hfun := congrFun (congrFun heq y') j
  simpa [plantZero, hne] using hfun

/-- Exact cardinality of `BlockSlice n` is `(2^n)^(2^n)`. -/
theorem card_blockSlice (n : Nat) : Fintype.card (BlockSlice n) = (2 ^ n) ^ (2 ^ n) := by
  simp [BlockSlice]

/-- Exact cardinality of zero-free slices on `BlockSlice n` is `(2^n - 1)^(2^n)`. -/
theorem card_zeroFree (n : Nat) :
    (Finset.univ.filter (fun s : BlockSlice n => isZeroFree s)).card =
      (2 ^ n - 1) ^ (2 ^ n) := by
  let NonZero := {b : Fin n → Bool // b ≠ fun _ => false}
  have hcardNZ : Fintype.card NonZero = 2 ^ n - 1 := by
    have hsub := Fintype.card_subtype_compl (fun b : Fin n → Bool => b = fun _ => false)
    have huniq : Fintype.card {b : Fin n → Bool // b = fun _ => false} = 1 :=
      Fintype.card_unique
    have htot : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    change Fintype.card {b : Fin n → Bool // ¬ (b = fun _ => false)} = 2 ^ n - 1
    rw [hsub, huniq, htot]
  have hbij :
      (Finset.univ.filter (fun s : BlockSlice n => isZeroFree s)).card =
        Fintype.card (Fin (2 ^ n) → NonZero) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij
      (fun s hs y => ⟨s y, fun h0 => (Finset.mem_filter.mp hs).2 y (fun j => congrFun h0 j)⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro s₁ _ s₂ _ h
      funext y j
      exact congrFun (congrArg Subtype.val (congrFun h y)) j
    · intro f _
      refine ⟨fun y => (f y).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hzb => ?_⟩, ?_⟩
      · exact (f y).property (funext hzb)
      · funext y; exact Subtype.ext rfl
  rw [hbij, Fintype.card_fun, hcardNZ, Fintype.card_fin]

/-- Zero-free slices occupy at least `1/4` of `BlockSlice n` for every `n ≥ 1`. -/
theorem four_mul_card_zeroFree_ge {n : Nat} (hn : 1 ≤ n) :
    Fintype.card (BlockSlice n) ≤
      4 * (Finset.univ.filter (fun s : BlockSlice n => isZeroFree s)).card := by
  rw [card_blockSlice, card_zeroFree]
  have hm : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  exact pow_le_four_mul_pred_pow hm

/-- **Unified `7/8` Bipartite Fooling Counting Lemma**:
For any `n ≥ 1`, query budget `q` with `2 * q ≤ 2^n`, and any slice predicate `accepts` whose
accepting executions on zero-free slices inspect at most `q` blocks (so planting `0^n` on any
unqueried block preserves acceptance), `accepts` agrees with `isZeroFree` on at most `7/8` of
`BlockSlice n`. -/
theorem bipartite_correct_card_le {n q : Nat} (hn : 1 ≤ n) (hq : 2 * q ≤ 2 ^ n)
    (accepts : BlockSlice n → Prop) [DecidablePred accepts]
    (queried : BlockSlice n → Finset (Fin (2 ^ n)))
    (hcard : ∀ s : BlockSlice n, isZeroFree s → accepts s → (queried s).card ≤ q)
    (hfool : ∀ (s : BlockSlice n) (y : Fin (2 ^ n)),
      isZeroFree s → accepts s → y ∉ queried s → accepts (plantZero s y)) :
    8 * (Finset.univ.filter (fun s : BlockSlice n => accepts s ↔ isZeroFree s)).card ≤
      7 * Fintype.card (BlockSlice n) := by
  let Correct : Finset (BlockSlice n) :=
    Finset.univ.filter (fun s => accepts s ↔ isZeroFree s)
  let Err : Finset (BlockSlice n) := Finset.univ \ Correct
  let ZF : Finset (BlockSlice n) := Finset.univ.filter isZeroFree
  let AccZF : Finset (BlockSlice n) := ZF.filter accepts
  let ErrNonZF : Finset (BlockSlice n) := Err.filter (fun s => ¬ isZeroFree s)
  have hAccSub : AccZF ⊆ ZF := Finset.filter_subset _ _
  have hDiffSub : ZF \ AccZF ⊆ Err := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    have hzf : isZeroFree s := (Finset.mem_filter.mp hs.1).2
    have hna : ¬ accepts s := fun ha => hs.2 (Finset.mem_filter.mpr ⟨hs.1, ha⟩)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => ?_⟩
    exact hna ((Finset.mem_filter.mp hc).2.mpr hzf)
  have hDisj : Disjoint (ZF \ AccZF) ErrNonZF := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact (Finset.mem_filter.mp hs2).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs1).1).2
  have hUnionSub : (ZF \ AccZF) ∪ ErrNonZF ⊆ Err :=
    Finset.union_subset hDiffSub (Finset.filter_subset _ _)
  have hErrGe : (ZF \ AccZF).card + ErrNonZF.card ≤ Err.card := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact Finset.card_le_card hUnionSub
  have hDiffCard : (ZF \ AccZF).card = ZF.card - AccZF.card :=
    Finset.card_sdiff_of_subset hAccSub
  -- Bipartite double count on `P := AccZF.sigma (fun s => Finset.univ \ queried s)`:
  let P : Finset (Σ _ : BlockSlice n, Fin (2 ^ n)) :=
    AccZF.sigma (fun s => Finset.univ \ queried s)
  have hP_lower : AccZF.card * 2 ^ n ≤ 2 * P.card := by
    have hPcard : P.card = AccZF.sum (fun s => (Finset.univ \ queried s).card) :=
      Finset.card_sigma _ _
    rw [hPcard, Finset.mul_sum]
    have hconst : AccZF.card * 2 ^ n = AccZF.sum (fun _ => 2 ^ n) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum (fun s hs => ?_)
    have hzf : isZeroFree s := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have hacc : accepts s := (Finset.mem_filter.mp hs).2
    have hqle : (queried s).card ≤ q := hcard s hzf hacc
    have hsdiff : (Finset.univ \ queried s).card = 2 ^ n - (queried s).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hsdiff]
    omega
  have hmaps : ∀ p ∈ P, plantZero p.1 p.2 ∈ ErrNonZF := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hs, hy⟩
    have hzf : isZeroFree p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have hacc : accepts p.1 := (Finset.mem_filter.mp hs).2
    have hnotq : p.2 ∉ queried p.1 := (Finset.mem_sdiff.mp hy).2
    have hacc' : accepts (plantZero p.1 p.2) := hfool p.1 p.2 hzf hacc hnotq
    have hnzf' : ¬ isZeroFree (plantZero p.1 p.2) := not_isZeroFree_plantZero p.1 p.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => ?_⟩, hnzf'⟩
    exact hnzf' ((Finset.mem_filter.mp hc).2.mp hacc')
  have hfiber : ∀ t ∈ ErrNonZF,
      (P.filter (fun p => plantZero p.1 p.2 = t)).card ≤ 2 ^ n := by
    intro t _
    have hinj : ∀ p₁ ∈ P.filter (fun p => plantZero p.1 p.2 = t),
        ∀ p₂ ∈ P.filter (fun p => plantZero p.1 p.2 = t),
        (fun j : Fin n => p₁.1 p₁.2 j) = (fun j : Fin n => p₂.1 p₂.2 j) → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hval
      rcases Finset.mem_filter.mp hp₁ with ⟨hp1P, heq1⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp2P, heq2⟩
      have hzf1 : isZeroFree p₁.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1P).1).1).2
      have hzf2 : isZeroFree p₂.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2P).1).1).2
      have hpeq := plantZero_eq_iff hzf1 hzf2 (heq1.trans heq2.symm)
      cases p₁ with
      | mk s₁ y₁ =>
        cases p₂ with
        | mk s₂ y₂ =>
          dsimp only at hpeq hval
          rcases hpeq with ⟨rfl, hrest⟩
          congr 1
          funext y' j
          by_cases hy' : y' = y₁
          · subst hy'; exact congrFun hval j
          · exact congrFun (hrest y' hy') j
    have hcard_img :
        (P.filter (fun p => plantZero p.1 p.2 = t)).card =
          ((P.filter (fun p => plantZero p.1 p.2 = t)).image
            (fun p => fun j : Fin n => p.1 p.2 j)).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_img]
    have hle := Finset.card_le_univ
      ((P.filter (fun p => plantZero p.1 p.2 = t)).image (fun p => fun j : Fin n => p.1 p.2 j))
    simpa [Fintype.card_fun] using hle
  have hP_upper : P.card ≤ ErrNonZF.card * 2 ^ n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p => plantZero p.1 p.2)
      (s := P) (t := ErrNonZF) (fun p hp => hmaps p hp)
    rw [hpart]
    calc
      ErrNonZF.sum (fun t => (P.filter (fun p => plantZero p.1 p.2 = t)).card)
          ≤ ErrNonZF.sum (fun _ => 2 ^ n) := Finset.sum_le_sum hfiber
      _ = ErrNonZF.card * 2 ^ n := by simp [Finset.sum_const, smul_eq_mul]
  have hAccLe : AccZF.card ≤ 2 * ErrNonZF.card := by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hmul : AccZF.card * 2 ^ n ≤ (2 * ErrNonZF.card) * 2 ^ n := by
      calc AccZF.card * 2 ^ n ≤ 2 * P.card := hP_lower
        _ ≤ 2 * (ErrNonZF.card * 2 ^ n) := Nat.mul_le_mul_left 2 hP_upper
        _ = (2 * ErrNonZF.card) * 2 ^ n := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have hAccCardLe : AccZF.card ≤ ZF.card := Finset.card_le_card hAccSub
  have h2Err : ZF.card ≤ 2 * Err.card := by
    omega
  have hZF4 : Fintype.card (BlockSlice n) ≤ 4 * ZF.card := four_mul_card_zeroFree_ge hn
  have hSplit : Correct.card + Err.card = Fintype.card (BlockSlice n) := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ Correct)
    have hle : Correct.card ≤ Fintype.card (BlockSlice n) := by
      simpa using Finset.card_le_univ Correct
    change Correct.card + (Finset.univ \ Correct).card = Fintype.card (BlockSlice n)
    rw [h, Finset.card_univ]
    omega
  change 8 * Correct.card ≤ 7 * Fintype.card (BlockSlice n)
  omega

/-! ## Section 2: Sparsified-Slice Prefix-Cube Tower and `Pr_A[P^A ≠ NP^A] = Pr_A[NP^A ≠ co-NP^A] = 1` -/

/-- Little-endian binary encoding of `k : Nat` as a `Word` of exact length `n`. -/
def natToBits : (n : Nat) → Nat → Word
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: natToBits n (k / 2)

/-- Exact length of `natToBits n k` is `n`. -/
@[simp]
theorem natToBits_length (n k : Nat) : (natToBits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [natToBits, ih]

/-- Little-endian decoding of a `Word` into a natural number `< 2^w.length`. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * bitsToNat w

/-- Upper bound `bitsToNat w < 2^w.length`. -/
theorem bitsToNat_lt : ∀ w : Word, bitsToNat w < 2 ^ w.length
  | [] => by simp [bitsToNat]
  | b :: w => by
    have ih := bitsToNat_lt w
    cases b <;> simp [bitsToNat, pow_succ] <;> omega

/-- Left inverse `natToBits w.length (bitsToNat w) = w`. -/
theorem natToBits_bitsToNat : ∀ w : Word, natToBits w.length (bitsToNat w) = w
  | [] => rfl
  | b :: w => by
    have ih := natToBits_bitsToNat w
    cases b with
    | false =>
      simp only [List.length_cons, natToBits, bitsToNat, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      have hmod : (2 * bitsToNat w) % 2 = 0 := Nat.mul_mod_right 2 _
      have hdiv : (2 * bitsToNat w) / 2 = bitsToNat w := by omega
      simp [hmod, hdiv, ih]
    | true =>
      simp only [List.length_cons, natToBits, bitsToNat, ↓reduceIte]
      have hmod : (1 + 2 * bitsToNat w) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bitsToNat w) / 2 = bitsToNat w := by omega
      simp [hmod, hdiv, ih]

/-- Right inverse `bitsToNat (natToBits n k) = k` for `k < 2^n`. -/
theorem bitsToNat_natToBits : ∀ (n k : Nat), k < 2 ^ n → bitsToNat (natToBits n k) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  | n + 1, k, hk => by
    have hdiv : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have ih := bitsToNat_natToBits n (k / 2) hdiv
    simp only [natToBits, bitsToNat, ih]
    by_cases hodd : k % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]; omega
    · have hev : k % 2 = 0 := by omega
      have hbeq : (k % 2 == 1) = false := by simp [hev]
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Oracle index of bit `j` of block `y` at input length `n`. -/
def sliceAddr (n : Nat) (y : Fin (2 ^ n)) (j : Fin n) : Nat :=
  wordToNat (blockQuery (natToBits n y.val) j.val)

/-- Distinct pairs `(y, j)` at the same slice length `n` map to distinct oracle addresses. -/
theorem sliceAddr_injective (n : Nat) :
    Function.Injective (fun p : Fin (2 ^ n) × Fin n => sliceAddr n p.1 p.2) := by
  intro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h
  have hbq := blockQuery_injective (wordToNat_injective h)
  have hyval : y₁.val = y₂.val := by
    have h1 := bitsToNat_natToBits n y₁.val y₁.isLt
    have h2 := bitsToNat_natToBits n y₂.val y₂.isLt
    rw [hbq.1] at h1
    exact h1.symm.trans h2
  exact Prod.ext (Fin.ext hyval) (Fin.ext hbq.2)

/-- Maximum oracle query length reachable by `N : NPOracleProg` on input `1^n` (also dominating `2*n`,
so every block query at length `n` lies strictly below `2^(npQueryHorizon N n + 1)`). -/
def npQueryHorizon (N : NPOracleProg) (n : Nat) : Nat :=
  max (max (max n (N.witLen n)) (maxConstLen N.verifier)) (2 * n) + N.fuel n

/-- Every `sliceAddr n y j` lies strictly below `2^(npQueryHorizon N n + 1)`. -/
theorem sliceAddr_lt_horizon (N : NPOracleProg) (n : Nat) (y : Fin (2 ^ n)) (j : Fin n) :
    sliceAddr n y j < 2 ^ (npQueryHorizon N n + 1) := by
  unfold sliceAddr
  apply wordToNat_lt_pow_of_le
  rw [blockQuery_length, natToBits_length]
  have hj : j.val < n := j.isLt
  unfold npQueryHorizon
  omega

/-- Whenever `Q + 1 ≤ n`, every `sliceAddr n y j` is at least `2^(Q + 1)`. -/
theorem sliceAddr_ge_of_horizon_lt {Q n : Nat} (hQn : Q + 1 ≤ n)
    (y : Fin (2 ^ n)) (j : Fin n) : 2 ^ (Q + 1) ≤ sliceAddr n y j := by
  unfold sliceAddr
  have hlow := wordToNat_lower (blockQuery (natToBits n y.val) j.val)
  rw [blockQuery_length, natToBits_length] at hlow
  have hlen : Q + 2 ≤ j.val + 1 + n := by omega
  have hpow : 2 ^ (Q + 2) ≤ 2 ^ (j.val + 1 + n) := Nat.pow_le_pow_right (by omega) hlen
  have hpos : 1 ≤ 2 ^ (Q + 1) := Nat.one_le_two_pow
  have hstep : 2 ^ (Q + 2) = 2 * 2 ^ (Q + 1) := by rw [pow_succ]; ring
  omega

/-- Sparsified sequence of slice lengths for `N : NPOracleProg` starting at `n₀`. -/
def npSliceLen (N : NPOracleProg) (n₀ : Nat) : Nat → Nat
  | 0 => n₀
  | k + 1 => npQueryHorizon N (npSliceLen N n₀ k) + 1

/-- Prefix horizon `2^(npQueryHorizon N (npSliceLen N n₀ k) + 1)` covering slices `0, ..., k`. -/
def npPrefixLen (N : NPOracleProg) (n₀ k : Nat) : Nat :=
  2 ^ (npQueryHorizon N (npSliceLen N n₀ k) + 1)

/-- Monotonicity of `npSliceLen`: `npSliceLen N n₀ k < npSliceLen N n₀ (k + 1)`. -/
theorem npSliceLen_lt_succ (N : NPOracleProg) (n₀ k : Nat) :
    npSliceLen N n₀ k < npSliceLen N n₀ (k + 1) := by
  simp only [npSliceLen, npQueryHorizon]
  omega

/-- Every `npSliceLen N n₀ k` is at least `n₀`. -/
theorem npSliceLen_ge_base (N : NPOracleProg) (n₀ : Nat) :
    ∀ k : Nat, n₀ ≤ npSliceLen N n₀ k
  | 0 => le_refl _
  | k + 1 => le_trans (npSliceLen_ge_base N n₀ k) (Nat.le_of_lt (npSliceLen_lt_succ N n₀ k))

/-- Monotonicity of `npQueryHorizon` along `npSliceLen`:
`npQueryHorizon N (npSliceLen N n₀ k) < npQueryHorizon N (npSliceLen N n₀ (k + 1))`. -/
theorem npQueryHorizon_step_lt (N : NPOracleProg) (n₀ k : Nat) :
    npQueryHorizon N (npSliceLen N n₀ k) < npQueryHorizon N (npSliceLen N n₀ (k + 1)) := by
  have h1 : npQueryHorizon N (npSliceLen N n₀ k) + 1 = npSliceLen N n₀ (k + 1) := rfl
  have h2 : npSliceLen N n₀ (k + 1) ≤ npQueryHorizon N (npSliceLen N n₀ (k + 1)) := by
    unfold npQueryHorizon
    omega
  omega

/-- Monotonicity of `npPrefixLen`: `npPrefixLen N n₀ k ≤ npPrefixLen N n₀ (k + 1)`. -/
theorem npPrefixLen_le_succ (N : NPOracleProg) (n₀ k : Nat) :
    npPrefixLen N n₀ k ≤ npPrefixLen N n₀ (k + 1) := by
  unfold npPrefixLen
  exact Nat.pow_le_pow_right (by omega)
    (Nat.succ_le_succ (Nat.le_of_lt (npQueryHorizon_step_lt N n₀ k)))

/-- Monotonicity of `npPrefixLen` for all `i ≤ k`. -/
theorem npPrefixLen_mono (N : NPOracleProg) (n₀ : Nat) {i k : Nat} (h : i ≤ k) :
    npPrefixLen N n₀ i ≤ npPrefixLen N n₀ k := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (npPrefixLen_le_succ N n₀ _)

/-- Agreement predicate asserting that `N` agrees with `coL_block A` on input `1^n`. -/
def npAgreesAt (N : NPOracleProg) (A : Oracle) (n : Nat) : Prop :=
  N.accepts A (List.replicate n true) ↔ coL_block A (List.replicate n true)

/-- Locality of `npAgreesAt`: if two oracles `A` and `B` agree on all indices below
`2^(npQueryHorizon N n + 1)`, then `npAgreesAt N A n ↔ npAgreesAt N B n`. -/
theorem npAgreesAt_of_prefix_agree (N : NPOracleProg) {A B : Oracle} {n : Nat}
    (hag : ∀ i < 2 ^ (npQueryHorizon N n + 1), A i = B i) :
    npAgreesAt N A n ↔ npAgreesAt N B n := by
  have hacc : N.accepts A (List.replicate n true) ↔ N.accepts B (List.replicate n true) := by
    unfold NPOracleProg.accepts NPOracleProg.verify
    have heq : ∀ w : Word, w.length = N.witLen (List.replicate n true).length →
        evalTerm A (N.fuel (List.replicate n true).length) [List.replicate n true, w] N.verifier =
        evalTerm B (N.fuel (List.replicate n true).length) [List.replicate n true, w] N.verifier := by
      intro w hw
      rw [List.length_replicate] at hw ⊢
      apply evalTerm_eq_of_prefix_agree (L := npQueryHorizon N n) _ hag
      have hmax : maxEnvLen [List.replicate n true, w] = max n (N.witLen n) := by
        simp [maxEnvLen, hw]
      rw [hmax]
      unfold npQueryHorizon
      omega
    constructor
    · rintro ⟨w, hw, hv⟩
      exact ⟨w, hw, by rwa [← heq w hw]⟩
    · rintro ⟨w, hw, hv⟩
      exact ⟨w, hw, by rwa [heq w hw]⟩
  have hcoL : coL_block A (List.replicate n true) ↔ coL_block B (List.replicate n true) := by
    unfold coL_block L_block allZeroBlock
    have hblk : ∀ y : Word, y.length = n →
        ((∀ j < y.length, A (wordToNat (blockQuery y j)) = false) ↔
         (∀ j < y.length, B (wordToNat (blockQuery y j)) = false)) := by
      intro y hy
      have hbit : ∀ j < y.length,
          A (wordToNat (blockQuery y j)) = B (wordToNat (blockQuery y j)) := by
        intro j hj
        apply hag
        apply wordToNat_lt_pow_of_le
        rw [blockQuery_length]
        unfold npQueryHorizon
        omega
      constructor
      · intro h j hj; rw [← hbit j hj]; exact h j hj
      · intro h j hj; rw [hbit j hj]; exact h j hj
    constructor
    · intro h ⟨hx, y, hy, hall⟩
      rw [List.length_replicate] at hy
      exact h ⟨hx, y, by simpa using hy, (hblk y hy).mpr hall⟩
    · intro h ⟨hx, y, hy, hall⟩
      rw [List.length_replicate] at hy
      exact h ⟨hx, y, by simpa using hy, (hblk y hy).mp hall⟩
  unfold npAgreesAt
  exact iff_congr hacc hcoL

/-- Translates `coL_block A (1^n)` into `isZeroFree` of the extracted `BlockSlice n`. -/
theorem coL_block_iff_isZeroFree (A : Oracle) (n : Nat) :
    coL_block A (List.replicate n true) ↔
      isZeroFree (fun (y : Fin (2 ^ n)) (j : Fin n) => A (sliceAddr n y j)) := by
  unfold coL_block L_block isZeroFree isZeroBlock allZeroBlock sliceAddr
  constructor
  · intro h y hzb
    apply h
    refine ⟨by simp, natToBits n y.val, by simp, fun j hj => ?_⟩
    rw [natToBits_length] at hj
    exact hzb ⟨j, hj⟩
  · intro h ⟨_, y, hy, hall⟩
    rw [List.length_replicate] at hy
    have hlt : bitsToNat y < 2 ^ n := by rw [← hy]; exact bitsToNat_lt y
    apply h ⟨bitsToNat y, hlt⟩
    intro j
    have hrew : natToBits n (bitsToNat y) = y := by rw [← hy]; exact natToBits_bitsToNat y
    dsimp only
    rw [hrew]
    exact hall j.val (by omega)

/-- Single-slice prefix-cube reduction: given a prefix length `R` containing all addresses
`sliceAddr n y j` (with `1 ≤ n` and `2 * N.fuel n ≤ 2^n`), and a background predicate `Keep`
that depends only on indices outside `{sliceAddr n y j}`, at most `7/8` of prefixes satisfying
`Keep` also satisfy `npAgreesAt N (extendPrefix f) n`. -/
theorem prefix_slice_factor_seven_eighths (N : NPOracleProg) {n R : Nat}
    (hn : 1 ≤ n) (hq : 2 * N.fuel n ≤ 2 ^ n)
    (hR : 2 ^ (npQueryHorizon N n + 1) ≤ R)
    (Keep : (Fin R → Bool) → Prop) [DecidablePred Keep]
    [DecidablePred (fun f : Fin R → Bool => npAgreesAt N (extendPrefix f) n)]
    (hKeep_indep : ∀ (f₁ f₂ : Fin R → Bool),
      (∀ i : Fin R, (∀ y j, i.val ≠ sliceAddr n y j) → f₁ i = f₂ i) →
      (Keep f₁ ↔ Keep f₂)) :
    8 * (Finset.univ.filter (fun f : Fin R → Bool =>
        Keep f ∧ npAgreesAt N (extendPrefix f) n)).card ≤
      7 * (Finset.univ.filter Keep).card := by
  classical
  let addrFin : Fin (2 ^ n) × Fin n → Fin R := fun p =>
    ⟨sliceAddr n p.1 p.2, lt_of_lt_of_le (sliceAddr_lt_horizon N n p.1 p.2) hR⟩
  have haddr_inj : Function.Injective addrFin := by
    intro p₁ p₂ h
    exact sliceAddr_injective n (congrArg Fin.val h)
  let addrSet : Finset (Fin R) := Finset.univ.image addrFin
  -- Split `Fin R → Bool` into background outside `addrSet` and `BlockSlice n` on `addrSet`:
  let eSplit : (Fin R → Bool) ≃ ({i : Fin R // i ∉ addrSet} → Bool) × BlockSlice n :=
    { toFun := fun f => (fun i => f i.val, fun y j => f (addrFin (y, j)))
      invFun := fun p i =>
        if h : i ∈ addrSet then
          let q := Classical.choose (Finset.mem_image.mp h)
          p.2 q.1 q.2
        else
          p.1 ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : i ∈ addrSet
        · simp only [h, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
          rw [hspec]
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨α, s⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩
          simp only [hi, ↓reduceDIte]
        · funext y j
          have hmem : addrFin (y, j) ∈ addrSet :=
            Finset.mem_image.mpr ⟨(y, j), Finset.mem_univ _, rfl⟩
          simp only [hmem, ↓reduceDIte]
          have hch : Classical.choose (Finset.mem_image.mp hmem) = (y, j) :=
            haddr_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hch] }
  let combine (α : {i : Fin R // i ∉ addrSet} → Bool) (s : BlockSlice n) : Fin R → Bool :=
    eSplit.symm (α, s)
  have hcomb_slice : ∀ α s y j, extendPrefix (combine α s) (sliceAddr n y j) = s y j := by
    intro α s y j
    have hlt : sliceAddr n y j < R := lt_of_lt_of_le (sliceAddr_lt_horizon N n y j) hR
    simp only [extendPrefix, hlt, ↓reduceDIte, combine]
    have hval := congrFun (congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (α, s))) y) j
    simpa [eSplit, addrFin] using hval
  have hcomb_bg : ∀ α s₁ s₂ (i : Fin R), (∀ y j, i.val ≠ sliceAddr n y j) →
      combine α s₁ i = combine α s₂ i := by
    intro α s₁ s₂ i hi
    have hnot : i ∉ addrSet := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨⟨y, j⟩, _, hfeq⟩
      exact hi y j (congrArg Fin.val hfeq.symm)
    simp only [combine, eSplit, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
  have hKeep_fiber : ∀ α s₁ s₂, Keep (combine α s₁) ↔ Keep (combine α s₂) :=
    fun α s₁ s₂ => hKeep_indep _ _ (hcomb_bg α s₁ s₂)
  -- For each fixed background `α`, apply `bipartite_correct_card_le` on `BlockSlice n`:
  have hfiber_le : ∀ α : {i : Fin R // i ∉ addrSet} → Bool,
      8 * (Finset.univ.filter (fun s : BlockSlice n =>
          npAgreesAt N (extendPrefix (combine α s)) n)).card ≤
        7 * Fintype.card (BlockSlice n) := by
    intro α
    let accepts : BlockSlice n → Prop :=
      fun s => N.accepts (extendPrefix (combine α s)) (List.replicate n true)
    let queried : BlockSlice n → Finset (Fin (2 ^ n)) := fun s =>
      if h : accepts s then
        let w := Classical.choose h
        match evalTerm (extendPrefix (combine α s)) (N.fuel n) [List.replicate n true, w] N.verifier with
        | some (_, tr, _) =>
            Finset.univ.filter (fun y : Fin (2 ^ n) =>
              ∃ j : Fin n, blockQuery (natToBits n y.val) j.val ∈ tr)
        | none => ∅
      else ∅
    have hvw_aux : ∀ (s : BlockSlice n) (w : Word),
        N.verify (extendPrefix (combine α s)) (List.replicate n true) w = true →
        ∃ v tr rem,
          evalTerm (extendPrefix (combine α s)) (N.fuel n)
              [List.replicate n true, w] N.verifier = some (v, tr, rem) ∧
            Bool.not v.isEmpty = true := by
      intro s w h
      unfold NPOracleProg.verify at h
      rw [List.length_replicate] at h
      cases hev : evalTerm (extendPrefix (combine α s)) (N.fuel n)
          [List.replicate n true, w] N.verifier with
      | none => rw [hev] at h; cases h
      | some res =>
        rcases res with ⟨v, tr, rem⟩
        rw [hev] at h
        exact ⟨v, tr, rem, rfl, h⟩
    have hcard : ∀ s : BlockSlice n, isZeroFree s → accepts s → (queried s).card ≤ N.fuel n := by
      intro s _ hacc
      simp only [queried, hacc, ↓reduceDIte]
      have hwspec := Classical.choose_spec hacc
      obtain ⟨v, tr, rem, hev, _⟩ := hvw_aux s (Classical.choose hacc) hwspec.2
      rw [hev]
      dsimp only
      have htrle : tr.length ≤ N.fuel n := by
        have hb := (evalTerm_bounds hev).2.1
        omega
      -- Each `y` in the filter maps injectively to an element of `tr.toFinset`:
      let S := Finset.univ.filter (fun y : Fin (2 ^ n) =>
        ∃ j : Fin n, blockQuery (natToBits n y.val) j.val ∈ tr)
      have hmap_sub : S.image (fun y =>
          if hy : ∃ j : Fin n, blockQuery (natToBits n y.val) j.val ∈ tr then
            blockQuery (natToBits n y.val) (Classical.choose hy).val
          else []) ⊆ tr.toFinset := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨y, hyS, rfl⟩
        have hex := (Finset.mem_filter.mp hyS).2
        simp only [hex, ↓reduceDIte]
        exact List.mem_toFinset.mpr (Classical.choose_spec hex)
      have hmap_inj : Set.InjOn (fun y : Fin (2 ^ n) =>
          if hy : ∃ j : Fin n, blockQuery (natToBits n y.val) j.val ∈ tr then
            blockQuery (natToBits n y.val) (Classical.choose hy).val
          else []) (S : Set (Fin (2 ^ n))) := by
        intro y₁ hy₁ y₂ hy₂ hqeq
        have hex1 := (Finset.mem_filter.mp hy₁).2
        have hex2 := (Finset.mem_filter.mp hy₂).2
        simp only [hex1, hex2, ↓reduceDIte] at hqeq
        have hbq := blockQuery_injective hqeq
        have h1 := bitsToNat_natToBits n y₁.val y₁.isLt
        have h2 := bitsToNat_natToBits n y₂.val y₂.isLt
        rw [hbq.1] at h1
        exact Fin.ext (h1.symm.trans h2)
      calc
        S.card = (S.image _).card := (Finset.card_image_of_injOn hmap_inj).symm
        _ ≤ tr.toFinset.card := Finset.card_le_card hmap_sub
        _ ≤ tr.length := List.toFinset_card_le tr
        _ ≤ N.fuel n := htrle
    have hfool : ∀ (s : BlockSlice n) (y : Fin (2 ^ n)),
        isZeroFree s → accepts s → y ∉ queried s → accepts (plantZero s y) := by
      intro s y _ hacc hnotq
      have hwspec := Classical.choose_spec hacc
      set w := Classical.choose hacc
      obtain ⟨v, tr, rem, hev, hvne⟩ := hvw_aux s w hwspec.2
      have hnot_in : ∀ j : Fin n, blockQuery (natToBits n y.val) j.val ∉ tr := by
        intro j hmem
        apply hnotq
        simp only [queried, hacc, ↓reduceDIte]
        change y ∈ (match evalTerm (extendPrefix (combine α s)) (N.fuel n)
            [List.replicate n true, w] N.verifier with
          | some (_, tr, _) =>
              Finset.univ.filter (fun y : Fin (2 ^ n) =>
                ∃ j : Fin n, blockQuery (natToBits n y.val) j.val ∈ tr)
          | none => ∅)
        rw [hev]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hmem⟩⟩
      have hag_tr : ∀ q ∈ tr,
          extendPrefix (combine α s) (wordToNat q) =
            extendPrefix (combine α (plantZero s y)) (wordToNat q) := by
        intro q hqmem
        by_cases hlt : wordToNat q < R
        · simp only [extendPrefix, hlt, ↓reduceDIte]
          by_cases hm : (⟨wordToNat q, hlt⟩ : Fin R) ∈ addrSet
          · rcases Finset.mem_image.mp hm with ⟨⟨y', j'⟩, _, hfeq⟩
            have hqnat : wordToNat q = sliceAddr n y' j' := congrArg Fin.val hfeq.symm
            have hqeq : q = blockQuery (natToBits n y'.val) j'.val :=
              wordToNat_injective hqnat
            have hne : y' ≠ y := by
              intro heqy; subst heqy; exact hnot_in j' (hqeq ▸ hqmem)
            have h1 := hcomb_slice α s y' j'
            have h2 := hcomb_slice α (plantZero s y) y' j'
            simp only [extendPrefix, lt_of_lt_of_le (sliceAddr_lt_horizon N n y' j') hR,
              ↓reduceDIte] at h1 h2
            have hidx : (⟨wordToNat q, hlt⟩ : Fin R) =
                ⟨sliceAddr n y' j', lt_of_lt_of_le (sliceAddr_lt_horizon N n y' j') hR⟩ :=
              Fin.ext hqnat
            rw [hidx, h1, h2]
            simp [plantZero, hne]
          · simp only [combine, eSplit, Equiv.coe_fn_symm_mk, hm, ↓reduceDIte]
        · simp only [extendPrefix, hlt, ↓reduceDIte]
      have hev' := evalTerm_oracle_agree hev hag_tr
      refine ⟨w, hwspec.1, ?_⟩
      unfold NPOracleProg.verify
      rw [List.length_replicate, hev']
      exact hvne
    have hb := bipartite_correct_card_le hn hq accepts queried hcard hfool
    have hiff_eq : ∀ s : BlockSlice n,
        (accepts s ↔ isZeroFree s) ↔ npAgreesAt N (extendPrefix (combine α s)) n := by
      intro s
      unfold npAgreesAt
      rw [coL_block_iff_isZeroFree]
      have hslice_eq : (fun (y : Fin (2 ^ n)) (j : Fin n) =>
          extendPrefix (combine α s) (sliceAddr n y j)) = s := by
        funext y j; exact hcomb_slice α s y j
      rw [hslice_eq]
    have hcard_eq :
        (Finset.univ.filter (fun s : BlockSlice n => accepts s ↔ isZeroFree s)).card =
          (Finset.univ.filter (fun s : BlockSlice n =>
            npAgreesAt N (extendPrefix (combine α s)) n)).card := by
      congr 1; ext s; simp [hiff_eq]
    rw [← hcard_eq]
    exact hb
  -- Sum `hfiber_le` over all backgrounds `α` satisfying `Keep`:
  let GoodBG : Finset ({i : Fin R // i ∉ addrSet} → Bool) :=
    Finset.univ.filter (fun α => Keep (combine α (fun _ _ => false)))
  have hLHS :
      (Finset.univ.filter (fun f : Fin R → Bool =>
          Keep f ∧ npAgreesAt N (extendPrefix f) n)).card =
        GoodBG.sum (fun α => (Finset.univ.filter (fun s : BlockSlice n =>
          npAgreesAt N (extendPrefix (combine α s)) n)).card) := by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun f _ => ⟨(eSplit f).1, (eSplit f).2⟩)
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨_, hK, hAg⟩
      have hfeq : combine (eSplit f).1 (eSplit f).2 = f := eSplit.symm_apply_apply f
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hfeq] using hAg⟩⟩
      exact (hKeep_fiber (eSplit f).1 (eSplit f).2 _).mp (by simpa [hfeq] using hK)
    · intro f₁ _ f₂ _ h
      have h1 : (eSplit f₁).1 = (eSplit f₂).1 := congrArg Sigma.fst h
      have h2 : (eSplit f₁).2 = (eSplit f₂).2 := by
        simpa [h1] using congrArg Sigma.snd h
      exact eSplit.injective (Prod.ext h1 h2)
    · intro ⟨α, s⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hα, hs⟩
      refine ⟨combine α s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · exact (hKeep_fiber α (fun _ _ => false) s).mp (Finset.mem_filter.mp hα).2
      · exact (Finset.mem_filter.mp hs).2
      · simp [combine]
  have hRHS :
      (Finset.univ.filter Keep).card = GoodBG.card * Fintype.card (BlockSlice n) := by
    have hprod : (GoodBG ×ˢ (Finset.univ : Finset (BlockSlice n))).card =
        GoodBG.card * Fintype.card (BlockSlice n) := by
      rw [Finset.card_product, Finset.card_univ]
    rw [← hprod]
    apply Finset.card_bij (fun f _ => eSplit f)
    · intro f hf
      have hK := (Finset.mem_filter.mp hf).2
      have hfeq : combine (eSplit f).1 (eSplit f).2 = f := eSplit.symm_apply_apply f
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      exact (hKeep_fiber (eSplit f).1 (eSplit f).2 _).mp (by simpa [hfeq] using hK)
    · intro f₁ _ f₂ _ h; exact eSplit.injective h
    · intro ⟨α, s⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hα, _⟩
      refine ⟨combine α s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eSplit.apply_symm_apply _⟩
      exact (hKeep_fiber α (fun _ _ => false) s).mp (Finset.mem_filter.mp hα).2
  rw [hLHS, hRHS, Finset.mul_sum]
  calc
    GoodBG.sum (fun α => 8 * (Finset.univ.filter (fun s : BlockSlice n =>
        npAgreesAt N (extendPrefix (combine α s)) n)).card)
        ≤ GoodBG.sum (fun _ => 7 * Fintype.card (BlockSlice n)) :=
          Finset.sum_le_sum (fun α _ => hfiber_le α)
    _ = GoodBG.card * (7 * Fintype.card (BlockSlice n)) := by
          simp [Finset.sum_const, smul_eq_mul]
    _ = 7 * (GoodBG.card * Fintype.card (BlockSlice n)) := by ring

/-- Set of prefix assignments of length `npPrefixLen N n₀ k` on which `N` agrees with `coL_block`
at all sparsified slices `0, 1, ..., k`. -/
noncomputable def goodNpPrefixes (N : NPOracleProg) (n₀ k : Nat) :
    Finset (Fin (npPrefixLen N n₀ k) → Bool) :=
  let _ : DecidablePred (fun f : Fin (npPrefixLen N n₀ k) → Bool =>
    ∀ i ≤ k, npAgreesAt N (extendPrefix f) (npSliceLen N n₀ i)) := Classical.decPred _
  Finset.univ.filter (fun f => ∀ i ≤ k, npAgreesAt N (extendPrefix f) (npSliceLen N n₀ i))

/-- Prefix-cube induction: when `n₀ ≥ 1` satisfies `∀ n ≥ n₀, 2 * N.fuel n ≤ 2^n`, the fraction of
prefixes of length `npPrefixLen N n₀ k` agreeing with `coL_block` across all `k + 1` slices is at
most `(7 / 8)^(k + 1)`. -/
theorem goodNpPrefixes_fraction_le (N : NPOracleProg) {n₀ : Nat}
    (hn₀ : 1 ≤ n₀) (hq : ∀ n ≥ n₀, 2 * N.fuel n ≤ 2 ^ n) :
    ∀ k : Nat,
      ((goodNpPrefixes N n₀ k).card : ℚ) / (2 : ℚ) ^ (npPrefixLen N n₀ k) ≤
        (7 / 8 : ℚ) ^ (k + 1)
  | 0 => by
    classical
    have hstep := prefix_slice_factor_seven_eighths N (n := n₀) (R := npPrefixLen N n₀ 0)
      hn₀ (hq n₀ (le_refl _)) (le_refl _) (Keep := fun _ => True) (fun _ _ _ => Iff.rfl)
    have hcard_eq : (goodNpPrefixes N n₀ 0).card =
        (Finset.univ.filter (fun f : Fin (npPrefixLen N n₀ 0) → Bool =>
          True ∧ npAgreesAt N (extendPrefix f) n₀)).card := by
      unfold goodNpPrefixes
      congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h 0 (le_refl 0)
      · intro h i hi
        have hi0 : i = 0 := by omega
        subst hi0; exact h
    have huniv : (Finset.univ.filter (fun _ : Fin (npPrefixLen N n₀ 0) → Bool => True)).card =
        2 ^ (npPrefixLen N n₀ 0) := by
      simp
    rw [← hcard_eq, huniv] at hstep
    have hqstep : (8 : ℚ) * ((goodNpPrefixes N n₀ 0).card : ℚ) ≤
        7 * (2 : ℚ) ^ (npPrefixLen N n₀ 0) := by exact_mod_cast hstep
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (npPrefixLen N n₀ 0) := by positivity
    rw [pow_one, div_le_iff₀ hpos]
    linarith
  | k + 1 => by
    classical
    have ih := goodNpPrefixes_fraction_le N hn₀ hq k
    set R₀ := npPrefixLen N n₀ k
    set R₁ := npPrefixLen N n₀ (k + 1)
    set n₁ := npSliceLen N n₀ (k + 1)
    have hRle : R₀ ≤ R₁ := npPrefixLen_le_succ N n₀ k
    have hn₁_ge : n₀ ≤ n₁ := npSliceLen_ge_base N n₀ (k + 1)
    let Keep : (Fin R₁ → Bool) → Prop :=
      fun f => ∀ i ≤ k, npAgreesAt N (extendPrefix f) (npSliceLen N n₀ i)
    have hKeep_indep : ∀ (f₁ f₂ : Fin R₁ → Bool),
        (∀ idx : Fin R₁, (∀ y j, idx.val ≠ sliceAddr n₁ y j) → f₁ idx = f₂ idx) →
        (Keep f₁ ↔ Keep f₂) := by
      intro f₁ f₂ hfg
      have hbelow : ∀ m < R₀, extendPrefix f₁ m = extendPrefix f₂ m := by
        intro m hm
        have hm1 : m < R₁ := lt_of_lt_of_le hm hRle
        simp only [extendPrefix, hm1, ↓reduceDIte]
        apply hfg ⟨m, hm1⟩
        intro y j heq
        dsimp only at heq
        have hge : R₀ ≤ sliceAddr n₁ y j :=
          sliceAddr_ge_of_horizon_lt (Q := npQueryHorizon N (npSliceLen N n₀ k))
            (le_refl _) y j
        omega
      constructor
      · intro h i hi
        have hpref := npPrefixLen_mono N n₀ hi
        exact (npAgreesAt_of_prefix_agree N (fun m hm => hbelow m (lt_of_lt_of_le hm hpref))).mp
          (h i hi)
      · intro h i hi
        have hpref := npPrefixLen_mono N n₀ hi
        exact (npAgreesAt_of_prefix_agree N (fun m hm => hbelow m (lt_of_lt_of_le hm hpref))).mpr
          (h i hi)
    have hstep := prefix_slice_factor_seven_eighths N (n := n₁) (R := R₁)
      (le_trans hn₀ hn₁_ge) (hq n₁ hn₁_ge) (le_refl _) Keep hKeep_indep
    have hLHS_eq : (goodNpPrefixes N n₀ (k + 1)).card =
        (Finset.univ.filter (fun f : Fin R₁ → Bool =>
          Keep f ∧ npAgreesAt N (extendPrefix f) n₁)).card := by
      unfold goodNpPrefixes
      congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Keep, R₁, n₁]
      constructor
      · intro h
        exact ⟨fun i hi => h i (Nat.le_succ_of_le hi), h (k + 1) (le_refl _)⟩
      · rintro ⟨hprev, hlast⟩ i hi
        by_cases heq : i = k + 1
        · subst heq; exact hlast
        · exact hprev i (by omega)
    -- Express `(Finset.univ.filter Keep).card` as `(goodNpPrefixes N n₀ k).card * 2^(R₁ - R₀)`:
    let eExt : (Fin R₁ → Bool) ≃ (Fin R₀ → Bool) × (Fin (R₁ - R₀) → Bool) :=
      { toFun := fun f =>
          (fun i => f ⟨i.val, lt_of_lt_of_le i.isLt hRle⟩,
           fun j => f ⟨R₀ + j.val, by omega⟩)
        invFun := fun p i =>
          if h : i.val < R₀ then p.1 ⟨i.val, h⟩
          else p.2 ⟨i.val - R₀, by omega⟩
        left_inv := fun f => by
          funext i
          by_cases h : i.val < R₀
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨g1, g2⟩ => by
          apply Prod.ext
          · funext i
            simp only [i.isLt, ↓reduceDIte]
          · funext j
            have hnot : ¬ (R₀ + j.val < R₀) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    have hKeep_eq : ∀ f : Fin R₁ → Bool,
        Keep f ↔ (eExt f).1 ∈ goodNpPrefixes N n₀ k := by
      intro f
      unfold goodNpPrefixes
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Keep]
      have hbelow : ∀ m < R₀, extendPrefix f m = extendPrefix (eExt f).1 m := by
        intro m hm
        have hm1 : m < R₁ := lt_of_lt_of_le hm hRle
        simp [extendPrefix, hm, hm1, eExt]
      constructor
      · intro h i hi
        have hpref := npPrefixLen_mono N n₀ hi
        exact (npAgreesAt_of_prefix_agree N (fun m hm => hbelow m (lt_of_lt_of_le hm hpref))).mp
          (h i hi)
      · intro h i hi
        have hpref := npPrefixLen_mono N n₀ hi
        exact (npAgreesAt_of_prefix_agree N (fun m hm => hbelow m (lt_of_lt_of_le hm hpref))).mpr
          (h i hi)
    have hKeep_card :
        (Finset.univ.filter Keep).card = (goodNpPrefixes N n₀ k).card * 2 ^ (R₁ - R₀) := by
      have hprod :
          ((goodNpPrefixes N n₀ k) ×ˢ (Finset.univ : Finset (Fin (R₁ - R₀) → Bool))).card =
            (goodNpPrefixes N n₀ k).card * 2 ^ (R₁ - R₀) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      rw [← hprod]
      apply Finset.card_bij (fun f _ => eExt f)
      · intro f hf
        exact Finset.mem_product.mpr ⟨(hKeep_eq f).mp (Finset.mem_filter.mp hf).2, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ h; exact eExt.injective h
      · intro p hp
        refine ⟨eExt.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eExt.apply_symm_apply p⟩
        rw [hKeep_eq, eExt.apply_symm_apply]
        exact (Finset.mem_product.mp hp).1
    rw [← hLHS_eq, hKeep_card] at hstep
    have hqstep : (8 : ℚ) * ((goodNpPrefixes N n₀ (k + 1)).card : ℚ) ≤
        7 * ((goodNpPrefixes N n₀ k).card : ℚ) * (2 : ℚ) ^ (R₁ - R₀) := by
      have h' : (8 : ℚ) * ((goodNpPrefixes N n₀ (k + 1)).card : ℚ) ≤
          7 * (((goodNpPrefixes N n₀ k).card : ℚ) * (2 : ℚ) ^ (R₁ - R₀)) := by
        exact_mod_cast hstep
      linarith
    have hpow_split : (2 : ℚ) ^ R₁ = (2 : ℚ) ^ R₀ * (2 : ℚ) ^ (R₁ - R₀) := by
      rw [← pow_add, Nat.add_sub_of_le hRle]
    have hpos0 : (0 : ℚ) < (2 : ℚ) ^ R₀ := by positivity
    have hpos1 : (0 : ℚ) < (2 : ℚ) ^ R₁ := by positivity
    have hposd : (0 : ℚ) < (2 : ℚ) ^ (R₁ - R₀) := by positivity
    have hdiv_step :
        ((goodNpPrefixes N n₀ (k + 1)).card : ℚ) / (2 : ℚ) ^ R₁ ≤
          (7 / 8 : ℚ) * (((goodNpPrefixes N n₀ k).card : ℚ) / (2 : ℚ) ^ R₀) := by
      rw [hpow_split]
      rw [div_le_iff₀ (mul_pos hpos0 hposd)]
      have hrhs :
          (7 / 8 : ℚ) * (((goodNpPrefixes N n₀ k).card : ℚ) / (2 : ℚ) ^ R₀) *
              ((2 : ℚ) ^ R₀ * (2 : ℚ) ^ (R₁ - R₀)) =
            (7 / 8 : ℚ) * ((goodNpPrefixes N n₀ k).card : ℚ) * (2 : ℚ) ^ (R₁ - R₀) := by
        field_simp [hpos0.ne']
      rw [hrhs]
      linarith
    calc
      ((goodNpPrefixes N n₀ (k + 1)).card : ℚ) / (2 : ℚ) ^ R₁
          ≤ (7 / 8 : ℚ) * (((goodNpPrefixes N n₀ k).card : ℚ) / (2 : ℚ) ^ R₀) := hdiv_step
      _ ≤ (7 / 8 : ℚ) * (7 / 8 : ℚ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (7 / 8 : ℚ) ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- For every fixed `NPOracleProg` `N`, the set of oracles on which `N` decides `coL_block A` has
Cantor dyadic outer measure zero. -/
theorem isMeasureZero_np_decides_coL_block (N : NPOracleProg) :
    IsMeasureZero {A : Oracle | N.decides A (coL_block A)} := by
  obtain ⟨n₀, hn₀, hq⟩ := exists_two_mul_polyBound_le_two_pow N.tC N.tD
  apply isMeasureZero_of_prefix_cubes
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt (r := (7 / 8 : ℚ)) (by norm_num) (by norm_num) hε
  refine ⟨npPrefixLen N n₀ K, goodNpPrefixes N n₀ K, ?_, ?_⟩
  · intro A hA
    unfold goodNpPrefixes
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have hpref := npPrefixLen_mono N n₀ hi
    have hag : ∀ m < 2 ^ (npQueryHorizon N (npSliceLen N n₀ i) + 1),
        A m = extendPrefix (fun idx : Fin (npPrefixLen N n₀ K) => A idx.val) m := by
      intro m hm
      have hmK : m < npPrefixLen N n₀ K := lt_of_lt_of_le hm hpref
      simp [extendPrefix, hmK]
    exact (npAgreesAt_of_prefix_agree N hag).mp (hA (List.replicate (npSliceLen N n₀ i) true))
  · have hfrac := goodNpPrefixes_fraction_le N hn₀ (fun n hn => by
      simpa [NPOracleProg.fuel] using hq n hn) K
    have hle : (7 / 8 : ℚ) ^ (K + 1) ≤ (7 / 8 : ℚ) ^ K := by
      rw [pow_succ]
      have hnn : (0 : ℚ) ≤ (7 / 8 : ℚ) ^ K := by positivity
      linarith
    exact lt_of_le_of_lt (le_trans hfrac hle) hK

/-- The set of oracles `A` for which `coL_block A ∈ NP^A` has Cantor measure zero. -/
theorem isMeasureZero_coL_block_in_NP :
    IsMeasureZero {A : Oracle | InNP A (coL_block A)} := by
  have hsub : {A : Oracle | InNP A (coL_block A)} ⊆
      ⋃ k : Nat, {A : Oracle | (npProgEquiv.symm k).decides A (coL_block A)} := by
    intro A ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨npProgEquiv N, ?_⟩
    simpa [Equiv.symm_apply_apply] using hN
  exact isMeasureZero_mono hsub
    (isMeasureZero_iUnion (fun k => isMeasureZero_np_decides_coL_block (npProgEquiv.symm k)))

/-- The set of oracles `A` for which `L_block A ∈ P^A` has Cantor measure zero. -/
theorem isMeasureZero_L_block_in_P :
    IsMeasureZero {A : Oracle | InP A (L_block A)} := by
  apply isMeasureZero_mono _ isMeasureZero_coL_block_in_NP
  intro A hP
  exact inP_subset_inNP (inP_compl hP)

/-- **Bennett & Gill (1981) Theorem 1 (`Pr_A[P^A ≠ NP^A] = 1`):**
The set of oracles relative to which `P^A = NP^A` has Cantor dyadic outer measure zero. -/
theorem bg81_random_oracle_P_ne_NP_measure_one :
    IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InP A L ↔ InNP A L} := by
  apply isMeasureZero_mono _ isMeasureZero_L_block_in_P
  intro A heq
  exact (heq (L_block A)).mpr (L_block_in_NP A)

/-- **Bennett & Gill (1981) Theorem 2 (`Pr_A[NP^A ≠ co-NP^A] = 1`):**
The set of oracles relative to which `NP^A = co-NP^A` has Cantor dyadic outer measure zero. -/
theorem bg81_random_oracle_NP_ne_coNP_measure_one :
    IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InNP A L ↔ InCoNP A L} := by
  apply isMeasureZero_mono _ isMeasureZero_coL_block_in_NP
  intro A heq
  exact (heq (coL_block A)).mpr (coL_block_in_CoNP A)

/-! ## Section 3: `Pr_A[P^A = BPP^A] = Pr_A[P^A = RP^A] = 1`, Joint Witness, and Cylinder Density -/

/-- **Bennett & Gill (1981) Theorem 4 (`Pr_A[P^A = BPP^A] = 1`):**
Re-exported top-level measure-1 collapse of `BPP^A` to `P^A` relative to a random oracle. -/
theorem bg81_random_oracle_P_eq_BPP_measure_one :
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} :=
  isMeasureZero_BPP_ne_P

/-- **Bennett & Gill (1981) Corollary (`Pr_A[P^A = RP^A] = 1`):**
Re-exported top-level measure-1 collapse of `RP^A` to `P^A` relative to a random oracle. -/
theorem bg81_random_oracle_P_eq_RP_measure_one :
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InRP A L)} :=
  isMeasureZero_RP_ne_P

/-- **Joint Bennett & Gill (1981) Measure-1 Theorem**:
The complement of the simultaneous event
`(P^A ≠ NP^A) ∧ (NP^A ≠ co-NP^A) ∧ (P^A = BPP^A) ∧ (P^A = RP^A)` has Cantor outer measure zero. -/
theorem bg81_random_oracle_joint_measure_one :
    IsMeasureZero {A : Oracle | ¬ (
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InRP A L))} := by
  have hbad :
      {A : Oracle | ¬ (
        (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
        (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
        (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
        (∀ L : Word → Prop, InP A L ↔ InRP A L))} ⊆
      ({A : Oracle | InP A (L_block A)} ∪ {A : Oracle | InNP A (coL_block A)}) ∪
      ({A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} ∪
       {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InRP A L)}) := by
    intro A hA
    by_cases h1 : InP A (L_block A)
    · exact Or.inl (Or.inl h1)
    by_cases h2 : InNP A (coL_block A)
    · exact Or.inl (Or.inr h2)
    by_cases h3 : ∀ L : Word → Prop, InP A L ↔ InBPP A L
    · by_cases h4 : ∀ L : Word → Prop, InP A L ↔ InRP A L
      · exact False.elim (hA ⟨⟨L_block A, L_block_in_NP A, h1⟩,
          ⟨coL_block A, coL_block_in_CoNP A, h2⟩, h3, h4⟩)
      · exact Or.inr (Or.inr h4)
    · exact Or.inr (Or.inl h3)
  exact isMeasureZero_mono hbad
    (isMeasureZero_union
      (isMeasureZero_union isMeasureZero_L_block_in_P isMeasureZero_coL_block_in_NP)
      (isMeasureZero_union bg81_random_oracle_P_eq_BPP_measure_one
        bg81_random_oracle_P_eq_RP_measure_one))

/-- Nonempty existence of an oracle `A : Oracle` simultaneously witnessing
`P^A ≠ NP^A`, `NP^A ≠ co-NP^A`, `P^A = BPP^A`, and `P^A = RP^A`. -/
theorem bg81_exists_random_oracle_witness :
    ∃ A : Oracle,
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InRP A L) := by
  obtain ⟨A, hA⟩ := exists_not_mem_of_isMeasureZero bg81_random_oracle_joint_measure_one
  exact ⟨A, Classical.not_not.mp hA⟩

/-- Cylinder-density consequence: every nonempty dyadic cylinder `c : Cylinder` (fixing any finite
set of oracle bits) contains an oracle simultaneously witnessing all Bennett–Gill random-oracle
separations and collapses. -/
theorem bg81_exists_random_oracle_in_cylinder (c : Cylinder) :
    ∃ A : Oracle, c.mem A ∧
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InRP A L) := by
  obtain ⟨A, hmem, hA⟩ :=
    exists_mem_cylinder_not_mem_of_isMeasureZero c bg81_random_oracle_joint_measure_one
  exact ⟨A, hmem, Classical.not_not.mp hA⟩

/-! ## Section 4: Sharpness and Kernel-Checked Finite Witnesses -/

/-- The all-false oracle `A(i) = false`: a measure-0 exception oracle where `L_block A ∈ P^A`. -/
def allFalseOracle : Oracle := fun _ => false

/-- The all-true oracle `A(i) = true`: a second measure-0 exception oracle where `L_block A ∈ P^A`. -/
def allTrueOracle : Oracle := fun _ => true

/-- **Exception-Oracle Sharpness 1**: Relative to `allFalseOracle`, every unary word `1^n` belongs to
`L_block allFalseOracle`, so `L_block allFalseOracle ∈ P^allFalseOracle` (showing the measure-0
exception set cannot be removed). -/
theorem allFalseOracle_L_block_in_P : InP allFalseOracle (L_block allFalseOracle) := by
  let M : DetOracleProg := { term := isAllTrueTerm, c := 10, d := 1 }
  refine ⟨M, ?_, ?_⟩
  · intro x
    obtain ⟨tr, rem, hev⟩ := eval_isAllTrueTerm allFalseOracle x []
    have hfle : 9 * x.length + 6 ≤ M.fuel x.length := by
      simp [M, DetOracleProg.fuel, polyBound]; omega
    have hmono := evalTerm_mono_fuel_le hev hfle
    rw [hmono]; rfl
  · intro x
    obtain ⟨tr, rem, hev⟩ := eval_isAllTrueTerm allFalseOracle x []
    have hfle : 9 * x.length + 6 ≤ M.fuel x.length := by
      simp [M, DetOracleProg.fuel, polyBound]; omega
    have hmono := evalTerm_mono_fuel_le hev hfle
    unfold DetOracleProg.eval
    rw [show M.term = isAllTrueTerm from rfl, hmono]
    dsimp only
    constructor
    · intro h
      by_cases hx : x = List.replicate x.length true
      · exact ⟨hx, List.replicate x.length false, by simp, fun _ _ => rfl⟩
      · have hite : (if x = List.replicate x.length true then [true] else ([] : Word)) = [] := by
          split_ifs; rfl
        rw [hite] at h; cases h
    · rintro ⟨hx, _⟩
      have hite : (if x = List.replicate x.length true then [true] else ([] : Word)) = [true] := by
        split_ifs; rfl
      rw [hite]; rfl

/-- **Exception-Oracle Sharpness 2**: Relative to `allTrueOracle`, `L_block allTrueOracle x ↔ x = []`,
so `L_block allTrueOracle ∈ P^allTrueOracle`. -/
theorem allTrueOracle_L_block_in_P : InP allTrueOracle (L_block allTrueOracle) := by
  let M : DetOracleProg :=
    { term := .ite (.var 0) (.constWord []) (.constWord [true]), c := 5, d := 0 }
  have hfuel : ∀ n, 3 ≤ M.fuel n := fun n => by simp [M, DetOracleProg.fuel, polyBound]
  have hrun : ∀ x : Word,
      RunsWithin allTrueOracle [x] M.term (if x.isEmpty then [true] else []) (M.fuel x.length) := by
    intro x
    have hite : RunsWithin allTrueOracle [x] M.term (if x.isEmpty then [true] else []) (1 + 1 + 1) := by
      apply runsWithin_ite (t := .constWord []) (e := .constWord [true])
        (runsWithin_var allTrueOracle [x] 0)
      cases x with
      | nil => exact runsWithin_constWord allTrueOracle [[]] [true]
      | cons b xs => exact runsWithin_constWord allTrueOracle [b :: xs] []
    exact runsWithin_mono hite (hfuel x.length)
  refine ⟨M, ?_, ?_⟩
  · intro x
    rcases hrun x with ⟨tr, rem, hev⟩
    rw [hev]; rfl
  · intro x
    rcases hrun x with ⟨tr, rem, hev⟩
    unfold DetOracleProg.eval
    rw [hev]; dsimp only
    cases x with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.not_false, true_iff]
      exact ⟨rfl, [], rfl, fun j hj => by simp at hj⟩
    | cons b xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
        false_iff]
      rintro ⟨_, y, hy, hall⟩
      have h0 := hall 0 (by simp at hy; omega)
      simp [allTrueOracle] at h0

/-- Decidability of `allZeroBlock A y` for any oracle `A` and word `y`. -/
instance instDecidableAllZeroBlock (A : Oracle) (y : Word) : Decidable (allZeroBlock A y) :=
  inferInstanceAs (Decidable (∀ j < y.length, A (wordToNat (blockQuery y j)) = false))

/-- Concrete `OracleTerm` checking whether a fixed candidate block `y` is all-zero in oracle `A` by
querying `blockQuery y 0, ..., blockQuery y (k - 1)`. -/
def checkFixedBlockTerm (y : Word) : Nat → OracleTerm
  | 0 => .constWord [true]
  | k + 1 => .ite (.query (.constWord (blockQuery y k))) (.constWord []) (checkFixedBlockTerm y k)

/-- Exact evaluation of `checkFixedBlockTerm y k`: returns `[true]` iff `A` returns `false` on
`blockQuery y j` for all `j < k`. -/
theorem runsWithin_checkFixedBlock (A : Oracle) (env : List Word) (y : Word) :
    ∀ k : Nat, RunsWithin A env (checkFixedBlockTerm y k)
      (if ∀ j < k, A (wordToNat (blockQuery y j)) = false then [true] else [])
      (4 * k + 1)
  | 0 => by
    have h := runsWithin_constWord A env [true]
    simpa [checkFixedBlockTerm] using h
  | k + 1 => by
    have hq := runsWithin_query (runsWithin_constWord A env (blockQuery y k))
    have hrec := runsWithin_checkFixedBlock A env y k
    cases hA : A (wordToNat (blockQuery y k)) with
    | true =>
      have hite := runsWithin_ite (t := .constWord []) (e := checkFixedBlockTerm y k) hq
        (by simpa [hA] using runsWithin_constWord A env [])
      have hno : ¬ (∀ j < k + 1, A (wordToNat (blockQuery y j)) = false) := by
        intro hall; have := hall k (Nat.lt_succ_self k); simp [hA] at this
      have hstep : 1 + 1 + 1 + 1 ≤ 4 * (k + 1) + 1 := by omega
      have hite' : RunsWithin A env (checkFixedBlockTerm y (k + 1)) [] (1 + 1 + 1 + 1) := by
        simpa [checkFixedBlockTerm, hA] using hite
      simp only [hno, ↓reduceIte]
      exact runsWithin_mono hite' hstep
    | false =>
      have hite := runsWithin_ite (t := .constWord []) (e := checkFixedBlockTerm y k) hq
        (by simpa [hA] using hrec)
      have hiff : (∀ j < k, A (wordToNat (blockQuery y j)) = false) ↔
          (∀ j < k + 1, A (wordToNat (blockQuery y j)) = false) := by
        constructor
        · intro h j hj
          by_cases hjk : j = k
          · subst hjk; exact hA
          · exact h j (by omega)
        · intro h j hj; exact h j (Nat.lt_succ_of_lt hj)
      have hstep : 1 + 1 + (4 * k + 1) + 1 ≤ 4 * (k + 1) + 1 := by omega
      have hite' : RunsWithin A env (checkFixedBlockTerm y (k + 1))
          (if ∀ j < k, A (wordToNat (blockQuery y j)) = false then [true] else [])
          (1 + 1 + (4 * k + 1) + 1) := by
        simpa [checkFixedBlockTerm, hA] using hite
      simpa [hiff] using runsWithin_mono hite' hstep

/-- Concrete `OracleTerm` exhaustively testing every word `y ∈ ws` for an all-zero block. -/
def checkAnyBlockTerm : List Word → OracleTerm
  | [] => .constWord []
  | y :: ws => .ite (checkFixedBlockTerm y y.length) (.constWord [true]) (checkAnyBlockTerm ws)

/-- Exact evaluation of `checkAnyBlockTerm ws`: decides `∃ y ∈ ws, allZeroBlock A y` on every oracle
`A` using at most `∑_{y ∈ ws} (4 * |y| + 2) + 1` steps. -/
theorem runsWithin_checkAnyBlock (A : Oracle) (env : List Word) (n : Nat) :
    ∀ ws : List Word, (∀ y ∈ ws, y.length = n) →
      RunsWithin A env (checkAnyBlockTerm ws)
        (if ∃ y ∈ ws, allZeroBlock A y then [true] else [])
        (ws.length * (4 * n + 3) + 1)
  | [], _ => by
    simpa [checkAnyBlockTerm] using runsWithin_constWord A env []
  | y :: ws, hlen => by
    have hy : y.length = n := hlen y List.mem_cons_self
    have hws : ∀ u ∈ ws, u.length = n := fun u hu => hlen u (List.mem_cons_of_mem y hu)
    have hcur := runsWithin_checkFixedBlock A env y y.length
    have hrec := runsWithin_checkAnyBlock A env n ws hws
    by_cases hall : allZeroBlock A y
    · have hall' : ∀ j < y.length, A (wordToNat (blockQuery y j)) = false := hall
      have hcond : (if ∀ j < y.length, A (wordToNat (blockQuery y j)) = false
          then [true] else ([] : Word)) = [true] := by split_ifs; rfl
      have hite := runsWithin_ite (t := .constWord [true]) (e := checkAnyBlockTerm ws) hcur
        (by rw [hcond]; exact runsWithin_constWord A env [true])
      have hex : ∃ u ∈ y :: ws, allZeroBlock A u := ⟨y, List.mem_cons_self, hall⟩
      have hle : 4 * y.length + 1 + 1 + 1 ≤ (y :: ws).length * (4 * n + 3) + 1 := by
        simp [hy, Nat.succ_mul]; omega
      have hite' : RunsWithin A env (checkAnyBlockTerm (y :: ws)) [true] (4 * y.length + 1 + 1 + 1) := by
        simpa [checkAnyBlockTerm, hcond] using hite
      simp only [hex, ↓reduceIte]
      exact runsWithin_mono hite' hle
    · have hall' : ¬ (∀ j < y.length, A (wordToNat (blockQuery y j)) = false) := hall
      have hcond : (if ∀ j < y.length, A (wordToNat (blockQuery y j)) = false
          then [true] else ([] : Word)) = [] := by split_ifs; rfl
      have hite := runsWithin_ite (t := .constWord [true]) (e := checkAnyBlockTerm ws) hcur
        (by rw [hcond]; exact hrec)
      have hiff : (∃ u ∈ ws, allZeroBlock A u) ↔ (∃ u ∈ y :: ws, allZeroBlock A u) := by
        constructor
        · rintro ⟨u, hu, ha⟩; exact ⟨u, List.mem_cons_of_mem y hu, ha⟩
        · rintro ⟨u, hu, ha⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact False.elim (hall ha)
          · exact ⟨u, hu', ha⟩
      have hle : 4 * y.length + 1 + (ws.length * (4 * n + 3) + 1) + 1 ≤
          (y :: ws).length * (4 * n + 3) + 1 := by
        simp [hy, Nat.succ_mul]; omega
      have hite' : RunsWithin A env (checkAnyBlockTerm (y :: ws))
          (if ∃ u ∈ ws, allZeroBlock A u then [true] else [])
          (4 * y.length + 1 + (ws.length * (4 * n + 3) + 1) + 1) := by
        simpa [checkAnyBlockTerm, hcond] using hite
      have hval : (if ∃ u ∈ y :: ws, allZeroBlock A u then [true] else ([] : Word)) =
          (if ∃ u ∈ ws, allZeroBlock A u then [true] else []) := by
        by_cases h : ∃ u ∈ ws, allZeroBlock A u
        · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
        · have h' : ¬ (∃ u ∈ y :: ws, allZeroBlock A u) := fun hx => h (hiff.mpr hx)
          simp only [h, h', ↓reduceIte]
      rw [hval]
      exact runsWithin_mono hite' hle

/-- **Query-Budget Sharpness**: For every fixed slice length `n`, an explicit deterministic
`DetOracleProg` with `O(n * 2^n)` budget decides `fun x => x = 1^n ∧ L_block A x` on EVERY oracle
`A : Oracle` with zero error, confirming that the subexponential query bound `2 * q ≤ 2^n` is
essential for the bipartite fooling obstruction. -/
theorem exact_slice_decidable_with_exp_queries (n : Nat) :
    ∃ M : DetOracleProg, ∀ A : Oracle,
      M.decides A (fun x : Word => x = List.replicate n true ∧ L_block A x) := by
  classical
  let M : DetOracleProg :=
    { term := .ite (.eqWord (.var 0) (.constWord (List.replicate n true)))
        (checkAnyBlockTerm (allWordsOfLen n)) (.constWord [])
      c := 2 ^ n * (4 * n + 3) + 10
      d := 0 }
  have hfuel_ge : ∀ m, 1 + 1 + 1 + (2 ^ n * (4 * n + 3) + 1) + 1 ≤ M.fuel m := fun m => by
    simp [M, DetOracleProg.fuel, polyBound]; omega
  refine ⟨M, fun A => ?_⟩
  have hrun : ∀ x : Word,
      RunsWithin A [x] M.term
        (if x = List.replicate n true ∧ L_block A x then [true] else [])
        (M.fuel x.length) := by
    intro x
    have heq := runsWithin_eqWord (runsWithin_var A [x] 0)
      (runsWithin_constWord A [x] (List.replicate n true))
    by_cases hx : x = List.replicate n true
    · have hbeq : (x == List.replicate n true) = true := by simp [hx]
      have hchk := runsWithin_checkAnyBlock A [x] n (allWordsOfLen n)
        (fun y hy => mem_allWordsOfLen.mp hy)
      have hite := runsWithin_ite (t := checkAnyBlockTerm (allWordsOfLen n)) (e := .constWord [])
        heq (by simpa [hbeq] using hchk)
      have hiff : (∃ y ∈ allWordsOfLen n, allZeroBlock A y) ↔
          (x = List.replicate n true ∧ L_block A x) := by
        constructor
        · rintro ⟨y, hy, hall⟩
          refine ⟨hx, ?_, y, ?_, hall⟩
          · rw [hx, List.length_replicate]
          · rw [hx, List.length_replicate]; exact mem_allWordsOfLen.mp hy
        · rintro ⟨_, _, y, hy, hall⟩
          rw [hx, List.length_replicate] at hy
          exact ⟨y, mem_allWordsOfLen.mpr hy, hall⟩
      have hle : 1 + 1 + 1 + ((allWordsOfLen n).length * (4 * n + 3) + 1) + 1 ≤ M.fuel x.length := by
        rw [allWordsOfLen_length]; exact hfuel_ge x.length
      have hite' : RunsWithin A [x] M.term
          (if ∃ y ∈ allWordsOfLen n, allZeroBlock A y then [true] else [])
          (1 + 1 + 1 + ((allWordsOfLen n).length * (4 * n + 3) + 1) + 1) := by
        simpa [M, hbeq] using hite
      simpa [hiff] using runsWithin_mono hite' hle
    · have hbeq : (x == List.replicate n true) = false := beq_false_of_ne hx
      have hite := runsWithin_ite (t := checkAnyBlockTerm (allWordsOfLen n)) (e := .constWord [])
        heq (by simpa [hbeq] using runsWithin_constWord A [x] [])
      have hle : 1 + 1 + 1 + 1 + 1 ≤ M.fuel x.length := le_trans (by omega) (hfuel_ge x.length)
      have hite' : RunsWithin A [x] M.term [] (1 + 1 + 1 + 1 + 1) := by
        simpa [M, hbeq] using hite
      have hfalse : ¬ (x = List.replicate n true ∧ L_block A x) := fun h => hx h.1
      simp only [hfalse, ↓reduceIte]
      exact runsWithin_mono hite' hle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rcases hrun x with ⟨tr, rem, hev⟩
    rw [hev]; rfl
  · rcases hrun x with ⟨tr, rem, hev⟩
    unfold DetOracleProg.eval
    rw [hev]; dsimp only
    by_cases h : x = List.replicate n true ∧ L_block A x
    · simp [h]
    · simp [h]

/-- Decodes a 2-bit block index `b : Fin 4` into a length-2 Boolean block `Fin 2 → Bool`. -/
def decodeBlock2 (b : Fin 4) : Fin 2 → Bool :=
  fun j => if j.val = 0 then b.val % 2 == 1 else b.val / 2 == 1

/-- Encodes a length-2 Boolean block `Fin 2 → Bool` into its 2-bit index `Fin 4`. -/
def encodeBlock2 (f : Fin 2 → Bool) : Fin 4 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0), by
    cases f 0 <;> cases f 1 <;> decide⟩

/-- Left inverse `encodeBlock2 (decodeBlock2 b) = b` verified by kernel reduction. -/
theorem encodeBlock2_decodeBlock2 : ∀ b : Fin 4, encodeBlock2 (decodeBlock2 b) = b := by
  decide

/-- Right inverse `decodeBlock2 (encodeBlock2 f) = f` verified by kernel reduction. -/
theorem decodeBlock2_encodeBlock2 : ∀ f : Fin 2 → Bool, decodeBlock2 (encodeBlock2 f) = f := by
  decide

/-- Packs four 2-bit blocks `(b₀, b₁, b₂, b₃) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)` into a
`BlockSlice 2` truth table. -/
def packSlice2 (q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) : BlockSlice 2 :=
  fun y =>
    match y.val with
    | 0 => decodeBlock2 q.1.1
    | 1 => decodeBlock2 q.1.2
    | 2 => decodeBlock2 q.2.1
    | _ => decodeBlock2 q.2.2

/-- Unpacks a `BlockSlice 2` truth table into its four 2-bit block indices. -/
def unpackSlice2 (s : BlockSlice 2) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  ((encodeBlock2 (s 0), encodeBlock2 (s 1)), (encodeBlock2 (s 2), encodeBlock2 (s 3)))

/-- Explicit bijection `((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ≃ BlockSlice 2` enabling depth-4
kernel-checked enumeration of all `256` truth tables. -/
def packSlice2Equiv : ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ≃ BlockSlice 2 where
  toFun := packSlice2
  invFun := unpackSlice2
  left_inv := fun ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ => by
    simp [packSlice2, unpackSlice2, encodeBlock2_decodeBlock2]
  right_inv := fun s => by
    funext y j
    rcases y with ⟨yv, hy⟩
    have hcases : yv = 0 ∨ yv = 1 ∨ yv = 2 ∨ yv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp [packSlice2, unpackSlice2, decodeBlock2_encodeBlock2]

/-- Transfers filter cardinality on `BlockSlice 2` to a depth-4 nested sum over `Fin 4`. -/
theorem card_filter_blockSlice2_eq_sum (P : BlockSlice 2 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ b0 : Fin 4, ∑ b1 : Fin 4, ∑ b2 : Fin 4, ∑ b3 : Fin 4,
        if P (packSlice2 ((b0, b1), (b2, b3))) then 1 else 0 := by
  have hbij : (Finset.univ.filter P).card =
      (Finset.univ.filter (fun q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) => P (packSlice2 q))).card := by
    apply Finset.card_bij (fun s _ => packSlice2Equiv.symm s)
    · intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hrew : packSlice2 (packSlice2Equiv.symm s) = s := packSlice2Equiv.apply_symm_apply s
      rw [hrew]
      exact (Finset.mem_filter.mp hs).2
    · intro s₁ _ s₂ _ h; exact packSlice2Equiv.symm.injective h
    · intro q hq
      refine ⟨packSlice2 q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
        packSlice2Equiv.symm_apply_apply q⟩
  rw [hbij, Finset.card_filter]
  simp only [Fintype.sum_prod_type]

/-- Kernel-checked finite witness at `n = 2`: exactly `81 = 3^4` of the `256` slices in `BlockSlice 2`
are zero-free (matching `card_zeroFree 2`). -/
theorem witness_n2_zeroFree_card :
    (Finset.univ.filter (fun s : BlockSlice 2 => isZeroFree s)).card = 81 := by
  rw [card_filter_blockSlice2_eq_sum]
  decide

/-- Kernel-checked finite witness at `n = 2`: exactly `108 = 4 * 3^3` of the `256` slices in
`BlockSlice 2` contain a unique all-zero block. -/
theorem witness_n2_uniqueZero_card :
    (Finset.univ.filter (fun s : BlockSlice 2 => ∃ y : Fin 4, isUniqueZero s y)).card = 108 := by
  rw [card_filter_blockSlice2_eq_sum]
  decide

/-- Kernel-checked finite witness at `n = 2`: a `1`-query acceptor that inspects only block `0`
(`s 0 0 = true ∨ s 0 1 = true`) errs on `111` of the `256` slices (strictly exceeding the general
bipartite lower bound `256 / 8 = 32`). -/
theorem witness_n2_oneQuery_err_card :
    (Finset.univ.filter (fun s : BlockSlice 2 =>
      ¬ ((s 0 0 = true ∨ s 0 1 = true) ↔ isZeroFree s))).card = 111 := by
  rw [card_filter_blockSlice2_eq_sum]
  decide

/-- Concrete zero-free slice on `BlockSlice 2` with every block equal to `(true, false)`. -/
def sampleZeroFreeSlice2 : BlockSlice 2 :=
  fun _ j => if j.val = 0 then true else false

/-- Kernel-checked fooling witness at `n = 2`: planting `00` at unqueried block `1` of
`sampleZeroFreeSlice2` flips `isZeroFree` from true to false while leaving block `0` identical. -/
theorem witness_n2_fooling_plant :
    isZeroFree sampleZeroFreeSlice2 ∧
    ¬ isZeroFree (plantZero sampleZeroFreeSlice2 1) ∧
    (∀ j : Fin 2, sampleZeroFreeSlice2 0 j = plantZero sampleZeroFreeSlice2 1 0 j) := by
  decide

/-- Kernel-checked coin-address disjointness witness for `Q = 4`, `R = 2`, `t < 3`, `j < 2`:
every extracted coin address has length `> 4` and all `6` addresses are pairwise distinct. -/
theorem witness_coinAddr_disjoint_q4_r2 :
    (∀ t : Fin 3, ∀ j : Fin 2, 4 < (coinAddr 4 2 t.val j.val).length) ∧
    (∀ t₁ t₂ : Fin 3, ∀ j₁ j₂ : Fin 2,
      coinAddr 4 2 t₁.val j₁.val = coinAddr 4 2 t₂.val j₂.val → t₁ = t₂ ∧ j₁ = j₂) := by
  decide

end PNP.BG81RandomOracleMainTheoremsAndSharpness
