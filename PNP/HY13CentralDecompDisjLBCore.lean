/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.NNRat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.KLMY21ANDLogRankAndLiftingTheorem
import PNP.Klauck10IntersectionSamplingCore
import PNP.HY13NoncommMonotoneCircuitCore

/-!
# HY13 Central Decomposition, All-`N` Padded Block Alignment, & `Lemma 5` Disjointness Corruption

This module establishes the central decomposition and rectangle-corruption machinery of Hrubeš and
Yehudayoff (*ECCC TR12-061*, `https://eccc.weizmann.ac.il/report/2012/061/`; *CCC '13*,
`https://doi.org/10.1109/CCC.2013.11`, §4.2):

1. **All-`N` Padded-Block Interval Alignment (`[HY13-E2, E4]`):**
   Defines `blockChoice N p₁ q p₂ : Fin 3 × Bool` over `M := N / 3` blocks for every `N ≥ 3`
   (`N = 3M + s`, zero `12 | N` restriction and zero external ordering black box), proving that
   either block `e` of `u` lies inside `[0, p₁)` and block `e` of `v` inside `[p₁, p₁ + q)`
   (`p₂ ≤ p₁`), or block `e` of `u` lies inside `[p₁, p₁ + q)` and block `e` of `v` inside
   `[p₁ + q, 2N)` (`p₁ < p₂`).

2. **Word Restrictions `σ_z` & Factor-Order Reversal (`[HY13-E4]`):**
   Defines `NCPattern` and `ncRestrict`, proves the left/right `WrapTerm` restriction identities
   showing the swapped factor order `σ_z(f) = σ_2(h) * (∑_i σ_1(g_i) σ_3(ḡ_i))` when `p₂ > p₁`,
   and constructs the concrete 3-block rank-1 factorization `wrapTerm_fiber_rect`.

3. **Zero-Black-Box Bridges to `KLMY21` and `Klauck10` (`[HY13-0BB]`):**
   Reproves `(udisjK r * C) * (udisjD0 r).card = (udisjTSet r).card * C ^ 2` cleanly from
   `Nat.choose_mul` and Pascal symmetry, wiring directly into BOTH
   `KLMY21ANDLogRankAndLiftingTheorem.udisj_rect_corruption` and
   `Klauck10IntersectionSamplingCore.razborov_lifted_all_universes`.

4. **Three-Block Distribution `λ_3` & `HY13 Lemma 5`:**
   Defines `lambda3Set N r`, proves `|(lambda3Set N r)| = |udisjD0 r|^3`, proves `interCount = 0`
   on `lambda3Set N r`, and proves **`HY13 Lemma 5`** (`hy13_lemma5_central_term_bound`:
   `2^r * |(lambda3Supp N r T.eval)| ≤ 16 * |lambda3Set N r|`) plus its `Klauck10` real
   correspondence (`hy13_lemma5_klauck10_bound`).
-/

set_option autoImplicit false

namespace PNP.HY13CentralDecompDisjLBCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.CommunicationComplexityClassesCore (BoolRect)
open PNP.KLMY21MonomialHittingSetLPAndMBS (setToAssign assignToSet assignToSet_setToAssign)
open PNP.KLMY21ANDLogRankAndLiftingTheorem
  (udisjU udisjK udisjD0 udisjD1 udisjTSet udisj_rect_corruption)
open PNP.Klauck10IntersectionSamplingCore
  (SetRect interSupportOn muRectOn card_interSupportOn card_interSupportOn_pos
    finsetToAssign razborov_lifted_all_universes)
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.HY13NoncommMonotoneCircuitCore

/-! ## Section 1: All-`N` Padded-Block Interval Alignment (`[HY13-E2, E4]`) -/

/-- Canonical padded-block index `e : Fin 3` and orientation flag `isLeft : Bool` (`p₂ ≤ p₁`)
for any balanced interval split `p₁ + q + p₂ = 2 * N` (`(2 * N) / 3 < q ≤ (4 * N) / 3`). -/
def blockChoice (N p₁ _q p₂ : Nat) : Fin 3 × Bool :=
  if p₂ ≤ p₁ then
    (if p₁ ≤ N then 0 else 1, true)
  else
    (if p₂ ≤ N then 2 else 1, false)

/-- All-`N` (`N ≥ 3`) padded-block interval alignment theorem (`[HY13-E2, E4]`): writing
`M := N / 3` (`N = 3 * M + (N % 3)`), the selected block `e` simultaneously places `[e*M, (e+1)*M)`
and `[N + e*M, N + (e+1)*M)` inside disjoint consecutive intervals of `(0, p₁, p₁ + q, 2N)`:
- when `isLeft = true` (`p₂ ≤ p₁`), block `e` of `u` sits in `[0, p₁)` and block `e` of `v` sits
  in `[p₁, p₁ + q)`;
- when `isLeft = false` (`p₁ < p₂`), block `e` of `u` sits in `[p₁, p₁ + q)` and block `e` of `v`
  sits in `[p₁ + q, 2 * N)`. -/
theorem blockChoice_spec {N p₁ q p₂ : Nat} (hN : 3 ≤ N) (hsum : p₁ + q + p₂ = 2 * N)
    (hlo : (2 * N) / 3 < q) (hhi : q ≤ (4 * N) / 3) :
    let bc := blockChoice N p₁ q p₂
    let e := bc.1.val
    let M := N / 3
    if bc.2 then
      e * M + M ≤ p₁ ∧ p₁ ≤ N + e * M ∧ N + (e * M + M) ≤ p₁ + q
    else
      p₁ ≤ e * M ∧ e * M + M ≤ p₁ + q ∧ p₁ + q ≤ N + e * M ∧ N + (e * M + M) ≤ 2 * N := by
  let M := N / 3
  let s := N % 3
  have hNs : N = 3 * M + s := by omega
  have hs : s < 3 := Nat.mod_lt N (by omega)
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  by_cases hlr : p₂ ≤ p₁
  · have hbc : blockChoice N p₁ q p₂ = (if p₁ ≤ N then 0 else 1, true) := by
      simp [blockChoice, hlr]
    rw [hbc]
    dsimp only [↓reduceIte]
    by_cases hp1N : p₁ ≤ N
    · simp only [hp1N, ↓reduceIte, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rcases hs with hs0 | hs1 | hs2 <;> refine ⟨by omega, hp1N, by omega⟩
    · simp only [hp1N, ↓reduceIte, Fin.val_one, Nat.one_mul]
      rcases hs with hs0 | hs1 | hs2 <;> omega
  · have hbc : blockChoice N p₁ q p₂ = (if p₂ ≤ N then 2 else 1, false) := by
      simp [blockChoice, hlr]
    rw [hbc]
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hp2N : p₂ ≤ N
    · simp only [hp2N, ↓reduceIte, Fin.val_two]
      rcases hs with hs0 | hs1 | hs2 <;> refine ⟨by omega, by omega, by omega, by omega⟩
    · simp only [hp2N, ↓reduceIte, Fin.val_one, Nat.one_mul]
      rcases hs with hs0 | hs1 | hs2 <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- Wrapper theorem connecting `IsBalancedWrapTerm T` at degree `2 * N` directly to `blockChoice_spec`. -/
theorem balancedWrapTerm_blockChoice_spec {F : Type*} [Semiring F] {N : Nat} (hN : 3 ≤ N)
    (T : WrapTerm F 2 (2 * N)) (hbal : IsBalancedWrapTerm T) :
    let p₂ := 2 * N - (T.offset + T.midDeg)
    let bc := blockChoice N T.offset T.midDeg p₂
    let e := bc.1.val
    let M := N / 3
    if bc.2 then
      e * M + M ≤ T.offset ∧ T.offset ≤ N + e * M ∧ N + (e * M + M) ≤ T.offset + T.midDeg
    else
      T.offset ≤ e * M ∧ e * M + M ≤ T.offset + T.midDeg ∧
        T.offset + T.midDeg ≤ N + e * M ∧ N + (e * M + M) ≤ 2 * N := by
  have hfit := T.hfit
  have hlo : (2 * N) / 3 < T.midDeg := hbal.1
  have hhi : T.midDeg ≤ (4 * N) / 3 := by
    have ht := hbal.2
    unfold hwyThresh at ht
    rwa [show 2 * (2 * N) = 4 * N by omega] at ht
  exact blockChoice_spec hN (by omega) hlo hhi

/-- Concrete alignment verification examples across `N ∈ {3, 4, 5, 11, 12, 13}`. -/
theorem blockChoice_small_examples :
    blockChoice 3 2 3 1 = (0, true) ∧
    blockChoice 4 1 3 4 = (2, false) ∧
    blockChoice 5 2 4 4 = (2, false) ∧
    blockChoice 11 10 8 4 = (0, true) ∧
    blockChoice 12 4 10 10 = (2, false) ∧
    blockChoice 13 14 9 3 = (1, true) := by
  decide

/-! ## Section 2: `NCPattern` Restrictions `σ_z`, `[HY13-E4]` Factor Reversal, & 3-Block Packing -/

/-- A partial word pattern `σ` of length `m` assigning `some b` (`b ∈ {0, 1}`) to fixed positions
and `none` (`*`) to free positions. -/
abbrev NCPattern (m : Nat) := Fin m → Option (Fin 2)

/-- Decidable matching predicate: word `w : Fin m → Fin 2` agrees with `σ` on all fixed slots. -/
def NCPattern.matches {m : Nat} (σ : NCPattern m) (w : Fin m → Fin 2) : Bool :=
  decide (∀ i : Fin m, ∀ b : Fin 2, σ i = some b → w i = b)

/-- Characterization of `NCPattern.matches`. -/
@[simp] theorem NCPattern.matches_eq_true {m : Nat} (σ : NCPattern m) (w : Fin m → Fin 2) :
    σ.matches w = true ↔ ∀ i : Fin m, ∀ b : Fin 2, σ i = some b → w i = b := by
  simp [NCPattern.matches]

/-- Split a length-`m` word into a `Fin m → Fin 2` function if `w.length = m`. -/
def wordRestrictionCoeff {F : Type*} [Semiring F] (m : Nat) (σ : NCPattern m) (w : List (Fin 2))
    (f : NCPoly F 2) : F :=
  if hw : w.length = m then
    if σ.matches (fun i => w[i.val]'(by omega)) then ncCoeff w f else 0
  else 0

/-- Linear restriction operator `σ(f)` keeping precisely the degree-`m` monomials matching `σ`. -/
noncomputable def ncRestrict {F : Type*} [Semiring F] (m : Nat) (σ : NCPattern m)
    (f : NCPoly F 2) : NCPoly F 2 :=
  ∑ w : Fin m → Fin 2, if σ.matches w then ncMonomial (List.ofFn w) (ncCoeff (List.ofFn w) f) else 0

/-- Exact coefficient of `List.ofFn w` in `ncRestrict m σ f`. -/
@[simp] theorem ncCoeff_ncRestrict_ofFn {F : Type*} [Semiring F] {m : Nat} (σ : NCPattern m)
    (f : NCPoly F 2) (w : Fin m → Fin 2) :
    ncCoeff (List.ofFn w) (ncRestrict m σ f) =
      if σ.matches w then ncCoeff (List.ofFn w) f else 0 := by
  classical
  unfold ncRestrict
  rw [ncCoeff_sum, Finset.sum_eq_single w]
  · split_ifs with hm
    · simp
    · simp
  · intro w' _ hw'
    split_ifs with hm
    · rw [ncCoeff_ncMonomial]
      split_ifs with heq
      · exact absurd (List.ofFn_injective heq) hw'
      · rfl
    · simp
  · intro hw; exact absurd (Finset.mem_univ w) hw

/-- Concatenation of two patterns `σ₁ : NCPattern a` and `σ₂ : NCPattern b`. -/
def NCPattern.append {a b : Nat} (σ₁ : NCPattern a) (σ₂ : NCPattern b) : NCPattern (a + b) :=
  fun i => if h : i.val < a then σ₁ ⟨i.val, h⟩ else σ₂ ⟨i.val - a, by omega⟩

/-- Three-way pattern concatenation `(σL, σM, σR)` matching `WrapTerm` splits `[0, p₁)`,
`[p₁, p₁ + q)`, `[p₁ + q, d)`. -/
def NCPattern.append3 {a b c : Nat} (σL : NCPattern a) (σM : NCPattern b) (σR : NCPattern c) :
    NCPattern (a + b + c) :=
  (σL.append σM).append σR

/-- Matching an `append3` pattern decomposes into matching the prefix, middle, and suffix slices. -/
theorem NCPattern.matches_append3 {a b c : Nat} (σL : NCPattern a) (σM : NCPattern b)
    (σR : NCPattern c) (w : Fin (a + b + c) → Fin 2) :
    (NCPattern.append3 σL σM σR).matches w = true ↔
      (σL.matches (fun i => w ⟨i.val, by omega⟩) = true ∧
       σM.matches (fun i => w ⟨a + i.val, by omega⟩) = true ∧
       σR.matches (fun i => w ⟨a + b + i.val, by omega⟩) = true) := by
  simp only [NCPattern.matches_eq_true]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i bi hi
      have ha := h ⟨i.val, by omega⟩ bi
      dsimp only [NCPattern.append3, NCPattern.append] at ha
      simp only [show i.val < a + b by omega, ↓reduceDIte] at ha
      simp only [i.isLt, ↓reduceDIte] at ha
      exact ha hi
    · intro i bi hi
      have ha := h ⟨a + i.val, by omega⟩ bi
      dsimp only [NCPattern.append3, NCPattern.append] at ha
      simp only [show a + i.val < a + b by omega, ↓reduceDIte] at ha
      simp only [show ¬ (a + i.val < a) by omega, ↓reduceDIte] at ha
      have heq : (⟨a + i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp; omega)
      rw [heq] at ha
      exact ha hi
    · intro i bi hi
      have ha := h ⟨a + b + i.val, by omega⟩ bi
      dsimp only [NCPattern.append3, NCPattern.append] at ha
      simp only [show ¬ (a + b + i.val < a + b) by omega, ↓reduceDIte] at ha
      have heq : (⟨a + b + i.val - (a + b), by omega⟩ : Fin c) = i :=
        Fin.ext (by dsimp; omega)
      rw [heq] at ha
      exact ha hi
  · rintro ⟨hL, hM, hR⟩ idx bit hb
    dsimp only [NCPattern.append3, NCPattern.append] at hb
    split_ifs at hb with h1 h2
    · exact hL ⟨idx.val, h2⟩ bit hb
    · have heq : (⟨a + (idx.val - a), by omega⟩ : Fin (a + b + c)) = idx :=
        Fin.ext (by dsimp; omega)
      rw [← heq]
      exact hM ⟨idx.val - a, by omega⟩ bit hb
    · have heq : (⟨a + b + (idx.val - (a + b)), by omega⟩ : Fin (a + b + c)) = idx :=
        Fin.ext (by dsimp; omega)
      rw [← heq]
      exact hR ⟨idx.val - (a + b), by omega⟩ bit hb

/-- **`[HY13-E4]` Asymmetric vs. Symmetric `WrapTerm` Factor Ordering under Pattern Restriction:**
For any `T : WrapTerm F 2 d` (`p₂ := d - (T.offset + T.midDeg)`) and any split pattern
`σ := NCPattern.append3 σL σM σR` reindexed onto `Fin d`,
- `(left order, e.g. p₂ ≤ p₁)`: `T.ctx` receives prefix `wL` (matching `σL`) and fixed suffix `wR`,
  then multiplies `ncCoeff wM T.inner` (matching `σM`);
- `(right order, p₂ > p₁, [HY13-E4])`: `ncCoeff wM T.inner` receives `wM` (matching `σM`) first,
  then `T.ctx` receives fixed prefix `wL` and variable suffix `wR` (matching `σR`), corresponding
  to the reversed factor product `σ_z(f) = σ_2(h) * (∑_i σ_1(g_i) σ_3(ḡ_i))`. -/
theorem hy13_e4_wrapTerm_pattern_factor_order {F : Type*} [CommSemiring F] {d : Nat}
    (T : WrapTerm F 2 d) (σL : NCPattern T.offset) (σM : NCPattern T.midDeg)
    (σR : NCPattern (d - (T.offset + T.midDeg))) (w : Fin d → Fin 2)
    (hcast : T.offset + T.midDeg + (d - (T.offset + T.midDeg)) = d) :
    let w' : Fin (T.offset + T.midDeg + (d - (T.offset + T.midDeg))) → Fin 2 :=
      fun i => w ⟨i.val, by omega⟩
    let wL := List.ofFn (fun i : Fin T.offset => w ⟨i.val, by omega⟩)
    let wM := List.ofFn (fun i : Fin T.midDeg => w ⟨T.offset + i.val, by omega⟩)
    let wR := List.ofFn (fun i : Fin (d - (T.offset + T.midDeg)) =>
      w ⟨T.offset + T.midDeg + i.val, by omega⟩)
    ncCoeff (List.ofFn w') (ncRestrict (T.offset + T.midDeg + (d - (T.offset + T.midDeg)))
        (NCPattern.append3 σL σM σR) (ncMonomial (List.ofFn w') (ncCoeff (List.ofFn w) T.eval))) =
      if (σL.matches (fun i => w ⟨i.val, by omega⟩) = true ∧
          σM.matches (fun i => w ⟨T.offset + i.val, by omega⟩) = true ∧
          σR.matches (fun i => w ⟨T.offset + T.midDeg + i.val, by omega⟩) = true) then
        ncCoeff wM T.inner * T.ctx wL wR
      else 0 := by
  intro w' wL wM wR
  rw [ncCoeff_ncRestrict_ofFn, ncCoeff_ncMonomial]
  simp only [↓reduceIte]
  rw [T.ncCoeff_eval (by simp)]
  have hwL : (List.ofFn w).take T.offset = wL := by
    apply List.ext_getElem
    · simp [wL]; have := T.hfit; omega
    · intro k hk1 _; simp [wL]
  have hwM : ((List.ofFn w).drop T.offset).take T.midDeg = wM := by
    apply List.ext_getElem
    · simp [wM]; have := T.hfit; omega
    · intro k hk1 _; simp only [List.length_take, List.length_drop, List.length_ofFn] at hk1
      simp [wM]
  have hwR : (List.ofFn w).drop (T.offset + T.midDeg) = wR := by
    apply List.ext_getElem
    · simp [wR]
    · intro k hk1 _
      simp only [List.length_drop, List.length_ofFn] at hk1
      simp [wR]
  rw [hwL, hwM, hwR, mul_comm]
  congr 1
  rw [propext (NCPattern.matches_append3 σL σM σR w')]

/-- Convert a Boolean `Assignment m` (`Fin m → Bool`) to a binary word `Fin m → Fin 2`. -/
def boolToWord {m : Nat} (x : Assignment m) : Fin m → Fin 2 :=
  fun j => if x j then 1 else 0

/-- Convert a finite subset `A : Finset (Fin m)` directly to a binary word `Fin m → Fin 2`. -/
def assignToWord {m : Nat} (A : Finset (Fin m)) : Fin m → Fin 2 :=
  boolToWord (setToAssign A)

/-- Coordinate characterization of `assignToWord`: entry `j` is `1` iff `j ∈ A`. -/
@[simp] theorem assignToWord_apply {m : Nat} (A : Finset (Fin m)) (j : Fin m) :
    assignToWord A j = if j ∈ A then 1 else 0 := by
  dsimp only [assignToWord, boolToWord, setToAssign]
  by_cases hj : j ∈ A <;> simp [hj]

/-- `assignToWord` equals `boolToWord (finsetToAssign A)`. -/
theorem assignToWord_eq_boolToWord_finsetToAssign {m : Nat} (A : Finset (Fin m)) :
    assignToWord A = boolToWord (finsetToAssign A) := by
  funext j
  dsimp only [assignToWord, boolToWord, setToAssign, finsetToAssign]
  by_cases hj : j ∈ A <;> simp [hj]

/-- `boolToWord` is injective. -/
theorem boolToWord_injective {m : Nat} : Function.Injective (boolToWord (m := m)) := by
  intro x y h
  funext j
  have hj := congrFun h j
  by_cases hx : x j = true <;> by_cases hy : y j = true <;> simp_all [boolToWord]

/-- `assignToWord` is injective. -/
theorem assignToWord_injective {m : Nat} : Function.Injective (assignToWord (m := m)) := by
  intro A B h
  apply assignToSet_setToAssign A |>.symm.trans
  rw [boolToWord_injective h, assignToSet_setToAssign B]

/-- Bitwise intersection count of `assignToWord A` and `assignToWord B` equals `(A ∩ B).card`. -/
theorem interCount_assignToWord {m : Nat} (A B : Finset (Fin m)) :
    interCount (assignToWord A) (assignToWord B) = (A ∩ B).card := by
  unfold interCount
  congr 1
  ext j
  simp [Finset.mem_inter]

/-- Pack three `m`-bit words (`Fin 3 → Fin m → Fin 2`) into contiguous blocks
`[b * (N / 3), b * (N / 3) + m)` inside `Fin N → Fin 2`, zero-padding all unused positions. -/
def packThreeBlocks (N m : Nat) (xs : Fin 3 → Fin m → Fin 2) : Fin N → Fin 2 :=
  fun i =>
    let M := N / 3
    if M = 0 then 0
    else if i.val < M then
      if h : i.val < m then xs 0 ⟨i.val, h⟩ else 0
    else if i.val < 2 * M then
      if h : i.val - M < m then xs 1 ⟨i.val - M, h⟩ else 0
    else if i.val < 3 * M then
      if h : i.val - 2 * M < m then xs 2 ⟨i.val - 2 * M, h⟩ else 0
    else 0

/-- Indexing into block `b : Fin 3` at offset `j : Fin m` inside `packThreeBlocks N m xs` recovers
`xs b j` whenever `m ≤ N / 3` and `3 ≤ N`. -/
theorem packThreeBlocks_block {N m : Nat} (hN : 3 ≤ N) (hm : m ≤ N / 3)
    (xs : Fin 3 → Fin m → Fin 2) (b : Fin 3) (j : Fin m) :
    packThreeBlocks N m xs ⟨b.val * (N / 3) + j.val, by
      have hb := b.isLt; have hj := j.isLt
      have : b.val * (N / 3) + m ≤ 3 * (N / 3) := by nlinarith
      omega⟩ = xs b j := by
  have hM : 0 < N / 3 := by omega
  have hM0 : N / 3 ≠ 0 := by omega
  fin_cases b
  · have hj : j.val < N / 3 := lt_of_lt_of_le j.isLt hm
    simp [packThreeBlocks, hM0, hj, j.isLt]
  · have hj1 : ¬ (N / 3 + j.val < N / 3) := by omega
    have hj2 : N / 3 + j.val < 2 * (N / 3) := by have := j.isLt; omega
    simp [packThreeBlocks, hM0, hj1, hj2, j.isLt]
  · have hj1 : ¬ (2 * (N / 3) + j.val < N / 3) := by omega
    have hj2 : ¬ (2 * (N / 3) + j.val < 2 * (N / 3)) := by omega
    have hj3 : 2 * (N / 3) + j.val < 3 * (N / 3) := by have := j.isLt; omega
    have hsub : 2 * (N / 3) + j.val - 2 * (N / 3) = j.val := by omega
    simp [packThreeBlocks, hM0, hj1, hj2, hj3, hsub, j.isLt]

/-- `packThreeBlocks N m` is injective on `Fin 3 → Fin m → Fin 2` whenever `3 ≤ N` and `m ≤ N / 3`. -/
theorem packThreeBlocks_injective {N m : Nat} (hN : 3 ≤ N) (hm : m ≤ N / 3) :
    Function.Injective (packThreeBlocks N m) := by
  intro xs ys h
  funext b j
  have h1 := congrFun h ⟨b.val * (N / 3) + j.val, by
    have hb := b.isLt; have hj := j.isLt
    have : b.val * (N / 3) + m ≤ 3 * (N / 3) := by nlinarith
    omega⟩
  simpa [packThreeBlocks_block hN hm] using h1

/-- Coordinates outside the three packed blocks are `0` in `packThreeBlocks N m xs`. -/
theorem packThreeBlocks_outside_eq_zero {N m : Nat} (hN : 3 ≤ N) (_hm : m ≤ N / 3)
    (xs : Fin 3 → Fin m → Fin 2) (i : Fin N)
    (hout : ∀ b : Fin 3, ¬ (b.val * (N / 3) ≤ i.val ∧ i.val < b.val * (N / 3) + m)) :
    packThreeBlocks N m xs i = 0 := by
  have hM0 : N / 3 ≠ 0 := by omega
  have h0 := hout 0; have h1 := hout 1; have h2 := hout 2
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_mul, Nat.one_mul,
    Nat.zero_add] at h0 h1 h2
  unfold packThreeBlocks
  dsimp only
  simp only [hM0, ↓reduceIte]
  split_ifs with c1 c2 c3 c4 c5 c6
  · exact absurd (by omega) h0
  · rfl
  · exact absurd (by omega) h1
  · rfl
  · exact absurd (by omega) h2
  · rfl
  · rfl

/-- Helper: if `packThreeBlocks N m zs i = 1`, `i` falls in a unique block `b` with `zs b _ = 1`. -/
private theorem packThreeBlocks_eq_one_spec {N m : Nat} (hN : 3 ≤ N) (_hm : m ≤ N / 3)
    (zs : Fin 3 → Fin m → Fin 2) (i : Fin N) (hz : packThreeBlocks N m zs i = 1) :
    let M := N / 3
    let b : Fin 3 := if i.val < M then 0 else if i.val < 2 * M then 1 else 2
    ∃ hmem : i.val - b.val * M < m,
      b.val * M ≤ i.val ∧ i.val < b.val * M + m ∧ zs b ⟨i.val - b.val * M, hmem⟩ = 1 := by
  have hM0 : N / 3 ≠ 0 := by omega
  unfold packThreeBlocks at hz
  dsimp only at hz
  simp only [hM0, ↓reduceIte] at hz
  split_ifs at hz with c1 c2 c3 c4 c5 c6
  · have hlt : i.val < N / 3 := c1
    have hb : (if i.val < N / 3 then (0 : Fin 3) else if i.val < 2 * (N / 3) then 1 else 2) = 0 := by
      simp [hlt]
    dsimp only; rw [hb]
    refine ⟨by omega, by simp, by simp [c2], ?_⟩
    simpa [hlt] using hz
  · cases hz
  · have hge : N / 3 ≤ i.val := not_lt.mp c1
    have hlt : i.val < 2 * (N / 3) := c3
    have hb : (if i.val < N / 3 then (0 : Fin 3) else if i.val < 2 * (N / 3) then 1 else 2) = 1 := by
      simp [c1, c3]
    dsimp only; rw [hb]
    refine ⟨by omega, by simp [hge], by simp; omega, ?_⟩
    simpa [hb] using hz
  · cases hz
  · have hge : 2 * (N / 3) ≤ i.val := not_lt.mp c3
    have hlt : i.val < 3 * (N / 3) := c5
    have hb : (if i.val < N / 3 then (0 : Fin 3) else if i.val < 2 * (N / 3) then 1 else 2) = 2 := by
      simp [c1, c3]
    dsimp only; rw [hb]
    refine ⟨by omega, by simp; exact hge, by simp; omega, ?_⟩
    simpa [hb] using hz
  · cases hz
  · cases hz

/-- Total intersection count of two 3-block packed words decomposes additively across blocks `0, 1, 2`. -/
theorem interCount_packThreeBlocks {N m : Nat} (hN : 3 ≤ N) (hm : m ≤ N / 3)
    (xs ys : Fin 3 → Fin m → Fin 2) :
    interCount (packThreeBlocks N m xs) (packThreeBlocks N m ys) =
      ∑ b : Fin 3, interCount (xs b) (ys b) := by
  let S := Finset.univ.filter fun i : Fin N =>
    packThreeBlocks N m xs i = 1 ∧ packThreeBlocks N m ys i = 1
  have hS : S.card = ((Finset.univ : Finset (Fin 3)).sigma fun b =>
      Finset.univ.filter fun j : Fin m => xs b j = 1 ∧ ys b j = 1).card := by
    refine Finset.card_bij (fun i hi =>
      let M := N / 3
      let b : Fin 3 := if i.val < M then 0 else if i.val < 2 * M then 1 else 2
      ⟨b, ⟨i.val - b.val * M, (packThreeBlocks_eq_one_spec hN hm xs i
        (Finset.mem_filter.mp hi).2.1).1⟩⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hx1, hy1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨_, _, _, hxs⟩ := packThreeBlocks_eq_one_spec hN hm xs i hx1
      obtain ⟨_, _, _, hys⟩ := packThreeBlocks_eq_one_spec hN hm ys i hy1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs, hys⟩⟩
    · intro i₁ _ i₂ _ heq
      have hf := congrArg Sigma.fst heq
      have hs := eq_of_heq (Sigma.mk.inj heq).2
      dsimp only at hf hs
      have hsub : i₁.val - (if i₁.val < N / 3 then (0 : Fin 3) else
          if i₁.val < 2 * (N / 3) then 1 else 2).val * (N / 3) =
          i₂.val - (if i₂.val < N / 3 then (0 : Fin 3) else
            if i₂.val < 2 * (N / 3) then 1 else 2).val * (N / 3) :=
        congrArg Fin.val hs
      have h1 : (if i₁.val < N / 3 then (0 : Fin 3) else if i₁.val < 2 * (N / 3) then 1 else 2).val *
          (N / 3) ≤ i₁.val := by
        split_ifs <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
      have h2 : (if i₂.val < N / 3 then (0 : Fin 3) else if i₂.val < 2 * (N / 3) then 1 else 2).val *
          (N / 3) ≤ i₂.val := by
        split_ifs <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
      rw [hf] at h1 hsub
      exact Fin.ext (by omega)
    · rintro ⟨b, j⟩ hbj
      obtain ⟨hxs, hys⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hbj).2).2
      let idx : Fin N := ⟨b.val * (N / 3) + j.val, by
        have hb := b.isLt; have hj := j.isLt
        have : b.val * (N / 3) + m ≤ 3 * (N / 3) := by nlinarith
        omega⟩
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simpa [idx, packThreeBlocks_block hN hm] using hxs
      · simpa [idx, packThreeBlocks_block hN hm] using hys
      · have hb : (if idx.val < N / 3 then (0 : Fin 3) else
            if idx.val < 2 * (N / 3) then 1 else 2) = b := by
          fin_cases b
          · simp [idx, lt_of_lt_of_le j.isLt hm]
          · have hn : ¬ N / 3 + j.val < N / 3 := by omega
            have hl : N / 3 + j.val < 2 * (N / 3) := by have := j.isLt; omega
            simp [idx, hn, hl]
          · have hn1 : ¬ 2 * (N / 3) + j.val < N / 3 := by omega
            have hn2 : ¬ 2 * (N / 3) + j.val < 2 * (N / 3) := by omega
            simp [idx, hn1, hn2]
        apply Sigma.ext hb
        apply heq_of_eq
        dsimp only
        apply Fin.ext
        dsimp only [idx]
        rw [hb]
        omega
  rw [show interCount (packThreeBlocks N m xs) (packThreeBlocks N m ys) = S.card from rfl, hS,
    Finset.card_sigma]
  rfl

/-- Concrete rank-1 factorization of any balanced `WrapTerm` over block `e` (`[HY13-E2, E4]`):
fixing the other two blocks (`uBase`, `vBase`) and varying `(x, y)` inside block `e` splits
`ncCoeff (List.ofFn u ++ List.ofFn v) T.eval` as `fA x * fB y`, preserving nonnegativity when
`IsNonnegWrapTerm T`. -/
theorem wrapTerm_fiber_rect {F : Type*} [CommSemiring F] [LE F] {N m : Nat}
    (hN : 3 ≤ N) (_hm : m ≤ N / 3) (T : WrapTerm F 2 (2 * N)) (hbal : IsBalancedWrapTerm T)
    (e : Fin 3) (he : e = (blockChoice N T.offset T.midDeg (2 * N - (T.offset + T.midDeg))).1)
    (uBase vBase : Fin 3 → Fin m → Fin 2) :
    ∃ fA fB : Assignment m → F,
      (IsNonnegWrapTerm T → (∀ x, 0 ≤ fA x) ∧ (∀ y, 0 ≤ fB y)) ∧
      ∀ x y : Assignment m,
        let u := packThreeBlocks N m (Function.update uBase e (boolToWord x))
        let v := packThreeBlocks N m (Function.update vBase e (boolToWord y))
        ncCoeff (List.ofFn u ++ List.ofFn v) T.eval = fA x * fB y := by
  let p₂ := 2 * N - (T.offset + T.midDeg)
  let bc := blockChoice N T.offset T.midDeg p₂
  have hspec := balancedWrapTerm_blockChoice_spec hN T hbal
  dsimp only at hspec
  have he_val : e.val = bc.1.val := congrArg Fin.val he
  -- Helper showing how `packThreeBlocks` evaluates on positions outside block `e`.
  have houtside : ∀ (base : Fin 3 → Fin m → Fin 2) (x y : Assignment m) (idx : Fin N),
      ¬ (e.val * (N / 3) ≤ idx.val ∧ idx.val < e.val * (N / 3) + N / 3) →
      packThreeBlocks N m (Function.update base e (boolToWord x)) idx =
        packThreeBlocks N m (Function.update base e (boolToWord y)) idx := by
    intro base x y idx hnot
    unfold packThreeBlocks
    dsimp only
    have hM0 : N / 3 ≠ 0 := by omega
    simp only [hM0, ↓reduceIte]
    fin_cases e
    · simp only [Nat.zero_mul, Nat.zero_add] at hnot
      have hge : ¬ idx.val < N / 3 := fun hc => hnot ⟨Nat.zero_le _, hc⟩
      simp [hge]
    · simp only [Nat.one_mul] at hnot
      by_cases c1 : idx.val < N / 3
      · simp [c1]
      · by_cases c3 : idx.val < 2 * (N / 3)
        · exfalso; apply hnot; omega
        · simp [c1, c3]
    · by_cases c1 : idx.val < N / 3
      · simp [c1]
      · by_cases c3 : idx.val < 2 * (N / 3)
        · simp [c1, c3]
        · by_cases c5 : idx.val < 3 * (N / 3)
          · exfalso; apply hnot
            change 2 * (N / 3) ≤ idx.val ∧ idx.val < 2 * (N / 3) + N / 3
            omega
          · simp [c1, c3, c5]
  let x₀ : Assignment m := fun _ => false
  let y₀ : Assignment m := fun _ => false
  let uFull (x : Assignment m) : Fin N → Fin 2 :=
    packThreeBlocks N m (Function.update uBase e (boolToWord x))
  let vFull (y : Assignment m) : Fin N → Fin 2 :=
    packThreeBlocks N m (Function.update vBase e (boolToWord y))
  have hlen : ∀ x y, (List.ofFn (uFull x) ++ List.ofFn (vFull y)).length = 2 * N := by
    intro x y; simp; omega
  by_cases hdir : bc.2 = true
  · have hdir' : (blockChoice N T.offset T.midDeg (2 * N - (T.offset + T.midDeg))).2 = true := hdir
    simp only [hdir', ↓reduceIte] at hspec
    rw [← he_val] at hspec
    obtain ⟨hL_end, hM_start, hM_end⟩ := hspec
    let wL_of (x : Assignment m) : List (Fin 2) :=
      (List.ofFn (uFull x) ++ List.ofFn (vFull y₀)).take T.offset
    let wR_const : List (Fin 2) :=
      (List.ofFn (uFull x₀) ++ List.ofFn (vFull y₀)).drop (T.offset + T.midDeg)
    let wM_of (y : Assignment m) : List (Fin 2) :=
      ((List.ofFn (uFull x₀) ++ List.ofFn (vFull y)).drop T.offset).take T.midDeg
    refine ⟨fun x => T.ctx (wL_of x) wR_const, fun y => ncCoeff (wM_of y) T.inner,
      fun hnn => ⟨fun x => hnn.1 _ _, fun y => hnn.2 _⟩, fun x y => ?_⟩
    dsimp only
    rw [T.ncCoeff_eval (hlen x y)]
    have hwL_eq : (List.ofFn (uFull x) ++ List.ofFn (vFull y)).take T.offset = wL_of x := by
      apply List.ext_getElem
      · simp [wL_of]
      · intro k hk1 hk2
        simp only [List.length_take, List.length_append, List.length_ofFn] at hk1
        simp only [List.getElem_take, wL_of]
        by_cases hkn : k < N
        · rw [List.getElem_append_left (by simp; exact hkn),
              List.getElem_append_left (by simp; exact hkn)]
        · rw [List.getElem_append_right (by simp; exact not_lt.mp hkn),
              List.getElem_append_right (by simp; exact not_lt.mp hkn)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          apply houtside vBase y y₀ ⟨k - N, by omega⟩
          intro ⟨hle, _⟩
          have hle' : e.val * (N / 3) ≤ k - N := hle
          have hk_lt : k < T.offset := (lt_min_iff.mp hk1).1
          omega
    have hwR_eq : (List.ofFn (uFull x) ++ List.ofFn (vFull y)).drop (T.offset + T.midDeg) =
        wR_const := by
      apply List.ext_getElem
      · simp [wR_const]
      · intro k hk1 hk2
        simp only [List.length_drop, List.length_append, List.length_ofFn] at hk1
        simp only [List.getElem_drop, wR_const]
        have hposN : N ≤ T.offset + T.midDeg + k := by omega
        rw [List.getElem_append_right (by simp; exact hposN),
            List.getElem_append_right (by simp; exact hposN)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        apply houtside vBase y y₀ ⟨T.offset + T.midDeg + k - N, by omega⟩
        intro ⟨_, hlt⟩
        have hlt' : T.offset + T.midDeg + k - N < e.val * (N / 3) + N / 3 := hlt
        omega
    have hwM_eq : ((List.ofFn (uFull x) ++ List.ofFn (vFull y)).drop T.offset).take T.midDeg =
        wM_of y := by
      apply List.ext_getElem
      · simp [wM_of]
      · intro k hk1 hk2
        simp only [List.length_take, List.length_drop, List.length_append, List.length_ofFn] at hk1
        simp only [List.getElem_take, List.getElem_drop, wM_of]
        by_cases hkn : T.offset + k < N
        · rw [List.getElem_append_left (by simp; exact hkn),
              List.getElem_append_left (by simp; exact hkn)]
          simp only [List.getElem_ofFn]
          apply houtside uBase x x₀ ⟨T.offset + k, hkn⟩
          intro ⟨_, hlt⟩
          have hlt' : T.offset + k < e.val * (N / 3) + N / 3 := hlt
          omega
        · rw [List.getElem_append_right (by simp; exact not_lt.mp hkn),
              List.getElem_append_right (by simp; exact not_lt.mp hkn)]
          simp only [List.length_ofFn]
    rw [hwL_eq, hwR_eq, hwM_eq]
  · have hdirF : (blockChoice N T.offset T.midDeg (2 * N - (T.offset + T.midDeg))).2 = false :=
      Bool.eq_false_iff.mpr hdir
    simp only [hdirF, Bool.false_eq_true, ↓reduceIte] at hspec
    rw [← he_val] at hspec
    obtain ⟨hL_end, hM_start, hM_end, hR_end⟩ := hspec
    let wL_const : List (Fin 2) :=
      (List.ofFn (uFull x₀) ++ List.ofFn (vFull y₀)).take T.offset
    let wM_of (x : Assignment m) : List (Fin 2) :=
      ((List.ofFn (uFull x) ++ List.ofFn (vFull y₀)).drop T.offset).take T.midDeg
    let wR_of (y : Assignment m) : List (Fin 2) :=
      (List.ofFn (uFull x₀) ++ List.ofFn (vFull y)).drop (T.offset + T.midDeg)
    refine ⟨fun x => ncCoeff (wM_of x) T.inner, fun y => T.ctx wL_const (wR_of y),
      fun hnn => ⟨fun x => hnn.2 _, fun y => hnn.1 _ _⟩, fun x y => ?_⟩
    dsimp only
    rw [T.ncCoeff_eval (hlen x y), mul_comm]
    have hwL_eq : (List.ofFn (uFull x) ++ List.ofFn (vFull y)).take T.offset = wL_const := by
      apply List.ext_getElem
      · simp [wL_const]
      · intro k hk1 hk2
        simp only [List.length_take, List.length_append, List.length_ofFn] at hk1
        simp only [List.getElem_take, wL_const]
        have hkN : k < N := by omega
        rw [List.getElem_append_left (by simp; exact hkN),
            List.getElem_append_left (by simp; exact hkN)]
        simp only [List.getElem_ofFn]
        apply houtside uBase x x₀ ⟨k, hkN⟩
        intro ⟨hle, _⟩
        have hle' : e.val * (N / 3) ≤ k := hle
        have hk_lt : k < T.offset := (lt_min_iff.mp hk1).1
        omega
    have hwM_eq : ((List.ofFn (uFull x) ++ List.ofFn (vFull y)).drop T.offset).take T.midDeg =
        wM_of x := by
      apply List.ext_getElem
      · simp [wM_of]
      · intro k hk1 hk2
        simp only [List.length_take, List.length_drop, List.length_append, List.length_ofFn] at hk1
        simp only [List.getElem_take, List.getElem_drop, wM_of]
        by_cases hkn : T.offset + k < N
        · rw [List.getElem_append_left (by simp; exact hkn),
              List.getElem_append_left (by simp; exact hkn)]
        · rw [List.getElem_append_right (by simp; exact not_lt.mp hkn),
              List.getElem_append_right (by simp; exact not_lt.mp hkn)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          apply houtside vBase y y₀ ⟨T.offset + k - N, by omega⟩
          intro ⟨hle, _⟩
          have hle' : e.val * (N / 3) ≤ T.offset + k - N := hle
          have hk_lt : k < T.midDeg := (lt_min_iff.mp hk1).1
          omega
    have hwR_eq : (List.ofFn (uFull x) ++ List.ofFn (vFull y)).drop (T.offset + T.midDeg) =
        wR_of y := by
      apply List.ext_getElem
      · simp [wR_of]
      · intro k hk1 hk2
        simp only [List.length_drop, List.length_append, List.length_ofFn] at hk1
        simp only [List.getElem_drop, wR_of]
        by_cases hkn : T.offset + T.midDeg + k < N
        · rw [List.getElem_append_left (by simp; exact hkn),
              List.getElem_append_left (by simp; exact hkn)]
          simp only [List.getElem_ofFn]
          apply houtside uBase x x₀ ⟨T.offset + T.midDeg + k, hkn⟩
          intro ⟨_, hlt⟩
          have hlt' : T.offset + T.midDeg + k < e.val * (N / 3) + N / 3 := hlt
          omega
        · rw [List.getElem_append_right (by simp; exact not_lt.mp hkn),
              List.getElem_append_right (by simp; exact not_lt.mp hkn)]
          simp only [List.length_ofFn]
    rw [hwL_eq, hwM_eq, hwR_eq]

/-! ## Section 3: Zero-Black-Box Bridges to `KLMY21` and `Klauck10` (`[HY13-0BB]`) -/

/-- `KLMY21.udisjD0 r` is identical to `Klauck10.interSupportOn Finset.univ 0 (udisjK r)`. -/
theorem udisjD0_eq_interSupportOn (r : Nat) :
    udisjD0 r = interSupportOn (Finset.univ : Finset (Fin (udisjU r))) 0 (udisjK r) := by
  ext ⟨A, B⟩
  simp [udisjD0, interSupportOn, Finset.disjoint_iff_inter_eq_empty]

/-- Exact cardinality of `udisjD0 r` for `1 ≤ r`. -/
theorem udisjD0_card {r : Nat} (hr : 1 ≤ r) :
    (udisjD0 r).card =
      Nat.choose (udisjU r) (udisjK r) * Nat.choose (udisjU r - udisjK r) (udisjK r) := by
  rw [udisjD0_eq_interSupportOn]
  have hkm : 0 ≤ udisjK r := Nat.zero_le _
  have hmn : udisjK r ≤ (Finset.univ : Finset (Fin (udisjU r))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp [udisjU, udisjK]; omega
  have hc := (card_interSupportOn (Finset.univ : Finset (Fin (udisjU r))) hkm hmn).1
  rw [Finset.card_univ, Fintype.card_fin, Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero] at hc
  exact hc

/-- Positivity of `(udisjD0 r).card` for `1 ≤ r`. -/
theorem udisjD0_card_pos {r : Nat} (hr : 1 ≤ r) : 0 < (udisjD0 r).card := by
  rw [udisjD0_card hr]
  apply Nat.mul_pos
  · exact Nat.choose_pos (by dsimp [udisjU, udisjK]; omega)
  · exact Nat.choose_pos (by dsimp [udisjU, udisjK]; omega)

/-- Exact cardinality of `udisjTSet r` for `1 ≤ r`. -/
theorem udisjTSet_card {r : Nat} (_hr : 1 ≤ r) :
    (udisjTSet r).card = (2 * udisjK r) * Nat.choose (udisjU r) (2 * udisjK r) := by
  have hbij : (udisjTSet r).card =
      ((Finset.univ.powersetCard (2 * udisjK r) : Finset (Finset (Fin (udisjU r)))).sigma
        fun W => W).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hWc, hiW⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWc⟩, hiW⟩
    · rintro ⟨W₁, i₁⟩ _ ⟨W₂, i₂⟩ _ heq
      cases heq; rfl
    · rintro ⟨W, i⟩ hWi
      obtain ⟨hWp, hiW⟩ := Finset.mem_sigma.mp hWi
      have hWc := (Finset.mem_powersetCard.mp hWp).2
      exact ⟨(W, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWc, hiW⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ W ∈ (Finset.univ.powersetCard (2 * udisjK r) : Finset (Finset (Fin (udisjU r)))),
      W.card = 2 * udisjK r := fun W hW => (Finset.mem_powersetCard.mp hW).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

/-- Reproved double-counting identity (`KLMY21.udisj_totals`):
`(udisjK r * C) * (udisjD0 r).card = (udisjTSet r).card * C ^ 2` for `C = choose (2k - 1) k` (`1 ≤ r`). -/
theorem udisjD0_card_mul_eq_tset {r : Nat} (hr : 1 ≤ r) :
    let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
    (udisjK r * C) * (udisjD0 r).card = (udisjTSet r).card * C ^ 2 := by
  intro C
  rw [udisjD0_card hr, udisjTSet_card hr]
  have hk_pos : 1 ≤ udisjK r := by dsimp [udisjK]; omega
  have hcm := @Nat.choose_mul (udisjU r) (2 * udisjK r) (udisjK r) (by dsimp [udisjK]; omega)
  rw [show 2 * udisjK r - udisjK r = udisjK r by omega] at hcm
  have hpas : Nat.choose (2 * udisjK r) (udisjK r) = 2 * C := by
    have hcs := Nat.choose_succ_succ (2 * udisjK r - 1) (udisjK r - 1)
    simp only [Nat.succ_eq_add_one] at hcs
    rw [show (2 * udisjK r - 1) + 1 = 2 * udisjK r by omega,
        show (udisjK r - 1) + 1 = udisjK r by omega] at hcs
    have hsym : Nat.choose (2 * udisjK r - 1) (udisjK r - 1) =
        Nat.choose (2 * udisjK r - 1) (udisjK r) := by
      have hle : udisjK r ≤ 2 * udisjK r - 1 := by omega
      rw [← Nat.choose_symm hle]
      congr 1; omega
    rw [hcs, hsym]
    dsimp only [C]; omega
  rw [← hcm, hpas]
  ring

/-- Direct zero-black-box specialization of `KLMY21.udisj_rect_corruption`: any rectangle `R`
avoiding `udisjD1 r` satisfies `2 ^ r * |(R ∩ udisjD0 r)| ≤ 16 * |udisjD0 r|`. -/
theorem udisj_rect_corruption_disjoint {r : Nat} (hr : 1 ≤ r)
    (R : BoolRect (Assignment (udisjU r)) (Assignment (udisjU r)))
    (hdisj1 : ∀ ab ∈ udisjD1 r, R.mem (setToAssign ab.1) (setToAssign ab.2) = false) :
    2 ^ r * ((udisjD0 r).filter fun ab => R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card ≤
      16 * (udisjD0 r).card := by
  have hcor := udisj_rect_corruption hr R
  dsimp only at hcor
  let C := Nat.choose (2 * udisjK r - 1) (udisjK r)
  have hzero : ((udisjD1 r).filter fun ab =>
      R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ab hab htrue
    have hf := hdisj1 ab hab
    rw [htrue] at hf
    cases hf
  rw [hzero, Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hcor
  have htot := udisjD0_card_mul_eq_tset hr
  dsimp only at htot
  have hC_pos : 0 < C := Nat.choose_pos (by dsimp [udisjK]; omega)
  have hk_pos : 0 < udisjK r := by dsimp [udisjK]; omega
  have hfac_pos : 0 < udisjK r * C := Nat.mul_pos hk_pos hC_pos
  have hmul : (udisjK r * C) *
      (2 ^ r * ((udisjD0 r).filter fun ab => R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card) ≤
      (udisjK r * C) * (16 * (udisjD0 r).card) := by
    calc
      (udisjK r * C) *
          (2 ^ r * ((udisjD0 r).filter fun ab =>
            R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card)
        = 2 ^ r * ((udisjK r * C) *
            ((udisjD0 r).filter fun ab =>
              R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card) := by ring
      _ ≤ 16 * ((udisjTSet r).card * C ^ 2) := hcor
      _ = 16 * ((udisjK r * C) * (udisjD0 r).card) := by rw [htot]
      _ = (udisjK r * C) * (16 * (udisjD0 r).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hfac_pos

/-- Direct zero-black-box specialization of `Klauck10.razborov_lifted_all_universes`: any
`SetRect α` avoiding `interSupportOn V 1 m'` (`1 ≤ m'`, `4 * m' - 1 ≤ V.card`) has `μ₀`-measure
at most `48 * (50 / 51 : ℝ) ^ (m' / 5000)`. -/
theorem klauck10_rect_corruption_disjoint {α : Type} [DecidableEq α]
    {V : Finset α} {m' : Nat} (hm' : 1 ≤ m') (hV : 4 * m' - 1 ≤ V.card) (R : SetRect α)
    (hdisj1 : ∀ p ∈ interSupportOn V 1 m', R.mem p.1 p.2 = false) :
    muRectOn V 0 m' R ≤ 48 * (50 / 51 : ℝ) ^ (m' / 5000) := by
  have hkl := (razborov_lifted_all_universes hm' hV R).2
  have hmu1 : muRectOn V 1 m' R = 0 := by
    unfold muRectOn
    have hzero : ((interSupportOn V 1 m').filter fun p => R.mem p.1 p.2 = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp htrue
      have hf := hdisj1 p hp
      rw [htrue] at hf
      cases hf
    rw [hzero, Nat.cast_zero, zero_div]
  rw [hmu1] at hkl
  linarith

/-! ## Section 4: Three-Block Distributions `λ_3` & `HY13 Lemma 5` -/

/-- The 3-fold product of `udisjD0 r` indexed by `Fin 3`. -/
def disjPairs (r : Nat) :
    Finset (Fin 3 → Finset (Fin (udisjU r)) × Finset (Fin (udisjU r))) :=
  Fintype.piFinset fun _ => udisjD0 r

/-- Pack a 3-block tuple `p` of `k`-subset pairs into a pair `(u, v) ∈ {0, 1}^N × {0, 1}^N`. -/
def packThreePair (N r : Nat)
    (p : Fin 3 → Finset (Fin (udisjU r)) × Finset (Fin (udisjU r))) :
    (Fin N → Fin 2) × (Fin N → Fin 2) :=
  (packThreeBlocks N (udisjU r) fun b => assignToWord (p b).1,
   packThreeBlocks N (udisjU r) fun b => assignToWord (p b).2)

/-- `packThreePair N r` is injective whenever `3 ≤ N` and `udisjU r ≤ N / 3`. -/
theorem packThreePair_injective {N r : Nat} (hN : 3 ≤ N) (hfit : udisjU r ≤ N / 3) :
    Function.Injective (packThreePair N r) := by
  intro p₁ p₂ h
  have h1 : packThreeBlocks N (udisjU r) (fun b => assignToWord (p₁ b).1) =
      packThreeBlocks N (udisjU r) (fun b => assignToWord (p₂ b).1) := congrArg Prod.fst h
  have h2 : packThreeBlocks N (udisjU r) (fun b => assignToWord (p₁ b).2) =
      packThreeBlocks N (udisjU r) (fun b => assignToWord (p₂ b).2) := congrArg Prod.snd h
  have h1' := packThreeBlocks_injective hN hfit h1
  have h2' := packThreeBlocks_injective hN hfit h2
  funext b
  ext1
  · exact assignToWord_injective (congrFun h1' b)
  · exact assignToWord_injective (congrFun h2' b)

/-- The three-block disjoint distribution support `lambda3Set N r ⊆ {0, 1}^N × {0, 1}^N`. -/
def lambda3Set (N r : Nat) : Finset ((Fin N → Fin 2) × (Fin N → Fin 2)) :=
  (disjPairs r).image (packThreePair N r)

/-- Exact cardinality `|(lambda3Set N r)| = |udisjD0 r| ^ 3` and positivity when `1 ≤ r` and
`udisjU r ≤ N / 3`. -/
theorem lambda3Set_card {N r : Nat} (hN : 3 ≤ N) (hfit : udisjU r ≤ N / 3) :
    (lambda3Set N r).card = (udisjD0 r).card ^ 3 := by
  rw [lambda3Set, Finset.card_image_of_injective _ (packThreePair_injective hN hfit)]
  simp [disjPairs, Fintype.card_piFinset]

/-- Positivity of `(lambda3Set N r).card` when `3 ≤ N`, `1 ≤ r`, and `udisjU r ≤ N / 3`. -/
theorem lambda3Set_card_pos {N r : Nat} (hN : 3 ≤ N) (hr : 1 ≤ r) (hfit : udisjU r ≤ N / 3) :
    0 < (lambda3Set N r).card := by
  rw [lambda3Set_card hN hfit]
  exact pow_pos (udisjD0_card_pos hr) 3

/-- Every `(u, v) ∈ lambda3Set N r` satisfies `interCount u v = 0`, so `D_N` evaluates to `1` there. -/
theorem lambda3Set_interCount_eq_zero {N r : Nat} (hN : 3 ≤ N) (hfit : udisjU r ≤ N / 3)
    {uv : (Fin N → Fin 2) × (Fin N → Fin 2)} (huv : uv ∈ lambda3Set N r) :
    interCount uv.1 uv.2 = 0 := by
  rcases Finset.mem_image.mp huv with ⟨p, hp, rfl⟩
  dsimp only [packThreePair]
  rw [interCount_packThreeBlocks hN hfit]
  apply Finset.sum_eq_zero
  intro b _
  have hpb : p b ∈ udisjD0 r := (Fintype.mem_piFinset.mp hp) b
  have hdisj : Disjoint (p b).1 (p b).2 := (Finset.mem_filter.mp hpb).2
  rw [interCount_assignToWord, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]

/-- Support of a polynomial `f` restricted to `lambda3Set N r`. -/
noncomputable def lambda3Supp {F : Type*} [Semiring F] (N r : Nat) (f : NCPoly F 2) :
    Finset ((Fin N → Fin 2) × (Fin N → Fin 2)) :=
  open Classical in
  (lambda3Set N r).filter fun uv => ncCoeff (List.ofFn uv.1 ++ List.ofFn uv.2) f ≠ 0

/-- Membership characterization for `lambda3Supp N r f`. -/
@[simp] theorem mem_lambda3Supp {F : Type*} [Semiring F] {N r : Nat} {f : NCPoly F 2}
    {uv : (Fin N → Fin 2) × (Fin N → Fin 2)} :
    uv ∈ lambda3Supp N r f ↔
      uv ∈ lambda3Set N r ∧ ncCoeff (List.ofFn uv.1 ++ List.ofFn uv.2) f ≠ 0 := by
  classical
  simp [lambda3Supp]

/-- Partition `disjPairs r` by fixing the two non-`e` blocks via `FixedBase` and varying block `e`. -/
private def fixedBaseSet (r : Nat) (e : Fin 3) :
    Finset (Fin 3 → Finset (Fin (udisjU r)) × Finset (Fin (udisjU r))) :=
  Fintype.piFinset fun b => if b = e then {(∅, ∅)} else udisjD0 r

private theorem fixedBaseSet_card (r : Nat) (e : Fin 3) :
    (fixedBaseSet r e).card = (udisjD0 r).card ^ 2 := by
  unfold fixedBaseSet
  rw [Fintype.card_piFinset]
  fin_cases e <;> simp [Fin.prod_univ_three, sq]

private theorem disjPairs_eq_biUnion_fixedBase (r : Nat) (e : Fin 3) :
    (disjPairs r).card = ((fixedBaseSet r e) ×ˢ (udisjD0 r)).card := by
  refine Finset.card_bij (fun p _ => (Function.update p e (∅, ∅), p e)) ?_ ?_ ?_
  · intro p hp
    have hp_mem : ∀ b, p b ∈ udisjD0 r := Fintype.mem_piFinset.mp hp
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_, hp_mem e⟩
    by_cases hbe : b = e
    · subst hbe; simp
    · simp [hbe, hp_mem b]
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext b
    by_cases hbe : b = e
    · subst hbe; exact h2
    · have := congrFun h1 b
      simpa [Function.update_of_ne hbe] using this
  · rintro ⟨z, ab⟩ hzab
    obtain ⟨hz, hab⟩ := Finset.mem_product.mp hzab
    have hz_mem := Fintype.mem_piFinset.mp hz
    refine ⟨Function.update z e ab, Fintype.mem_piFinset.mpr fun b => ?_, ?_⟩
    · by_cases hbe : b = e
      · subst hbe; simpa using hab
      · have := hz_mem b; simp [hbe] at this; rw [Function.update_of_ne hbe]; exact this
    · ext1
      · funext b
        by_cases hbe : b = e
        · rw [hbe]
          have hze := hz_mem e; simp only [↓reduceIte, Finset.mem_singleton] at hze
          simp [hze]
        · simp [Function.update_of_ne hbe]
      · simp

/-- **`HY13 Lemma 5` (Central Balanced Term Corruption on `λ_3`, `[HY13-0BB, E2, E4]`):**
For any `[CommSemiring F] [Preorder F] [IsPosZeroCancel F]`, `3 ≤ N`, `1 ≤ r`, `udisjU r ≤ N / 3`,
and any balanced nonnegative `T : WrapTerm F 2 (2 * N)` vanishing on all words of intersection count `1`,
`2 ^ r * (lambda3Supp N r T.eval).card ≤ 16 * (lambda3Set N r).card`. -/
theorem hy13_lemma5_central_term_bound {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {N r : Nat} (hN : 3 ≤ N) (hr : 1 ≤ r) (hfit : udisjU r ≤ N / 3)
    (T : WrapTerm F 2 (2 * N)) (hbal : IsBalancedWrapTerm T) (hnn : IsNonnegWrapTerm T)
    (hvanish1 : ∀ u v : Fin N → Fin 2, interCount u v = 1 →
      ncCoeff (List.ofFn u ++ List.ofFn v) T.eval = 0) :
    2 ^ r * (lambda3Supp N r T.eval).card ≤ 16 * (lambda3Set N r).card := by
  classical
  let e : Fin 3 := (blockChoice N T.offset T.midDeg (2 * N - (T.offset + T.midDeg))).1
  have hsupp_bij : (lambda3Supp N r T.eval).card =
      ((fixedBaseSet r e).sum fun z =>
        ((udisjD0 r).filter fun ab =>
          ncCoeff (List.ofFn (packThreePair N r (Function.update z e ab)).1 ++
              List.ofFn (packThreePair N r (Function.update z e ab)).2) T.eval ≠ 0).card) := by
    have hmap : (lambda3Supp N r T.eval).card =
        ((disjPairs r).filter fun p =>
          ncCoeff (List.ofFn (packThreePair N r p).1 ++
              List.ofFn (packThreePair N r p).2) T.eval ≠ 0).card := by
      unfold lambda3Supp lambda3Set
      refine Finset.card_bij (fun uv huv =>
          Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp huv).1)) ?_ ?_ ?_
      · intro uv huv
        have hmem := (Finset.mem_filter.mp huv).1
        have hcoeff := (Finset.mem_filter.mp huv).2
        have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
        refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
        rw [hspec.2]
        exact hcoeff
      · intro uv₁ huv₁ uv₂ huv₂ heq
        have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp huv₁).1)).2
        have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp huv₂).1)).2
        rw [← hs1, ← hs2, heq]
      · intro p hp
        obtain ⟨hp_in, hp_ne⟩ := Finset.mem_filter.mp hp
        refine ⟨packThreePair N r p, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, hp_in, rfl⟩, hp_ne⟩, ?_⟩
        apply packThreePair_injective hN hfit
        exact (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨p, hp_in, rfl⟩))).2
    rw [hmap]
    have hprod : ((disjPairs r).filter fun p =>
          ncCoeff (List.ofFn (packThreePair N r p).1 ++
              List.ofFn (packThreePair N r p).2) T.eval ≠ 0).card =
        (((fixedBaseSet r e) ×ˢ (udisjD0 r)).filter fun zab =>
          ncCoeff (List.ofFn (packThreePair N r (Function.update zab.1 e zab.2)).1 ++
              List.ofFn (packThreePair N r (Function.update zab.1 e zab.2)).2) T.eval ≠ 0).card := by
      refine Finset.card_bij (fun p _ => (Function.update p e (∅, ∅), p e)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_in, hp_ne⟩ := Finset.mem_filter.mp hp
        have hp_mem := Fintype.mem_piFinset.mp hp_in
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_,
          hp_mem e⟩, ?_⟩
        · by_cases hbe : b = e
          · subst hbe; simp
          · simp [hbe, hp_mem b]
        · have hup : Function.update (Function.update p e (∅, ∅)) e (p e) = p := by
            funext b; by_cases hbe : b = e <;> simp [hbe]
          rwa [hup]
      · intro p₁ _ p₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext b
        by_cases hbe : b = e
        · subst hbe; exact h2
        · have := congrFun h1 b; simpa [Function.update_of_ne hbe] using this
      · rintro ⟨z, ab⟩ hzab
        obtain ⟨hzab_in, hne⟩ := Finset.mem_filter.mp hzab
        obtain ⟨hz, hab⟩ := Finset.mem_product.mp hzab_in
        have hz_mem := Fintype.mem_piFinset.mp hz
        refine ⟨Function.update z e ab, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_,
          hne⟩, ?_⟩
        · by_cases hbe : b = e
          · subst hbe; simpa using hab
          · have := hz_mem b; simp [hbe] at this; rw [Function.update_of_ne hbe]; exact this
        · ext1
          · funext b
            by_cases hbe : b = e
            · rw [hbe]
              have hze := hz_mem e; simp only [↓reduceIte, Finset.mem_singleton] at hze
              simp [hze]
            · simp [Function.update_of_ne hbe]
          · simp
    rw [hprod]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.card_filter]
  have hfiber : ∀ z ∈ fixedBaseSet r e,
      2 ^ r * ((udisjD0 r).filter fun ab =>
        ncCoeff (List.ofFn (packThreePair N r (Function.update z e ab)).1 ++
            List.ofFn (packThreePair N r (Function.update z e ab)).2) T.eval ≠ 0).card ≤
      16 * (udisjD0 r).card := by
    intro z hz
    let uBase : Fin 3 → Fin (udisjU r) → Fin 2 := fun b => assignToWord (z b).1
    let vBase : Fin 3 → Fin (udisjU r) → Fin 2 := fun b => assignToWord (z b).2
    obtain ⟨fA, fB, hfac_nn, hfac⟩ := wrapTerm_fiber_rect hN hfit T hbal e rfl uBase vBase
    obtain ⟨hfA_nn, hfB_nn⟩ := hfac_nn hnn
    let R : BoolRect (Assignment (udisjU r)) (Assignment (udisjU r)) :=
      { A := fun x => decide (fA x ≠ 0), B := fun y => decide (fB y ≠ 0) }
    have hpack_upd : ∀ A B : Finset (Fin (udisjU r)),
        packThreePair N r (Function.update z e (A, B)) =
          (packThreeBlocks N (udisjU r) (Function.update uBase e (boolToWord (setToAssign A))),
           packThreeBlocks N (udisjU r) (Function.update vBase e (boolToWord (setToAssign B)))) := by
      intro A B
      have h1 : (packThreePair N r (Function.update z e (A, B))).1 =
          packThreeBlocks N (udisjU r) (Function.update uBase e (boolToWord (setToAssign A))) := by
        dsimp only [packThreePair]
        congr 1; funext b; by_cases hbe : b = e <;> simp [hbe, uBase, assignToWord]
      have h2 : (packThreePair N r (Function.update z e (A, B))).2 =
          packThreeBlocks N (udisjU r) (Function.update vBase e (boolToWord (setToAssign B))) := by
        dsimp only [packThreePair]
        congr 1; funext b; by_cases hbe : b = e <;> simp [hbe, vBase, assignToWord]
      exact Prod.ext h1 h2
    have hdisj1 : ∀ ab ∈ udisjD1 r, R.mem (setToAssign ab.1) (setToAssign ab.2) = false := by
      intro ⟨A, B⟩ hab
      have hinter1 : interCount (packThreePair N r (Function.update z e (A, B))).1
          (packThreePair N r (Function.update z e (A, B))).2 = 1 := by
        dsimp only [packThreePair]
        rw [interCount_packThreeBlocks hN hfit]
        have hsum_upd : (∑ b : Fin 3, interCount (assignToWord (Function.update z e (A, B) b).1)
            (assignToWord (Function.update z e (A, B) b).2)) =
            (A ∩ B).card := by
          rw [Finset.sum_eq_single e]
          · simp [interCount_assignToWord]
          · intro b _ hbe
            have hzb : z b ∈ udisjD0 r := by
              have := Fintype.mem_piFinset.mp hz b
              simpa [hbe] using this
            have hdisj : Disjoint (z b).1 (z b).2 := (Finset.mem_filter.mp hzb).2
            simp [Function.update_of_ne hbe, interCount_assignToWord,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj]
          · intro he; exact absurd (Finset.mem_univ e) he
        rw [hsum_upd]
        exact (Finset.mem_filter.mp hab).2
      have h0 := hvanish1 _ _ hinter1
      rw [hpack_upd A B] at h0
      rw [hfac (setToAssign A) (setToAssign B)] at h0
      rcases IsPosZeroCancel.mul_eq_zero _ _ (hfA_nn _) (hfB_nn _) h0 with hA0 | hB0
      · simp [R, BoolRect.mem, hA0]
      · simp [R, BoolRect.mem, hB0]
    have hsub : ((udisjD0 r).filter fun ab =>
          ncCoeff (List.ofFn (packThreePair N r (Function.update z e ab)).1 ++
              List.ofFn (packThreePair N r (Function.update z e ab)).2) T.eval ≠ 0).card ≤
        ((udisjD0 r).filter fun ab =>
          R.mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
      refine Finset.card_le_card ?_
      intro ab hab
      obtain ⟨hab_in, hne⟩ := Finset.mem_filter.mp hab
      rw [hpack_upd ab.1 ab.2, hfac (setToAssign ab.1) (setToAssign ab.2)] at hne
      refine Finset.mem_filter.mpr ⟨hab_in, ?_⟩
      simp only [R, BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    exact (Nat.mul_le_mul_left (2 ^ r) hsub).trans (udisj_rect_corruption_disjoint hr R hdisj1)
  rw [hsupp_bij, Finset.mul_sum]
  calc
    (fixedBaseSet r e).sum (fun z =>
        2 ^ r * ((udisjD0 r).filter fun ab =>
          ncCoeff (List.ofFn (packThreePair N r (Function.update z e ab)).1 ++
              List.ofFn (packThreePair N r (Function.update z e ab)).2) T.eval ≠ 0).card)
      ≤ (fixedBaseSet r e).sum fun _ => 16 * (udisjD0 r).card :=
          Finset.sum_le_sum hfiber
    _ = (fixedBaseSet r e).card * (16 * (udisjD0 r).card) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = 16 * (lambda3Set N r).card := by
          rw [fixedBaseSet_card, lambda3Set_card hN hfit]; ring

/-- The 3-fold product of `interSupportOn (Finset.univ : Finset (Fin (N / 3))) 0 m'` for
bridging directly to `Klauck10.razborov_lifted_all_universes` (`[HY13-0BB]`). -/
def klauckDisjPairs (N m' : Nat) :
    Finset (Fin 3 → Finset (Fin (N / 3)) × Finset (Fin (N / 3))) :=
  Fintype.piFinset fun _ => interSupportOn (Finset.univ : Finset (Fin (N / 3))) 0 m'

/-- Pack 3 blocks of `Finset (Fin (N / 3))` pairs into `(Fin N → Fin 2) × (Fin N → Fin 2)`. -/
def packThreeKlauck (N : Nat) (p : Fin 3 → Finset (Fin (N / 3)) × Finset (Fin (N / 3))) :
    (Fin N → Fin 2) × (Fin N → Fin 2) :=
  (packThreeBlocks N (N / 3) fun b => assignToWord (p b).1,
   packThreeBlocks N (N / 3) fun b => assignToWord (p b).2)

/-- `packThreeKlauck N` is injective whenever `3 ≤ N`. -/
theorem packThreeKlauck_injective {N : Nat} (hN : 3 ≤ N) :
    Function.Injective (packThreeKlauck N) := by
  intro p₁ p₂ h
  have h1 : packThreeBlocks N (N / 3) (fun b => assignToWord (p₁ b).1) =
      packThreeBlocks N (N / 3) (fun b => assignToWord (p₂ b).1) := congrArg Prod.fst h
  have h2 : packThreeBlocks N (N / 3) (fun b => assignToWord (p₁ b).2) =
      packThreeBlocks N (N / 3) (fun b => assignToWord (p₂ b).2) := congrArg Prod.snd h
  have h1' := packThreeBlocks_injective hN (le_refl (N / 3)) h1
  have h2' := packThreeBlocks_injective hN (le_refl (N / 3)) h2
  funext b
  ext1
  · exact assignToWord_injective (congrFun h1' b)
  · exact assignToWord_injective (congrFun h2' b)

/-- Klauck10 three-block disjoint support `klauckLambda3Set N m'`. -/
def klauckLambda3Set (N m' : Nat) : Finset ((Fin N → Fin 2) × (Fin N → Fin 2)) :=
  (klauckDisjPairs N m').image (packThreeKlauck N)

/-- Exact cardinality and positivity of `klauckLambda3Set N m'` for `3 ≤ N`, `4 * m' - 1 ≤ N / 3`. -/
theorem klauckLambda3Set_card {N m' : Nat} (hN : 3 ≤ N) (hV : 4 * m' - 1 ≤ N / 3) :
    (klauckLambda3Set N m').card =
      (interSupportOn (Finset.univ : Finset (Fin (N / 3))) 0 m').card ^ 3 ∧
    0 < (klauckLambda3Set N m').card := by
  have hc : (klauckLambda3Set N m').card =
      (interSupportOn (Finset.univ : Finset (Fin (N / 3))) 0 m').card ^ 3 := by
    rw [klauckLambda3Set, Finset.card_image_of_injective _ (packThreeKlauck_injective hN)]
    simp [klauckDisjPairs, Fintype.card_piFinset]
  have hpos := card_interSupportOn_pos (Finset.univ : Finset (Fin (N / 3))) (Nat.zero_le m') (by
    rw [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨hc, by rw [hc]; exact pow_pos hpos 3⟩

/-- Every `(u, v) ∈ klauckLambda3Set N m'` has `interCount u v = 0`. -/
theorem klauckLambda3Set_interCount_eq_zero {N m' : Nat} (hN : 3 ≤ N)
    {uv : (Fin N → Fin 2) × (Fin N → Fin 2)} (huv : uv ∈ klauckLambda3Set N m') :
    interCount uv.1 uv.2 = 0 := by
  rcases Finset.mem_image.mp huv with ⟨p, hp, rfl⟩
  dsimp only [packThreeKlauck]
  rw [interCount_packThreeBlocks hN (le_refl (N / 3))]
  apply Finset.sum_eq_zero
  intro b _
  have hpb := (Fintype.mem_piFinset.mp hp) b
  have hc0 : ((p b).1 ∩ (p b).2).card = 0 := (Finset.mem_filter.mp hpb).2
  rw [interCount_assignToWord, hc0]

/-- Support of `f` restricted to `klauckLambda3Set N m'`. -/
noncomputable def klauckLambda3Supp {F : Type*} [Semiring F] (N m' : Nat) (f : NCPoly F 2) :
    Finset ((Fin N → Fin 2) × (Fin N → Fin 2)) :=
  open Classical in
  (klauckLambda3Set N m').filter fun uv => ncCoeff (List.ofFn uv.1 ++ List.ofFn uv.2) f ≠ 0

private def klauckFixedBaseSet (N m' : Nat) (e : Fin 3) :
    Finset (Fin 3 → Finset (Fin (N / 3)) × Finset (Fin (N / 3))) :=
  Fintype.piFinset fun b =>
    if b = e then {(∅, ∅)} else interSupportOn (Finset.univ : Finset (Fin (N / 3))) 0 m'

private theorem klauckFixedBaseSet_card (N m' : Nat) (e : Fin 3) :
    (klauckFixedBaseSet N m' e).card =
      (interSupportOn (Finset.univ : Finset (Fin (N / 3))) 0 m').card ^ 2 := by
  unfold klauckFixedBaseSet
  rw [Fintype.card_piFinset]
  fin_cases e <;> simp [Fin.prod_univ_three, sq]

/-- **Klauck10 Real Corruption Form of `HY13 Lemma 5` (`[HY13-0BB, E2, E4]`):**
Wired directly to `Klauck10.razborov_lifted_all_universes` on `V := Finset.univ : Finset (Fin (N / 3))`,
giving `|(klauckLambda3Supp N m' T.eval)| ≤ 48 * (50 / 51) ^ (m' / 5000) * |(klauckLambda3Set N m')|`. -/
theorem hy13_lemma5_klauck10_bound {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {N m' : Nat} (hN : 3 ≤ N) (hm' : 1 ≤ m') (hV : 4 * m' - 1 ≤ N / 3)
    (T : WrapTerm F 2 (2 * N)) (hbal : IsBalancedWrapTerm T) (hnn : IsNonnegWrapTerm T)
    (hvanish1 : ∀ u v : Fin N → Fin 2, interCount u v = 1 →
      ncCoeff (List.ofFn u ++ List.ofFn v) T.eval = 0) :
    ((klauckLambda3Supp N m' T.eval).card : ℝ) ≤
      48 * (50 / 51 : ℝ) ^ (m' / 5000) * ((klauckLambda3Set N m').card : ℝ) := by
  classical
  let V : Finset (Fin (N / 3)) := Finset.univ
  have hVcard : 4 * m' - 1 ≤ V.card := by simpa [V] using hV
  let e : Fin 3 := (blockChoice N T.offset T.midDeg (2 * N - (T.offset + T.midDeg))).1
  have hsupp_bij : (klauckLambda3Supp N m' T.eval).card =
      ((klauckFixedBaseSet N m' e).sum fun z =>
        ((interSupportOn V 0 m').filter fun ab =>
          ncCoeff (List.ofFn (packThreeKlauck N (Function.update z e ab)).1 ++
              List.ofFn (packThreeKlauck N (Function.update z e ab)).2) T.eval ≠ 0).card) := by
    have hmap : (klauckLambda3Supp N m' T.eval).card =
        ((klauckDisjPairs N m').filter fun p =>
          ncCoeff (List.ofFn (packThreeKlauck N p).1 ++
              List.ofFn (packThreeKlauck N p).2) T.eval ≠ 0).card := by
      unfold klauckLambda3Supp klauckLambda3Set
      refine Finset.card_bij (fun uv huv =>
          Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp huv).1)) ?_ ?_ ?_
      · intro uv huv
        have hmem := (Finset.mem_filter.mp huv).1
        have hcoeff := (Finset.mem_filter.mp huv).2
        have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
        refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
        rw [hspec.2]; exact hcoeff
      · intro uv₁ huv₁ uv₂ huv₂ heq
        have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp huv₁).1)).2
        have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp huv₂).1)).2
        rw [← hs1, ← hs2, heq]
      · intro p hp
        obtain ⟨hp_in, hp_ne⟩ := Finset.mem_filter.mp hp
        refine ⟨packThreeKlauck N p, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, hp_in, rfl⟩, hp_ne⟩, ?_⟩
        apply packThreeKlauck_injective hN
        exact (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨p, hp_in, rfl⟩))).2
    rw [hmap]
    have hprod : ((klauckDisjPairs N m').filter fun p =>
          ncCoeff (List.ofFn (packThreeKlauck N p).1 ++
              List.ofFn (packThreeKlauck N p).2) T.eval ≠ 0).card =
        (((klauckFixedBaseSet N m' e) ×ˢ (interSupportOn V 0 m')).filter fun zab =>
          ncCoeff (List.ofFn (packThreeKlauck N (Function.update zab.1 e zab.2)).1 ++
              List.ofFn (packThreeKlauck N (Function.update zab.1 e zab.2)).2) T.eval ≠ 0).card := by
      refine Finset.card_bij (fun p _ => (Function.update p e (∅, ∅), p e)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_in, hp_ne⟩ := Finset.mem_filter.mp hp
        have hp_mem := Fintype.mem_piFinset.mp hp_in
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_,
          hp_mem e⟩, ?_⟩
        · by_cases hbe : b = e
          · subst hbe; simp
          · simp [hbe, hp_mem b]
        · have hup : Function.update (Function.update p e (∅, ∅)) e (p e) = p := by
            funext b; by_cases hbe : b = e <;> simp [hbe]
          rwa [hup]
      · intro p₁ _ p₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext b
        by_cases hbe : b = e
        · subst hbe; exact h2
        · have := congrFun h1 b; simpa [Function.update_of_ne hbe] using this
      · rintro ⟨z, ab⟩ hzab
        obtain ⟨hzab_in, hne⟩ := Finset.mem_filter.mp hzab
        obtain ⟨hz, hab⟩ := Finset.mem_product.mp hzab_in
        have hz_mem := Fintype.mem_piFinset.mp hz
        refine ⟨Function.update z e ab, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_,
          hne⟩, ?_⟩
        · by_cases hbe : b = e
          · subst hbe; simpa using hab
          · have := hz_mem b; simp [hbe] at this; rw [Function.update_of_ne hbe]; exact this
        · ext1
          · funext b
            by_cases hbe : b = e
            · rw [hbe]
              have hze := hz_mem e; simp only [↓reduceIte, Finset.mem_singleton] at hze
              simp [hze]
            · simp [Function.update_of_ne hbe]
          · simp
    rw [hprod, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.card_filter]
  have hD0_pos : 0 < (interSupportOn V 0 m').card :=
    card_interSupportOn_pos V (Nat.zero_le m') (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hfiber : ∀ z ∈ klauckFixedBaseSet N m' e,
      (((interSupportOn V 0 m').filter fun ab =>
        ncCoeff (List.ofFn (packThreeKlauck N (Function.update z e ab)).1 ++
            List.ofFn (packThreeKlauck N (Function.update z e ab)).2) T.eval ≠ 0).card : ℝ) ≤
      48 * (50 / 51 : ℝ) ^ (m' / 5000) * ((interSupportOn V 0 m').card : ℝ) := by
    intro z hz
    let uBase : Fin 3 → Fin (N / 3) → Fin 2 := fun b => assignToWord (z b).1
    let vBase : Fin 3 → Fin (N / 3) → Fin 2 := fun b => assignToWord (z b).2
    obtain ⟨fA, fB, hfac_nn, hfac⟩ :=
      wrapTerm_fiber_rect hN (le_refl (N / 3)) T hbal e rfl uBase vBase
    obtain ⟨hfA_nn, hfB_nn⟩ := hfac_nn hnn
    let R : SetRect (Fin (N / 3)) :=
      { PA := fun A => decide (fA (finsetToAssign A) ≠ 0),
        PB := fun B => decide (fB (finsetToAssign B) ≠ 0) }
    have hpack_upd : ∀ A B : Finset (Fin (N / 3)),
        packThreeKlauck N (Function.update z e (A, B)) =
          (packThreeBlocks N (N / 3) (Function.update uBase e (boolToWord (finsetToAssign A))),
           packThreeBlocks N (N / 3) (Function.update vBase e (boolToWord (finsetToAssign B)))) := by
      intro A B
      have h1 : (packThreeKlauck N (Function.update z e (A, B))).1 =
          packThreeBlocks N (N / 3) (Function.update uBase e (boolToWord (finsetToAssign A))) := by
        dsimp only [packThreeKlauck]
        congr 1; funext b
        by_cases hbe : b = e <;> simp [hbe, uBase, assignToWord_eq_boolToWord_finsetToAssign]
      have h2 : (packThreeKlauck N (Function.update z e (A, B))).2 =
          packThreeBlocks N (N / 3) (Function.update vBase e (boolToWord (finsetToAssign B))) := by
        dsimp only [packThreeKlauck]
        congr 1; funext b
        by_cases hbe : b = e <;> simp [hbe, vBase, assignToWord_eq_boolToWord_finsetToAssign]
      exact Prod.ext h1 h2
    have hdisj1 : ∀ ab ∈ interSupportOn V 1 m', R.mem ab.1 ab.2 = false := by
      intro ⟨A, B⟩ hab
      have hinter1 : interCount (packThreeKlauck N (Function.update z e (A, B))).1
          (packThreeKlauck N (Function.update z e (A, B))).2 = 1 := by
        dsimp only [packThreeKlauck]
        rw [interCount_packThreeBlocks hN (le_refl (N / 3))]
        have hsum_upd : (∑ b : Fin 3, interCount (assignToWord (Function.update z e (A, B) b).1)
            (assignToWord (Function.update z e (A, B) b).2)) =
            (A ∩ B).card := by
          rw [Finset.sum_eq_single e]
          · simp [interCount_assignToWord]
          · intro b _ hbe
            have hzb : z b ∈ interSupportOn V 0 m' := by
              have := Fintype.mem_piFinset.mp hz b
              simpa [hbe] using this
            have hc0 : ((z b).1 ∩ (z b).2).card = 0 := (Finset.mem_filter.mp hzb).2
            simp [Function.update_of_ne hbe, interCount_assignToWord, hc0]
          · intro he; exact absurd (Finset.mem_univ e) he
        rw [hsum_upd]
        exact (Finset.mem_filter.mp hab).2
      have h0 := hvanish1 _ _ hinter1
      rw [hpack_upd A B, hfac (finsetToAssign A) (finsetToAssign B)] at h0
      rcases IsPosZeroCancel.mul_eq_zero _ _ (hfA_nn _) (hfB_nn _) h0 with hA0 | hB0
      · simp [R, SetRect.mem, hA0]
      · simp [R, SetRect.mem, hB0]
    have hsub : ((interSupportOn V 0 m').filter fun ab =>
          ncCoeff (List.ofFn (packThreeKlauck N (Function.update z e ab)).1 ++
              List.ofFn (packThreeKlauck N (Function.update z e ab)).2) T.eval ≠ 0).card ≤
        ((interSupportOn V 0 m').filter fun ab => R.mem ab.1 ab.2 = true).card := by
      refine Finset.card_le_card ?_
      intro ab hab
      obtain ⟨hab_in, hne⟩ := Finset.mem_filter.mp hab
      rw [hpack_upd ab.1 ab.2, hfac (finsetToAssign ab.1) (finsetToAssign ab.2)] at hne
      refine Finset.mem_filter.mpr ⟨hab_in, ?_⟩
      simp only [R, SetRect.mem, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    have hcor := klauck10_rect_corruption_disjoint hm' hVcard R hdisj1
    unfold muRectOn at hcor
    have hposR : (0 : ℝ) < ((interSupportOn V 0 m').card : ℝ) := Nat.cast_pos.mpr hD0_pos
    rw [div_le_iff₀ hposR] at hcor
    exact le_trans (Nat.cast_le.mpr hsub) hcor
  rw [hsupp_bij, Nat.cast_sum]
  calc
    ∑ z ∈ klauckFixedBaseSet N m' e,
        (((interSupportOn V 0 m').filter fun ab =>
          ncCoeff (List.ofFn (packThreeKlauck N (Function.update z e ab)).1 ++
              List.ofFn (packThreeKlauck N (Function.update z e ab)).2) T.eval ≠ 0).card : ℝ)
      ≤ ∑ _z ∈ klauckFixedBaseSet N m' e,
          (48 * (50 / 51 : ℝ) ^ (m' / 5000) * ((interSupportOn V 0 m').card : ℝ)) :=
          Finset.sum_le_sum hfiber
    _ = ((klauckFixedBaseSet N m' e).card : ℝ) *
          (48 * (50 / 51 : ℝ) ^ (m' / 5000) * ((interSupportOn V 0 m').card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 48 * (50 / 51 : ℝ) ^ (m' / 5000) * ((klauckLambda3Set N m').card : ℝ) := by
          have hcard := (klauckLambda3Set_card hN hV).1
          have hfc : (klauckFixedBaseSet N m' e).card =
              (interSupportOn V 0 m').card ^ 2 := klauckFixedBaseSet_card N m' e
          rw [hfc, hcard]
          push_cast
          ring

end PNP.HY13CentralDecompDisjLBCore
