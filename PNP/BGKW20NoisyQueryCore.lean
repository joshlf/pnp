/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomizedQueryAndCommCore

/-!
# Noisy Decision Trees, Promise Composition, Post-Selection, WAPP, and `BPP*(Or_n) ≤ 30n`

This module lays the query-complexity foundations for Ben-David, Göös, Kothari, and Watson
(*"When Is Amplification Necessary for Composition in Randomized Query Complexity?"*,
*APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 28:1–28:16,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`):

1. **Promise Functions & Block Composition (`Section 1`):**
   - Formalizes partial Boolean functions `PromiseBool n`, canonical block indexing on
     `Fin (n * m)`, function composition `PromiseBool.compose`, total outer functions `orFn`,
     `xorFn`, `majFn`, and canonical inner promise functions `gapOr` (`2 ∣ m`), `gapMaj` (`3 ∣ m`),
     and `whichFn`.
2. **Randomized, `RP`, Expected-Cost, `PostBPP`, `WAPP`, & Noisy Decision Trees (`Section 2`):**
   - Defines `HasPromiseRandDTDepth`, `HasPromiseRPDepth`, `HasPromiseExpRandDT`,
     `HasPostBPPDepth`, and `HasWAPPDepth` together with `2`-sided (`BPP*`, `PostBPP*`, `WAPP*`)
     and `1`-sided (`BPP†`, `PostBPP†`, `WAPP†`) noisy query models and leaf-subcube
     decompositions (`dtLeafSubcubes`).
   - Proves `1`-query upper bounds `bpp_gapMaj_le_one` and `rp_gapOr_le_one`, plus basic
     model inclusions `PostBPP ≤ BPP` and `WAPP ≤ BPP`.
3. **`Observation 1` — Noisy Query Composition (`Section 3`):**
   - Proves exact tree composition `composeRandDT` and all six noisy-to-composed simulation
     bounds (`BPP(f ◦ g^n) ≤ BPP*(f) · BPP(g)`, `BPP(f ◦ g^n) ≤ BPP†(f) · RP(g)`, and the
     analogous `PostBPP` and `WAPP` composition inequalities).
4. **Promise-Relation Majority Amplification (`Section 4`):**
   - Proves `randDT_rel_promise_majority_amplify` lifting `HasRandRelDTDepth R ε d` (`ε < 1/2`)
     for any functional-or-vacuous promise relation (including `f.promiseRel`) to
     `(4 * ε * (1 - ε)) ^ k` in depth `(2 * k + 1) * d`.
5. **Finite-Horizon Drunkard's Walk (`Lemma 14`) & `Theorem 2` (`BPP*(Or_n) ≤ 30n`) (`Section 5`):**
   - Proves `3`-fold majority fails `≤ 1/4` (`7/27 > 1/4`) while `5`-fold majority strictly clears
     `1/4` (`17/81 ≤ 1/4`) for all `0 ≤ p ≤ 1/3`, establishes finite-horizon `Lemma 14(i)–(ii)`
     bounds without infinite Markov chains or real exponentials, and proves `BPP*(Or_n) ≤ 30 * n` and
     `BPP(Or ◦ g^n) ≤ 30 * n * BPP(g)`.

## References

- Shalev Ben-David, Mika Göös, Robin Kothari, and Thomas Watson (2020), *When Is Amplification
  Necessary for Composition in Randomized Query Complexity?*, *APPROX/RANDOM 2020*, LIPIcs
  Vol. 176, pp. 28:1–28:16, `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`.
-/

set_option autoImplicit false

namespace PNP.BGKW20NoisyQueryCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn dtSolvesRel Subcube)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT HasRandRelDTDepth)

/-! ## Section 1: Promise Boolean Functions, Block Indexing, & Canonical Functions -/

/-- Hamming weight `|x|` of a Boolean assignment `x : Assignment n`. -/
def hammingWt {n : Nat} (x : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Every assignment `x : Assignment n` satisfies `hammingWt x ≤ n`. -/
theorem hammingWt_le {n : Nat} (x : Assignment n) : hammingWt x ≤ n := by
  dsimp only [hammingWt]
  calc (Finset.univ.filter fun i : Fin n => x i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- A partial (promise) Boolean function on `{0, 1}^n`: defined on inputs satisfying `dom`, with
target bit `val`. -/
structure PromiseBool (n : Nat) where
  -- Input promise predicate specifying where the partial function is defined.
  dom : Assignment n → Prop
  -- Output bit on promised inputs.
  val : Assignment n → Bool

/-- Functional-or-vacuous relation associated with a partial function `f : PromiseBool n`:
every bit is accepted outside `f.dom`, and only `f.val x` is accepted inside `f.dom`. -/
def PromiseBool.promiseRel {n : Nat} (f : PromiseBool n) : Assignment n → Bool → Prop :=
  fun x b => f.dom x → b = f.val x

/-- Every `f.promiseRel` satisfies the functional-or-vacuous dichotomy at every input `z`. -/
theorem PromiseBool.promiseRel_dichotomy {n : Nat} (f : PromiseBool n) (z : Assignment n) :
    (∀ b : Bool, f.promiseRel z b) ∨ ∃ b₀ : Bool, ∀ b : Bool, f.promiseRel z b ↔ b = b₀ := by
  by_cases h : f.dom z
  · right
    refine ⟨f.val z, fun b => ⟨fun hrel => hrel h, fun hb _ => hb⟩⟩
  · left
    intro b hdom
    exact absurd hdom h

/-- Embed a total Boolean function `f : Assignment n → Bool` as a `PromiseBool n`. -/
def PromiseBool.ofTotal {n : Nat} (f : Assignment n → Bool) : PromiseBool n where
  dom := fun _ => True
  val := f

private theorem blockIdx_lt {n m : Nat} (i : Fin n) (j : Fin m) : i.val * m + j.val < n * m := by
  have hi : i.val + 1 ≤ n := i.isLt
  have hj : j.val < m := j.isLt
  have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Flatten block-local coordinates `(i, j) : Fin n × Fin m` into `Fin (n * m)`. -/
def blockIdx {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, blockIdx_lt i j⟩

/-- Recover the outer block index `i : Fin n` from a flattened coordinate `k : Fin (n * m)`. -/
def unblockFst {n m : Nat} (hm : 0 < m) (k : Fin (n * m)) : Fin n :=
  ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩

/-- Recover the inner coordinate `j : Fin m` from a flattened coordinate `k : Fin (n * m)`. -/
def unblockSnd {n m : Nat} (_hm : 0 < m) (k : Fin (n * m)) : Fin m :=
  ⟨k.val % m, Nat.mod_lt k.val ‹0 < m›⟩

/-- Left inverse: `unblockFst` recovers `i` from `blockIdx i j`. -/
theorem unblockFst_blockIdx {n m : Nat} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    unblockFst hm (blockIdx i j) = i := by
  apply Fin.ext
  dsimp only [unblockFst, blockIdx]
  rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- Left inverse: `unblockSnd` recovers `j` from `blockIdx i j`. -/
theorem unblockSnd_blockIdx {n m : Nat} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    unblockSnd hm (blockIdx i j) = j := by
  apply Fin.ext
  dsimp only [unblockSnd, blockIdx]
  rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Right inverse: `blockIdx (unblockFst hm k) (unblockSnd hm k) = k`. -/
theorem blockIdx_unblock {n m : Nat} (hm : 0 < m) (k : Fin (n * m)) :
    blockIdx (unblockFst hm k) (unblockSnd hm k) = k := by
  apply Fin.ext
  dsimp only [blockIdx, unblockFst, unblockSnd]
  rw [Nat.mul_comm (k.val / m) m, Nat.div_add_mod]

/-- Restrict an assignment on `Fin (n * m)` to its `i`-th `m`-bit block. -/
def blockSlice {n m : Nat} (x : Assignment (n * m)) (i : Fin n) : Assignment m :=
  fun j => x (blockIdx i j)

/-- Assemble `n` block assignments `Fin n → Assignment m` into a single `Assignment (n * m)`. -/
def joinBlocks {n m : Nat} (hm : 0 < m) (xs : Fin n → Assignment m) : Assignment (n * m) :=
  fun k => xs (unblockFst hm k) (unblockSnd hm k)

/-- Slicing `joinBlocks xs` at block `i` recovers `xs i`. -/
@[simp] theorem blockSlice_joinBlocks {n m : Nat} (hm : 0 < m) (xs : Fin n → Assignment m)
    (i : Fin n) : blockSlice (joinBlocks hm xs) i = xs i := by
  funext j
  dsimp only [blockSlice, joinBlocks]
  rw [unblockFst_blockIdx hm i j, unblockSnd_blockIdx hm i j]

/-- Re-joining all `blockSlice x` recovers `x`. -/
@[simp] theorem joinBlocks_blockSlice {n m : Nat} (hm : 0 < m) (x : Assignment (n * m)) :
    joinBlocks hm (blockSlice x) = x := by
  funext k
  dsimp only [joinBlocks, blockSlice]
  rw [blockIdx_unblock hm k]

/-- Composition `(f ◦ g^n)` of an outer partial function `f : PromiseBool n` with `n` independent
copies of an inner partial function `g : PromiseBool m`, defined iff every inner block `x_i` is in
`g.dom` and `(g x_0, ..., g x_{n-1})` lies in `f.dom`. -/
def PromiseBool.compose {n m : Nat} (f : PromiseBool n) (g : PromiseBool m) :
    PromiseBool (n * m) where
  dom x := (∀ i : Fin n, g.dom (blockSlice x i)) ∧ f.dom (fun i => g.val (blockSlice x i))
  val x := f.val (fun i => g.val (blockSlice x i))

/-- Total `n`-bit Boolean `Or_n` function. -/
def orFn (n : Nat) (y : Assignment n) : Bool :=
  (List.finRange n).any fun i => y i

/-- Characterization of `orFn n y = true`. -/
theorem orFn_eq_true_iff {n : Nat} (y : Assignment n) :
    orFn n y = true ↔ ∃ i : Fin n, y i = true := by
  dsimp only [orFn]
  simp [List.any_eq_true, List.mem_finRange]

/-- Characterization of `orFn n y = false`. -/
theorem orFn_eq_false_iff {n : Nat} (y : Assignment n) :
    orFn n y = false ↔ ∀ i : Fin n, y i = false := by
  constructor
  · intro h i
    cases hyi : y i with
    | false => rfl
    | true =>
        have ht : orFn n y = true := (orFn_eq_true_iff y).mpr ⟨i, hyi⟩
        rw [ht] at h; cases h
  · intro h
    cases ho : orFn n y with
    | false => rfl
    | true =>
        obtain ⟨i, hi⟩ := (orFn_eq_true_iff y).mp ho
        rw [h i] at hi; cases hi

/-- Total `n`-bit Boolean parity function `Xor_n`. -/
def xorFn (n : Nat) (y : Assignment n) : Bool :=
  decide (hammingWt y % 2 = 1)

/-- Flipping two distinct coordinates of `y` preserves `xorFn n y`. -/
theorem xorFn_flip_two {n : Nat} (y : Assignment n) {j k : Fin n} (hjk : j ≠ k) :
    xorFn n (fun i => if i = j ∨ i = k then !y i else y i) = xorFn n y := by
  classical
  let y' : Assignment n := fun i => if i = j ∨ i = k then !y i else y i
  have hcard : hammingWt y' + (if y j then 1 else 0) + (if y k then 1 else 0) =
      hammingWt y + (if !y j then 1 else 0) + (if !y k then 1 else 0) := by
    let S := Finset.univ.filter fun i : Fin n => y i = true
    let S' := Finset.univ.filter fun i : Fin n => y' i = true
    let U : Finset (Fin n) := Finset.univ \ {j, k}
    have hpart : ∀ (f : Fin n → Bool),
        (Finset.univ.filter fun i => f i = true).card =
          (U.filter fun i => f i = true).card +
          (if f j then 1 else 0) + (if f k then 1 else 0) := by
      intro f
      have hdisj : Disjoint (U.filter fun i => f i = true)
          (({j, k} : Finset (Fin n)).filter fun i => f i = true) :=
        Finset.disjoint_left.mpr fun a ha1 ha2 => by
          have haU := (Finset.mem_filter.mp ha1).1
          have haJK := (Finset.mem_filter.mp ha2).1
          exact (Finset.mem_sdiff.mp haU).2 haJK
      have hunion : Finset.univ.filter (fun i => f i = true) =
          U.filter (fun i => f i = true) ∪
            ({j, k} : Finset (Fin n)).filter (fun i => f i = true) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, U]
        by_cases hm : a ∈ ({j, k} : Finset (Fin n)) <;> simp [hm]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hjk_card : (({j, k} : Finset (Fin n)).filter fun i => f i = true).card =
          (if f j then 1 else 0) + (if f k then 1 else 0) := by
        have hjnot : j ∉ ({k} : Finset (Fin n)) := by simp [hjk]
        have hpair : ({j, k} : Finset (Fin n)) = insert j {k} := rfl
        rw [hpair]
        cases hfj : f j <;> cases hfk : f k <;>
          simp [Finset.filter_insert, Finset.filter_singleton, hfj, hfk, hjnot]
      omega
    have hUeq : U.filter (fun i => y' i = true) = U.filter (fun i => y i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, U, y']
      constructor
      · rintro ⟨hnot, hyi⟩
        refine ⟨hnot, ?_⟩
        simpa [hnot] using hyi
      · rintro ⟨hnot, hyi⟩
        refine ⟨hnot, ?_⟩
        simpa [hnot] using hyi
    have hj' : y' j = !y j := by simp [y']
    have hk' : y' k = !y k := by simp [y']
    dsimp only [hammingWt]
    rw [hpart y', hpart y, hUeq, hj', hk']
    omega
  have hmod : hammingWt y' % 2 = hammingWt y % 2 := by
    cases hfj : y j <;> cases hfk : y k <;> simp [hfj, hfk] at hcard <;> omega
  dsimp only [xorFn]
  rw [hmod]

/-- Total `n`-bit Boolean majority function `Maj_n` with even-`n` tiebreaker `Maj(y) = 1` when
`|y| = n / 2` (`n ≤ 2 * |y|`). -/
def majFn (n : Nat) (y : Assignment n) : Bool :=
  decide (n ≤ 2 * hammingWt y)

/-- Explicit tiebreaker characterization for `majFn n` when `Even n` (`n = 2 * h`). -/
theorem majFn_even_iff {n : Nat} (hn : Even n) (y : Assignment n) :
    (majFn n y = true ↔ n / 2 ≤ hammingWt y) ∧
    (majFn n y = false ↔ hammingWt y < n / 2) := by
  obtain ⟨h, rfl⟩ := hn
  have heq : (h + h) / 2 = h := by omega
  dsimp only [majFn]
  rw [heq]
  constructor
  · simp only [decide_eq_true_eq]; omega
  · simp only [decide_eq_false_iff_not]; omega

/-- Partial function `GapOr_m`: defined when `0 < m`, `2 ∣ m`, and Hamming weight is either `0`
(output `false`) or `m / 2` (output `true`). -/
def gapOr (m : Nat) : PromiseBool m where
  dom x := 0 < m ∧ 2 ∣ m ∧ (hammingWt x = 0 ∨ hammingWt x = m / 2)
  val x := decide (hammingWt x = m / 2)

/-- Characterization of `0`- and `1`-inputs of `gapOr m`. -/
theorem gapOr_val_iff {m : Nat} {x : Assignment m} (hx : (gapOr m).dom x) :
    ((gapOr m).val x = false ↔ hammingWt x = 0) ∧
    ((gapOr m).val x = true ↔ hammingWt x = m / 2) := by
  obtain ⟨hm, hdiv, hwt⟩ := hx
  have hpos : 0 < m / 2 := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by decide)
  dsimp only [gapOr]
  constructor
  · simp only [decide_eq_false_iff_not]
    rcases hwt with h0 | hhalf <;> omega
  · simp only [decide_eq_true_eq]

/-- Partial function `GapMaj_m`: defined when `0 < m`, `3 ∣ m`, and Hamming weight is either
`m / 3` (output `false`) or `2 * (m / 3)` (output `true`). -/
def gapMaj (m : Nat) : PromiseBool m where
  dom x := 0 < m ∧ 3 ∣ m ∧ (hammingWt x = m / 3 ∨ hammingWt x = 2 * (m / 3))
  val x := decide (hammingWt x = 2 * (m / 3))

/-- Characterization of `0`- and `1`-inputs of `gapMaj m`. -/
theorem gapMaj_val_iff {m : Nat} {x : Assignment m} (hx : (gapMaj m).dom x) :
    ((gapMaj m).val x = false ↔ hammingWt x = m / 3) ∧
    ((gapMaj m).val x = true ↔ hammingWt x = 2 * (m / 3)) := by
  obtain ⟨hm, hdiv, hwt⟩ := hx
  have hpos : 0 < m / 3 := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by decide)
  dsimp only [gapMaj]
  constructor
  · simp only [decide_eq_false_iff_not]
    rcases hwt with h1 | h2 <;> omega
  · simp only [decide_eq_true_eq]

/-- Two-bit promise selector `Which`: on inputs of Hamming weight `1`, outputs the index (`0` or
`1`) of the unique `1` bit. -/
def whichFn : PromiseBool 2 where
  dom y := hammingWt y = 1
  val y := y 1

/-- On promised `whichFn` inputs (`|y| = 1`), `whichFn.val y = false ↔ y 0 = true ∧ y 1 = false`
and `whichFn.val y = true ↔ y 0 = false ∧ y 1 = true`. -/
theorem whichFn_val_iff {y : Assignment 2} (hy : whichFn.dom y) :
    (whichFn.val y = false ↔ y 0 = true ∧ y 1 = false) ∧
    (whichFn.val y = true ↔ y 0 = false ∧ y 1 = true) := by
  have hwt : hammingWt y = (if y 0 = true then 1 else 0) + (if y 1 = true then 1 else 0) := by
    dsimp only [hammingWt]
    rw [Finset.card_filter, Fin.sum_univ_two]
  have hcard : (if y 0 = true then 1 else 0) + (if y 1 = true then 1 else 0) = 1 := by
    rw [← hwt]; exact hy
  dsimp only [whichFn]
  cases h0 : y 0 <;> cases h1 : y 1 <;> simp_all

/-! ## Section 2: `BPP`, `RP`, Expected Cost, `PostBPP`, `WAPP`, & Noisy Models -/

/-- Worst-case `ε`-error randomized decision-tree complexity predicate for partial functions
(`BPP_ε(f) ≤ d`). -/
def HasPromiseRandDTDepth {n : Nat} (f : PromiseBool n) (ε : ℝ) (d : Nat) : Prop :=
  HasRandRelDTDepth f.promiseRel ε d

private theorem bool_dichotomy (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

/-- Explicit event-probability characterization of `HasPromiseRandDTDepth f ε d`. -/
theorem hasPromiseRandDTDepth_iff {n : Nat} (f : PromiseBool n) (ε : ℝ) (d : Nat)
    (hε : 0 ≤ ε) :
    HasPromiseRandDTDepth f ε d ↔
      ∃ T : RandDT n Bool, T.depth ≤ d ∧
        ∀ z : Assignment n, f.dom z → T.eventProb (fun b => b != f.val z) z ≤ ε := by
  classical
  constructor
  · rintro ⟨T, hdep, herr⟩
    refine ⟨T, hdep, fun z hz => ?_⟩
    have hrew : T.eventProb (fun b => b != f.val z) z = T.relErrProb f.promiseRel z := by
      dsimp only [RandDT.eventProb, FinDist.prob, RandDT.relErrProb]
      refine T.expect_congr fun e _ => ?_
      by_cases h : e.2.eval z = f.val z <;> simp [PromiseBool.promiseRel, hz, h]
    rw [hrew]
    exact herr z
  · rintro ⟨T, hdep, herr⟩
    refine ⟨T, hdep, fun z => ?_⟩
    by_cases hz : f.dom z
    · have hrew : T.relErrProb f.promiseRel z = T.eventProb (fun b => b != f.val z) z := by
        dsimp only [RandDT.eventProb, FinDist.prob, RandDT.relErrProb]
        refine T.expect_congr fun e _ => ?_
        by_cases h : e.2.eval z = f.val z <;> simp [PromiseBool.promiseRel, hz, h]
      rw [hrew]
      exact herr z hz
    · have h0 : T.relErrProb f.promiseRel z = 0 := by
        dsimp only [RandDT.relErrProb]
        have hcon : T.expect (fun t => if f.promiseRel z (t.eval z) then (0 : ℝ) else 1) =
            T.expect (fun _ => 0) :=
          T.expect_congr fun e _ => by
            have hpr : f.promiseRel z (e.2.eval z) := fun hd => absurd hd hz
            simp [hpr]
        rw [hcon, T.expect_const]
      rw [h0]
      exact hε

/-- One-sided `ε`-error randomized query complexity (`RP_ε(f) ≤ d`): zero error on `0`-inputs
and error `≤ ε` on `1`-inputs. -/
def HasPromiseRPDepth {n : Nat} (f : PromiseBool n) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, T.depth ≤ d ∧
    (∀ z : Assignment n, f.dom z → f.val z = false → T.eventProb id z = 0) ∧
    (∀ z : Assignment n, f.dom z → f.val z = true → T.eventProb (fun b => !b) z ≤ ε)

/-- Number of queries made by deterministic tree `t` on input `z`. -/
def dtPathCost {n : Nat} {α : Type} : QueryDT n α → Assignment n → Nat
  | .leaf _, _ => 0
  | .branch v k, z => 1 + dtPathCost (k (z v)) z

/-- Path cost on any input is at most `dtDepth t`. -/
theorem dtPathCost_le_dtDepth {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (z : Assignment n), dtPathCost t z ≤ dtDepth t
  | .leaf _, _ => Nat.le_refl 0
  | .branch v k, z => by
      dsimp only [dtPathCost, dtDepth]
      have hsub := dtPathCost_le_dtDepth (k (z v)) z
      cases hzv : z v with
      | false =>
          rw [hzv] at hsub
          have := Nat.le_max_left (dtDepth (k false)) (dtDepth (k true))
          omega
      | true =>
          rw [hzv] at hsub
          have := Nat.le_max_right (dtDepth (k false)) (dtDepth (k true))
          omega

/-- Expected number of queries made by randomized decision tree `T` on input `z`. -/
def randExpCost {n : Nat} {α : Type} (T : RandDT n α) (z : Assignment n) : ℝ :=
  T.expect fun t => (dtPathCost t z : ℝ)

/-- Expected-cost `ε`-error randomized query complexity predicate (`\overline{BPP}_ε(f) ≤ c`). -/
def HasPromiseExpRandDT {n : Nat} (f : PromiseBool n) (ε : ℝ) (c : ℝ) : Prop :=
  ∃ T : RandDT n Bool,
    (∀ z : Assignment n, f.dom z → randExpCost T z ≤ c) ∧
    (∀ z : Assignment n, f.dom z → T.relErrProb f.promiseRel z ≤ ε)

/-- Post-selected bounded-error randomized query complexity (`PostBPP_ε(f) ≤ d`): a distribution
over `Option Bool` decision trees (`none` = abort `⊥`) with positive non-abort probability and
error probability `≤ ε` conditioned on not aborting. -/
def HasPostBPPDepth {n : Nat} (f : PromiseBool n) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n (Option Bool), T.depth ≤ d ∧
    ∀ z : Assignment n, f.dom z →
      0 < T.eventProb Option.isSome z ∧
      T.eventProb (fun o => o == some (!f.val z)) z ≤ ε * T.eventProb Option.isSome z

private theorem optBool_trichotomy (o : Option Bool) :
    o = none ∨ o = some false ∨ o = some true := by
  cases o with
  | none => simp
  | some b => cases b <;> simp

/-- Conditioning identity for `PostBPP`: `T.eventProb Option.isSome z` splits into correct
non-abort probability plus erroneous non-abort probability. -/
theorem randDT_opt_isSome_split {n : Nat} (T : RandDT n (Option Bool)) (b : Bool)
    (z : Assignment n) :
    T.eventProb Option.isSome z =
      T.eventProb (fun o => o == some b) z + T.eventProb (fun o => o == some (!b)) z := by
  dsimp only [RandDT.eventProb, FinDist.prob]
  have hadd : ∀ (g₁ g₂ : QueryDT n (Option Bool) → ℝ),
      T.expect (fun t => g₁ t + g₂ t) = T.expect g₁ + T.expect g₂ := by
    intro g₁ g₂
    dsimp only [FinDist.expect]
    induction T.entries with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [← hadd]
  refine T.expect_congr fun e _ => ?_
  rcases optBool_trichotomy (e.2.eval z) with h | h | h <;> cases b <;> simp [h]

/-- Every `BPP_ε` randomized decision tree yields a `PostBPP_ε` decision tree of the same depth. -/
theorem hasPromiseRandDTDepth_implies_hasPostBPPDepth {n : Nat} {f : PromiseBool n}
    {ε : ℝ} {d : Nat} (hε : 0 ≤ ε) (hdt : HasPromiseRandDTDepth f ε d) :
    HasPostBPPDepth f ε d := by
  obtain ⟨T, hdep, herr⟩ := (hasPromiseRandDTDepth_iff f ε d hε).mp hdt
  let Topt : RandDT n (Option Bool) := T.map (PNP.QueryTFNP.QueryDT.map some)
  refine ⟨Topt, ?_, fun z hz => ?_⟩
  · refine RandDT.depth_le_of_all Topt d fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hdeq : ∀ t : QueryDT n Bool, dtDepth (PNP.QueryTFNP.QueryDT.map some t) = dtDepth t := by
      intro t
      induction t with
      | leaf _ => rfl
      | branch _ k ih =>
          dsimp only [PNP.QueryTFNP.QueryDT.map, dtDepth]
          rw [ih false, ih true]
    rw [hdeq]
    exact Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hdep
  · have his : Topt.eventProb Option.isSome z = 1 := by
      dsimp only [RandDT.eventProb, FinDist.prob, Topt]
      rw [FinDist.expect_map]
      refine Eq.trans (T.expect_congr fun e _ => ?_) (T.expect_const 1)
      simp [PNP.QueryTFNP.QueryDT.map_eval]
    have herr_eq : Topt.eventProb (fun o => o == some (!f.val z)) z =
        T.eventProb (fun b => b != f.val z) z := by
      dsimp only [RandDT.eventProb, FinDist.prob, Topt]
      rw [FinDist.expect_map]
      refine T.expect_congr fun e _ => ?_
      simp only [PNP.QueryTFNP.QueryDT.map_eval]
      rcases bool_dichotomy (e.2.eval z) with h | h <;> cases f.val z <;> simp [h]
    rw [his, mul_one, herr_eq]
    exact ⟨zero_lt_one, herr z hz⟩

/-- Weak almost-wide PP (`WAPP_ε(f) ≤ d`): there exists `t > 0` such that on `1`-inputs the
acceptance probability lies in `[(1 - ε) t, t]` and on `0`-inputs it lies in `[0, ε t]`. -/
def HasWAPPDepth {n : Nat} (f : PromiseBool n) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, ∃ t : ℝ, T.depth ≤ d ∧ 0 < t ∧
    ∀ z : Assignment n, f.dom z →
      (f.val z = true → (1 - ε) * t ≤ T.eventProb id z ∧ T.eventProb id z ≤ t) ∧
      (f.val z = false → T.eventProb id z ≤ ε * t)

/-- Every `BPP_ε` tree yields a `WAPP_ε` tree of the same depth (with threshold `t = 1`). -/
theorem hasPromiseRandDTDepth_implies_hasWAPPDepth {n : Nat} {f : PromiseBool n}
    {ε : ℝ} {d : Nat} (hε : 0 ≤ ε) (hdt : HasPromiseRandDTDepth f ε d) :
    HasWAPPDepth f ε d := by
  obtain ⟨T, hdep, herr⟩ := (hasPromiseRandDTDepth_iff f ε d hε).mp hdt
  refine ⟨T, 1, hdep, zero_lt_one, fun z hz => ?_⟩
  have h1 : T.eventProb id z + T.eventProb (fun b => !b) z = 1 := by
    dsimp only [RandDT.eventProb, FinDist.prob]
    have hadd : ∀ (g₁ g₂ : QueryDT n Bool → ℝ),
        T.expect (fun tr => g₁ tr + g₂ tr) = T.expect g₁ + T.expect g₂ := by
      intro g₁ g₂
      dsimp only [FinDist.expect]
      induction T.entries with
      | nil => simp
      | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [← hadd]
    refine Eq.trans (T.expect_congr fun e _ => ?_) (T.expect_const 1)
    rcases bool_dichotomy (e.2.eval z) with h | h <;> simp [h]
  have hub := (T.prob_bounds (fun tr : QueryDT n Bool => id (tr.eval z))).2
  constructor
  · intro ht
    have hle := herr z hz
    have heq : T.eventProb (fun b => b != f.val z) z = T.eventProb (fun b => !b) z := by
      dsimp only [RandDT.eventProb, FinDist.prob]
      exact T.expect_congr fun e _ => by
        rcases bool_dichotomy (e.2.eval z) with h | h <;> simp [h, ht]
    rw [heq] at hle
    exact ⟨by linarith, by simpa [RandDT.eventProb] using hub⟩
  · intro hf
    have hle := herr z hz
    have heq : T.eventProb (fun b => b != f.val z) z = T.eventProb id z := by
      dsimp only [RandDT.eventProb, FinDist.prob]
      exact T.expect_congr fun e _ => by
        rcases bool_dichotomy (e.2.eval z) with h | h <;> simp [h, hf]
    rw [heq] at hle
    linarith

/-- Expected value of observable `g : α → ℝ` when deterministic tree `t : QueryDT n α` queries
noisy oracle `y` where coordinate `i` independently flips with probability `ν i`. -/
def dtNoisyExpect {n : Nat} {α : Type} (ν : Fin n → ℝ) (y : Assignment n)
    (g : α → ℝ) : QueryDT n α → ℝ
  | .leaf out => g out
  | .branch v k =>
      (1 - ν v) * dtNoisyExpect ν y g (k (y v)) +
      ν v * dtNoisyExpect ν y g (k (!(y v)))

/-- Pointwise bounds on `g` propagate through `dtNoisyExpect` whenever `0 ≤ ν i ≤ 1`. -/
theorem dtNoisyExpect_bounds {n : Nat} {α : Type} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ 1) (y : Assignment n) {g : α → ℝ} {lo hi : ℝ}
    (hlo : ∀ a, lo ≤ g a) (hhi : ∀ a, g a ≤ hi) :
    ∀ t : QueryDT n α, lo ≤ dtNoisyExpect ν y g t ∧ dtNoisyExpect ν y g t ≤ hi
  | .leaf out => ⟨hlo out, hhi out⟩
  | .branch v k => by
      obtain ⟨hv0, hv1⟩ := hν v
      have h1mv : 0 ≤ 1 - ν v := by linarith
      obtain ⟨hlT, hhT⟩ := dtNoisyExpect_bounds hν y hlo hhi (k (y v))
      obtain ⟨hlF, hhF⟩ := dtNoisyExpect_bounds hν y hlo hhi (k (!(y v)))
      dsimp only [dtNoisyExpect]
      constructor
      · nlinarith
      · nlinarith

/-- Linearity of `dtNoisyExpect` under additive observables. -/
theorem dtNoisyExpect_add {n : Nat} {α : Type} (ν : Fin n → ℝ) (y : Assignment n)
    (g₁ g₂ : α → ℝ) :
    ∀ t : QueryDT n α,
      dtNoisyExpect ν y (fun a => g₁ a + g₂ a) t =
        dtNoisyExpect ν y g₁ t + dtNoisyExpect ν y g₂ t
  | .leaf _ => rfl
  | .branch v k => by
      dsimp only [dtNoisyExpect]
      rw [dtNoisyExpect_add ν y g₁ g₂ (k (y v)), dtNoisyExpect_add ν y g₁ g₂ (k (!(y v)))]
      ring

/-- Congruence of `dtNoisyExpect` under pointwise equal observables. -/
theorem dtNoisyExpect_congr {n : Nat} {α : Type} (ν : Fin n → ℝ) (y : Assignment n)
    {g₁ g₂ : α → ℝ} (h : ∀ a, g₁ a = g₂ a) :
    ∀ t : QueryDT n α, dtNoisyExpect ν y g₁ t = dtNoisyExpect ν y g₂ t
  | .leaf a => h a
  | .branch v k => by
      dsimp only [dtNoisyExpect]
      rw [dtNoisyExpect_congr ν y h (k (y v)), dtNoisyExpect_congr ν y h (k (!(y v)))]

/-- Noisy expectation of randomized decision tree `T : RandDT n α` on input `y` with noise
probabilities `ν : Fin n → ℝ`. -/
def randNoisyExpect {n : Nat} {α : Type} (T : RandDT n α) (ν : Fin n → ℝ)
    (y : Assignment n) (g : α → ℝ) : ℝ :=
  T.expect fun t => dtNoisyExpect ν y g t

/-- Noisy event probability for randomized decision tree `T`. -/
def randNoisyEventProb {n : Nat} {α : Type} (T : RandDT n α) (ν : Fin n → ℝ)
    (y : Assignment n) (P : α → Bool) : ℝ :=
  randNoisyExpect T ν y fun a => if P a then 1 else 0

/-- One-sided noise profile: coordinate `i` never flips if `y i = false` and flips with
probability `ν i` if `y i = true`. -/
def oneSidedNoise {n : Nat} (ν : Fin n → ℝ) (y : Assignment n) : Fin n → ℝ :=
  fun i => if y i then ν i else 0

/-- Two-sided noisy randomized query complexity (`BPP*_ε(f) ≤ d` at noise ceiling `νMax`). -/
def HasNoisyRandDTDepth {n : Nat} (f : PromiseBool n) (νMax ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, T.depth ≤ d ∧
    ∀ (y : Assignment n) (ν : Fin n → ℝ), f.dom y →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) →
      randNoisyEventProb T ν y (fun b => b != f.val y) ≤ ε

/-- One-sided noisy randomized query complexity (`BPP†_ε(f) ≤ d` at noise ceiling `νMax`). -/
def HasOneSidedNoisyRandDTDepth {n : Nat} (f : PromiseBool n) (νMax ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, T.depth ≤ d ∧
    ∀ (y : Assignment n) (ν : Fin n → ℝ), f.dom y →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) →
      randNoisyEventProb T (oneSidedNoise ν y) y (fun b => b != f.val y) ≤ ε

/-- Two-sided noisy `PostBPP` query complexity (`PostBPP*_ε(f) ≤ d`). -/
def HasNoisyPostBPPDepth {n : Nat} (f : PromiseBool n) (νMax ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n (Option Bool), T.depth ≤ d ∧
    ∀ (y : Assignment n) (ν : Fin n → ℝ), f.dom y →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) →
      0 < randNoisyEventProb T ν y Option.isSome ∧
      randNoisyEventProb T ν y (fun o => o == some (!f.val y)) ≤
        ε * randNoisyEventProb T ν y Option.isSome

/-- One-sided noisy `PostBPP` query complexity (`PostBPP†_ε(f) ≤ d`). -/
def HasOneSidedNoisyPostBPPDepth {n : Nat} (f : PromiseBool n) (νMax ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n (Option Bool), T.depth ≤ d ∧
    ∀ (y : Assignment n) (ν : Fin n → ℝ), f.dom y →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) →
      0 < randNoisyEventProb T (oneSidedNoise ν y) y Option.isSome ∧
      randNoisyEventProb T (oneSidedNoise ν y) y (fun o => o == some (!f.val y)) ≤
        ε * randNoisyEventProb T (oneSidedNoise ν y) y Option.isSome

/-- Two-sided noisy `WAPP` query complexity (`WAPP*_ε(f) ≤ d`). -/
def HasNoisyWAPPDepth {n : Nat} (f : PromiseBool n) (νMax ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, ∃ t : ℝ, T.depth ≤ d ∧ 0 < t ∧
    ∀ (y : Assignment n) (ν : Fin n → ℝ), f.dom y →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) →
      (f.val y = true →
        (1 - ε) * t ≤ randNoisyEventProb T ν y id ∧ randNoisyEventProb T ν y id ≤ t) ∧
      (f.val y = false → randNoisyEventProb T ν y id ≤ ε * t)

/-- One-sided noisy `WAPP` query complexity (`WAPP†_ε(f) ≤ d`). -/
def HasOneSidedNoisyWAPPDepth {n : Nat} (f : PromiseBool n) (νMax ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, ∃ t : ℝ, T.depth ≤ d ∧ 0 < t ∧
    ∀ (y : Assignment n) (ν : Fin n → ℝ), f.dom y →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) →
      (f.val y = true →
        (1 - ε) * t ≤ randNoisyEventProb T (oneSidedNoise ν y) y id ∧
        randNoisyEventProb T (oneSidedNoise ν y) y id ≤ t) ∧
      (f.val y = false → randNoisyEventProb T (oneSidedNoise ν y) y id ≤ ε * t)

/-- Uniform `1`-query randomized decision tree outputting `x i` for uniformly random `i : Fin m`. -/
noncomputable def uniformSingleBitDT (m : Nat) (hm : 0 < m) : RandDT m Bool where
  entries := (List.finRange m).map fun i => ((m : ℝ)⁻¹, .branch i fun b => .leaf b)
  nonneg := fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    have heq : ((List.finRange m).map (Prod.fst ∘ fun i : Fin m =>
        (((m : ℝ)⁻¹, PNP.QueryTFNP.QueryDT.branch i fun b : Bool =>
          PNP.QueryTFNP.QueryDT.leaf b) : ℝ × QueryDT m Bool))).sum =
        (List.finRange m).length * (m : ℝ)⁻¹ := by
      clear * -
      induction List.finRange m with
      | nil => simp
      | cons _ xs ih => simp only [List.map_cons, Function.comp_apply, List.sum_cons,
          List.length_cons, ih]; push_cast; ring
    rw [heq, List.length_finRange]
    have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    exact mul_inv_cancel₀ hne

private theorem uniformSingleBitDT_prob_true {m : Nat} (hm : 0 < m) (x : Assignment m) :
    (uniformSingleBitDT m hm).eventProb id x = (hammingWt x : ℝ) / (m : ℝ) := by
  dsimp only [RandDT.eventProb, FinDist.prob, uniformSingleBitDT, FinDist.expect]
  rw [List.map_map]
  have hsum : ((List.finRange m).map ((fun e : ℝ × QueryDT m Bool =>
      e.1 * if id (e.2.eval x) then 1 else 0) ∘
      fun i : Fin m => (((m : ℝ)⁻¹, PNP.QueryTFNP.QueryDT.branch i fun b : Bool =>
        PNP.QueryTFNP.QueryDT.leaf b) : ℝ × QueryDT m Bool))).sum =
      (m : ℝ)⁻¹ * (hammingWt x : ℝ) := by
    have hfl : ∀ (l : List (Fin m)), l.Nodup →
        (l.map fun i : Fin m => (m : ℝ)⁻¹ * if x i = true then (1 : ℝ) else 0).sum =
          (m : ℝ)⁻¹ * ((l.filter fun i => x i = true).length : ℝ) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a as ih =>
          obtain ⟨_, has⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih has]
          cases x a
          · simp
          · simp; ring
    have h1 : ((List.finRange m).map ((fun e : ℝ × QueryDT m Bool =>
        e.1 * if id (e.2.eval x) then 1 else 0) ∘
        fun i : Fin m => (((m : ℝ)⁻¹, PNP.QueryTFNP.QueryDT.branch i fun b : Bool =>
          PNP.QueryTFNP.QueryDT.leaf b) : ℝ × QueryDT m Bool))) =
        (List.finRange m).map fun i : Fin m => (m : ℝ)⁻¹ * if x i = true then (1 : ℝ) else 0 := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, id_eq]
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      rfl
    rw [h1, hfl (List.finRange m) (List.nodup_finRange m)]
    have hndf : ((List.finRange m).filter fun i => x i = true).Nodup :=
      (List.nodup_finRange m).filter _
    have hto : ((List.finRange m).filter fun i => x i = true).toFinset =
        Finset.univ.filter fun i : Fin m => x i = true := by
      ext i; simp
    dsimp only [hammingWt]
    rw [← hto, List.toFinset_card_of_nodup hndf]
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- `BPP_{1/3}(GapMaj_m) ≤ 1` whenever `0 < m` and `3 ∣ m`. -/
theorem bpp_gapMaj_le_one {m : Nat} (hm : 0 < m) (hdiv : 3 ∣ m) :
    HasPromiseRandDTDepth (gapMaj m) (1 / 3) 1 := by
  refine (hasPromiseRandDTDepth_iff (gapMaj m) (1 / 3) 1 (by norm_num)).mpr ?_
  refine ⟨uniformSingleBitDT m hm, ?_, fun z hz => ?_⟩
  · refine RandDT.depth_le_of_all _ 1 fun e he => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    simp [dtDepth]
  · have ⟨_, _, hwt⟩ := hz
    obtain ⟨r, rfl⟩ := hdiv
    have hr : (3 * r) / 3 = r := by omega
    have hr2 : 2 * (3 * r / 3) = 2 * r := by omega
    have hrnat : 0 < r := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrnat
    rcases hwt with h0 | h1
    · have hf : (gapMaj (3 * r)).val z = false := (gapMaj_val_iff hz).1.mpr h0
      have hev : (uniformSingleBitDT (3 * r) hm).eventProb
          (fun b => b != (gapMaj (3 * r)).val z) z =
          (uniformSingleBitDT (3 * r) hm).eventProb id z := by
        dsimp only [RandDT.eventProb, FinDist.prob]
        exact (uniformSingleBitDT (3 * r) hm).expect_congr fun e _ => by
          rcases bool_dichotomy (e.2.eval z) with h | h <;> simp [h, hf]
      rw [hev, uniformSingleBitDT_prob_true hm z, h0, hr]
      push_cast
      have : (r : ℝ) / (3 * (r : ℝ)) = 1 / 3 := by
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        field_simp [hr0]
      linarith
    · have ht : (gapMaj (3 * r)).val z = true := (gapMaj_val_iff hz).2.mpr h1
      have htot : (uniformSingleBitDT (3 * r) hm).eventProb id z +
          (uniformSingleBitDT (3 * r) hm).eventProb
            (fun b => b != (gapMaj (3 * r)).val z) z = 1 := by
        dsimp only [RandDT.eventProb, FinDist.prob]
        have hadd : ∀ g₁ g₂ : QueryDT (3 * r) Bool → ℝ,
            (uniformSingleBitDT (3 * r) hm).expect (fun tr => g₁ tr + g₂ tr) =
            (uniformSingleBitDT (3 * r) hm).expect g₁ +
            (uniformSingleBitDT (3 * r) hm).expect g₂ := by
          intro g₁ g₂
          dsimp only [FinDist.expect]
          induction (uniformSingleBitDT (3 * r) hm).entries with
          | nil => simp
          | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [← hadd]
        refine Eq.trans ((uniformSingleBitDT (3 * r) hm).expect_congr fun e _ => ?_)
          ((uniformSingleBitDT (3 * r) hm).expect_const 1)
        rcases bool_dichotomy (e.2.eval z) with h | h <;> simp [h, ht]
      have hprob := uniformSingleBitDT_prob_true hm z
      rw [h1, hr2] at hprob
      push_cast at hprob
      have : (2 * (r : ℝ)) / (3 * (r : ℝ)) = 2 / 3 := by
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        field_simp [hr0]
      linarith

/-- `RP_{1/2}(GapOr_m) ≤ 1` whenever `0 < m` and `2 ∣ m`. -/
theorem rp_gapOr_le_one {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) :
    HasPromiseRPDepth (gapOr m) (1 / 2) 1 := by
  refine ⟨uniformSingleBitDT m hm, ?_, fun z hz hf => ?_, fun z hz ht => ?_⟩
  · refine RandDT.depth_le_of_all _ 1 fun e he => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    simp [dtDepth]
  · have h0 := (gapOr_val_iff hz).1.mp hf
    rw [uniformSingleBitDT_prob_true hm z, h0]
    simp
  · have h1 := (gapOr_val_iff hz).2.mp ht
    obtain ⟨r, rfl⟩ := hdiv
    have hr : (2 * r) / 2 = r := by omega
    have hprob := uniformSingleBitDT_prob_true hm z
    rw [h1, hr] at hprob
    push_cast at hprob
    have htot : (uniformSingleBitDT (2 * r) hm).eventProb id z +
        (uniformSingleBitDT (2 * r) hm).eventProb (fun b => !b) z = 1 := by
      dsimp only [RandDT.eventProb, FinDist.prob]
      have hadd : ∀ g₁ g₂ : QueryDT (2 * r) Bool → ℝ,
          (uniformSingleBitDT (2 * r) hm).expect (fun tr => g₁ tr + g₂ tr) =
          (uniformSingleBitDT (2 * r) hm).expect g₁ +
          (uniformSingleBitDT (2 * r) hm).expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction (uniformSingleBitDT (2 * r) hm).entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [← hadd]
      refine Eq.trans ((uniformSingleBitDT (2 * r) hm).expect_congr fun e _ => ?_)
        ((uniformSingleBitDT (2 * r) hm).expect_const 1)
      rcases bool_dichotomy (e.2.eval z) with h | h <;> simp [h]
    have hhalf : (r : ℝ) / (2 * (r : ℝ)) = 1 / 2 := by
      have hr0 : (r : ℝ) ≠ 0 := by
        have : 0 < 2 * r := hm
        have : 0 < r := by omega
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
      field_simp [hr0]
    linarith

private def dtLeafSubcubesAux {n : Nat} {α : Type} :
    QueryDT n α → (fixed : List (Fin n)) → fixed.Nodup → (Fin n → Bool) → List (Subcube n α)
  | .leaf out, fixed, hnd, assign => [⟨fixed, hnd, assign, out⟩]
  | .branch v k, fixed, hnd, assign =>
      if hv : v ∈ fixed then
        dtLeafSubcubesAux (k (assign v)) fixed hnd assign
      else
        dtLeafSubcubesAux (k false) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then false else assign w) ++
        dtLeafSubcubesAux (k true) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then true else assign w)

private theorem dtLeafSubcubesAux_width_le {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (fixed : List (Fin n)) (hnd : fixed.Nodup) (assign : Fin n → Bool)
      {c : Subcube n α}, c ∈ dtLeafSubcubesAux t fixed hnd assign →
      c.fixed.length ≤ fixed.length + dtDepth t
  | .leaf _, fixed, _, _, c, hc => by
      rcases List.mem_singleton.mp hc with rfl
      simp [dtDepth]
  | .branch v k, fixed, hnd, assign, c, hc => by
      dsimp only [dtLeafSubcubesAux] at hc
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte] at hc
        have ih := dtLeafSubcubesAux_width_le (k (assign v)) fixed hnd assign hc
        dsimp only [dtDepth]
        cases hav : assign v <;> rw [hav] at ih <;> omega
      · simp only [hv, ↓reduceDIte] at hc
        dsimp only [dtDepth]
        rcases List.mem_append.mp hc with hL | hR
        · have ih := dtLeafSubcubesAux_width_le (k false) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hL
          simp only [List.length_cons] at ih
          have := Nat.le_max_left (dtDepth (k false)) (dtDepth (k true))
          omega
        · have ih := dtLeafSubcubesAux_width_le (k true) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hR
          simp only [List.length_cons] at ih
          have := Nat.le_max_right (dtDepth (k false)) (dtDepth (k true))
          omega

private theorem dtLeafSubcubesAux_extends {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (fixed : List (Fin n)) (hnd : fixed.Nodup) (assign : Fin n → Bool)
      {c : Subcube n α}, c ∈ dtLeafSubcubesAux t fixed hnd assign →
      ∀ u ∈ fixed, u ∈ c.fixed ∧ c.assign u = assign u
  | .leaf _, fixed, _, assign, c, hc => by
      rcases List.mem_singleton.mp hc with rfl
      intro u hu
      exact ⟨hu, rfl⟩
  | .branch v k, fixed, hnd, assign, c, hc => by
      dsimp only [dtLeafSubcubesAux] at hc
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte] at hc
        exact dtLeafSubcubesAux_extends (k (assign v)) fixed hnd assign hc
      · simp only [hv, ↓reduceDIte] at hc
        rcases List.mem_append.mp hc with hL | hR
        · intro u hu
          have huv : u ≠ v := fun heq => hv (heq ▸ hu)
          have ih := dtLeafSubcubesAux_extends (k false) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hL u (List.mem_cons_of_mem v hu)
          simpa [huv] using ih
        · intro u hu
          have huv : u ≠ v := fun heq => hv (heq ▸ hu)
          have ih := dtLeafSubcubesAux_extends (k true) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hR u (List.mem_cons_of_mem v hu)
          simpa [huv] using ih

private theorem dtLeafSubcubesAux_sum {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (fixed : List (Fin n)) (hnd : fixed.Nodup) (assign z : Assignment n)
      (g : α → ℝ), (∀ u ∈ fixed, z u = assign u) →
      ((dtLeafSubcubesAux t fixed hnd assign).map
        (fun c => if c.mem z then g c.val else 0)).sum = g (t.eval z)
  | .leaf out, fixed, hnd, assign, z, g, hag => by
      dsimp only [dtLeafSubcubesAux, PNP.QueryTFNP.QueryDT.eval]
      have hmem : (⟨fixed, hnd, assign, out⟩ : Subcube n α).mem z = true :=
        List.all_eq_true.mpr fun u hu => beq_iff_eq.mpr (hag u hu)
      simp [hmem]
  | .branch v k, fixed, hnd, assign, z, g, hag => by
      by_cases hv : v ∈ fixed
      · simp only [dtLeafSubcubesAux, hv, ↓reduceDIte]
        have heq := dtLeafSubcubesAux_sum (k (assign v)) fixed hnd assign z g hag
        have hz : z v = assign v := hag v hv
        change _ = g ((k (z v)).eval z)
        rw [heq, hz]
      · simp only [dtLeafSubcubesAux, hv, ↓reduceDIte, List.map_append, List.sum_append]
        change _ = g ((k (z v)).eval z)
        cases hzv : z v with
        | false =>
            have hL := dtLeafSubcubesAux_sum (k false) (v :: fixed)
              (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then false else assign w)
              z g fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hus
                · simpa using hzv
                · have huv : u ≠ v := fun h => hv (h ▸ hus)
                  simp only [huv, ↓reduceIte]; exact hag u hus
            have hR0 : ((dtLeafSubcubesAux (k true) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩)
                (fun w => if w = v then true else assign w)).map
                fun c => if c.mem z then g c.val else 0).sum = 0 := by
              have hz_all : ∀ l : List (Subcube n α),
                  (∀ c ∈ l, c.mem z = false) →
                  (l.map fun c => if c.mem z then g c.val else 0).sum = 0 := by
                intro l hl
                induction l with
                | nil => simp
                | cons c cs ih =>
                    simp [hl c List.mem_cons_self, ih fun d hd => hl d (List.mem_cons_of_mem c hd)]
              apply hz_all
              intro c hc
              obtain ⟨hv_mem, hv_eq⟩ := dtLeafSubcubesAux_extends (k true) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hc v List.mem_cons_self
              by_contra hnt
              have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv_mem
              have hzv_eq := eq_of_beq hall
              simp only [↓reduceIte] at hv_eq
              rw [hzv, hv_eq] at hzv_eq
              cases hzv_eq
            rw [hL, hR0, add_zero]
        | true =>
            have hR := dtLeafSubcubesAux_sum (k true) (v :: fixed)
              (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then true else assign w)
              z g fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hus
                · simpa using hzv
                · have huv : u ≠ v := fun h => hv (h ▸ hus)
                  simp only [huv, ↓reduceIte]; exact hag u hus
            have hL0 : ((dtLeafSubcubesAux (k false) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩)
                (fun w => if w = v then false else assign w)).map
                fun c => if c.mem z then g c.val else 0).sum = 0 := by
              have hz_all : ∀ l : List (Subcube n α),
                  (∀ c ∈ l, c.mem z = false) →
                  (l.map fun c => if c.mem z then g c.val else 0).sum = 0 := by
                intro l hl
                induction l with
                | nil => simp
                | cons c cs ih =>
                    simp [hl c List.mem_cons_self, ih fun d hd => hl d (List.mem_cons_of_mem c hd)]
              apply hz_all
              intro c hc
              obtain ⟨hv_mem, hv_eq⟩ := dtLeafSubcubesAux_extends (k false) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hc v List.mem_cons_self
              by_contra hnt
              have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv_mem
              have hzv_eq := eq_of_beq hall
              simp only [↓reduceIte] at hv_eq
              rw [hzv, hv_eq] at hzv_eq
              cases hzv_eq
            rw [hL0, hR, zero_add]

/-- Decompose a deterministic decision tree `t : QueryDT n α` into its finite list of leaf
subcubes `Subcube n α`, each fixing at most `dtDepth t` coordinates. -/
def dtLeafSubcubes {n : Nat} {α : Type} (t : QueryDT n α) : List (Subcube n α) :=
  dtLeafSubcubesAux t [] List.nodup_nil (fun _ => false)

/-- Every leaf subcube in `dtLeafSubcubes t` fixes at most `dtDepth t` variables. -/
theorem dtLeafSubcubes_width_le {n : Nat} {α : Type} (t : QueryDT n α) {c : Subcube n α}
    (hc : c ∈ dtLeafSubcubes t) : c.fixed.length ≤ dtDepth t := by
  simpa using dtLeafSubcubesAux_width_le t [] List.nodup_nil (fun _ => false) hc

/-- Partition-of-unity sum identity for `dtLeafSubcubes t`: on every input `z`, exactly the
leaf subcube reached by `t` on `z` fires and supplies `g (t.eval z)`. -/
theorem dtLeafSubcubes_sum_eval {n : Nat} {α : Type} (t : QueryDT n α) (z : Assignment n)
    (g : α → ℝ) :
    ((dtLeafSubcubes t).map fun c => if c.mem z then g c.val else 0).sum = g (t.eval z) :=
  dtLeafSubcubesAux_sum t [] List.nodup_nil (fun _ => false) z g
    (fun _ h => False.elim (List.not_mem_nil h))

/-! ## Section 3: `Observation 1` — Noisy Query Composition Simulation -/

/-- Monadic bind on finite probability distributions `FinDist`. -/
def distBind {α β : Type} (D : FinDist α) (F : α → FinDist β) : FinDist β where
  entries := D.entries.flatMap fun e => (F e.2).entries.map fun e' => (e.1 * e'.1, e'.2)
  nonneg := by
    intro e he
    obtain ⟨e₀, he₀, hmap⟩ := List.mem_flatMap.mp he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
    exact mul_nonneg (D.nonneg e₀ he₀) ((F e₀.2).nonneg e' he')
  sum_one := by
    have haux : ∀ (L : List (ℝ × α)),
        ((L.flatMap fun e => (F e.2).entries.map fun e' => (e.1 * e'.1, e'.2)).map
          Prod.fst).sum = (L.map Prod.fst).sum := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
          congr 1
          rw [List.map_map]
          have hmul : ∀ (L₂ : List (ℝ × β)),
              (L₂.map (Prod.fst ∘ fun e' => (e.1 * e'.1, e'.2))).sum =
                e.1 * (L₂.map Prod.fst).sum := by
            intro L₂
            induction L₂ with
            | nil => simp
            | cons e₂ r₂ ih₂ =>
                simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]
          rw [hmul, (F e.2).sum_one, mul_one]
    rw [haux, D.sum_one]

/-- Expectation of `g` under `distBind D F` iterates expectations over `D` and `F`. -/
theorem distExpect_bind {α β : Type} (D : FinDist α) (F : α → FinDist β) (g : β → ℝ) :
    (distBind D F).expect g = D.expect fun a => (F a).expect g := by
  dsimp only [distBind, FinDist.expect]
  induction D.entries with
  | nil => simp
  | cons e rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [List.map_map]
      have hmul : ∀ (L₂ : List (ℝ × β)),
          (L₂.map ((fun e' : ℝ × β => e'.1 * g e'.2) ∘ fun e' => (e.1 * e'.1, e'.2))).sum =
            e.1 * (L₂.map fun e' => e'.1 * g e'.2).sum := by
        intro L₂
        induction L₂ with
        | nil => simp
        | cons e₂ r₂ ih₂ =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih₂, mul_add]
            ring
      exact hmul (F e.2).entries

private def seqDetWithRand {n : Nat} {α β : Type} :
    QueryDT n α → (α → RandDT n β) → RandDT n β
  | .leaf a, K => K a
  | .branch v k, K => RandDT.branch v (seqDetWithRand (k false) K) (seqDetWithRand (k true) K)

private theorem seqDetWithRand_depth_le {n : Nat} {α β : Type} (d₂ : Nat)
    (K : α → RandDT n β) (hK : ∀ a, (K a).depth ≤ d₂) :
    ∀ t : QueryDT n α, (seqDetWithRand t K).depth ≤ dtDepth t + d₂
  | .leaf a => by simpa [seqDetWithRand, dtDepth] using hK a
  | .branch v k => by
      dsimp only [seqDetWithRand, dtDepth]
      have hF := seqDetWithRand_depth_le d₂ K hK (k false)
      have hT := seqDetWithRand_depth_le d₂ K hK (k true)
      have hbr := RandDT.branch_depth_le v (seqDetWithRand (k false) K)
        (seqDetWithRand (k true) K)
      omega

private theorem seqDetWithRand_eventProb {n : Nat} {α β : Type}
    (K : α → RandDT n β) (P : β → Bool) (x : Assignment n) :
    ∀ t : QueryDT n α, (seqDetWithRand t K).eventProb P x = (K (t.eval x)).eventProb P x
  | .leaf _ => rfl
  | .branch v k => by
      dsimp only [seqDetWithRand]
      rw [PNP.QueryTFNP.QueryDT.eval, RandDT.branch_eventProb]
      cases hxv : x v
      · simpa [hxv] using seqDetWithRand_eventProb K P x (k false)
      · simpa [hxv] using seqDetWithRand_eventProb K P x (k true)

/-- Rewire an inner decision tree `t_g : QueryDT m Bool` onto block `i : Fin n` inside
`Assignment (n * m)`. -/
def liftBlockDT {n m : Nat} (i : Fin n) : QueryDT m Bool → QueryDT (n * m) Bool
  | .leaf b => .leaf b
  | .branch j k => .branch (blockIdx i j) fun b => liftBlockDT i (k b)

/-- `liftBlockDT` preserves tree depth identically. -/
theorem liftBlockDT_depth {n m : Nat} (i : Fin n) :
    ∀ t : QueryDT m Bool, dtDepth (liftBlockDT i t) = dtDepth t
  | .leaf _ => rfl
  | .branch _ k => by
      simp [liftBlockDT, dtDepth, liftBlockDT_depth i (k false), liftBlockDT_depth i (k true)]

/-- Evaluating `liftBlockDT i t` on `x` equals evaluating `t` on `blockSlice x i`. -/
@[simp] theorem liftBlockDT_eval {n m : Nat} (i : Fin n) (x : Assignment (n * m)) :
    ∀ t : QueryDT m Bool, (liftBlockDT i t).eval x = t.eval (blockSlice x i)
  | .leaf _ => rfl
  | .branch j k => by
      dsimp only [liftBlockDT, PNP.QueryTFNP.QueryDT.eval, blockSlice]
      exact liftBlockDT_eval i x (k (x (blockIdx i j)))

/-- Sequentially compose a deterministic outer tree `t : QueryDT n α` with an inner
randomized tree `S : RandDT m Bool` evaluated on each queried coordinate block `i`. -/
def composeDetTree {n m : Nat} {α : Type} (S : RandDT m Bool) :
    QueryDT n α → RandDT (n * m) α
  | .leaf out => FinDist.pure (.leaf out)
  | .branch i k =>
      distBind (S.map (liftBlockDT i)) fun tg =>
        seqDetWithRand tg fun b => composeDetTree S (k b)

/-- Depth bound for `composeDetTree S t`: at most `dtDepth t * S.depth`. -/
theorem composeDetTree_depth_le {n m : Nat} {α : Type} (S : RandDT m Bool) :
    ∀ t : QueryDT n α, (composeDetTree S t).depth ≤ dtDepth t * S.depth
  | .leaf _ => by
      simp only [dtDepth, Nat.zero_mul]
      refine RandDT.depth_le_of_all _ 0 fun e he => ?_
      simp only [composeDetTree, FinDist.pure, List.mem_singleton] at he
      rw [he]; rfl
  | .branch i k => by
      refine RandDT.depth_le_of_all _ _ fun e he => ?_
      dsimp only [composeDetTree, distBind, FinDist.map] at he
      obtain ⟨e₀, he₀, hmap⟩ := List.mem_flatMap.mp he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
      obtain ⟨es, hes, rfl⟩ := List.mem_map.mp he₀
      have htg : dtDepth (liftBlockDT i es.2) ≤ S.depth := by
        rw [liftBlockDT_depth]
        exact S.dtDepth_le_depth es hes
      have hcont : ∀ b : Bool,
          (composeDetTree S (k b)).depth ≤
            max (dtDepth (k false)) (dtDepth (k true)) * S.depth := fun b => by
        have hb := composeDetTree_depth_le S (k b)
        cases b
        · exact Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        · exact Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
      have hseq := seqDetWithRand_depth_le
        (max (dtDepth (k false)) (dtDepth (k true)) * S.depth)
        (fun b => composeDetTree S (k b)) hcont (liftBlockDT i es.2)
      have he_le := (seqDetWithRand (liftBlockDT i es.2)
        (fun b => composeDetTree S (k b))).dtDepth_le_depth e' he'
      have hmul : dtDepth (.branch i k) * S.depth =
          S.depth + max (dtDepth (k false)) (dtDepth (k true)) * S.depth := by
        dsimp only [dtDepth]; rw [Nat.succ_mul, Nat.add_comm]
      dsimp only
      omega

/-- Core `Observation 1` identity: the event probability of `composeDetTree S t` on input
`x : Assignment (n * m)` equals the noisy expectation of `t` on the inner assignment
`y_x i := g.val (blockSlice x i)` with coordinatewise flip probability
`ν_x i := S.eventProb (fun b => b != y_x i) (blockSlice x i)`. -/
theorem composeDetTree_eventProb {n m : Nat} {α : Type} (S : RandDT m Bool)
    (y : Assignment n) (P : α → Bool) (x : Assignment (n * m)) :
    ∀ t : QueryDT n α,
      (composeDetTree S t).eventProb P x =
        dtNoisyExpect (fun i => S.eventProb (fun b => b != y i) (blockSlice x i)) y
          (fun a => if P a then 1 else 0) t
  | .leaf out => by
      dsimp only [composeDetTree, RandDT.eventProb, FinDist.prob, dtNoisyExpect]
      simp only [FinDist.expect_pure, PNP.QueryTFNP.QueryDT.eval]
      by_cases hp : P out <;> simp [hp]
  | .branch i k => by
      dsimp only [composeDetTree, RandDT.eventProb, FinDist.prob, dtNoisyExpect]
      rw [distExpect_bind, FinDist.expect_map]
      have hstep : S.expect (fun tg =>
          (seqDetWithRand (liftBlockDT i tg) fun b => composeDetTree S (k b)).expect
            fun tr => if P (tr.eval x) then 1 else 0) =
          S.expect (fun tg =>
            if tg.eval (blockSlice x i) = y i then
              (composeDetTree S (k (y i))).eventProb P x
            else
              (composeDetTree S (k (!(y i)))).eventProb P x) := by
        refine S.expect_congr fun e _ => ?_
        have hprob := seqDetWithRand_eventProb (fun b => composeDetTree S (k b)) P x
          (liftBlockDT i e.2)
        dsimp only [RandDT.eventProb, FinDist.prob] at hprob
        rw [hprob, liftBlockDT_eval]
        dsimp only [RandDT.eventProb, FinDist.prob]
        split_ifs with h
        · rw [h]
        · have hne : e.2.eval (blockSlice x i) = !(y i) := by
            rcases bool_dichotomy (e.2.eval (blockSlice x i)) with hev | hev <;>
              rcases bool_dichotomy (y i) with hy | hy <;> simp_all
          rw [hne]
      rw [hstep]
      let p₀ := (composeDetTree S (k (y i))).eventProb P x
      let p₁ := (composeDetTree S (k (!(y i)))).eventProb P x
      have hlin : S.expect (fun tg => if tg.eval (blockSlice x i) = y i then p₀ else p₁) =
          S.expect (fun tg =>
            (if tg.eval (blockSlice x i) == y i then (1 : ℝ) else 0) * p₀ +
            (if tg.eval (blockSlice x i) != y i then (1 : ℝ) else 0) * p₁) :=
        S.expect_congr fun e _ => by
          by_cases h : e.2.eval (blockSlice x i) = y i <;> simp [h]
      have hadd : ∀ g₁ g₂ : QueryDT m Bool → ℝ,
          S.expect (fun tr => g₁ tr + g₂ tr) = S.expect g₁ + S.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction S.entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hlin, hadd]
      have hmulR : ∀ (c : ℝ) (g : QueryDT m Bool → ℝ),
          S.expect (fun tr => g tr * c) = S.expect g * c := by
        intro c g
        rw [mul_comm _ c, ← S.expect_const_mul]
        exact S.expect_congr fun _ _ => mul_comm _ _
      rw [hmulR p₀ _, hmulR p₁ _]
      have hcomp : S.expect (fun tr => if tr.eval (blockSlice x i) == y i then (1 : ℝ) else 0) =
          1 - S.eventProb (fun b => b != y i) (blockSlice x i) := by
        have htot : S.expect (fun tr => if tr.eval (blockSlice x i) == y i then (1 : ℝ) else 0) +
            S.eventProb (fun b => b != y i) (blockSlice x i) = 1 := by
          dsimp only [RandDT.eventProb, FinDist.prob]
          rw [← hadd]
          refine Eq.trans (S.expect_congr fun e _ => ?_) (S.expect_const 1)
          rcases bool_dichotomy (e.2.eval (blockSlice x i)) with hev | hev <;>
            rcases bool_dichotomy (y i) with hy | hy <;> simp [hev, hy]
        linarith
      rw [hcomp]
      have ihT := composeDetTree_eventProb S y P x (k (y i))
      have ihF := composeDetTree_eventProb S y P x (k (!(y i)))
      dsimp only [RandDT.eventProb, FinDist.prob] at ihT ihF
      rw [← ihT, ← ihF]
      dsimp only [p₀, p₁]
      rfl

/-- Compose a randomized outer decision tree `T_f : RandDT n α` with an inner randomized
decision tree `S : RandDT m Bool` over `n` blocks of length `m`. -/
def composeRandDT {n m : Nat} {α : Type} (T_f : RandDT n α) (S : RandDT m Bool) :
    RandDT (n * m) α :=
  distBind T_f (composeDetTree S)

/-- Depth bound for `composeRandDT T_f S`: at most `T_f.depth * S.depth`. -/
theorem composeRandDT_depth_le {n m : Nat} {α : Type} (T_f : RandDT n α) (S : RandDT m Bool) :
    (composeRandDT T_f S).depth ≤ T_f.depth * S.depth := by
  refine RandDT.depth_le_of_all _ _ fun e he => ?_
  dsimp only [composeRandDT, distBind] at he
  obtain ⟨e₀, he₀, hmap⟩ := List.mem_flatMap.mp he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
  have h1 := (composeDetTree S e₀.2).dtDepth_le_depth e' he'
  have h2 := composeDetTree_depth_le S e₀.2
  have h3 := T_f.dtDepth_le_depth e₀ he₀
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul_right _ h3))

/-- Exact `Observation 1` simulation identity for randomized trees:
`(composeRandDT T_f S).eventProb P x = randNoisyEventProb T_f ν_x y P`. -/
theorem composeRandDT_eventProb {n m : Nat} {α : Type} (T_f : RandDT n α) (S : RandDT m Bool)
    (y : Assignment n) (P : α → Bool) (x : Assignment (n * m)) :
    (composeRandDT T_f S).eventProb P x =
      randNoisyEventProb T_f
        (fun i => S.eventProb (fun b => b != y i) (blockSlice x i)) y P := by
  dsimp only [composeRandDT, RandDT.eventProb, FinDist.prob, randNoisyEventProb, randNoisyExpect]
  rw [distExpect_bind]
  refine T_f.expect_congr fun e _ => ?_
  have hdet := composeDetTree_eventProb S y P x e.2
  dsimp only [RandDT.eventProb, FinDist.prob] at hdet
  exact hdet

private theorem oneSided_noise_of_rp {n m : Nat} {g : PromiseBool m} {νMax : ℝ}
    (hνMax : 0 ≤ νMax)
    (S : RandDT m Bool) (h0 : ∀ z, g.dom z → g.val z = false → S.eventProb id z = 0)
    (h1 : ∀ z, g.dom z → g.val z = true → S.eventProb (fun b => !b) z ≤ νMax)
    (x : Assignment (n * m)) (hx : ∀ i : Fin n, g.dom (blockSlice x i)) :
    let y : Assignment n := fun i => g.val (blockSlice x i)
    ∃ ν : Fin n → ℝ, (∀ i, 0 ≤ ν i ∧ ν i ≤ νMax) ∧
      (fun i => S.eventProb (fun b => b != y i) (blockSlice x i)) = oneSidedNoise ν y := by
  intro y
  refine ⟨fun i => S.eventProb (fun b => b != y i) (blockSlice x i), fun i => ?_, ?_⟩
  · constructor
    · exact (S.prob_bounds _).1
    · cases hy : y i with
      | false =>
          have h0i := h0 (blockSlice x i) (hx i) hy
          have heq : S.eventProb (fun b => b != y i) (blockSlice x i) =
              S.eventProb id (blockSlice x i) := by
            dsimp only [RandDT.eventProb, FinDist.prob]
            exact S.expect_congr fun e _ => by
              rcases bool_dichotomy (e.2.eval (blockSlice x i)) with hev | hev <;> simp [hev, hy]
          change S.eventProb (fun b => b != y i) (blockSlice x i) ≤ νMax
          rw [heq, h0i]
          exact hνMax
      | true =>
          have h1i := h1 (blockSlice x i) (hx i) hy
          have heq : S.eventProb (fun b => b != y i) (blockSlice x i) =
              S.eventProb (fun b => !b) (blockSlice x i) := by
            dsimp only [RandDT.eventProb, FinDist.prob]
            exact S.expect_congr fun e _ => by
              rcases bool_dichotomy (e.2.eval (blockSlice x i)) with hev | hev <;> simp [hev, hy]
          change S.eventProb (fun b => b != y i) (blockSlice x i) ≤ νMax
          rw [heq]
          exact h1i
  · funext i
    dsimp only [oneSidedNoise]
    cases hy : y i with
    | false =>
        have h0i := h0 (blockSlice x i) (hx i) hy
        have heq : S.eventProb (fun b => b != y i) (blockSlice x i) =
            S.eventProb id (blockSlice x i) := by
          dsimp only [RandDT.eventProb, FinDist.prob]
          exact S.expect_congr fun e _ => by
            rcases bool_dichotomy (e.2.eval (blockSlice x i)) with hev | hev <;> simp [hev, hy]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hy] at heq
        rw [heq, h0i]
    | true => simp

/-- **`Observation 1` (`BPP` 2-Sided Noise):** `BPP_{ε_f}(f ◦ g^n) ≤ BPP*_{ν_g, ε_f}(f) · BPP_{ν_g}(g)`. -/
theorem obs1_bpp_compose_le_bppStar_mul_bpp {n m d_f d_g : Nat} {ν_g ε_f : ℝ}
    (hεf : 0 ≤ ε_f) {f : PromiseBool n} {g : PromiseBool m}
    (hf : HasNoisyRandDTDepth f ν_g ε_f d_f)
    (hg : HasPromiseRandDTDepth g ν_g d_g) (hνg : 0 ≤ ν_g) :
    HasPromiseRandDTDepth (f.compose g) ε_f (d_f * d_g) := by
  obtain ⟨Tf, hTfd, hTfe⟩ := hf
  obtain ⟨Sg, hSgd, hSge⟩ := (hasPromiseRandDTDepth_iff g ν_g d_g hνg).mp hg
  refine (hasPromiseRandDTDepth_iff (f.compose g) ε_f (d_f * d_g) hεf).mpr
    ⟨composeRandDT Tf Sg, Nat.le_trans (composeRandDT_depth_le Tf Sg)
      (Nat.mul_le_mul hTfd hSgd), fun x hx => ?_⟩
  obtain ⟨hxg, hxf⟩ := hx
  let y : Assignment n := fun i => g.val (blockSlice x i)
  rw [composeRandDT_eventProb Tf Sg y]
  exact hTfe y (fun i => Sg.eventProb (fun b => b != y i) (blockSlice x i)) hxf
    (fun i => ⟨(Sg.prob_bounds _).1, hSge (blockSlice x i) (hxg i)⟩)

/-- **`Observation 1` (`BPP` 1-Sided Noise):** `BPP_{ε_f}(f ◦ g^n) ≤ BPP†_{ν_g, ε_f}(f) · RP_{ν_g}(g)`. -/
theorem obs1_bpp_compose_le_bppDagger_mul_rp {n m d_f d_g : Nat} {ν_g ε_f : ℝ}
    (hεf : 0 ≤ ε_f) {f : PromiseBool n} {g : PromiseBool m}
    (hf : HasOneSidedNoisyRandDTDepth f ν_g ε_f d_f)
    (hg : HasPromiseRPDepth g ν_g d_g) (hνg : 0 ≤ ν_g) :
    HasPromiseRandDTDepth (f.compose g) ε_f (d_f * d_g) := by
  obtain ⟨Tf, hTfd, hTfe⟩ := hf
  obtain ⟨Sg, hSgd, hSg0, hSg1⟩ := hg
  refine (hasPromiseRandDTDepth_iff (f.compose g) ε_f (d_f * d_g) hεf).mpr
    ⟨composeRandDT Tf Sg, Nat.le_trans (composeRandDT_depth_le Tf Sg)
      (Nat.mul_le_mul hTfd hSgd), fun x hx => ?_⟩
  obtain ⟨hxg, hxf⟩ := hx
  let y : Assignment n := fun i => g.val (blockSlice x i)
  obtain ⟨ν, hν, hνeq⟩ := oneSided_noise_of_rp hνg Sg hSg0 hSg1 x hxg
  rw [composeRandDT_eventProb Tf Sg y, hνeq]
  exact hTfe y ν hxf hν

/-- **`Observation 1` (`PostBPP` 2-Sided Noise):**
`PostBPP_{ε_f}(f ◦ g^n) ≤ PostBPP*_{ν_g, ε_f}(f) · BPP_{ν_g}(g)`. -/
theorem obs1_postBPP_compose_le_postBPPStar_mul_bpp {n m d_f d_g : Nat} {ν_g : ℝ}
    {ε_f : ℝ} {f : PromiseBool n} {g : PromiseBool m}
    (hf : HasNoisyPostBPPDepth f ν_g ε_f d_f)
    (hg : HasPromiseRandDTDepth g ν_g d_g) (hνg : 0 ≤ ν_g) :
    HasPostBPPDepth (f.compose g) ε_f (d_f * d_g) := by
  obtain ⟨Tf, hTfd, hTfe⟩ := hf
  obtain ⟨Sg, hSgd, hSge⟩ := (hasPromiseRandDTDepth_iff g ν_g d_g hνg).mp hg
  refine ⟨composeRandDT Tf Sg, Nat.le_trans (composeRandDT_depth_le Tf Sg)
    (Nat.mul_le_mul hTfd hSgd), fun x hx => ?_⟩
  obtain ⟨hxg, hxf⟩ := hx
  let y : Assignment n := fun i => g.val (blockSlice x i)
  rw [composeRandDT_eventProb Tf Sg y, composeRandDT_eventProb Tf Sg y]
  exact hTfe y (fun i => Sg.eventProb (fun b => b != y i) (blockSlice x i)) hxf
    (fun i => ⟨(Sg.prob_bounds _).1, hSge (blockSlice x i) (hxg i)⟩)

/-- **`Observation 1` (`PostBPP` 1-Sided Noise):**
`PostBPP_{ε_f}(f ◦ g^n) ≤ PostBPP†_{ν_g, ε_f}(f) · RP_{ν_g}(g)`. -/
theorem obs1_postBPP_compose_le_postBPPDagger_mul_rp {n m d_f d_g : Nat} {ν_g : ℝ}
    {ε_f : ℝ} {f : PromiseBool n} {g : PromiseBool m}
    (hf : HasOneSidedNoisyPostBPPDepth f ν_g ε_f d_f)
    (hg : HasPromiseRPDepth g ν_g d_g) (hνg : 0 ≤ ν_g) :
    HasPostBPPDepth (f.compose g) ε_f (d_f * d_g) := by
  obtain ⟨Tf, hTfd, hTfe⟩ := hf
  obtain ⟨Sg, hSgd, hSg0, hSg1⟩ := hg
  refine ⟨composeRandDT Tf Sg, Nat.le_trans (composeRandDT_depth_le Tf Sg)
    (Nat.mul_le_mul hTfd hSgd), fun x hx => ?_⟩
  obtain ⟨hxg, hxf⟩ := hx
  let y : Assignment n := fun i => g.val (blockSlice x i)
  obtain ⟨ν, hν, hνeq⟩ := oneSided_noise_of_rp hνg Sg hSg0 hSg1 x hxg
  rw [composeRandDT_eventProb Tf Sg y, composeRandDT_eventProb Tf Sg y, hνeq]
  exact hTfe y ν hxf hν

/-- **`Observation 1` (`WAPP` 2-Sided Noise):**
`WAPP_{ε_f}(f ◦ g^n) ≤ WAPP*_{ν_g, ε_f}(f) · BPP_{ν_g}(g)`. -/
theorem obs1_wapp_compose_le_wappStar_mul_bpp {n m d_f d_g : Nat} {ν_g ε_f : ℝ}
    {f : PromiseBool n} {g : PromiseBool m}
    (hf : HasNoisyWAPPDepth f ν_g ε_f d_f)
    (hg : HasPromiseRandDTDepth g ν_g d_g) (hνg : 0 ≤ ν_g) :
    HasWAPPDepth (f.compose g) ε_f (d_f * d_g) := by
  obtain ⟨Tf, t, hTfd, ht, hTfe⟩ := hf
  obtain ⟨Sg, hSgd, hSge⟩ := (hasPromiseRandDTDepth_iff g ν_g d_g hνg).mp hg
  refine ⟨composeRandDT Tf Sg, t, Nat.le_trans (composeRandDT_depth_le Tf Sg)
    (Nat.mul_le_mul hTfd hSgd), ht, fun x hx => ?_⟩
  obtain ⟨hxg, hxf⟩ := hx
  let y : Assignment n := fun i => g.val (blockSlice x i)
  rw [composeRandDT_eventProb Tf Sg y]
  exact hTfe y (fun i => Sg.eventProb (fun b => b != y i) (blockSlice x i)) hxf
    (fun i => ⟨(Sg.prob_bounds _).1, hSge (blockSlice x i) (hxg i)⟩)

/-- **`Observation 1` (`WAPP` 1-Sided Noise):**
`WAPP_{ε_f}(f ◦ g^n) ≤ WAPP†_{ν_g, ε_f}(f) · RP_{ν_g}(g)`. -/
theorem obs1_wapp_compose_le_wappDagger_mul_rp {n m d_f d_g : Nat} {ν_g ε_f : ℝ}
    {f : PromiseBool n} {g : PromiseBool m}
    (hf : HasOneSidedNoisyWAPPDepth f ν_g ε_f d_f)
    (hg : HasPromiseRPDepth g ν_g d_g) (hνg : 0 ≤ ν_g) :
    HasWAPPDepth (f.compose g) ε_f (d_f * d_g) := by
  obtain ⟨Tf, t, hTfd, ht, hTfe⟩ := hf
  obtain ⟨Sg, hSgd, hSg0, hSg1⟩ := hg
  refine ⟨composeRandDT Tf Sg, t, Nat.le_trans (composeRandDT_depth_le Tf Sg)
    (Nat.mul_le_mul hTfd hSgd), ht, fun x hx => ?_⟩
  obtain ⟨hxg, hxf⟩ := hx
  let y : Assignment n := fun i => g.val (blockSlice x i)
  obtain ⟨ν, hν, hνeq⟩ := oneSided_noise_of_rp hνg Sg hSg0 hSg1 x hxg
  rw [composeRandDT_eventProb Tf Sg y, hνeq]
  exact hTfe y ν hxf hν

/-! ## Section 4: Promise-Relation Majority Amplification (`randDT_rel_promise_majority_amplify`) -/

private theorem iidList_length' {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries → e.2.length = m
  | 0, e, he => by
      simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
      rw [he]; rfl
  | m + 1, e, he => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
      simp only [List.length_cons, iidList_length' D m e₂ he₂]

private theorem iidList_mem' {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries →
      ∀ a ∈ e.2, ∃ w, (w, a) ∈ D.entries
  | 0, e, he, _, ha => by
      simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
      rw [he] at ha; cases ha
  | m + 1, e, he, a, ha => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact ⟨e₁.1, he₁⟩
      · exact iidList_mem' D m e₂ he₂ a hrest

private theorem iidList_exp_moment' {α : Type} (D : FinDist α) (fail : α → Bool) (r : ℝ) :
    ∀ m : Nat,
      (FinDist.iidList m D).expect (fun ls => r ^ (ls.filter fail).length) =
        (1 - D.prob fail + D.prob fail * r) ^ m
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ a : α,
          (FinDist.iidList m D).expect (fun ls => r ^ ((a :: ls).filter fail).length) =
            (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := by
        intro a
        cases hfa : fail a with
        | false =>
            simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, one_mul]
            exact iidList_exp_moment' D fail r m
        | true =>
            simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, pow_succ']
            rw [FinDist.expect_const_mul, iidList_exp_moment' D fail r m]
      have hrew : (D.expect fun a =>
          (FinDist.iidList m D).expect fun b => r ^ ((a :: b).filter fail).length) =
          D.expect fun a => (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m :=
        D.expect_congr fun e _ => hstep e.2
      dsimp only
      rw [hrew]
      have hpull : D.expect (fun a => (if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m) =
          D.expect (fun a => if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m := by
        rw [mul_comm (D.expect _), ← D.expect_const_mul]
        exact D.expect_congr fun _ _ => mul_comm _ _
      rw [hpull, pow_succ']
      congr 1
      have hlin : D.expect (fun a => if fail a then r else 1) =
          D.expect (fun a => 1 + (r - 1) * (if fail a then 1 else 0)) :=
        D.expect_congr fun e _ => by cases fail e.2 <;> (simp; try ring)
      rw [hlin]
      have hadd : ∀ g₁ g₂ : α → ℝ, D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction D.entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      rw [hadd, D.expect_const, D.expect_const_mul]
      dsimp only [FinDist.prob]
      ring

private theorem chernoff_majority_bound' {α : Type} (D : FinDist α) (fail : α → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hprob : D.prob fail ≤ ε) (k : Nat) :
    (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
      (4 * ε * (1 - ε)) ^ k := by
  have hp0 : 0 ≤ D.prob fail := (D.prob_bounds fail).1
  by_cases hε_zero : ε = 0
  · subst hε_zero
    have hp_zero : D.prob fail = 0 := le_antisymm hprob hp0
    have hmom := iidList_exp_moment' D fail 2 (2 * k + 1)
    rw [hp_zero] at hmom
    simp only [sub_zero, zero_mul, add_zero, one_pow] at hmom
    have hle : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) := by
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2
        linarith
      · simp only [hc, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          one_le_pow₀ (by norm_num)
        linarith
    have hsub : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) =
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length) - 1 := by
      have hadd : ∀ g₁ g₂ : List α → ℝ,
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => g₁ ls + g₂ ls) =
          (FinDist.iidList (2 * k + 1) D).expect g₁ + (FinDist.iidList (2 * k + 1) D).expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction (FinDist.iidList (2 * k + 1) D).entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      have hrew := hadd (fun ls => (2 : ℝ) ^ (ls.filter fail).length) (fun _ => (-1 : ℝ))
      rw [FinDist.expect_const] at hrew
      simpa [sub_eq_add_neg] using hrew
    rw [hsub, hmom, sub_self] at hle
    exact le_trans hle (by positivity)
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    have h1mε : 0 < 1 - ε := by linarith
    let r : ℝ := (1 - ε) / ε
    have hr_ge1 : 1 ≤ r := by
      dsimp only [r]
      rw [one_le_div hεpos]
      linarith
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    have h1 : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (r ^ (k + 1))⁻¹ *
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => r ^ (ls.filter fail).length) := by
      rw [← FinDist.expect_const_mul]
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        rw [inv_mul_eq_div, one_le_div (pow_pos hr_pos _)]
        exact pow_le_pow_right₀ hr_ge1 hc
      · simp only [hc, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))
          (pow_nonneg (le_of_lt hr_pos) _)
    rw [iidList_exp_moment'] at h1
    have hbase_le : 1 - D.prob fail + D.prob fail * r ≤ 1 - ε + ε * r := by
      have hdiff : (1 - ε + ε * r) - (1 - D.prob fail + D.prob fail * r) =
          (ε - D.prob fail) * (r - 1) := by ring
      have hnn : 0 ≤ (ε - D.prob fail) * (r - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hbase_nn : 0 ≤ 1 - D.prob fail + D.prob fail * r := by
      have hp1 : D.prob fail ≤ 1 := (D.prob_bounds fail).2
      nlinarith
    have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (2 * k + 1)
    have hcalc : (r ^ (k + 1))⁻¹ * (1 - ε + ε * r) ^ (2 * k + 1) ≤ (4 * ε * (1 - ε)) ^ k := by
      have hmgf : 1 - ε + ε * r = 2 * (1 - ε) := by
        dsimp only [r]; field_simp [ne_of_gt hεpos]; ring
      rw [hmgf, ← inv_pow]
      have hinv : r⁻¹ = ε / (1 - ε) := by dsimp only [r]; rw [inv_div]
      rw [hinv, pow_succ, pow_succ, pow_mul, mul_pow]
      have hsq : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hsq]
      have hstep : (ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k = (4 * ε * (1 - ε)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mε]
      have hhead : (ε / (1 - ε)) * (2 * (1 - ε)) = 2 * ε := by field_simp [ne_of_gt h1mε]
      have hprod : ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) *
          ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε))) = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by
        calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
            = ((ε / (1 - ε)) * (2 * (1 - ε))) *
                ((ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k) := by ring
          _ = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by rw [hhead, hstep]
      have hpow_nn : 0 ≤ (4 * ε * (1 - ε)) ^ k := by positivity
      have h2ε : 2 * ε ≤ 1 := by linarith
      calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
          = (2 * ε) * (4 * ε * (1 - ε)) ^ k := hprod
        _ ≤ 1 * (4 * ε * (1 - ε)) ^ k := mul_le_mul_of_nonneg_right h2ε hpow_nn
        _ = (4 * ε * (1 - ε)) ^ k := one_mul _
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow_le
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))) hcalc)

/-- **Majority-Vote Error Amplification for Functional-or-Vacuous Promise Relations
(`randDT_rel_promise_majority_amplify`):**
For any relation `R : Assignment n → Bool → Prop` satisfying the promise dichotomy at every input
`z`, repeating a depth-`d` randomized decision tree with error `≤ ε < 1/2` independently
`2 * k + 1` times and taking majority yields `HasRandRelDTDepth R ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * d)`. -/
theorem randDT_rel_promise_majority_amplify {n : Nat} {R : Assignment n → Bool → Prop}
    (hprom : ∀ z : Assignment n,
      (∀ b : Bool, R z b) ∨ ∃ b₀ : Bool, ∀ b : Bool, R z b ↔ b = b₀)
    {ε : ℝ} {d : Nat} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2)
    (hdt : HasRandRelDTDepth R ε d) (k : Nat) :
    HasRandRelDTDepth R ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * d) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let Tmaj : RandDT n Bool :=
    (FinDist.iidList (2 * k + 1) T).map PNP.RandomizedQueryAndCommCore.majorityDT
  refine ⟨Tmaj, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all Tmaj _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen := iidList_length' T (2 * k + 1) e₀ he₀
    have hmem : ∀ t ∈ e₀.2, dtDepth t ≤ d := fun t ht => by
      obtain ⟨w, hw⟩ := iidList_mem' T (2 * k + 1) e₀ he₀ t ht
      exact Nat.le_trans (T.dtDepth_le_depth (w, t) hw) hTdep
    rw [← hlen]
    exact PNP.RandomizedQueryAndCommCore.majorityDT_depth_le d e₀.2 hmem
  · rcases hprom z with hvac | ⟨b₀, hfn⟩
    · have h0 : Tmaj.relErrProb R z = 0 := by
        dsimp only [RandDT.relErrProb]
        have hcon : Tmaj.expect (fun t => if R z (t.eval z) then (0 : ℝ) else 1) =
            Tmaj.expect (fun _ => 0) := Tmaj.expect_congr fun e _ => by simp [hvac (e.2.eval z)]
        rw [hcon, Tmaj.expect_const]
      rw [h0]
      exact pow_nonneg (by nlinarith) k
    · dsimp only [RandDT.relErrProb, Tmaj]
      rw [FinDist.expect_map]
      let fail : QueryDT n Bool → Bool := fun t => decide (t.eval z ≠ b₀)
      have hprob : T.prob fail ≤ ε := by
        have hrew : T.prob fail = T.relErrProb R z := by
          dsimp only [FinDist.prob, RandDT.relErrProb, fail]
          exact T.expect_congr fun e _ => by
            by_cases h : e.2.eval z = b₀
            · simp [h, (hfn b₀).mpr rfl]
            · have hn : ¬ R z (e.2.eval z) := fun hr => h ((hfn _).mp hr)
              simp [h, hn]
        rw [hrew]
        exact hTerr z
      have hcomp : ∀ e ∈ (FinDist.iidList (2 * k + 1) T).entries,
          (if R z ((PNP.RandomizedQueryAndCommCore.majorityDT e.2).eval z) then (0 : ℝ) else 1) ≤
            if k + 1 ≤ (e.2.filter fail).length then 1 else 0 := by
        intro e he
        have hlen := iidList_length' T (2 * k + 1) e he
        have hpart : (e.2.filter fun t => t.eval z).length +
            (e.2.filter fun t => !t.eval z).length = 2 * k + 1 := by
          rw [← hlen]; clear * -
          induction e.2 with
          | nil => simp
          | cons t ts ih =>
              simp only [List.filter_cons, List.length_cons]
              cases t.eval z <;> simp <;> omega
        by_cases hfail : k + 1 ≤ (e.2.filter fail).length
        · simp only [hfail, ↓reduceIte]
          split <;> norm_num
        · simp only [hfail, ↓reduceIte]
          have hok : (PNP.RandomizedQueryAndCommCore.majorityDT e.2).eval z = b₀ := by
            rw [PNP.RandomizedQueryAndCommCore.majorityDT_eval, hlen]
            cases hb₀ : b₀ with
            | true =>
                have hfeq : e.2.filter fail = e.2.filter fun t => !t.eval z :=
                  List.filter_congr fun t _ => by
                    dsimp only [fail]; rw [hb₀]; cases t.eval z <;> decide
                rw [hfeq] at hfail
                exact decide_eq_true (by omega)
            | false =>
                have hfeq : e.2.filter fail = e.2.filter fun t => t.eval z :=
                  List.filter_congr fun t _ => by
                    dsimp only [fail]; rw [hb₀]; cases t.eval z <;> decide
                rw [hfeq] at hfail
                exact decide_eq_false (by omega)
          have hrok : R z ((PNP.RandomizedQueryAndCommCore.majorityDT e.2).eval z) :=
            (hfn _).mpr hok
          simp [hrok]
      refine le_trans ?_ (chernoff_majority_bound' T fail hε0 hεhalf hprob k)
      exact FinDist.expect_le_expect _ fun e he => hcomp e he

/-- Specialization of `randDT_rel_promise_majority_amplify` to any `f : PromiseBool n`. -/
theorem randDT_promise_majority_amplify {n : Nat} (f : PromiseBool n) {ε : ℝ} {d : Nat}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2)
    (hdt : HasPromiseRandDTDepth f ε d) (k : Nat) :
    HasPromiseRandDTDepth f ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * d) :=
  randDT_rel_promise_majority_amplify f.promiseRel_dichotomy hε0 hεhalf hdt k

/-! ## Section 5: Finite-Horizon Drunkard's Walk (`Lemma 14`) & `Theorem 2` (`BPP*(Or_n) ≤ 30n`) -/

/-- Exact `3`-fold majority flip probability `3 p^2 (1 - p) + p^3` fails to beat `1/4` at
`p = 1/3` (`7/27 > 1/4`), whereas `5`-fold majority achieves `17/81 ≤ 1/4`. -/
theorem maj3_fails_quarter_and_maj5_eq :
    (3 * (1 / 3 : ℚ) ^ 2 * (1 - 1 / 3) + (1 / 3 : ℚ) ^ 3 = 7 / 27 ∧ (1 / 4 : ℚ) < 7 / 27) ∧
    (10 * (1 / 3 : ℚ) ^ 3 * (1 - 1 / 3) ^ 2 + 5 * (1 / 3 : ℚ) ^ 4 * (1 - 1 / 3) + (1 / 3 : ℚ) ^ 5 =
      17 / 81 ∧ (17 / 81 : ℚ) ≤ 1 / 4) := by
  constructor <;> constructor <;> norm_num

/-- Boolean `5`-input majority gate. -/
def maj5Bool (b₁ b₂ b₃ b₄ b₅ : Bool) : Bool :=
  decide (3 ≤ (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) +
    (if b₄ then 1 else 0) + (if b₅ then 1 else 0))

/-- Build a `5`-fold repeated-query tree on coordinate `i : Fin n`, feeding the majority output
into continuation `k : Bool → QueryDT n Bool`. -/
def maj5Query {n : Nat} (i : Fin n) (k : Bool → QueryDT n Bool) : QueryDT n Bool :=
  .branch i fun b₁ => .branch i fun b₂ => .branch i fun b₃ =>
    .branch i fun b₄ => .branch i fun b₅ => k (maj5Bool b₁ b₂ b₃ b₄ b₅)

/-- Depth of `maj5Query i k` is at most `5 + max (dtDepth (k false)) (dtDepth (k true))`. -/
theorem maj5Query_depth_le {n : Nat} (i : Fin n) (k : Bool → QueryDT n Bool) :
    dtDepth (maj5Query i k) ≤ 5 + max (dtDepth (k false)) (dtDepth (k true)) := by
  let M := max (dtDepth (k false)) (dtDepth (k true))
  have hleaf : ∀ b₁ b₂ b₃ b₄ b₅ : Bool,
      dtDepth (k (maj5Bool b₁ b₂ b₃ b₄ b₅)) ≤ M := fun b₁ b₂ b₃ b₄ b₅ => by
    cases maj5Bool b₁ b₂ b₃ b₄ b₅
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have h4 : ∀ b₁ b₂ b₃ b₄ : Bool,
      dtDepth (.branch i fun b₅ => k (maj5Bool b₁ b₂ b₃ b₄ b₅)) ≤ M + 1 := fun b₁ b₂ b₃ b₄ =>
    Nat.add_le_add_right (max_le (hleaf b₁ b₂ b₃ b₄ false) (hleaf b₁ b₂ b₃ b₄ true)) 1
  have h3 : ∀ b₁ b₂ b₃ : Bool,
      dtDepth (.branch i fun b₄ => .branch i fun b₅ => k (maj5Bool b₁ b₂ b₃ b₄ b₅)) ≤ M + 2 :=
    fun b₁ b₂ b₃ =>
      Nat.add_le_add_right (max_le (h4 b₁ b₂ b₃ false) (h4 b₁ b₂ b₃ true)) 1
  have h2 : ∀ b₁ b₂ : Bool,
      dtDepth (.branch i fun b₃ => .branch i fun b₄ => .branch i fun b₅ =>
        k (maj5Bool b₁ b₂ b₃ b₄ b₅)) ≤ M + 3 := fun b₁ b₂ =>
    Nat.add_le_add_right (max_le (h3 b₁ b₂ false) (h3 b₁ b₂ true)) 1
  have h1 : ∀ b₁ : Bool,
      dtDepth (.branch i fun b₂ => .branch i fun b₃ => .branch i fun b₄ => .branch i fun b₅ =>
        k (maj5Bool b₁ b₂ b₃ b₄ b₅)) ≤ M + 4 := fun b₁ =>
    Nat.add_le_add_right (max_le (h2 b₁ false) (h2 b₁ true)) 1
  have h0 : dtDepth (maj5Query i k) ≤ M + 5 :=
    Nat.add_le_add_right (max_le (h1 false) (h1 true)) 1
  omega

/-- Exact `maj5` output-`1` probability polynomial `P₅(q) = 10 q^3 (1-q)^2 + 5 q^4 (1-q) + q^5`. -/
def maj5Prob (q : ℝ) : ℝ :=
  10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) + q ^ 5

private def bern1 (q : ℝ) (f : Bool → ℝ) : ℝ :=
  (1 - q) * f false + q * f true

private theorem bern1_mono_q {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) {f : Bool → ℝ}
    (hf : f false ≤ f true) : bern1 q₁ f ≤ bern1 q₂ f := by
  dsimp only [bern1]
  nlinarith

private theorem bern1_mono_f {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f₁ f₂ : Bool → ℝ}
    (hf : ∀ b, f₁ b ≤ f₂ b) : bern1 q f₁ ≤ bern1 q f₂ := by
  dsimp only [bern1]
  have h1 := mul_le_mul_of_nonneg_left (hf false) (by linarith : 0 ≤ 1 - q)
  have h2 := mul_le_mul_of_nonneg_left (hf true) hq0
  linarith

private theorem bool_le_ite_one_zero {a b : Bool} (h : a = false ∨ b = true) :
    (if a then (1 : ℝ) else 0) ≤ if b then 1 else 0 := by
  rcases h with rfl | rfl <;> [cases b; cases a] <;> norm_num

private theorem maj5Bool_mono_5 (b₁ b₂ b₃ b₄ : Bool) :
    (if maj5Bool b₁ b₂ b₃ b₄ false then (1 : ℝ) else 0) ≤
      if maj5Bool b₁ b₂ b₃ b₄ true then 1 else 0 :=
  bool_le_ite_one_zero (by cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide)

private theorem maj5Bool_mono_4 (b₁ b₂ b₃ b₅ : Bool) :
    (if maj5Bool b₁ b₂ b₃ false b₅ then (1 : ℝ) else 0) ≤
      if maj5Bool b₁ b₂ b₃ true b₅ then 1 else 0 :=
  bool_le_ite_one_zero (by cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₅ <;> decide)

private theorem maj5Bool_mono_3 (b₁ b₂ b₄ b₅ : Bool) :
    (if maj5Bool b₁ b₂ false b₄ b₅ then (1 : ℝ) else 0) ≤
      if maj5Bool b₁ b₂ true b₄ b₅ then 1 else 0 :=
  bool_le_ite_one_zero (by cases b₁ <;> cases b₂ <;> cases b₄ <;> cases b₅ <;> decide)

private theorem maj5Bool_mono_2 (b₁ b₃ b₄ b₅ : Bool) :
    (if maj5Bool b₁ false b₃ b₄ b₅ then (1 : ℝ) else 0) ≤
      if maj5Bool b₁ true b₃ b₄ b₅ then 1 else 0 :=
  bool_le_ite_one_zero (by cases b₁ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide)

private theorem maj5Bool_mono_1 (b₂ b₃ b₄ b₅ : Bool) :
    (if maj5Bool false b₂ b₃ b₄ b₅ then (1 : ℝ) else 0) ≤
      if maj5Bool true b₂ b₃ b₄ b₅ then 1 else 0 :=
  bool_le_ite_one_zero (by cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide)

private theorem maj5Bool_eq_expr (b₁ b₂ b₃ b₄ b₅ : Bool) :
    maj5Bool b₁ b₂ b₃ b₄ b₅ =
      ((b₁ && b₂ && (b₃ || b₄ || b₅)) ||
        ((b₁ || b₂) && ((b₃ && b₄) || ((b₃ || b₄) && b₅))) || (b₃ && b₄ && b₅)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> rfl

private theorem maj5Prob_eq_bern (q : ℝ) :
    maj5Prob q = bern1 q fun b₁ => bern1 q fun b₂ => bern1 q fun b₃ =>
      bern1 q fun b₄ => bern1 q fun b₅ => if maj5Bool b₁ b₂ b₃ b₄ b₅ then 1 else 0 := by
  dsimp only [maj5Prob, bern1]
  simp only [maj5Bool_eq_expr]
  simp
  ring

/-- Monotonicity of `maj5Prob` on `[0, 1]`: if `0 ≤ q₁ ≤ q₂ ≤ 1`, then
`maj5Prob q₁ ≤ maj5Prob q₂`. -/
theorem maj5Prob_mono {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    maj5Prob q₁ ≤ maj5Prob q₂ := by
  have hq₁1 : q₁ ≤ 1 := le_trans hq₁₂ hq₂
  have hq₂0 : 0 ≤ q₂ := le_trans hq₁ hq₁₂
  rw [maj5Prob_eq_bern q₁, maj5Prob_eq_bern q₂]
  let f : Bool → Bool → Bool → Bool → Bool → ℝ :=
    fun b₁ b₂ b₃ b₄ b₅ => if maj5Bool b₁ b₂ b₃ b₄ b₅ then 1 else 0
  have s5 : ∀ b₁ b₂ b₃ b₄, bern1 q₁ (f b₁ b₂ b₃ b₄) ≤ bern1 q₂ (f b₁ b₂ b₃ b₄) :=
    fun b₁ b₂ b₃ b₄ => bern1_mono_q hq₁₂ (maj5Bool_mono_5 b₁ b₂ b₃ b₄)
  have s4 : ∀ b₁ b₂ b₃,
      bern1 q₁ (fun b₄ => bern1 q₁ (f b₁ b₂ b₃ b₄)) ≤
      bern1 q₂ (fun b₄ => bern1 q₂ (f b₁ b₂ b₃ b₄)) := fun b₁ b₂ b₃ =>
    le_trans (bern1_mono_f hq₁ hq₁1 fun b₄ => s5 b₁ b₂ b₃ b₄)
      (bern1_mono_q hq₁₂ (bern1_mono_f hq₂0 hq₂ fun b₅ => maj5Bool_mono_4 b₁ b₂ b₃ b₅))
  have s3 : ∀ b₁ b₂,
      bern1 q₁ (fun b₃ => bern1 q₁ (fun b₄ => bern1 q₁ (f b₁ b₂ b₃ b₄))) ≤
      bern1 q₂ (fun b₃ => bern1 q₂ (fun b₄ => bern1 q₂ (f b₁ b₂ b₃ b₄))) := fun b₁ b₂ =>
    le_trans (bern1_mono_f hq₁ hq₁1 fun b₃ => s4 b₁ b₂ b₃)
      (bern1_mono_q hq₁₂ (bern1_mono_f hq₂0 hq₂ fun b₄ =>
        bern1_mono_f hq₂0 hq₂ fun b₅ => maj5Bool_mono_3 b₁ b₂ b₄ b₅))
  have s2 : ∀ b₁,
      bern1 q₁ (fun b₂ => bern1 q₁ (fun b₃ => bern1 q₁ (fun b₄ => bern1 q₁ (f b₁ b₂ b₃ b₄)))) ≤
      bern1 q₂ (fun b₂ => bern1 q₂ (fun b₃ => bern1 q₂ (fun b₄ => bern1 q₂ (f b₁ b₂ b₃ b₄)))) :=
    fun b₁ =>
      le_trans (bern1_mono_f hq₁ hq₁1 fun b₂ => s3 b₁ b₂)
        (bern1_mono_q hq₁₂ (bern1_mono_f hq₂0 hq₂ fun b₃ =>
          bern1_mono_f hq₂0 hq₂ fun b₄ => bern1_mono_f hq₂0 hq₂ fun b₅ =>
            maj5Bool_mono_2 b₁ b₃ b₄ b₅))
  exact le_trans (bern1_mono_f hq₁ hq₁1 fun b₁ => s2 b₁)
    (bern1_mono_q hq₁₂ (bern1_mono_f hq₂0 hq₂ fun b₂ =>
      bern1_mono_f hq₂0 hq₂ fun b₃ => bern1_mono_f hq₂0 hq₂ fun b₄ =>
        bern1_mono_f hq₂0 hq₂ fun b₅ => maj5Bool_mono_1 b₂ b₃ b₄ b₅))

/-- Five-fold majority error bound: for any `0 ≤ p ≤ 1 / 3`, `maj5Prob p ≤ 17 / 81 ≤ 1 / 4`. -/
theorem maj5Prob_le_quarter {p : ℝ} (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 3) :
    maj5Prob p ≤ 1 / 4 := by
  have h1 : maj5Prob p ≤ maj5Prob (1 / 3) := maj5Prob_mono hp0 hp13 (by norm_num)
  have h2 : maj5Prob (1 / 3) = 17 / 81 := by dsimp only [maj5Prob]; norm_num
  linarith

/-- Symmetry identity `maj5Prob (1 - q) = 1 - maj5Prob q`. -/
theorem maj5Prob_one_sub (q : ℝ) : maj5Prob (1 - q) = 1 - maj5Prob q := by
  dsimp only [maj5Prob]
  ring

private theorem dtNoisyExpect_five {n : Nat} {α : Type} (ν : Fin n → ℝ)
    (y : Assignment n) (g : α → ℝ) (i : Fin n) (h : Bool → Bool → Bool → Bool → Bool → QueryDT n α) :
    dtNoisyExpect ν y g (PNP.QueryTFNP.QueryDT.branch i fun b₁ =>
      .branch i fun b₂ => .branch i fun b₃ =>
      .branch i fun b₄ => .branch i fun b₅ => h b₁ b₂ b₃ b₄ b₅) =
      bern1 (if y i then 1 - ν i else ν i) fun b₁ =>
      bern1 (if y i then 1 - ν i else ν i) fun b₂ =>
      bern1 (if y i then 1 - ν i else ν i) fun b₃ =>
      bern1 (if y i then 1 - ν i else ν i) fun b₄ =>
      bern1 (if y i then 1 - ν i else ν i) fun b₅ =>
        dtNoisyExpect ν y g (h b₁ b₂ b₃ b₄ b₅) := by
  have hb : ∀ k : Bool → QueryDT n α,
      dtNoisyExpect ν y g (PNP.QueryTFNP.QueryDT.branch i k) =
        bern1 (if y i then 1 - ν i else ν i) fun b => dtNoisyExpect ν y g (k b) := by
    intro k
    dsimp only [dtNoisyExpect, bern1]
    cases y i <;> (simp; try ring)
  rw [hb]
  congr 1; funext b₁; rw [hb]
  congr 1; funext b₂; rw [hb]
  congr 1; funext b₃; rw [hb]
  congr 1; funext b₄; rw [hb]

/-- Exact noisy expectation formula for `maj5Query i k`. -/
theorem maj5Query_dtNoisyExpect {n : Nat} (ν : Fin n → ℝ) (y : Assignment n)
    (g : Bool → ℝ) (i : Fin n) (k : Bool → QueryDT n Bool) :
    dtNoisyExpect ν y g (maj5Query i k) =
      let pRight := if y i then 1 - maj5Prob (ν i) else maj5Prob (ν i)
      (1 - pRight) * dtNoisyExpect ν y g (k false) + pRight * dtNoisyExpect ν y g (k true) := by
  dsimp only [maj5Query]
  rw [dtNoisyExpect_five]
  let q := if y i then 1 - ν i else ν i
  have hlin : ∀ (b₁ b₂ b₃ b₄ b₅ : Bool),
      dtNoisyExpect ν y g (k (maj5Bool b₁ b₂ b₃ b₄ b₅)) =
        dtNoisyExpect ν y g (k false) +
        (if maj5Bool b₁ b₂ b₃ b₄ b₅ then (1 : ℝ) else 0) *
          (dtNoisyExpect ν y g (k true) - dtNoisyExpect ν y g (k false)) := by
    intro b₁ b₂ b₃ b₄ b₅
    cases maj5Bool b₁ b₂ b₃ b₄ b₅ <;> simp
  have hpull : ∀ (c d : ℝ) (f : Bool → ℝ),
      bern1 q (fun b => c + f b * d) = c + bern1 q f * d := by
    intro c d f
    dsimp only [bern1]
    ring
  have hpull5 :
      (bern1 q fun b₁ => bern1 q fun b₂ => bern1 q fun b₃ => bern1 q fun b₄ => bern1 q fun b₅ =>
        dtNoisyExpect ν y g (k (maj5Bool b₁ b₂ b₃ b₄ b₅))) =
      dtNoisyExpect ν y g (k false) +
        (bern1 q fun b₁ => bern1 q fun b₂ => bern1 q fun b₃ => bern1 q fun b₄ =>
          bern1 q fun b₅ => if maj5Bool b₁ b₂ b₃ b₄ b₅ then 1 else 0) *
          (dtNoisyExpect ν y g (k true) - dtNoisyExpect ν y g (k false)) := by
    simp_rw [hlin, hpull]
  rw [hpull5, ← maj5Prob_eq_bern q]
  have hqeq : maj5Prob q = if y i then 1 - maj5Prob (ν i) else maj5Prob (ν i) := by
    dsimp only [q]
    cases y i <;> simp [maj5Prob_one_sub]
  rw [hqeq]
  ring

/-- **`Lemma 14(i)` (Finite-Horizon Drunkard's Walk Truncated Expectation):**
For a random walk on `ℤ` starting at `bal : Nat` that moves right (`+1`) with probability `p < 1/2`
and left (`-1`) with probability `1 - p`, the `K`-step truncated expected hitting time of `-1`
(`walkSteps p bal K`) satisfies `walkSteps p bal K ≤ (bal + 1) / (1 - 2 * p)` for every `K`. -/
def walkSteps (p : ℝ) : Nat → Nat → ℝ
  | _, 0 => 0
  | 0, K + 1 => 1 + p * walkSteps p 1 K
  | b + 1, K + 1 => 1 + (1 - p) * walkSteps p b K + p * walkSteps p (b + 2) K

/-- Proof of finite-horizon `Lemma 14(i)` (`walkSteps p bal K ≤ (bal + 1) / (1 - 2 * p)`). -/
theorem lemma14_part1_finite_horizon {p : ℝ} (hp0 : 0 ≤ p) (hphalf : p < 1 / 2) :
    ∀ (K bal : Nat), walkSteps p bal K ≤ ((bal + 1 : Nat) : ℝ) / (1 - 2 * p)
  | 0, bal => by
      dsimp only [walkSteps]
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  | K + 1, 0 => by
      dsimp only [walkSteps]
      have ih := lemma14_part1_finite_horizon hp0 hphalf K 1
      have hpos : 0 < 1 - 2 * p := by linarith
      have h1 : 1 + p * walkSteps p 1 K ≤ 1 + p * (((1 + 1 : Nat) : ℝ) / (1 - 2 * p)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih hp0) 1
      have hinv : (1 - 2 * p) * (1 - 2 * p)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
      have hid : 1 + p * (((1 + 1 : Nat) : ℝ) / (1 - 2 * p)) =
          ((0 + 1 : Nat) : ℝ) / (1 - 2 * p) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc 1 + p * (((1 + 1 : Nat) : ℝ) * (1 - 2 * p)⁻¹)
            = (1 - 2 * p) * (1 - 2 * p)⁻¹ + 2 * p * (1 - 2 * p)⁻¹ := by
                rw [hinv]; push_cast; ring
          _ = ((0 + 1 : Nat) : ℝ) * (1 - 2 * p)⁻¹ := by
                push_cast; ring
      exact le_trans h1 (le_of_eq hid)
  | K + 1, b + 1 => by
      dsimp only [walkSteps]
      have ihL := lemma14_part1_finite_horizon hp0 hphalf K b
      have ihR := lemma14_part1_finite_horizon hp0 hphalf K (b + 2)
      have h1mp : 0 ≤ 1 - p := by linarith
      have hpos : 0 < 1 - 2 * p := by linarith
      have h1 : 1 + (1 - p) * walkSteps p b K + p * walkSteps p (b + 2) K ≤
          1 + (1 - p) * (((b + 1 : Nat) : ℝ) / (1 - 2 * p)) +
            p * (((b + 2 + 1 : Nat) : ℝ) / (1 - 2 * p)) := by
        have ha := mul_le_mul_of_nonneg_left ihL h1mp
        have hb := mul_le_mul_of_nonneg_left ihR hp0
        linarith
      have hinv : (1 - 2 * p) * (1 - 2 * p)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
      have hid : 1 + (1 - p) * (((b + 1 : Nat) : ℝ) / (1 - 2 * p)) +
          p * (((b + 2 + 1 : Nat) : ℝ) / (1 - 2 * p)) =
          ((b + 1 + 1 : Nat) : ℝ) / (1 - 2 * p) := by
        simp only [div_eq_mul_inv]
        calc 1 + (1 - p) * (((b + 1 : Nat) : ℝ) * (1 - 2 * p)⁻¹) +
              p * (((b + 2 + 1 : Nat) : ℝ) * (1 - 2 * p)⁻¹)
            = (1 - 2 * p) * (1 - 2 * p)⁻¹ + (1 - p) * ((b : ℝ) + 1) * (1 - 2 * p)⁻¹ +
                p * ((b : ℝ) + 3) * (1 - 2 * p)⁻¹ := by
                rw [hinv]; push_cast; ring
          _ = ((b + 1 + 1 : Nat) : ℝ) * (1 - 2 * p)⁻¹ := by
                push_cast; ring
      exact le_trans h1 (le_of_eq hid)

/-- **`Lemma 14(ii)` (Finite-Horizon Drunkard's Walk Hitting Probability):**
Probability `hitProb p bal K` that the walk starting at `bal : Nat` reaches `-1` within `K` steps. -/
def hitProb (p : ℝ) : Nat → Nat → ℝ
  | _, 0 => 0
  | 0, K + 1 => (1 - p) + p * hitProb p 1 K
  | b + 1, K + 1 => (1 - p) * hitProb p b K + p * hitProb p (b + 2) K

/-- Proof of finite-horizon `Lemma 14(ii)`: for `1 / 2 < p ≤ 1`,
`hitProb p bal K ≤ ((1 - p) / p) ^ (bal + 1)` for every `K` and `bal`. -/
theorem lemma14_part2_finite_horizon {p : ℝ} (hphalf : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∀ (K bal : Nat), hitProb p bal K ≤ ((1 - p) / p) ^ (bal + 1)
  | 0, bal => by
      dsimp only [hitProb]
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  | K + 1, 0 => by
      dsimp only [hitProb]
      have ih := lemma14_part2_finite_horizon hphalf hp1 K 1
      have hp0 : 0 < p := by linarith
      have hp_inv : p * p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp0)
      have h1 : (1 - p) + p * hitProb p 1 K ≤ (1 - p) + p * ((1 - p) / p) ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih (le_of_lt hp0)) _
      have hid : (1 - p) + p * ((1 - p) / p) ^ 2 = ((1 - p) / p) ^ 1 := by
        rw [pow_one, div_eq_mul_inv]
        calc (1 - p) + p * ((1 - p) * p⁻¹) ^ 2
            = (1 - p) + (p * p⁻¹) * (1 - p) ^ 2 * p⁻¹ := by ring
          _ = (1 - p) * (p * p⁻¹) + (1 - p) ^ 2 * p⁻¹ := by rw [hp_inv]; ring
          _ = (1 - p) * p⁻¹ := by ring
      exact le_trans h1 (le_of_eq hid)
  | K + 1, b + 1 => by
      dsimp only [hitProb]
      have ihL := lemma14_part2_finite_horizon hphalf hp1 K b
      have ihR := lemma14_part2_finite_horizon hphalf hp1 K (b + 2)
      have hp0 : 0 < p := by linarith
      have hp_inv : p * p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp0)
      have h1mp : 0 ≤ 1 - p := by linarith
      have h1 : (1 - p) * hitProb p b K + p * hitProb p (b + 2) K ≤
          (1 - p) * ((1 - p) / p) ^ (b + 1) + p * ((1 - p) / p) ^ (b + 3) := by
        have ha := mul_le_mul_of_nonneg_left ihL h1mp
        have hb := mul_le_mul_of_nonneg_left ihR (le_of_lt hp0)
        linarith
      have hquad : (1 - p) + p * ((1 - p) / p) ^ 2 = (1 - p) / p := by
        rw [div_eq_mul_inv]
        calc (1 - p) + p * ((1 - p) * p⁻¹) ^ 2
            = (1 - p) + (p * p⁻¹) * (1 - p) ^ 2 * p⁻¹ := by ring
          _ = (1 - p) * (p * p⁻¹) + (1 - p) ^ 2 * p⁻¹ := by rw [hp_inv]; ring
          _ = (1 - p) * p⁻¹ := by ring
      have hid : (1 - p) * ((1 - p) / p) ^ (b + 1) + p * ((1 - p) / p) ^ (b + 3) =
          ((1 - p) / p) ^ (b + 2) := by
        calc (1 - p) * ((1 - p) / p) ^ (b + 1) + p * ((1 - p) / p) ^ (b + 3)
            = ((1 - p) + p * ((1 - p) / p) ^ 2) * ((1 - p) / p) ^ (b + 1) := by
                rw [show b + 3 = (b + 1) + 2 from rfl, pow_add]; ring
          _ = ((1 - p) / p) * ((1 - p) / p) ^ (b + 1) := by rw [hquad]
          _ = ((1 - p) / p) ^ (b + 2) := by rw [← pow_succ']
      exact le_trans h1 (le_of_eq hid)

/-- Finite-horizon recursive bound `q_{k+1} ≤ (1 - p) + p · q_k^2 ≤ (1 - p) / p` from
Appendix A of BGKW '20 (`hitProb p 0 K`). -/
theorem lemma14_part2_q_step {p : ℝ} (hphalf : 1 / 2 < p) (hp1 : p ≤ 1) (K : Nat) :
    hitProb p 0 (K + 1) ≤ (1 - p) + p * (hitProb p 0 K) ^ 2 ∨
      hitProb p 0 (K + 1) ≤ (1 - p) / p := by
  have h := lemma14_part2_finite_horizon hphalf hp1 (K + 1) 0
  simp only [Nat.zero_add, pow_one] at h
  exact Or.inr h

/-- Deterministic `5`-amplified Drunkard's Walk query tree for noisy `Or_n`: scans coordinates
`i = 0, ..., n - 1`, repeating each `5`-fold majority macro-query until observing more `0`s than
`1`s (`bal` hits `-1`), halting with output `true` if `rem = 6 * n` macro-steps are exhausted. -/
def orLoopDT (n : Nat) (i bal : Nat) : Nat → QueryDT n Bool
  | 0 => if i < n then .leaf true else .leaf false
  | rem + 1 =>
      if hi : i < n then
        maj5Query ⟨i, hi⟩ fun b =>
          if b then orLoopDT n i (bal + 1) rem
          else if bal = 0 then orLoopDT n (i + 1) 0 rem
          else orLoopDT n i (bal - 1) rem
      else
        .leaf false

/-- Worst-case query depth of `orLoopDT n i bal rem` is at most `5 * rem`. -/
theorem orLoopDT_depth_le (n : Nat) :
    ∀ (rem i bal : Nat), dtDepth (orLoopDT n i bal rem) ≤ 5 * rem
  | 0, i, _ => by
      dsimp only [orLoopDT]
      split <;> simp [dtDepth]
  | rem + 1, i, bal => by
      dsimp only [orLoopDT]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        have hT := orLoopDT_depth_le n rem i (bal + 1)
        have hF : dtDepth (if bal = 0 then orLoopDT n (i + 1) 0 rem
            else orLoopDT n i (bal - 1) rem) ≤ 5 * rem := by
          split
          · exact orLoopDT_depth_le n rem (i + 1) 0
          · exact orLoopDT_depth_le n rem i (bal - 1)
        have hmaj := maj5Query_depth_le ⟨i, hi⟩ fun b =>
          if b then orLoopDT n i (bal + 1) rem
          else if bal = 0 then orLoopDT n (i + 1) 0 rem
          else orLoopDT n i (bal - 1) rem
        simp only [Bool.false_eq_true, ↓reduceIte] at hmaj
        have hmax := max_le hF hT
        omega
      · simp only [hi, ↓reduceDIte, dtDepth]
        omega

private def orLoopSteps (n : Nat) (ν : Fin n → ℝ) (y : Assignment n) :
    Nat → Nat → Nat → ℝ
  | 0, _, _ => 0
  | rem + 1, i, bal =>
      if hi : i < n then
        let pRight := if y ⟨i, hi⟩ then 1 - maj5Prob (ν ⟨i, hi⟩) else maj5Prob (ν ⟨i, hi⟩)
        1 + pRight * orLoopSteps n ν y rem i (bal + 1) +
          (1 - pRight) * (if bal = 0 then orLoopSteps n ν y rem (i + 1) 0
            else orLoopSteps n ν y rem i (bal - 1))
      else 0

private theorem orLoopDT_true_mul_le_steps (n : Nat) (ν : Fin n → ℝ)
    (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1 / 3) (y : Assignment n) :
    ∀ (rem i bal : Nat),
      (rem : ℝ) * dtNoisyExpect ν y (fun b => if b then 1 else 0) (orLoopDT n i bal rem) ≤
        orLoopSteps n ν y rem i bal
  | 0, i, bal => by
      simp only [Nat.cast_zero, zero_mul, orLoopSteps, le_refl]
  | rem + 1, i, bal => by
      dsimp only [orLoopDT, orLoopSteps]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        rw [maj5Query_dtNoisyExpect]
        simp only [Bool.false_eq_true, ↓reduceIte]
        let pRight := if y ⟨i, hi⟩ then 1 - maj5Prob (ν ⟨i, hi⟩) else maj5Prob (ν ⟨i, hi⟩)
        have hp0 : 0 ≤ pRight := by
          obtain ⟨h0, h13⟩ := hν ⟨i, hi⟩
          have hm1 : maj5Prob (ν ⟨i, hi⟩) ≤ 1 :=
            le_trans (maj5Prob_le_quarter h0 h13) (by norm_num)
          have hm0 : 0 ≤ maj5Prob (ν ⟨i, hi⟩) := by
            have := maj5Prob_mono (by norm_num : (0 : ℝ) ≤ 0) h0 (by linarith)
            have hz : maj5Prob 0 = 0 := by dsimp only [maj5Prob]; norm_num
            linarith
          dsimp only [pRight]
          cases y ⟨i, hi⟩ <;> simp <;> linarith
        have hp1 : pRight ≤ 1 := by
          obtain ⟨h0, h13⟩ := hν ⟨i, hi⟩
          have hm1 : maj5Prob (ν ⟨i, hi⟩) ≤ 1 :=
            le_trans (maj5Prob_le_quarter h0 h13) (by norm_num)
          have hm0 : 0 ≤ maj5Prob (ν ⟨i, hi⟩) := by
            have := maj5Prob_mono (by norm_num : (0 : ℝ) ≤ 0) h0 (by linarith)
            have hz : maj5Prob 0 = 0 := by dsimp only [maj5Prob]; norm_num
            linarith
          dsimp only [pRight]
          cases y ⟨i, hi⟩ <;> simp <;> linarith
        have h1mp : 0 ≤ 1 - pRight := by linarith
        have hT := orLoopDT_true_mul_le_steps n ν hν y rem i (bal + 1)
        have hF : (rem : ℝ) * dtNoisyExpect ν y (fun b => if b then 1 else 0)
            (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) ≤
            (if bal = 0 then orLoopSteps n ν y rem (i + 1) 0
              else orLoopSteps n ν y rem i (bal - 1)) := by
          split
          · exact orLoopDT_true_mul_le_steps n ν hν y rem (i + 1) 0
          · exact orLoopDT_true_mul_le_steps n ν hν y rem i (bal - 1)
        have hbnd : ∀ (i' bal' : Nat),
            dtNoisyExpect ν y (fun b => if b then 1 else 0) (orLoopDT n i' bal' rem) ≤ 1 := by
          intro i' bal'
          have hlo : ∀ b : Bool, (0 : ℝ) ≤ if b then 1 else 0 := fun b => by
            cases b <;> norm_num
          have hhi : ∀ b : Bool, (if b then (1 : ℝ) else 0) ≤ 1 := fun b => by
            cases b <;> norm_num
          exact (dtNoisyExpect_bounds
            (fun j => ⟨(hν j).1, le_trans (hν j).2 (by norm_num)⟩) y
            hlo hhi (orLoopDT n i' bal' rem)).2
        have hbound_mix : (1 - pRight) *
            dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) +
            pRight * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (orLoopDT n i (bal + 1) rem) ≤ 1 := by
          have hbF : dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem
                else orLoopDT n i (bal - 1) rem) ≤ 1 := by
            split <;> exact hbnd _ _
          have hbT := hbnd i (bal + 1)
          nlinarith
        push_cast
        change (↑rem + 1) * ((1 - pRight) *
            dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) +
            pRight * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (orLoopDT n i (bal + 1) rem)) ≤
          1 + pRight * orLoopSteps n ν y rem i (bal + 1) +
            (1 - pRight) * (if bal = 0 then orLoopSteps n ν y rem (i + 1) 0
              else orLoopSteps n ν y rem i (bal - 1))
        have hsplit : ((rem : ℝ) + 1) * ((1 - pRight) *
            dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) +
            pRight * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (orLoopDT n i (bal + 1) rem)) =
            ((1 - pRight) * ((rem : ℝ) * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem)) +
              pRight * ((rem : ℝ) * dtNoisyExpect ν y (fun b => if b then 1 else 0)
                (orLoopDT n i (bal + 1) rem))) +
            ((1 - pRight) * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) +
              pRight * dtNoisyExpect ν y (fun b => if b then 1 else 0)
                (orLoopDT n i (bal + 1) rem)) := by
          ring
        rw [hsplit]
        have hmul1 : (1 - pRight) * ((rem : ℝ) * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem)) ≤
            (1 - pRight) * (if bal = 0 then orLoopSteps n ν y rem (i + 1) 0
              else orLoopSteps n ν y rem i (bal - 1)) := mul_le_mul_of_nonneg_left hF h1mp
        have hmul2 : pRight * ((rem : ℝ) * dtNoisyExpect ν y (fun b => if b then 1 else 0)
              (orLoopDT n i (bal + 1) rem)) ≤
            pRight * orLoopSteps n ν y rem i (bal + 1) := mul_le_mul_of_nonneg_left hT hp0
        linarith
      · simp only [hi, ↓reduceDIte, dtNoisyExpect, Bool.false_eq_true, ↓reduceIte,
          mul_zero, le_refl]

private theorem orLoopSteps_le_potential (n : Nat) (ν : Fin n → ℝ)
    (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1 / 3) (y : Assignment n) (hy0 : ∀ j, y j = false) :
    ∀ (rem i bal : Nat),
      orLoopSteps n ν y rem i bal ≤ if n ≤ i then 0 else ((2 * (n - i + bal) : Nat) : ℝ)
  | 0, i, bal => by
      dsimp only [orLoopSteps]
      split <;> [exact le_rfl; exact Nat.cast_nonneg _]
  | rem + 1, i, bal => by
      dsimp only [orLoopSteps]
      by_cases hi : i < n
      · have hnot : ¬ (n ≤ i) := by omega
        simp only [hi, ↓reduceDIte, hnot, ↓reduceIte]
        have hyi : y ⟨i, hi⟩ = false := hy0 ⟨i, hi⟩
        let pRight := if y ⟨i, hi⟩ then 1 - maj5Prob (ν ⟨i, hi⟩) else maj5Prob (ν ⟨i, hi⟩)
        have hp_le : pRight ≤ 1 / 4 := by
          dsimp only [pRight]
          rw [hyi]
          exact maj5Prob_le_quarter (hν ⟨i, hi⟩).1 (hν ⟨i, hi⟩).2
        have hp_nn : 0 ≤ pRight := by
          dsimp only [pRight]
          rw [hyi]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hm0 := maj5Prob_mono (le_rfl : (0 : ℝ) ≤ 0) (hν ⟨i, hi⟩).1
            (le_trans (hν ⟨i, hi⟩).2 (by norm_num))
          have hz : maj5Prob 0 = 0 := by dsimp only [maj5Prob]; norm_num
          linarith
        have h1mp : 0 ≤ 1 - pRight := by linarith
        have ihT := orLoopSteps_le_potential n ν hν y hy0 rem i (bal + 1)
        simp only [hnot, ↓reduceIte] at ihT
        have ihF : (if bal = 0 then orLoopSteps n ν y rem (i + 1) 0
            else orLoopSteps n ν y rem i (bal - 1)) ≤
            ((2 * (n - i + bal) - 2 : Nat) : ℝ) := by
          by_cases hb0 : bal = 0
          · simp only [hb0, ↓reduceIte]
            have hsub := orLoopSteps_le_potential n ν hν y hy0 rem (i + 1) 0
            by_cases hni : n ≤ i + 1
            · simp only [hni, ↓reduceIte] at hsub
              exact le_trans hsub (Nat.cast_nonneg _)
            · simp only [hni, ↓reduceIte] at hsub
              have heq : 2 * (n - (i + 1) + 0) = 2 * (n - i + 0) - 2 := by omega
              rwa [heq] at hsub
          · simp only [hb0, ↓reduceIte]
            have hsub := orLoopSteps_le_potential n ν hν y hy0 rem i (bal - 1)
            simp only [hnot, ↓reduceIte] at hsub
            have heq : 2 * (n - i + (bal - 1)) = 2 * (n - i + bal) - 2 := by omega
            rwa [heq] at hsub
        have hpos2 : 2 ≤ 2 * (n - i + bal) := by omega
        have hcastT : ((2 * (n - i + (bal + 1)) : Nat) : ℝ) =
            ((2 * (n - i + bal) : Nat) : ℝ) + 2 := by
          have : 2 * (n - i + (bal + 1)) = 2 * (n - i + bal) + 2 := by omega
          rw [this]; push_cast; ring
        have hcastF : ((2 * (n - i + bal) - 2 : Nat) : ℝ) =
            ((2 * (n - i + bal) : Nat) : ℝ) - 2 := by
          rw [Nat.cast_sub hpos2]
          norm_num
        rw [hcastT] at ihT
        rw [hcastF] at ihF
        have hstep : 1 + pRight * (((2 * (n - i + bal) : Nat) : ℝ) + 2) +
            (1 - pRight) * (((2 * (n - i + bal) : Nat) : ℝ) - 2) ≤
            ((2 * (n - i + bal) : Nat) : ℝ) := by
          have hcalc : 1 + pRight * (((2 * (n - i + bal) : Nat) : ℝ) + 2) +
              (1 - pRight) * (((2 * (n - i + bal) : Nat) : ℝ) - 2) =
              ((2 * (n - i + bal) : Nat) : ℝ) + (4 * pRight - 1) := by ring
          linarith
        have hm1 := mul_le_mul_of_nonneg_left ihT hp_nn
        have hm2 := mul_le_mul_of_nonneg_left ihF h1mp
        linarith
      · have hle : n ≤ i := by omega
        simp only [hi, ↓reduceDIte, hle, ↓reduceIte, le_refl]

private theorem orLoopDT_false_le_supermartingale (n : Nat) (ν : Fin n → ℝ)
    (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1 / 3) (y : Assignment n) (i₀ : Fin n) (hyi₀ : y i₀ = true) :
    ∀ (rem i bal : Nat),
      dtNoisyExpect ν y (fun b => if !b then 1 else 0) (orLoopDT n i bal rem) ≤
        if i < i₀.val then (1 / 3 : ℝ)
        else if i = i₀.val then (1 / 3 : ℝ) ^ (bal + 1)
        else 1
  | 0, i, bal => by
      dsimp only [orLoopDT]
      by_cases hi : i < n
      · simp [hi, dtNoisyExpect]
        split_ifs <;> positivity
      · have hgt : i₀.val < i := Nat.lt_of_lt_of_le i₀.isLt (Nat.le_of_not_lt hi)
        have h1 : ¬ (i < i₀.val) := by omega
        have h2 : i ≠ i₀.val := by omega
        simp [hi, dtNoisyExpect, h1, h2]
  | rem + 1, i, bal => by
      dsimp only [orLoopDT]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        rw [maj5Query_dtNoisyExpect]
        simp only [Bool.false_eq_true, ↓reduceIte]
        let pRight := if y ⟨i, hi⟩ then 1 - maj5Prob (ν ⟨i, hi⟩) else maj5Prob (ν ⟨i, hi⟩)
        have hν0 : 0 ≤ maj5Prob (ν ⟨i, hi⟩) := by
          have := maj5Prob_mono (le_rfl : (0 : ℝ) ≤ 0) (hν ⟨i, hi⟩).1
            (le_trans (hν ⟨i, hi⟩).2 (by norm_num))
          have hz : maj5Prob 0 = 0 := by dsimp only [maj5Prob]; norm_num
          linarith
        have hν14 : maj5Prob (ν ⟨i, hi⟩) ≤ 1 / 4 :=
          maj5Prob_le_quarter (hν ⟨i, hi⟩).1 (hν ⟨i, hi⟩).2
        have hp0 : 0 ≤ pRight := by
          dsimp only [pRight]; cases y ⟨i, hi⟩ <;> simp <;> linarith
        have hp1 : pRight ≤ 1 := by
          dsimp only [pRight]; cases y ⟨i, hi⟩ <;> simp <;> linarith
        have h1mp : 0 ≤ 1 - pRight := by linarith
        let Ψ : Nat → Nat → ℝ := fun a b =>
          if a < i₀.val then 1 / 3 else if a = i₀.val then (1 / 3 : ℝ) ^ (b + 1) else 1
        have ihT : dtNoisyExpect ν y (fun b => if !b then 1 else 0) (orLoopDT n i (bal + 1) rem) ≤
            Ψ i (bal + 1) := orLoopDT_false_le_supermartingale n ν hν y i₀ hyi₀ rem i (bal + 1)
        have ihF : dtNoisyExpect ν y (fun b => if !b then 1 else 0)
            (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) ≤
            (if bal = 0 then Ψ (i + 1) 0 else Ψ i (bal - 1)) := by
          split
          · exact orLoopDT_false_le_supermartingale n ν hν y i₀ hyi₀ rem (i + 1) 0
          · exact orLoopDT_false_le_supermartingale n ν hν y i₀ hyi₀ rem i (bal - 1)
        have hmix : (1 - pRight) * (if bal = 0 then Ψ (i + 1) 0 else Ψ i (bal - 1)) +
            pRight * Ψ i (bal + 1) ≤ Ψ i bal := by
          rcases lt_trichotomy i i₀.val with hlt | heq | hgt
          · have h1 : Ψ i (bal + 1) = 1 / 3 := by dsimp only [Ψ]; simp [hlt]
            have h2 : Ψ i bal = 1 / 3 := by dsimp only [Ψ]; simp [hlt]
            have h3 : Ψ (i + 1) 0 = 1 / 3 := by
              dsimp only [Ψ]
              by_cases hlt1 : i + 1 < i₀.val
              · simp [hlt1]
              · have heq1 : i + 1 = i₀.val := by omega
                simp [heq1]
            have h4 : Ψ i (bal - 1) = 1 / 3 := by dsimp only [Ψ]; simp [hlt]
            rw [h1, h2]
            split <;> [rw [h3]; rw [h4]] <;> ring_nf <;> linarith
          · have hlt_i : ¬ (i < i₀.val) := by omega
            have hlt_i1 : ¬ (i + 1 < i₀.val) := by omega
            have hne_i1 : i + 1 ≠ i₀.val := by omega
            have hΨi1 : Ψ (i + 1) 0 = 1 := by dsimp only [Ψ]; simp [hlt_i1, hne_i1]
            have hΨT : Ψ i (bal + 1) = (1 / 3 : ℝ) ^ (bal + 2) := by
              dsimp only [Ψ]; simp [heq]
            have hΨB : Ψ i bal = (1 / 3 : ℝ) ^ (bal + 1) := by
              dsimp only [Ψ]; simp [heq]
            have hfin : (⟨i, hi⟩ : Fin n) = i₀ := Fin.ext heq
            have hν14' : maj5Prob (ν i₀) ≤ 1 / 4 := by rw [← hfin]; exact hν14
            have hpR_ge : 3 / 4 ≤ pRight := by
              dsimp only [pRight]
              rw [hfin, hyi₀]
              simp only [↓reduceIte]
              linarith
            have h1mp_le : 1 - pRight ≤ 1 / 4 := by linarith
            rw [hΨT, hΨB]
            by_cases hb0 : bal = 0
            · subst hb0
              simp only [↓reduceIte, hΨi1, Nat.zero_add, pow_one]
              have hsq : (1 / 3 : ℝ) ^ (0 + 2) = 1 / 9 := by norm_num
              rw [hsq]
              nlinarith
            · simp only [hb0, ↓reduceIte]
              have hΨF : Ψ i (bal - 1) = (1 / 3 : ℝ) ^ bal := by
                have hlt_i₀ : ¬ (i₀.val < i₀.val) := lt_irrefl _
                dsimp only [Ψ]
                rw [heq]
                simp only [hlt_i₀, ↓reduceIte]
                have hbal : bal - 1 + 1 = bal := by omega
                rw [hbal]
              rw [hΨF]
              have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ bal := by positivity
              have h13 : (1 / 3 : ℝ) ^ (bal + 2) = (1 / 9 : ℝ) * (1 / 3 : ℝ) ^ bal := by
                rw [pow_add]; ring
              have h13_b : (1 / 3 : ℝ) ^ (bal + 1) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ bal :=
                pow_succ' (1 / 3 : ℝ) bal
              rw [h13, h13_b]
              have hcoeff : (1 - pRight) * 1 + pRight * (1 / 9 : ℝ) ≤ 1 / 3 := by nlinarith
              calc (1 - pRight) * (1 / 3 : ℝ) ^ bal + pRight * ((1 / 9 : ℝ) * (1 / 3 : ℝ) ^ bal)
                  = ((1 - pRight) * 1 + pRight * (1 / 9 : ℝ)) * (1 / 3 : ℝ) ^ bal := by ring
                _ ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ bal := mul_le_mul_of_nonneg_right hcoeff hpow_nn
          · have hlt_i : ¬ (i < i₀.val) := by omega
            have hne_i : i ≠ i₀.val := by omega
            have hlt_i1 : ¬ (i + 1 < i₀.val) := by omega
            have hne_i1 : i + 1 ≠ i₀.val := by omega
            have hΨi1 : Ψ (i + 1) 0 = 1 := by dsimp only [Ψ]; simp [hlt_i1, hne_i1]
            have hΨT : Ψ i (bal + 1) = 1 := by dsimp only [Ψ]; simp [hlt_i, hne_i]
            have hΨF : Ψ i (bal - 1) = 1 := by dsimp only [Ψ]; simp [hlt_i, hne_i]
            have hΨB : Ψ i bal = 1 := by dsimp only [Ψ]; simp [hlt_i, hne_i]
            rw [hΨT, hΨB]
            split <;> [rw [hΨi1]; rw [hΨF]] <;> linarith
        change (1 - pRight) * _ + pRight * _ ≤ Ψ i bal
        have hmul1 : (1 - pRight) * dtNoisyExpect ν y (fun b => if !b then 1 else 0)
            (if bal = 0 then orLoopDT n (i + 1) 0 rem else orLoopDT n i (bal - 1) rem) ≤
            (1 - pRight) * (if bal = 0 then Ψ (i + 1) 0 else Ψ i (bal - 1)) :=
          mul_le_mul_of_nonneg_left ihF h1mp
        have hmul2 : pRight * dtNoisyExpect ν y (fun b => if !b then 1 else 0)
              (orLoopDT n i (bal + 1) rem) ≤
            pRight * Ψ i (bal + 1) := mul_le_mul_of_nonneg_left ihT hp0
        linarith
      · have hgt : i₀.val < i := Nat.lt_of_lt_of_le i₀.isLt (Nat.le_of_not_lt hi)
        have h1 : ¬ (i < i₀.val) := by omega
        have h2 : i ≠ i₀.val := by omega
        simp [hi, dtNoisyExpect, h1, h2]

/-- **`Theorem 2` (`BPP*(Or_n) ≤ 30 * n`, `[BGKW20-E5]`):**
Using `5`-fold per-query majority amplification (reducing flip probability `≤ 1/3` to
`≤ 17/81 ≤ 1/4`) and a finite-horizon `K = 6 * n` macro-step Drunkard's Walk (`orLoopDT`),
`Or_n` is computed under `2`-sided noise ceiling `1/3` with worst-case error `≤ 1/3` in
at most `30 * n` raw queries. -/
theorem theorem2_bppStar_or_le_30n (n : Nat) :
    HasNoisyRandDTDepth (PromiseBool.ofTotal (orFn n)) (1 / 3) (1 / 3) (30 * n) := by
  let t : QueryDT n Bool := orLoopDT n 0 0 (6 * n)
  refine ⟨FinDist.pure t, ?_, fun y ν _ hν => ?_⟩
  · refine RandDT.depth_le_of_all (FinDist.pure t) (30 * n) fun e he => ?_
    simp only [FinDist.pure, List.mem_singleton] at he
    rw [he]
    dsimp only [t]
    have hdep := orLoopDT_depth_le n (6 * n) 0 0
    omega
  · dsimp only [randNoisyEventProb, randNoisyExpect, PromiseBool.ofTotal]
    rw [FinDist.expect_pure]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : orFn 0 y = false := (orFn_eq_false_iff y).mpr fun i => Fin.elim0 i
      simp [t, orLoopDT, h0, dtNoisyExpect]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      cases hor : orFn n y with
      | false =>
          have hy0 : ∀ j, y j = false := (orFn_eq_false_iff y).mp hor
          have hcongr : dtNoisyExpect ν y (fun b => if b != false then 1 else 0) t =
              dtNoisyExpect ν y (fun b => if b then 1 else 0) t :=
            dtNoisyExpect_congr ν y (fun b => by cases b <;> simp) t
          rw [hcongr]
          have hmul := orLoopDT_true_mul_le_steps n ν hν y (6 * n) 0 0
          have hpot := orLoopSteps_le_potential n ν hν y hy0 (6 * n) 0 0
          have hnot : ¬ (n ≤ 0) := by omega
          simp only [hnot, ↓reduceIte, Nat.sub_zero, Nat.add_zero] at hpot
          have h6n : (0 : ℝ) < (6 * n : Nat) := by positivity
          have hle2n : ((6 * n : Nat) : ℝ) *
              dtNoisyExpect ν y (fun b => if b then 1 else 0) t ≤ ((2 * n : Nat) : ℝ) :=
            le_trans hmul hpot
          have hcast6 : ((6 * n : Nat) : ℝ) = 6 * (n : ℝ) := by push_cast; ring
          have hcast2 : ((2 * n : Nat) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
          rw [hcast6, hcast2] at hle2n
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          nlinarith
      | true =>
          obtain ⟨i₀, hyi₀⟩ := (orFn_eq_true_iff y).mp hor
          have hcongr : dtNoisyExpect ν y (fun b => if b != true then 1 else 0) t =
              dtNoisyExpect ν y (fun b => if !b then 1 else 0) t :=
            dtNoisyExpect_congr ν y (fun b => by cases b <;> simp) t
          rw [hcongr]
          have hsup := orLoopDT_false_le_supermartingale n ν hν y i₀ hyi₀ (6 * n) 0 0
          refine le_trans hsup ?_
          split_ifs
          · norm_num
          · norm_num
          · omega

/-- **`Theorem 2` Composition Corollary (`Or` Never Necessitates Amplification):**
For any `0 < m`, any partial function `g : PromiseBool m`, and any `d_g` with
`HasPromiseRandDTDepth g (1 / 3) d_g`, composing `Or_n ◦ g^n` requires at most
`30 * n * d_g` queries with error `≤ 1 / 3` (`BPP(Or ◦ g^n) = O(n · BPP(g))`). -/
theorem theorem2_or_compose_bpp_le {n m d_g : Nat} (g : PromiseBool m)
    (hg : HasPromiseRandDTDepth g (1 / 3) d_g) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (orFn n)).compose g) (1 / 3) (30 * n * d_g) :=
  obs1_bpp_compose_le_bppStar_mul_bpp (by norm_num) (theorem2_bppStar_or_le_30n n) hg
    (by norm_num)

end PNP.BGKW20NoisyQueryCore

