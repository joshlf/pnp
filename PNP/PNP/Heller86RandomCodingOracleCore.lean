/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Heller86RelBPPAndExpCore

/-!
# Heller's Majority-Block Coding and Priority-Freezing Oracles (Heller 1986)

This module constructs the concrete majority-block coding and diagonalization oracles
underlying Hans Heller, *"On relativized exponential and probabilistic complexity classes"*,
*Information and Control* 71(3):231–243 (December 1986),
`doi:10.1016/s0019-9958(86)80012-2`.

## Core Components

1. **Partial Oracles & Combinatorial `3/4`-vs-`1/4` Adversary Gap:**
   - Partial oracles `PartialOracle := Word → Option Bool`, extension `Extends`, refinement
     `Refines`, finite query-set freezing `freezeSet`, and block-default freezing
     `freezeBlockDefault`.
   - `noisy_block_adversary_gap`: unconditional proof that any `< 2^m / 4`-query branch
     leaves at least `3/4` of a `2^m`-string block free, allowing an adversary to preserve
     every queried bit while forcing either `≥ 3/4` density or `≤ 1/4` density.
2. **Prefix-Free `NEXP` Coding Blocks & Weight-Sorted Stage Schedule:**
   - Self-delimiting prefix-free coding tags `codeTag u` for `NExpQuery = ℕ × Word × ℕ × ℕ`
     (disjoint from all diagonal words `false :: r` and pairwise disjoint across distinct `u`).
   - Explicit weight-sorted stage enumeration `stageTask : ℕ → StageTask` covering every
     `NExpQuery` and every diagonal length `n`, with exact frozen-query budget bound
     `≤ 2 ^ (5 * W + 3)` against block size `2 ^ (5 * W + 8)`.
   - Polynomial-vs-exponential threshold schedule `diagWeightAux` assigning every `(P, wc, wd)`
     both an `NP`-diagonalization weight and a `co-NP`-diagonalization weight with
     `P.polyStepBound W ≤ 2 ^ W`.
3. **Standalone Separation Oracle `sepOracle` & Full Priority-Freezing Oracle `hellerOracle`:**
   - `sepOracle`: lightweight diagonalization-only oracle establishing the exact `3/4`-vs-`1/4`
     promise on `MajLang sepOracle` while killing every `NP` and `co-NP` program.
   - `hellerOracle`: priority-freezing majority-block oracle simultaneously encoding every
     `NExpAccepts hellerOracle u` into `codeBlock u` with `≥ 3/4` vs `≤ 1/4` density AND
     killing every `NP` and `co-NP` program against `MajLang hellerOracle`.
-/

namespace PNP.Heller86

/-! ## Section 1: Partial Oracles & Combinatorial `3/4`-vs-`1/4` Adversary Gap -/

/-- Partial Boolean oracle specifying committed answers on a subset of words. -/
abbrev PartialOracle := Word → Option Bool

/-- Total oracle `A` extends partial oracle `F` iff `A` agrees with every committed bit of `F`. -/
def Extends (F : PartialOracle) (A : Oracle) : Prop :=
  ∀ w b, F w = some b → A w = b

/-- Partial oracle `F₂` refines `F₁` iff every committed bit of `F₁` is preserved by `F₂`. -/
def Refines (F₁ F₂ : PartialOracle) : Prop :=
  ∀ w b, F₁ w = some b → F₂ w = some b

/-- Empty partial oracle committing no strings. -/
def emptyPartial : PartialOracle := fun _ => none

/-- Default total completion of a partial oracle (uncommitted strings default to `false`). -/
def defaultCompletion (F : PartialOracle) : Oracle :=
  fun w => (F w).getD false

/-- `defaultCompletion F` always extends `F`. -/
theorem extends_defaultCompletion (F : PartialOracle) : Extends F (defaultCompletion F) := by
  intro w b hw
  simp [defaultCompletion, hw]

/-- Refinement is reflexive. -/
theorem refines_refl (F : PartialOracle) : Refines F F :=
  fun _ _ h => h

/-- Refinement is transitive. -/
theorem refines_trans {F₁ F₂ F₃ : PartialOracle}
    (h12 : Refines F₁ F₂) (h23 : Refines F₂ F₃) : Refines F₁ F₃ :=
  fun w b h => h23 w b (h12 w b h)

/-- If `A` extends `F₂` and `F₂` refines `F₁`, then `A` extends `F₁`. -/
theorem extends_of_refines {F₁ F₂ : PartialOracle} {A : Oracle}
    (hRef : Refines F₁ F₂) (hExt : Extends F₂ A) : Extends F₁ A :=
  fun w b h => hExt w b (hRef w b h)

/-- Freeze all currently uncommitted words in finite set `Q` to their values under `B`. -/
def freezeSet (F : PartialOracle) (Q : Finset Word) (B : Oracle) : PartialOracle :=
  fun w =>
    match F w with
    | some b => some b
    | none => if w ∈ Q then some (B w) else none

/-- Freeze all currently uncommitted words in finite block `blk` to default value `dflt`. -/
def freezeBlockDefault (F : PartialOracle) (blk : Finset Word) (dflt : Bool) : PartialOracle :=
  fun w =>
    match F w with
    | some b => some b
    | none => if w ∈ blk then some dflt else none

/-- `freezeSet` refines `F`. -/
theorem freezeSet_refines (F : PartialOracle) (Q : Finset Word) (B : Oracle) :
    Refines F (freezeSet F Q B) := by
  intro w b hw
  simp [freezeSet, hw]

/-- `freezeBlockDefault` refines `F`. -/
theorem freezeBlockDefault_refines (F : PartialOracle) (blk : Finset Word) (dflt : Bool) :
    Refines F (freezeBlockDefault F blk dflt) := by
  intro w b hw
  simp [freezeBlockDefault, hw]

/-- Any string defined in `freezeBlockDefault F blk dflt` was already defined in `F` or lies in `blk`. -/
theorem freezeBlockDefault_isSome_mem {F : PartialOracle} {blk : Finset Word} {dflt : Bool} {w : Word}
    (hs : (freezeBlockDefault F blk dflt w).isSome) : (F w).isSome ∨ w ∈ blk := by
  unfold freezeBlockDefault at hs
  cases hF : F w with
  | some b => exact Or.inl (by simp)
  | none =>
    rw [hF] at hs
    by_cases hmem : w ∈ blk
    · exact Or.inr hmem
    · simp [hmem] at hs

/-- If `B` extends `F`, then `B` also extends `freezeSet F Q B`. -/
theorem extends_freezeSet_self {F : PartialOracle} {B : Oracle} (hExt : Extends F B)
    (Q : Finset Word) : Extends (freezeSet F Q B) B := by
  intro w b hw
  unfold freezeSet at hw
  cases hF : F w with
  | some b' =>
    rw [hF] at hw
    cases hw
    exact hExt w b hF
  | none =>
    rw [hF] at hw
    by_cases hq : w ∈ Q
    · simp only [hq, ↓reduceIte, Option.some.injEq] at hw
      exact hw
    · simp [hq] at hw

/-- Any string defined in `freezeSet F Q B` was already defined in `F` or lies in `Q`. -/
theorem freezeSet_isSome_mem {F : PartialOracle} {Q : Finset Word} {B : Oracle} {w : Word}
    (hs : (freezeSet F Q B w).isSome) : (F w).isSome ∨ w ∈ Q := by
  unfold freezeSet at hs
  cases hF : F w with
  | some b => exact Or.inl (by simp)
  | none =>
    rw [hF] at hs
    by_cases hq : w ∈ Q
    · exact Or.inr hq
    · simp [hq] at hs

/-- Any oracle `A` extending `freezeSet F Q B` (where `B` extends `F`) agrees with `B` on `Q`. -/
theorem agree_on_freezeSet {F : PartialOracle} {B A : Oracle} {Q : Finset Word}
    (hB : Extends F B) (hA : Extends (freezeSet F Q B) A) :
    ∀ w ∈ Q, A w = B w := by
  intro w hw
  cases hF : F w with
  | some b =>
    have h1 : A w = b := hA w b (freezeSet_refines F Q B w b hF)
    have h2 : B w = b := hB w b hF
    rw [h1, h2]
  | none =>
    have hfs : freezeSet F Q B w = some (B w) := by simp [freezeSet, hF, hw]
    exact hA w (B w) hfs

/-- If `A` extends `freezeBlockDefault F blk false` and every `F`-committed word in `blk`
lies in `S`, then at most `S.card` words in `blk` have `A w = true`. -/
theorem card_true_le_of_freezeBlockDefault_false {F : PartialOracle} {A : Oracle}
    {blk S : Finset Word} (hA : Extends (freezeBlockDefault F blk false) A)
    (hSub : ∀ w ∈ blk, (F w).isSome → w ∈ S) :
    (blk.filter (fun w => A w = true)).card ≤ S.card := by
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter] at hw
  cases hF : F w with
  | some b => exact hSub w hw.1 (by simp [hF])
  | none =>
    have hfd : freezeBlockDefault F blk false w = some false := by
      simp [freezeBlockDefault, hF, hw.1]
    have hAf : A w = false := hA w false hfd
    rw [hw.2] at hAf
    exact Bool.noConfusion hAf

/-- If `A` extends `freezeBlockDefault F blk true` and every `F`-committed word in `blk`
lies in `S`, then at least `blk.card - S.card` words in `blk` have `A w = true`. -/
theorem card_true_ge_of_freezeBlockDefault_true {F : PartialOracle} {A : Oracle}
    {blk S : Finset Word} (hA : Extends (freezeBlockDefault F blk true) A)
    (hSub : ∀ w ∈ blk, (F w).isSome → w ∈ S) :
    blk.card - S.card ≤ (blk.filter (fun w => A w = true)).card := by
  have hFalseLe : (blk.filter (fun w => ¬ A w = true)).card ≤ S.card := by
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_filter] at hw
    cases hF : F w with
    | some b => exact hSub w hw.1 (by simp [hF])
    | none =>
      have hfd : freezeBlockDefault F blk true w = some true := by
        simp [freezeBlockDefault, hF, hw.1]
      exact False.elim (hw.2 (hA w true hfd))
  have hsum := Finset.card_filter_add_card_filter_not (s := blk) (p := fun w => A w = true)
  omega

/-- **Combinatorial `3/4`-vs-`1/4` Noisy-Block Adversary Theorem:** Given any finite block `blk`
of cardinality `2 ^ m`, pre-frozen subset `S₀` covering all `F`-committed words in `blk`, and
any queried set `Q` satisfying `4 * (S₀.card + Q.card) ≤ 2 ^ m`, for any oracle `B` extending `F`
there exist total oracles `A_false` and `A_true` extending `F` and agreeing verbatim with `B` on
every string in `Q`, such that `A_false` has `≤ 1/4` density on `blk` while `A_true` has
`≥ 3/4` density on `blk`. -/
theorem noisy_block_adversary_gap {m : ℕ} {F : PartialOracle} {B : Oracle}
    {blk S₀ Q : Finset Word}
    (hCard : blk.card = 2 ^ m)
    (hB : Extends F B)
    (hPre : ∀ w ∈ blk, (F w).isSome → w ∈ S₀)
    (hBudget : 4 * (S₀.card + Q.card) ≤ 2 ^ m) :
    (∃ A_false : Oracle, Extends F A_false ∧ (∀ w ∈ Q, A_false w = B w) ∧
      4 * (blk.filter (fun w => A_false w = true)).card ≤ 2 ^ m) ∧
    (∃ A_true : Oracle, Extends F A_true ∧ (∀ w ∈ Q, A_true w = B w) ∧
      3 * 2 ^ m ≤ 4 * (blk.filter (fun w => A_true w = true)).card) := by
  let Fq := freezeSet F Q B
  have hSubQ : ∀ w ∈ blk, (Fq w).isSome → w ∈ S₀ ∪ Q := by
    intro w hw hsome
    unfold Fq freezeSet at hsome
    cases hF : F w with
    | some b => exact Finset.mem_union_left Q (hPre w hw (by simp [hF]))
    | none =>
      rw [hF] at hsome
      by_cases hq : w ∈ Q
      · exact Finset.mem_union_right S₀ hq
      · simp [hq] at hsome
  have hCardU : (S₀ ∪ Q).card ≤ S₀.card + Q.card := Finset.card_union_le S₀ Q
  constructor
  · let Ff := freezeBlockDefault Fq blk false
    let Af := defaultCompletion Ff
    have hAfFf : Extends Ff Af := extends_defaultCompletion Ff
    have hAfFq : Extends Fq Af := extends_of_refines (freezeBlockDefault_refines Fq blk false) hAfFf
    have hAfF : Extends F Af := extends_of_refines (freezeSet_refines F Q B) hAfFq
    have hLe : (blk.filter (fun w => Af w = true)).card ≤ (S₀ ∪ Q).card :=
      card_true_le_of_freezeBlockDefault_false hAfFf hSubQ
    exact ⟨Af, hAfF, agree_on_freezeSet hB hAfFq, by omega⟩
  · let Ft := freezeBlockDefault Fq blk true
    let At := defaultCompletion Ft
    have hAtFt : Extends Ft At := extends_defaultCompletion Ft
    have hAtFq : Extends Fq At := extends_of_refines (freezeBlockDefault_refines Fq blk true) hAtFt
    have hAtF : Extends F At := extends_of_refines (freezeSet_refines F Q B) hAtFq
    have hGe : blk.card - (S₀ ∪ Q).card ≤ (blk.filter (fun w => At w = true)).card :=
      card_true_ge_of_freezeBlockDefault_true hAtFt hSubQ
    exact ⟨At, hAtF, agree_on_freezeSet hB hAtFq, by omega⟩

/-! ## Section 2: `DiagBlock`, `MajLang`, and Polynomial-vs-Exponential Thresholds -/

/-- Coin-bit length `5 * W + 8` used for every majority block of weight `W`. -/
def blockCoins (W : ℕ) : ℕ := 5 * W + 8

/-- `blockCoins` is strictly increasing in `W`. -/
theorem blockCoins_injective : Function.Injective blockCoins := by
  intro a b h
  unfold blockCoins at h
  omega

/-- Tag a coin string `r` into the diagonalization namespace `false :: r`. -/
def diagWord (r : Word) : Word := false :: r

/-- The `2 ^ (5 * n + 8)`-element diagonalization block at input length `n`. -/
def diagBlock (n : ℕ) : Finset Word :=
  (allWordsOfLen (blockCoins n)).image diagWord

/-- `diagBlock n` has cardinality `2 ^ (blockCoins n)`. -/
theorem card_diagBlock (n : ℕ) : (diagBlock n).card = 2 ^ blockCoins n := by
  unfold diagBlock diagWord
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), card_allWordsOfLen]

/-- Distinct diagonalization blocks `diagBlock n₁` and `diagBlock n₂` (`n₁ ≠ n₂`) are disjoint. -/
theorem disjoint_diagBlock {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Disjoint (diagBlock n₁) (diagBlock n₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [diagBlock, Finset.mem_image, mem_allWordsOfLen, diagWord] at hw1 hw2
  obtain ⟨r₁, hr₁, rfl⟩ := hw1
  obtain ⟨r₂, hr₂, hEq⟩ := hw2
  have hrEq : r₁ = r₂ := (List.cons.inj hEq).2.symm
  subst hrEq
  exact hne (blockCoins_injective (hr₁.symm.trans hr₂))

/-- Majority count of `true` strings in `diagBlock n` equals the count over `allWordsOfLen`. -/
theorem card_diagBlock_filter_eq (A : Oracle) (n : ℕ) :
    ((diagBlock n).filter (fun w => A w = true)).card =
      ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card := by
  symm
  refine Finset.card_bij (fun r _ => false :: r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, mem_allWordsOfLen] at hr
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨r, (mem_allWordsOfLen _ r).mpr hr.1, rfl⟩, hr.2⟩
  · intro _ _ _ _ h; exact (List.cons.inj h).2
  · intro w hw
    simp only [Finset.mem_filter, diagBlock, Finset.mem_image, mem_allWordsOfLen, diagWord] at hw
    obtain ⟨⟨r, hr, rfl⟩, hA⟩ := hw
    exact ⟨r, Finset.mem_filter.mpr ⟨(mem_allWordsOfLen _ r).mpr hr, hA⟩, rfl⟩

/-- **Heller Majority Test Language `MajLang A`:** `x ∈ MajLang A` iff `x = 1^n` and at least
`3/4` of strings in `diagBlock n` belong to `A`. -/
def MajLang (A : Oracle) (x : Word) : Prop :=
  x = unaryWord x.length ∧
    3 * 2 ^ blockCoins x.length ≤
      4 * ((allWordsOfLen (blockCoins x.length)).filter (fun r => A (false :: r) = true)).card

/-- Elementary growth bound: `m * (m + 1) ^ d ≤ (m + 2 ^ d - 1) * m ^ d` for all `m ≥ 1`. -/
theorem mul_succ_pow_le (d m : ℕ) (hm : 1 ≤ m) :
    m * (m + 1) ^ d ≤ (m + 2 ^ d - 1) * m ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hstep : m * (m + 1) ^ (d + 1) ≤ (m + 1) * ((m + 2 ^ d - 1) * m ^ d) := by
      calc
        m * (m + 1) ^ (d + 1) = (m + 1) * (m * (m + 1) ^ d) := by rw [Nat.pow_succ]; ring
        _ ≤ (m + 1) * ((m + 2 ^ d - 1) * m ^ d) := Nat.mul_le_mul_left (m + 1) ih
    have hcoeff : (m + 1) * (m + 2 ^ d - 1) ≤ (m + 2 ^ (d + 1) - 1) * m := by
      zify [h2, show 1 ≤ m + 2 ^ d by omega, show 1 ≤ m + 2 ^ (d + 1) by omega]
      have hpowZ : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ]; ring
      rw [hpowZ]
      nlinarith
    calc
      m * (m + 1) ^ (d + 1) ≤ ((m + 1) * (m + 2 ^ d - 1)) * m ^ d := by linarith
      _ ≤ ((m + 2 ^ (d + 1) - 1) * m) * m ^ d := Nat.mul_le_mul_right (m ^ d) hcoeff
      _ = (m + 2 ^ (d + 1) - 1) * m ^ (d + 1) := by rw [Nat.pow_succ]; ring

/-- Exponential dominates any polynomial `polyBound c d W` from an explicit threshold onward. -/
theorem exists_exp_ge_poly (c d : ℕ) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → polyBound c d W ≤ 2 ^ W := by
  let M := 2 ^ (d + 1)
  have hMpos : 1 ≤ M := Nat.one_le_pow (d + 1) 2 (by omega)
  have hStepRatio : ∀ m : ℕ, M ≤ m → 2 * (m + 1) ^ d ≤ 3 * m ^ d := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hMpos hm
    have h1 := mul_succ_pow_le d m hm1
    have h2 : 2 * (m + 2 ^ d - 1) ≤ 3 * m := by
      have h2d : 2 * 2 ^ d = M := by dsimp [M]; rw [Nat.pow_succ, Nat.mul_comm]
      have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      omega
    have h3 : m * (2 * (m + 1) ^ d) ≤ m * (3 * m ^ d) := by
      calc
        m * (2 * (m + 1) ^ d) = 2 * (m * (m + 1) ^ d) := by ring
        _ ≤ 2 * ((m + 2 ^ d - 1) * m ^ d) := Nat.mul_le_mul_left 2 h1
        _ = (2 * (m + 2 ^ d - 1)) * m ^ d := by ring
        _ ≤ (3 * m) * m ^ d := Nat.mul_le_mul_right (m ^ d) h2
        _ = m * (3 * m ^ d) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hm1
  have hIter : ∀ k : ℕ, 2 ^ k * (M + k) ^ d ≤ 3 ^ k * M ^ d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hr := hStepRatio (M + k) (by omega)
      calc
        2 ^ (k + 1) * (M + (k + 1)) ^ d = 2 ^ k * (2 * (M + k + 1) ^ d) := by
          rw [Nat.pow_succ, show M + (k + 1) = M + k + 1 by omega]; ring
        _ ≤ 2 ^ k * (3 * (M + k) ^ d) := Nat.mul_le_mul_left (2 ^ k) hr
        _ = 3 * (2 ^ k * (M + k) ^ d) := by ring
        _ ≤ 3 * (3 ^ k * M ^ d) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1) * M ^ d := by rw [Nat.pow_succ]; ring
  let B := c * M ^ d
  let K0 := 3 * B
  refine ⟨M + K0, fun W hW => ?_⟩
  let k := W + 1 - M
  have hkGe : K0 ≤ k := by omega
  have hMk : M + k = W + 1 := by omega
  have h34 : ∀ t : ℕ, K0 ≤ t → B * 3 ^ t ≤ 4 ^ t := by
    intro t ht
    have hBase : 2 * 3 ^ 3 ≤ 4 ^ 3 := by norm_num
    have hPowB : 2 ^ B * 3 ^ (3 * B) ≤ 4 ^ (3 * B) := by
      calc
        2 ^ B * 3 ^ (3 * B) = (2 * 3 ^ 3) ^ B := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (4 ^ 3) ^ B := Nat.pow_le_pow_left hBase B
        _ = 4 ^ (3 * B) := (pow_mul 4 3 B).symm
    have hB2 : B ≤ 2 ^ B := nat_le_two_pow B
    have hAtK0 : B * 3 ^ K0 ≤ 4 ^ K0 := le_trans (Nat.mul_le_mul_right _ hB2) hPowB
    have hRem : 3 ^ (t - K0) ≤ 4 ^ (t - K0) := Nat.pow_le_pow_left (by omega) _
    have hmul := Nat.mul_le_mul hAtK0 hRem
    rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le ht] at hmul
    exact hmul
  have h1 := hIter k
  rw [hMk] at h1
  have h2 : 2 ^ k * polyBound c d W ≤ B * 3 ^ k := by
    unfold polyBound
    calc
      2 ^ k * (c * (W + 1) ^ d) = c * (2 ^ k * (W + 1) ^ d) := by ring
      _ ≤ c * (3 ^ k * M ^ d) := Nat.mul_le_mul_left c h1
      _ = B * 3 ^ k := by dsimp [B]; ring
  have h3 : 4 ^ k ≤ 2 ^ k * 2 ^ W := by
    have h4eq : 4 ^ k = 2 ^ k * 2 ^ k := by rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.mul_pow]
    rw [h4eq]
    have hkw : k ≤ W := by omega
    exact Nat.mul_le_mul_left (2 ^ k) (Nat.pow_le_pow_right (by omega) hkw)
  have h4 : 2 ^ k * polyBound c d W ≤ 2 ^ k * 2 ^ W :=
    le_trans h2 (le_trans (h34 k hkGe) h3)
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

/-- Surjective enumeration of all diagonalization targets `(P, wc, wd, parity)`:
`parity = false` targets `NP` verifier `(P, wc, wd)`, `parity = true` targets `co-NP`. -/
def enumDiagTarget (e : ℕ) : OracleProgram × ℕ × ℕ × Bool :=
  let (pIdx, r1) := e.unpair
  let (wc, r2) := r1.unpair
  let (wd, par) := r2.unpair
  (enumProgram pIdx, wc, wd, par % 2 == 1)

/-- `enumDiagTarget` hits every `(P, wc, wd, parity)` tuple. -/
theorem enumDiagTarget_surjective : Function.Surjective enumDiagTarget := by
  rintro ⟨P, wc, wd, parity⟩
  refine ⟨Nat.pair (encodeProgram P) (Nat.pair wc (Nat.pair wd (if parity then 1 else 0))), ?_⟩
  simp only [enumDiagTarget, Nat.unpair_pair, enumProgram_encodeProgram]
  cases parity <;> simp

/-- Chosen threshold weight `W₀` above which the `e`-th diagonal target satisfies
`P.polyStepBound W ≤ 2 ^ W`. -/
noncomputable def diagThreshold (e : ℕ) : ℕ :=
  let t := enumDiagTarget e
  Classical.choose (exists_exp_ge_poly t.1.stepCoeff t.1.stepDeg)

/-- Specification of `diagThreshold e`. -/
theorem diagThreshold_spec (e W : ℕ) (hW : diagThreshold e ≤ W) :
    (enumDiagTarget e).1.polyStepBound W ≤ 2 ^ W :=
  Classical.choose_spec
    (exists_exp_ge_poly (enumDiagTarget e).1.stepCoeff (enumDiagTarget e).1.stepDeg) W hW

/-- Strictly increasing schedule assigning each diagonal target `e : ℕ` a unique weight `W`. -/
noncomputable def diagWeight : ℕ → ℕ
  | 0 => diagThreshold 0
  | e + 1 => max (diagWeight e + 1) (diagThreshold (e + 1))

/-- `diagWeight` is strictly increasing. -/
theorem diagWeight_strictMono : StrictMono diagWeight := by
  refine strictMono_nat_of_lt_succ fun e => ?_
  simp only [diagWeight]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- `diagWeight e` always dominates both `e` and `diagThreshold e`. -/
theorem diagWeight_ge_self_and_threshold (e : ℕ) :
    e ≤ diagWeight e ∧ diagThreshold e ≤ diagWeight e := by
  induction e with
  | zero => exact ⟨Nat.zero_le _, le_rfl⟩
  | succ e ih =>
    simp only [diagWeight]
    exact ⟨le_trans (Nat.succ_le_succ ih.1) (le_max_left _ _), le_max_right _ _⟩

/-- Query bound of target `e` at its assigned diagonal weight `diagWeight e` is `≤ 2 ^ diagWeight e`. -/
theorem diagWeight_stepBound_le (e : ℕ) :
    (enumDiagTarget e).1.polyStepBound (diagWeight e) ≤ 2 ^ diagWeight e :=
  diagThreshold_spec e (diagWeight e) (diagWeight_ge_self_and_threshold e).2

/-- Recover the unique diagonal target `e` assigned to weight `n`, if any. -/
noncomputable def diagAssign (n : ℕ) : Option ℕ :=
  letI := Classical.decPred (fun e => diagWeight e = n)
  (List.range (n + 1)).find? (fun e => decide (diagWeight e = n))

/-- `diagAssign (diagWeight e) = some e` for every `e : ℕ`. -/
theorem diagAssign_diagWeight (e : ℕ) : diagAssign (diagWeight e) = some e := by
  unfold diagAssign
  have hmem : e ∈ List.range (diagWeight e + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (diagWeight_ge_self_and_threshold e).1)
  generalize hf : (List.range (diagWeight e + 1)).find? _ = res
  cases res with
  | none =>
    have hnone := List.find?_eq_none.mp hf e hmem
    simp at hnone
  | some e' =>
    have hsome := List.find?_some hf
    simp only [decide_eq_true_eq] at hsome
    exact congrArg some (diagWeight_strictMono.injective hsome)

/-! ## Section 3: Standalone Separation Oracle `sepOracle` (`A_sep`) -/

/-- Inner diagonalization step for an explicit `(P, wc, wd, parity)` target on `diagBlock n`. -/
noncomputable def diagStepCore (F : PartialOracle) (n : ℕ) (P : OracleProgram)
    (wc wd : ℕ) (parity : Bool) : PartialOracle × Finset Word :=
  let x := unaryWord n
  if parity = false then
    letI := Classical.dec (∃ B : Oracle, Extends F B ∧
      ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B x w = true)
    if h : ∃ B : Oracle, Extends F B ∧
        ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B x w = true then
      let B := Classical.choose h
      let hB := Classical.choose_spec h
      let w := Classical.choose hB.2
      let Q := queriedStrings P.toPolyMachine B x w
      (freezeBlockDefault (freezeSet F Q B) (diagBlock n) false, Q)
    else
      (freezeBlockDefault F (diagBlock n) true, ∅)
  else
    letI := Classical.dec (∃ B : Oracle, Extends F B ∧
      ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B x w = false)
    if h : ∃ B : Oracle, Extends F B ∧
        ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B x w = false then
      let B := Classical.choose h
      let hB := Classical.choose_spec h
      let w := Classical.choose hB.2
      let Q := queriedStrings P.toPolyMachine B x w
      (freezeBlockDefault (freezeSet F Q B) (diagBlock n) true, Q)
    else
      (freezeBlockDefault F (diagBlock n) false, ∅)

/-- Refinement, query-count, and support invariants for `diagStepCore`. -/
theorem diagStepCore_refines_and_card (F : PartialOracle) (n : ℕ) (P : OracleProgram)
    (wc wd : ℕ) (parity : Bool) (hStepLe : P.polyStepBound n ≤ 2 ^ n) :
    Refines F (diagStepCore F n P wc wd parity).1 ∧
    (diagStepCore F n P wc wd parity).2.card ≤ 2 ^ n ∧
    (∀ w, ((diagStepCore F n P wc wd parity).1 w).isSome →
      (F w).isSome ∨ w ∈ (diagStepCore F n P wc wd parity).2 ∨ w ∈ diagBlock n) := by
  unfold diagStepCore
  by_cases hpar : parity = false
  · simp only [hpar, ↓reduceIte]
    by_cases h : ∃ B : Oracle, Extends F B ∧
        ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B (unaryWord n) w = true
    · simp only [h, ↓reduceDIte]
      set B := Classical.choose h
      set w0 := Classical.choose (Classical.choose_spec h).2
      set Q := queriedStrings P.toPolyMachine B (unaryWord n) w0
      refine ⟨refines_trans (freezeSet_refines F Q B) (freezeBlockDefault_refines _ _ _),
        le_trans (card_queriedStrings_le _ _ _ _) (by simpa [OracleProgram.toPolyMachine] using hStepLe),
        fun w hw => ?_⟩
      rcases freezeBlockDefault_isSome_mem hw with hfs | hb
      · rcases freezeSet_isSome_mem hfs with hF | hq
        · exact Or.inl hF
        · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hb)
    · simp only [h, ↓reduceDIte]
      refine ⟨freezeBlockDefault_refines F (diagBlock n) true, by simp, fun w hw => ?_⟩
      rcases freezeBlockDefault_isSome_mem hw with hF | hb
      · exact Or.inl hF
      · exact Or.inr (Or.inr hb)
  · simp only [hpar]
    by_cases h : ∃ B : Oracle, Extends F B ∧
        ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B (unaryWord n) w = false
    · simp only [h, ↓reduceDIte]
      set B := Classical.choose h
      set w0 := Classical.choose (Classical.choose_spec h).2
      set Q := queriedStrings P.toPolyMachine B (unaryWord n) w0
      refine ⟨refines_trans (freezeSet_refines F Q B) (freezeBlockDefault_refines _ _ _),
        le_trans (card_queriedStrings_le _ _ _ _) (by simpa [OracleProgram.toPolyMachine] using hStepLe),
        fun w hw => ?_⟩
      rcases freezeBlockDefault_isSome_mem hw with hfs | hb
      · rcases freezeSet_isSome_mem hfs with hF | hq
        · exact Or.inl hF
        · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hb)
    · simp only [h, ↓reduceDIte]
      refine ⟨freezeBlockDefault_refines F (diagBlock n) false, by simp, fun w hw => ?_⟩
      rcases freezeBlockDefault_isSome_mem hw with hF | hb
      · exact Or.inl hF
      · exact Or.inr (Or.inr hb)

/-- One diagonalization step on `diagBlock n` relative to partial oracle `F`:
returns the refined partial oracle and the finite set of newly frozen queries (at most `2 ^ n`). -/
noncomputable def diagStep (F : PartialOracle) (n : ℕ) : PartialOracle × Finset Word :=
  match diagAssign n with
  | none => (freezeBlockDefault F (diagBlock n) false, ∅)
  | some e =>
    let tgt := enumDiagTarget e
    diagStepCore F n tgt.1 tgt.2.1 tgt.2.2.1 tgt.2.2.2

/-- `diagStep F n` refines `F` and freezes at most `2 ^ n` external queries. -/
theorem diagStep_refines_and_card (F : PartialOracle) (n : ℕ) :
    Refines F (diagStep F n).1 ∧ (diagStep F n).2.card ≤ 2 ^ n ∧
    (∀ w, ((diagStep F n).1 w).isSome →
      (F w).isSome ∨ w ∈ (diagStep F n).2 ∨ w ∈ diagBlock n) := by
  unfold diagStep
  cases hda : diagAssign n with
  | none =>
    refine ⟨freezeBlockDefault_refines F (diagBlock n) false, by simp, fun w hw => ?_⟩
    rcases freezeBlockDefault_isSome_mem hw with hF | hb
    · exact Or.inl hF
    · exact Or.inr (Or.inr hb)
  | some e =>
    have heq : diagWeight e = n := by
      unfold diagAssign at hda
      have hs := List.find?_some hda
      simpa using hs
    have hStepLe : (enumDiagTarget e).1.polyStepBound n ≤ 2 ^ n := by
      rw [← heq]; exact diagWeight_stepBound_le e
    exact diagStepCore_refines_and_card F n _ _ _ _ hStepLe

/-- Staged partial oracle and accumulated external frozen queries for `sepOracle`. -/
noncomputable def sepStagePair : ℕ → PartialOracle × Finset Word
  | 0 => (emptyPartial, ∅)
  | n + 1 =>
    let prev := sepStagePair n
    let next := diagStep prev.1 n
    (next.1, prev.2 ∪ next.2)

/-- Stage `n` partial oracle of `sepOracle`. -/
noncomputable def sepStage (n : ℕ) : PartialOracle := (sepStagePair n).1

/-- Stage `n` accumulated external frozen query set of `sepOracle`. -/
noncomputable def sepExtFrozen (n : ℕ) : Finset Word := (sepStagePair n).2

/-- Monotonicity of `sepStage`. -/
theorem sepStage_refines {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Refines (sepStage n₁) (sepStage n₂) := by
  induction h with
  | refl => exact refines_refl _
  | step _ ih => exact refines_trans ih (diagStep_refines_and_card _ _).1

/-- Support and cardinality invariants of `sepStage n`: external frozen set has size `< 2 ^ n`
and covers all committed strings outside earlier diagonal blocks. -/
theorem sepStage_invariants (n : ℕ) :
    (sepExtFrozen n).card + 1 ≤ 2 ^ n ∧
    ∀ w, (sepStage n w).isSome → w ∈ sepExtFrozen n ∨ ∃ m < n, w ∈ diagBlock m := by
  induction n with
  | zero =>
    refine ⟨by simp [sepExtFrozen, sepStagePair], fun w hw => ?_⟩
    simp [sepStage, sepStagePair, emptyPartial] at hw
  | succ n ih =>
    have hstep := diagStep_refines_and_card (sepStage n) n
    constructor
    · have hu : (sepExtFrozen (n + 1)).card ≤ (sepExtFrozen n).card + (diagStep (sepStage n) n).2.card :=
        Finset.card_union_le _ _
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      omega
    · intro w hw
      rcases hstep.2.2 w hw with hprev | hq | hblk
      · rcases ih.2 w hprev with hext | ⟨m, hm, hbm⟩
        · exact Or.inl (Finset.mem_union_left _ hext)
        · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, hbm⟩
      · exact Or.inl (Finset.mem_union_right _ hq)
      · exact Or.inr ⟨n, Nat.lt_succ_self n, hblk⟩

/-- Total limit oracle `sepOracle` (`A_sep`) extracted from `sepStage`. -/
noncomputable def sepOracle : Oracle := fun w =>
  letI := Classical.dec (∃ n, (sepStage n w).isSome)
  if h : ∃ n, (sepStage n w).isSome then
    (sepStage (Nat.find h) w).get (Nat.find_spec h)
  else false

/-- `sepOracle` extends every stage `sepStage n`. -/
theorem sepOracle_extends_stage (n : ℕ) : Extends (sepStage n) sepOracle := by
  intro w b hw
  classical
  have hex : ∃ k, (sepStage k w).isSome := ⟨n, by simp [hw]⟩
  unfold sepOracle
  simp only [hex, ↓reduceDIte]
  set k0 := Nat.find hex
  have hk0Some : (sepStage k0 w).isSome := Nat.find_spec hex
  have h1 : sepStage (max k0 n) w = some ((sepStage k0 w).get hk0Some) :=
    sepStage_refines (le_max_left k0 n) w _ (Option.some_get hk0Some).symm
  have h2 : sepStage (max k0 n) w = some b :=
    sepStage_refines (le_max_right k0 n) w b hw
  rw [h1] at h2
  exact Option.some.inj h2

/-- Density promise and diagonalization outcome for `diagStepCore` with abstract target parameters. -/
theorem diagStepCore_density_and_kill {F : PartialOracle} {A : Oracle} {S : Finset Word} {n : ℕ}
    {P : OracleProgram} {wc wd : ℕ} {parity : Bool}
    (hStepLe : P.polyStepBound n ≤ 2 ^ n)
    (hExt : Extends (diagStepCore F n P wc wd parity).1 A)
    (hPre : ∀ w ∈ diagBlock n, (F w).isSome → w ∈ S)
    (hBudget : 4 * (S.card + 2 ^ n) ≤ 2 ^ blockCoins n) :
    (3 * 2 ^ blockCoins n ≤ 4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ∨
      4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤ 2 ^ blockCoins n) ∧
    (if parity = false then
      MajLang A (unaryWord n) ↔
        ¬ ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine A (unaryWord n) w = true
    else
      MajLang A (unaryWord n) ↔
        ¬ ∀ w : Word, w.length = polyBound wc wd n → runMachine P.toPolyMachine A (unaryWord n) w = true) := by
  have hExtF : Extends F A :=
    extends_of_refines (diagStepCore_refines_and_card F n P wc wd parity hStepLe).1 hExt
  have hCardD : (diagBlock n).card = 2 ^ blockCoins n := card_diagBlock n
  have hFiltEq := card_diagBlock_filter_eq A n
  have hPos : 0 < 2 ^ blockCoins n := by positivity
  have h4S : 4 * S.card ≤ 2 ^ blockCoins n :=
    le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right S.card (2 ^ n))) hBudget
  by_cases hpar : parity = false
  · simp only [hpar, ↓reduceIte]
    by_cases hex : ∃ B : Oracle, Extends F B ∧
        ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B (unaryWord n) w = true
    · set B := Classical.choose hex
      have hB := Classical.choose_spec hex
      set w0 := Classical.choose hB.2
      have hw0 := Classical.choose_spec hB.2
      set Q := queriedStrings P.toPolyMachine B (unaryWord n) w0
      have hQle : Q.card ≤ 2 ^ n :=
        le_trans (card_queriedStrings_le _ _ _ _) (by simpa [OracleProgram.toPolyMachine] using hStepLe)
      have hEf : Extends (freezeBlockDefault (freezeSet F Q B) (diagBlock n) false) A := by
        simpa [diagStepCore, hpar, hex, B, w0, Q] using hExt
      have hEfq : Extends (freezeSet F Q B) A :=
        extends_of_refines (freezeBlockDefault_refines _ _ _) hEf
      have hAgreeQ : ∀ u ∈ Q, A u = B u := agree_on_freezeSet hB.1 hEfq
      have hRunA : runMachine P.toPolyMachine A (unaryWord n) w0 = true := by
        rw [runMachine_eq_of_oracle_agree_on_queried P.toPolyMachine B A (unaryWord n) w0 hAgreeQ]
        exact hw0.2
      have hSubQ : ∀ w ∈ diagBlock n, (freezeSet F Q B w).isSome → w ∈ S ∪ Q := by
        intro w hw hs
        rcases freezeSet_isSome_mem hs with hFw | hq
        · exact Finset.mem_union_left Q (hPre w hw hFw)
        · exact Finset.mem_union_right S hq
      have hDens : 4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤
          2 ^ blockCoins n := by
        rw [← hFiltEq]
        have hle := card_true_le_of_freezeBlockDefault_false hEf hSubQ
        have hu := Finset.card_union_le S Q
        omega
      refine ⟨Or.inr hDens, ?_⟩
      constructor
      · intro hMaj; exfalso
        have h34 := hMaj.2; simp only [unaryWord_length] at h34; omega
      · intro hnot; exact False.elim (hnot ⟨w0, hw0.1, hRunA⟩)
    · have hEt : Extends (freezeBlockDefault F (diagBlock n) true) A := by
        simpa [diagStepCore, hpar, hex] using hExt
      have hDens : 3 * 2 ^ blockCoins n ≤
          4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card := by
        rw [← hFiltEq]
        have hge := card_true_ge_of_freezeBlockDefault_true hEt hPre
        rw [hCardD] at hge; omega
      refine ⟨Or.inl hDens, ?_⟩
      constructor
      · intro _ hexA; exact hex ⟨A, hExtF, hexA⟩
      · intro _; exact ⟨by simp, by simpa [unaryWord_length] using hDens⟩
  · simp only [hpar]
    by_cases hex : ∃ B : Oracle, Extends F B ∧
        ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine B (unaryWord n) w = false
    · set B := Classical.choose hex
      have hB := Classical.choose_spec hex
      set w0 := Classical.choose hB.2
      have hw0 := Classical.choose_spec hB.2
      set Q := queriedStrings P.toPolyMachine B (unaryWord n) w0
      have hQle : Q.card ≤ 2 ^ n :=
        le_trans (card_queriedStrings_le _ _ _ _) (by simpa [OracleProgram.toPolyMachine] using hStepLe)
      have hEt : Extends (freezeBlockDefault (freezeSet F Q B) (diagBlock n) true) A := by
        simpa [diagStepCore, hpar, hex, B, w0, Q] using hExt
      have hEfq : Extends (freezeSet F Q B) A :=
        extends_of_refines (freezeBlockDefault_refines _ _ _) hEt
      have hAgreeQ : ∀ u ∈ Q, A u = B u := agree_on_freezeSet hB.1 hEfq
      have hRunA : runMachine P.toPolyMachine A (unaryWord n) w0 = false := by
        rw [runMachine_eq_of_oracle_agree_on_queried P.toPolyMachine B A (unaryWord n) w0 hAgreeQ]
        exact hw0.2
      have hSubQ : ∀ w ∈ diagBlock n, (freezeSet F Q B w).isSome → w ∈ S ∪ Q := by
        intro w hw hs
        rcases freezeSet_isSome_mem hs with hFw | hq
        · exact Finset.mem_union_left Q (hPre w hw hFw)
        · exact Finset.mem_union_right S hq
      have hDens : 3 * 2 ^ blockCoins n ≤
          4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card := by
        rw [← hFiltEq]
        have hge := card_true_ge_of_freezeBlockDefault_true hEt hSubQ
        have hu := Finset.card_union_le S Q
        rw [hCardD] at hge; omega
      refine ⟨Or.inl hDens, ?_⟩
      constructor
      · intro _ hall
        have ht := hall w0 hw0.1; rw [hRunA] at ht; exact Bool.noConfusion ht
      · intro _; exact ⟨by simp, by simpa [unaryWord_length] using hDens⟩
    · have hEf : Extends (freezeBlockDefault F (diagBlock n) false) A := by
        simpa [diagStepCore, hpar, hex] using hExt
      have hDens : 4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤
          2 ^ blockCoins n := by
        rw [← hFiltEq]
        have hle := card_true_le_of_freezeBlockDefault_false hEf hPre
        omega
      refine ⟨Or.inr hDens, ?_⟩
      constructor
      · intro hMaj; exfalso
        have h34 := hMaj.2; simp only [unaryWord_length] at h34; omega
      · intro hnot; exfalso
        apply hnot
        intro w hw
        cases hr : runMachine P.toPolyMachine A (unaryWord n) w
        · exact False.elim (hex ⟨A, hExtF, w, hw, hr⟩)
        · rfl

/-- Helper proving density promise and diagonalization outcome for any oracle `A` extending
`diagStep F n` when all `F`-committed words in `diagBlock n` lie in `S` with
`4 * (S.card + 2 ^ n) ≤ 2 ^ blockCoins n`. -/
theorem diagStep_density_and_kill {F : PartialOracle} {A : Oracle} {S : Finset Word} {n : ℕ}
    (hExt : Extends (diagStep F n).1 A)
    (hPre : ∀ w ∈ diagBlock n, (F w).isSome → w ∈ S)
    (hBudget : 4 * (S.card + 2 ^ n) ≤ 2 ^ blockCoins n) :
    (3 * 2 ^ blockCoins n ≤ 4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ∨
      4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤ 2 ^ blockCoins n) ∧
    (∀ e, diagAssign n = some e →
      let P := (enumDiagTarget e).1
      let wc := (enumDiagTarget e).2.1
      let wd := (enumDiagTarget e).2.2.1
      if (enumDiagTarget e).2.2.2 = false then
        MajLang A (unaryWord n) ↔
          ¬ ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine A (unaryWord n) w = true
      else
        MajLang A (unaryWord n) ↔
          ¬ ∀ w : Word, w.length = polyBound wc wd n → runMachine P.toPolyMachine A (unaryWord n) w = true) := by
  have hFiltEq := card_diagBlock_filter_eq A n
  have hCaseSome : ∀ e, diagAssign n = some e →
      (3 * 2 ^ blockCoins n ≤ 4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ∨
        4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤ 2 ^ blockCoins n) ∧
      (let P := (enumDiagTarget e).1
       let wc := (enumDiagTarget e).2.1
       let wd := (enumDiagTarget e).2.2.1
       if (enumDiagTarget e).2.2.2 = false then
         MajLang A (unaryWord n) ↔
           ¬ ∃ w : Word, w.length = polyBound wc wd n ∧ runMachine P.toPolyMachine A (unaryWord n) w = true
       else
         MajLang A (unaryWord n) ↔
           ¬ ∀ w : Word, w.length = polyBound wc wd n → runMachine P.toPolyMachine A (unaryWord n) w = true) := by
    intro e hda
    have heq : diagWeight e = n := by
      unfold diagAssign at hda
      have hs := List.find?_some hda
      simpa using hs
    have hStepLe : (enumDiagTarget e).1.polyStepBound n ≤ 2 ^ n := by
      rw [← heq]; exact diagWeight_stepBound_le e
    have hExtCore : Extends (diagStepCore F n (enumDiagTarget e).1 (enumDiagTarget e).2.1
        (enumDiagTarget e).2.2.1 (enumDiagTarget e).2.2.2).1 A := by
      simpa [diagStep, hda] using hExt
    exact diagStepCore_density_and_kill hStepLe hExtCore hPre hBudget
  constructor
  · cases hda : diagAssign n with
    | none =>
      right
      rw [← hFiltEq]
      have hE : Extends (freezeBlockDefault F (diagBlock n) false) A := by
        simpa [diagStep, hda] using hExt
      have hle := card_true_le_of_freezeBlockDefault_false hE hPre
      have h4S : 4 * S.card ≤ 2 ^ blockCoins n :=
        le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right S.card (2 ^ n))) hBudget
      omega
    | some e => exact (hCaseSome e hda).1
  · intro e hda
    exact (hCaseSome e hda).2

/-- `sepOracle` satisfies the exact `3/4`-vs-`1/4` promise on EVERY diagonal block `n`. -/
theorem sepOracle_diagBlock_promise (n : ℕ) :
    3 * 2 ^ blockCoins n ≤
      4 * ((allWordsOfLen (blockCoins n)).filter (fun r => sepOracle (false :: r) = true)).card ∨
    4 * ((allWordsOfLen (blockCoins n)).filter (fun r => sepOracle (false :: r) = true)).card ≤
      2 ^ blockCoins n := by
  have hInv := sepStage_invariants n
  have hExt : Extends (diagStep (sepStage n) n).1 sepOracle := sepOracle_extends_stage (n + 1)
  have hPre : ∀ w ∈ diagBlock n, (sepStage n w).isSome → w ∈ sepExtFrozen n := by
    intro w hw hs
    rcases hInv.2 w hs with hext | ⟨m, hm, hbm⟩
    · exact hext
    · exact False.elim (Finset.disjoint_left.mp (disjoint_diagBlock (Nat.ne_of_lt hm)) hbm hw)
  have hBud : 4 * ((sepExtFrozen n).card + 2 ^ n) ≤ 2 ^ blockCoins n := by
    have h1 : (sepExtFrozen n).card + 2 ^ n ≤ 2 * 2 ^ n := by omega
    have h2 : 4 * (2 * 2 ^ n) = 2 ^ (n + 3) := by rw [Nat.pow_add]; ring
    have h3 : n + 3 ≤ blockCoins n := by unfold blockCoins; omega
    calc
      4 * ((sepExtFrozen n).card + 2 ^ n) ≤ 4 * (2 * 2 ^ n) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (n + 3) := h2
      _ ≤ 2 ^ blockCoins n := Nat.pow_le_pow_right (by omega) h3
  exact (diagStep_density_and_kill hExt hPre hBud).1

/-- `sepOracle` kills EVERY `NP` verifier against `MajLang sepOracle`. -/
theorem sepOracle_majLang_not_in_np : ¬ InNPA sepOracle (MajLang sepOracle) := by
  rintro ⟨P, wc, wd, _, hL⟩
  obtain ⟨e, he⟩ := enumDiagTarget_surjective (P, wc, wd, false)
  let n := diagWeight e
  have hInv := sepStage_invariants n
  have hExt : Extends (diagStep (sepStage n) n).1 sepOracle := sepOracle_extends_stage (n + 1)
  have hPre : ∀ w ∈ diagBlock n, (sepStage n w).isSome → w ∈ sepExtFrozen n := by
    intro w hw hs
    rcases hInv.2 w hs with hext | ⟨m, hm, hbm⟩
    · exact hext
    · exact False.elim (Finset.disjoint_left.mp (disjoint_diagBlock (Nat.ne_of_lt hm)) hbm hw)
  have hBud : 4 * ((sepExtFrozen n).card + 2 ^ n) ≤ 2 ^ blockCoins n := by
    have h1 : (sepExtFrozen n).card + 2 ^ n ≤ 2 * 2 ^ n := by omega
    have h2 : 4 * (2 * 2 ^ n) = 2 ^ (n + 3) := by rw [Nat.pow_add]; ring
    have h3 : n + 3 ≤ blockCoins n := by unfold blockCoins; omega
    calc 4 * ((sepExtFrozen n).card + 2 ^ n) ≤ 4 * (2 * 2 ^ n) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (n + 3) := h2
      _ ≤ 2 ^ blockCoins n := Nat.pow_le_pow_right (by omega) h3
  have hKill := (diagStep_density_and_kill hExt hPre hBud).2 e (diagAssign_diagWeight e)
  simp only [he, ↓reduceIte] at hKill
  have hMatch := hL (unaryWord n)
  simp only [unaryWord_length] at hMatch
  have hc := hMatch.symm.trans hKill
  exact (fun hp => (hc.mp hp) hp) (hc.mpr fun hp => (hc.mp hp) hp)

/-- `sepOracle` kills EVERY `co-NP` verifier against `MajLang sepOracle`. -/
theorem sepOracle_majLang_not_in_conp : ¬ InCoNPA sepOracle (MajLang sepOracle) := by
  rintro ⟨P, wc, wd, _, hL⟩
  obtain ⟨e, he⟩ := enumDiagTarget_surjective (P, wc, wd, true)
  let n := diagWeight e
  have hInv := sepStage_invariants n
  have hExt : Extends (diagStep (sepStage n) n).1 sepOracle := sepOracle_extends_stage (n + 1)
  have hPre : ∀ w ∈ diagBlock n, (sepStage n w).isSome → w ∈ sepExtFrozen n := by
    intro w hw hs
    rcases hInv.2 w hs with hext | ⟨m, hm, hbm⟩
    · exact hext
    · exact False.elim (Finset.disjoint_left.mp (disjoint_diagBlock (Nat.ne_of_lt hm)) hbm hw)
  have hBud : 4 * ((sepExtFrozen n).card + 2 ^ n) ≤ 2 ^ blockCoins n := by
    have h1 : (sepExtFrozen n).card + 2 ^ n ≤ 2 * 2 ^ n := by omega
    have h2 : 4 * (2 * 2 ^ n) = 2 ^ (n + 3) := by rw [Nat.pow_add]; ring
    have h3 : n + 3 ≤ blockCoins n := by unfold blockCoins; omega
    calc 4 * ((sepExtFrozen n).card + 2 ^ n) ≤ 4 * (2 * 2 ^ n) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (n + 3) := h2
      _ ≤ 2 ^ blockCoins n := Nat.pow_le_pow_right (by omega) h3
  have hKill := (diagStep_density_and_kill hExt hPre hBud).2 e (diagAssign_diagWeight e)
  simp only [he, Bool.true_eq_false, ↓reduceIte] at hKill
  have hMatch := hL (unaryWord n)
  simp only [unaryWord_length] at hMatch
  have hc := hMatch.symm.trans hKill
  exact (fun hp => (hc.mp hp) hp) (hc.mpr fun hp => (hc.mp hp) hp)

/-! ## Section 4: Prefix-Free `NEXP` Coding & Priority-Freezing Oracle `hellerOracle` -/

/-- A universal `NEXP^A` query `(progIdx, x, wExp, t)` asking whether `(enumProgram progIdx).toExpMachine`
accepts `x` with some witness of length `2 ^ wExp` within `2 ^ t` steps. -/
abbrev NExpQuery := ℕ × Word × ℕ × ℕ

/-- Weight `progIdx + |x| + wExp + t` controlling stage ordering and block coin length. -/
def queryWeight (u : NExpQuery) : ℕ :=
  u.1 + u.2.1.length + u.2.2.1 + u.2.2.2

/-- Exact `NEXP^A` acceptance predicate for a query `u = (progIdx, x, wExp, t)`. -/
def NExpAccepts (A : Oracle) (u : NExpQuery) : Prop :=
  ∃ w : Word, w.length = 2 ^ u.2.2.1 ∧
    (execSteps (enumProgram u.1).toExpMachine A u.2.1 w (2 ^ u.2.2.2)
      (enumProgram u.1).initState).1 = true

/-- Self-delimiting prefix-free coding tag for `u = (p, x, wExp, t)` in the `true :: ...`
namespace (disjoint from all `false :: r` diagonalization words). -/
def codeTag (u : NExpQuery) : Word :=
  true :: (unaryWord u.1 ++ [false] ++ unaryWord u.2.2.1 ++ [false] ++
    unaryWord u.2.2.2 ++ [false] ++ unaryWord u.2.1.length ++ [false] ++ u.2.1)

/-- Exact length of `codeTag u`. -/
theorem codeTag_length (u : NExpQuery) :
    (codeTag u).length = u.1 + u.2.2.1 + u.2.2.2 + 2 * u.2.1.length + 5 := by
  simp only [codeTag, List.length_cons, List.length_append, List.length_nil, unaryWord_length]
  omega

/-- Helper: unary prefix terminated by `false` is prefix-free. -/
theorem unary_false_prefix_inj {a b : ℕ} {s₁ s₂ : Word}
    (h : unaryWord a ++ false :: s₁ = unaryWord b ++ false :: s₂) :
    a = b ∧ s₁ = s₂ := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [unaryWord] using h
    | succ b' => simp [unaryWord, List.replicate_succ] at h
  | succ a' ih =>
    cases b with
    | zero => simp [unaryWord, List.replicate_succ] at h
    | succ b' =>
      simp only [unaryWord, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have ⟨hab, hs⟩ := ih h
      exact ⟨congrArg Nat.succ hab, hs⟩

/-- `codeTag` is strictly prefix-free: `codeTag u₁ ++ r₁ = codeTag u₂ ++ r₂ → u₁ = u₂ ∧ r₁ = r₂`. -/
theorem codeTag_prefix_free {u₁ u₂ : NExpQuery} {r₁ r₂ : Word}
    (h : codeTag u₁ ++ r₁ = codeTag u₂ ++ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  rcases u₁ with ⟨p₁, x₁, w₁, t₁⟩
  rcases u₂ with ⟨p₂, x₂, w₂, t₂⟩
  simp only [codeTag, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq,
    true_and] at h
  obtain ⟨hp, h1⟩ := unary_false_prefix_inj h
  obtain ⟨hw, h2⟩ := unary_false_prefix_inj h1
  obtain ⟨ht, h3⟩ := unary_false_prefix_inj h2
  obtain ⟨hlen, h4⟩ := unary_false_prefix_inj h3
  have hx : x₁ = x₂ := by
    have htake := congrArg (List.take x₁.length) h4
    rw [List.take_left, hlen, List.take_left] at htake
    exact htake
  subst hp hw ht hx
  have hr : r₁ = r₂ := List.append_cancel_left h4
  exact ⟨rfl, hr⟩

/-- Coding words (`true :: ...`) never collide with diagonalization words (`false :: ...`). -/
theorem codeTag_append_ne_diagWord (u : NExpQuery) (r r' : Word) :
    codeTag u ++ r ≠ diagWord r' := by
  simp [codeTag, diagWord]

/-- Coding block for `NExpQuery u`: `2 ^ (blockCoins (queryWeight u))` strings `codeTag u ++ r`. -/
def codeBlock (u : NExpQuery) : Finset Word :=
  (allWordsOfLen (blockCoins (queryWeight u))).image (codeTag u ++ ·)

/-- `codeBlock u` has cardinality `2 ^ (blockCoins (queryWeight u))`. -/
theorem card_codeBlock (u : NExpQuery) : (codeBlock u).card = 2 ^ blockCoins (queryWeight u) := by
  unfold codeBlock
  rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h), card_allWordsOfLen]

/-- Distinct `codeBlock`s are disjoint. -/
theorem disjoint_codeBlock {u₁ u₂ : NExpQuery} (hne : u₁ ≠ u₂) :
    Disjoint (codeBlock u₁) (codeBlock u₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [codeBlock, Finset.mem_image] at hw1 hw2
  obtain ⟨r₁, _, rfl⟩ := hw1
  obtain ⟨r₂, _, hEq⟩ := hw2
  exact hne (codeTag_prefix_free hEq.symm).1

/-- Every `codeBlock u` is disjoint from every `diagBlock n`. -/
theorem disjoint_codeBlock_diagBlock (u : NExpQuery) (n : ℕ) :
    Disjoint (codeBlock u) (diagBlock n) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [codeBlock, diagBlock, Finset.mem_image] at hw1 hw2
  obtain ⟨r₁, _, rfl⟩ := hw1
  obtain ⟨r₂, _, hEq⟩ := hw2
  exact codeTag_append_ne_diagWord u r₁ r₂ hEq.symm

/-- Unified stage task for `hellerOracle`: either encode an `NExpQuery` or diagonalize at `n`. -/
inductive StageTask where
  -- Encode universal `NEXP` query `u` into `codeBlock u`.
  | encode (u : NExpQuery)
  -- Diagonalize against `diagAssign n` (or freeze to `false`) on `diagBlock n`.
  | diag (n : ℕ)
  deriving DecidableEq

/-- Weight of a `StageTask`. -/
def StageTask.weight : StageTask → ℕ
  | .encode u => queryWeight u
  | .diag n => n

/-- Majority block owned by a `StageTask`. -/
def StageTask.block : StageTask → Finset Word
  | .encode u => codeBlock u
  | .diag n => diagBlock n

/-- Distinct stage tasks own pairwise disjoint majority blocks. -/
theorem StageTask.disjoint_block {t₁ t₂ : StageTask} (hne : t₁ ≠ t₂) :
    Disjoint t₁.block t₂.block := by
  cases t₁ with
  | encode u₁ =>
    cases t₂ with
    | encode u₂ => exact disjoint_codeBlock (fun h => hne (congrArg StageTask.encode h))
    | diag n₂ => exact disjoint_codeBlock_diagBlock u₁ n₂
  | diag n₁ =>
    cases t₂ with
    | encode u₂ => exact (disjoint_codeBlock_diagBlock u₂ n₁).symm
    | diag n₂ => exact disjoint_diagBlock (fun h => hne (congrArg StageTask.diag h))

/-- Explicit duplicate-free list of all `NExpQuery` instances of exact weight `W`. -/
def queriesAtWeight (W : ℕ) : List NExpQuery :=
  (List.range (W + 1)).flatMap fun p =>
    (List.range (W + 1)).flatMap fun l =>
      (wordList l).flatMap fun x =>
        (List.range (W + 1)).flatMap fun wExp =>
          if p + l + wExp ≤ W then [(p, x, wExp, W - (p + l + wExp))] else []

/-- Membership in `queriesAtWeight W` characterizes queries of exact weight `W`. -/
theorem mem_queriesAtWeight_iff (W : ℕ) (u : NExpQuery) :
    u ∈ queriesAtWeight W ↔ queryWeight u = W := by
  rcases u with ⟨p, x, wExp, t⟩
  unfold queriesAtWeight queryWeight
  simp only [List.mem_flatMap, List.mem_range, mem_wordList_iff]
  constructor
  · rintro ⟨p', _, l', _, x', hx', w', _, hmem⟩
    by_cases hle : p' + l' + w' ≤ W
    · simp only [hle, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      omega
    · simp [hle] at hmem
  · intro hw
    refine ⟨p, by omega, x.length, by omega, x, rfl, wExp, by omega, ?_⟩
    have hle : p + x.length + wExp ≤ W := by omega
    simp only [hle, ↓reduceIte, List.mem_singleton, Prod.mk.injEq, true_and]
    omega

/-- `queriesAtWeight W` has no duplicates. -/
theorem queriesAtWeight_nodup (W : ℕ) : (queriesAtWeight W).Nodup := by
  unfold queriesAtWeight
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun l _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ => ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun wExp _ => by split_ifs <;> simp, ?_⟩
        refine List.nodup_range.pairwise_of_forall_ne fun w₁ _ w₂ _ hne => ?_
        intro u hu1 hu2
        by_cases h1 : p + l + w₁ ≤ W <;> by_cases h2 : p + l + w₂ ≤ W <;>
          simp_all
      · refine (wordList_nodup l).pairwise_of_forall_ne fun x₁ _ x₂ _ hne => ?_
        intro u hu1 hu2
        simp only [List.mem_flatMap] at hu1 hu2
        obtain ⟨w₁, _, h1⟩ := hu1; obtain ⟨w₂, _, h2⟩ := hu2
        by_cases c1 : p + l + w₁ ≤ W <;> by_cases c2 : p + l + w₂ ≤ W <;> simp_all
    · refine List.nodup_range.pairwise_of_forall_ne fun l₁ _ l₂ _ hne => ?_
      intro u hu1 hu2
      simp only [List.mem_flatMap, mem_wordList_iff] at hu1 hu2
      obtain ⟨x₁, hx₁, w₁, _, h1⟩ := hu1; obtain ⟨x₂, hx₂, w₂, _, h2⟩ := hu2
      by_cases c1 : p + l₁ + w₁ ≤ W <;> by_cases c2 : p + l₂ + w₂ ≤ W <;> simp_all
  · refine List.nodup_range.pairwise_of_forall_ne fun p₁ _ p₂ _ hne => ?_
    intro u hu1 hu2
    simp only [List.mem_flatMap] at hu1 hu2
    obtain ⟨l₁, _, x₁, _, w₁, _, h1⟩ := hu1; obtain ⟨l₂, _, x₂, _, w₂, _, h2⟩ := hu2
    by_cases c1 : p₁ + l₁ + w₁ ≤ W <;> by_cases c2 : p₂ + l₂ + w₂ ≤ W <;> simp_all

/-- Pointwise monotonicity of `List.sum` under `List.map`. -/
private theorem list_map_sum_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Upper bound on the number of `NExpQuery` instances of exact weight `W`. -/
theorem length_queriesAtWeight_le (W : ℕ) :
    (queriesAtWeight W).length ≤ (W + 1) ^ 2 * 2 ^ (W + 1) := by
  have hSumPow : ((List.range (W + 1)).map (fun l => 2 ^ l)).sum ≤ 2 ^ (W + 1) := by
    induction W with
    | zero => simp
    | succ W ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [Nat.pow_succ 2 (W + 1)]
      omega
  unfold queriesAtWeight
  have h1 : ∀ (p l : ℕ) (x : Word), ((List.range (W + 1)).flatMap fun wExp =>
      if p + l + wExp ≤ W then [(p, x, wExp, W - (p + l + wExp))] else []).length ≤ W + 1 := by
    intro p l x
    rw [List.length_flatMap]
    calc
      ((List.range (W + 1)).map (fun wExp =>
          (if p + l + wExp ≤ W then [(p, x, wExp, W - (p + l + wExp))] else []).length)).sum
          ≤ ((List.range (W + 1)).map (fun _ => 1)).sum :=
        list_map_sum_le _ _ _ fun wExp _ => by split_ifs <;> simp
      _ = W + 1 := by simp [List.map_const']
  have h2 : ∀ (p l : ℕ), ((wordList l).flatMap fun x =>
      (List.range (W + 1)).flatMap fun wExp =>
        if p + l + wExp ≤ W then [(p, x, wExp, W - (p + l + wExp))] else []).length ≤
      2 ^ l * (W + 1) := by
    intro p l
    rw [List.length_flatMap]
    calc
      ((wordList l).map _).sum ≤ ((wordList l).map (fun _ => W + 1)).sum :=
        list_map_sum_le _ _ _ fun x _ => h1 p l x
      _ = 2 ^ l * (W + 1) := by simp [List.map_const', wordList_length]
  have h3 : ∀ p : ℕ, ((List.range (W + 1)).flatMap fun l =>
      (wordList l).flatMap fun x =>
        (List.range (W + 1)).flatMap fun wExp =>
          if p + l + wExp ≤ W then [(p, x, wExp, W - (p + l + wExp))] else []).length ≤
      2 ^ (W + 1) * (W + 1) := by
    intro p
    rw [List.length_flatMap]
    calc
      ((List.range (W + 1)).map _).sum
          ≤ ((List.range (W + 1)).map (fun l => 2 ^ l * (W + 1))).sum :=
        list_map_sum_le _ _ _ fun l _ => h2 p l
      _ = ((List.range (W + 1)).map (fun l => 2 ^ l)).sum * (W + 1) := by
        clear h2 h1 hSumPow
        induction (List.range (W + 1)) with
        | nil => simp
        | cons a as ih => simp [ih, Nat.add_mul]
      _ ≤ 2 ^ (W + 1) * (W + 1) := Nat.mul_le_mul_right (W + 1) hSumPow
  rw [List.length_flatMap]
  calc
    ((List.range (W + 1)).map _).sum
        ≤ ((List.range (W + 1)).map (fun _ => 2 ^ (W + 1) * (W + 1))).sum :=
      list_map_sum_le _ _ _ fun p _ => h3 p
    _ = (W + 1) * (2 ^ (W + 1) * (W + 1)) := by simp [List.map_const']
    _ = (W + 1) ^ 2 * 2 ^ (W + 1) := by ring

/-- Explicit duplicate-free list of all `StageTask`s of exact weight `W`. -/
def tasksAtWeight (W : ℕ) : List StageTask :=
  (queriesAtWeight W).map StageTask.encode ++ [.diag W]

/-- Membership in `tasksAtWeight W` characterizes tasks of exact weight `W`. -/
theorem mem_tasksAtWeight_iff (W : ℕ) (t : StageTask) :
    t ∈ tasksAtWeight W ↔ t.weight = W := by
  cases t with
  | encode u =>
    simp [tasksAtWeight, StageTask.weight, mem_queriesAtWeight_iff]
  | diag n =>
    simp [tasksAtWeight, StageTask.weight]

/-- `tasksAtWeight W` has no duplicates. -/
theorem tasksAtWeight_nodup (W : ℕ) : (tasksAtWeight W).Nodup := by
  unfold tasksAtWeight
  rw [List.nodup_append]
  refine ⟨(queriesAtWeight_nodup W).map (fun _ _ h => StageTask.encode.inj h), List.nodup_singleton _, ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_singleton] at ha hb
  obtain ⟨u, _, rfl⟩ := ha; subst hb; simp

/-- Prefix list of all `StageTask`s of weight `≤ W`, sorted by weight `0, 1, ..., W`. -/
def allTasksUpTo (W : ℕ) : List StageTask :=
  (List.range (W + 1)).flatMap tasksAtWeight

/-- `allTasksUpTo (W + 1)` extends `allTasksUpTo W` by appending `tasksAtWeight (W + 1)`. -/
theorem allTasksUpTo_succ (W : ℕ) :
    allTasksUpTo (W + 1) = allTasksUpTo W ++ tasksAtWeight (W + 1) := by
  unfold allTasksUpTo
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- `allTasksUpTo W₁` is a prefix of `allTasksUpTo W₂` whenever `W₁ ≤ W₂`. -/
theorem allTasksUpTo_isPrefix {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    (allTasksUpTo W₁).IsPrefix (allTasksUpTo W₂) := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [allTasksUpTo_succ]
    exact ih.trans (List.prefix_append _ _)

/-- Membership in `allTasksUpTo W` characterizes tasks of weight `≤ W`. -/
theorem mem_allTasksUpTo_iff (W : ℕ) (t : StageTask) :
    t ∈ allTasksUpTo W ↔ t.weight ≤ W := by
  unfold allTasksUpTo
  simp only [List.mem_flatMap, List.mem_range, mem_tasksAtWeight_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; omega
  · intro h; exact ⟨t.weight, by omega, rfl⟩

/-- `allTasksUpTo W` has no duplicates. -/
theorem allTasksUpTo_nodup (W : ℕ) : (allTasksUpTo W).Nodup := by
  unfold allTasksUpTo
  rw [List.nodup_flatMap]
  refine ⟨fun w _ => tasksAtWeight_nodup w, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun w₁ _ w₂ _ hne => ?_
  intro t ht1 ht2
  rw [mem_tasksAtWeight_iff] at ht1 ht2
  exact hne (ht1.symm.trans ht2)

/-- `allTasksUpTo W` has length at least `W + 1` (at least `.diag w` for each `w ≤ W`). -/
theorem length_allTasksUpTo_ge (W : ℕ) : W + 1 ≤ (allTasksUpTo W).length := by
  induction W with
  | zero => simp [allTasksUpTo, tasksAtWeight]
  | succ W ih =>
    rw [allTasksUpTo_succ, List.length_append]
    have hpos : 1 ≤ (tasksAtWeight (W + 1)).length := by simp [tasksAtWeight]
    omega

/-- Upper bound: `(allTasksUpTo W).length ≤ 2 ^ (4 * W + 3)`. -/
theorem length_allTasksUpTo_le (W : ℕ) : (allTasksUpTo W).length ≤ 2 ^ (4 * W + 3) := by
  have hCubic : (W + 1) * ((W + 1) ^ 2 + 1) ≤ 2 ^ (3 * W + 2) := by
    induction W with
    | zero => norm_num
    | succ W ih =>
      have h8 : 2 ^ (3 * (W + 1) + 2) = 8 * 2 ^ (3 * W + 2) := by
        rw [show 3 * (W + 1) + 2 = (3 * W + 2) + 3 by omega, Nat.pow_add]; ring
      rw [h8]
      nlinarith
  have hAt : ∀ w ≤ W, (tasksAtWeight w).length ≤ ((W + 1) ^ 2 + 1) * 2 ^ (W + 1) := by
    intro w hw
    have h1 := length_queriesAtWeight_le w
    have h2 : (w + 1) ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 2 ^ (w + 1) ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (w + 1) ^ 2 * 2 ^ (w + 1) ≤ (W + 1) ^ 2 * 2 ^ (W + 1) := Nat.mul_le_mul h2 h3
    have h5 : 1 ≤ 2 ^ (W + 1) := Nat.one_le_pow _ 2 (by omega)
    simp only [tasksAtWeight, List.length_append, List.length_map, List.length_singleton]
    have hmul : ((W + 1) ^ 2 + 1) * 2 ^ (W + 1) = (W + 1) ^ 2 * 2 ^ (W + 1) + 2 ^ (W + 1) := by ring
    omega
  have hSum : (allTasksUpTo W).length ≤ (W + 1) * (((W + 1) ^ 2 + 1) * 2 ^ (W + 1)) := by
    unfold allTasksUpTo
    rw [List.length_flatMap]
    calc
      ((List.range (W + 1)).map (fun w => (tasksAtWeight w).length)).sum
          ≤ ((List.range (W + 1)).map (fun _ => ((W + 1) ^ 2 + 1) * 2 ^ (W + 1))).sum :=
        list_map_sum_le _ _ _ fun w hw => hAt w (Nat.lt_succ_iff.mp (List.mem_range.mp hw))
      _ = (W + 1) * (((W + 1) ^ 2 + 1) * 2 ^ (W + 1)) := by simp [List.map_const']
  calc
    (allTasksUpTo W).length ≤ ((W + 1) * ((W + 1) ^ 2 + 1)) * 2 ^ (W + 1) := by linarith
    _ ≤ 2 ^ (3 * W + 2) * 2 ^ (W + 1) := Nat.mul_le_mul_right _ hCubic
    _ = 2 ^ (4 * W + 3) := by rw [← pow_add]; congr 1; omega

/-- Canonical weight-sorted bijection `stageTask : ℕ → StageTask`. -/
def stageTask (k : ℕ) : StageTask :=
  (allTasksUpTo k)[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (length_allTasksUpTo_ge k))

/-- Consistency of `stageTask k` with `allTasksUpTo W` for every `W` with `k < (allTasksUpTo W).length`. -/
theorem stageTask_eq_getElem {k W : ℕ} (hk : k < (allTasksUpTo W).length) :
    stageTask k = (allTasksUpTo W)[k]'hk := by
  by_cases hle : k ≤ W
  · obtain ⟨rest, hrest⟩ := allTasksUpTo_isPrefix hle
    have hlt : k < (allTasksUpTo k).length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (length_allTasksUpTo_ge k)
    simp only [stageTask, ← hrest]
    exact (List.getElem_append_left hlt).symm
  · obtain ⟨rest, hrest⟩ := allTasksUpTo_isPrefix (Nat.le_of_not_ge hle)
    simp only [stageTask, ← hrest]
    exact List.getElem_append_left hk

/-- `stageTask` is injective. -/
theorem stageTask_injective : Function.Injective stageTask := by
  intro j k hEq
  let W := max j k
  have hj : j < (allTasksUpTo W).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left j k)) (length_allTasksUpTo_ge W)
  have hk : k < (allTasksUpTo W).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right j k)) (length_allTasksUpTo_ge W)
  rw [stageTask_eq_getElem hj, stageTask_eq_getElem hk] at hEq
  exact (List.Nodup.getElem_inj_iff (allTasksUpTo_nodup W)).mp hEq

/-- Every `StageTask` occurs at a unique stage index `< (allTasksUpTo t.weight).length`. -/
theorem exists_stageIdx (t : StageTask) :
    ∃ k : ℕ, k < (allTasksUpTo t.weight).length ∧ stageTask k = t := by
  have hmem : t ∈ allTasksUpTo t.weight := (mem_allTasksUpTo_iff t.weight t).mpr le_rfl
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨k, hk, (stageTask_eq_getElem hk).trans hget⟩

/-- `stageTask` is non-decreasing in task weight: `j ≤ k → (stageTask j).weight ≤ (stageTask k).weight`. -/
theorem stageTask_weight_mono {j k : ℕ} (hjk : j ≤ k) :
    (stageTask j).weight ≤ (stageTask k).weight := by
  by_contra hlt
  have hgt : (stageTask k).weight < (stageTask j).weight := Nat.lt_of_not_ge hlt
  let W := (stageTask k).weight
  have hmemK : stageTask k ∈ allTasksUpTo W := (mem_allTasksUpTo_iff W _).mpr le_rfl
  obtain ⟨k', hk', hgetK⟩ := List.getElem_of_mem hmemK
  have hkEq : k = k' := stageTask_injective ((stageTask_eq_getElem hk').trans hgetK).symm
  subst hkEq
  have hjLt : j < (allTasksUpTo W).length := lt_of_le_of_lt hjk hk'
  have hmemJ : stageTask j ∈ allTasksUpTo W := by
    rw [stageTask_eq_getElem hjLt]; exact List.getElem_mem hjLt
  have hjLe : (stageTask j).weight ≤ W := (mem_allTasksUpTo_iff W _).mp hmemJ
  omega

/-- Every stage `k` satisfies `k < 2 ^ (4 * (stageTask k).weight + 3)`. -/
theorem stageIdx_lt_bound (k : ℕ) : k < 2 ^ (4 * (stageTask k).weight + 3) := by
  obtain ⟨k', hk', hEq⟩ := exists_stageIdx (stageTask k)
  have hkk : k = k' := stageTask_injective hEq.symm
  subst hkk
  exact lt_of_lt_of_le hk' (length_allTasksUpTo_le _)

/-- One priority-freezing step for `hellerOracle` at stage `k` (processing `stageTask k`). -/
noncomputable def hellerStep (F : PartialOracle) (k : ℕ) : PartialOracle × Finset Word :=
  match stageTask k with
  | .encode u =>
    letI := Classical.dec (∃ B : Oracle, Extends F B ∧ NExpAccepts B u)
    if h : ∃ B : Oracle, Extends F B ∧ NExpAccepts B u then
      let B := Classical.choose h
      let hB := Classical.choose_spec h
      let w0 := Classical.choose hB.2
      let Q := (execSteps (enumProgram u.1).toExpMachine B u.2.1 w0 (2 ^ u.2.2.2)
        (enumProgram u.1).initState).2
      (freezeBlockDefault (freezeSet F Q B) (codeBlock u) true, Q)
    else
      (freezeBlockDefault F (codeBlock u) false, ∅)
  | .diag n => diagStep F n

/-- `hellerStep F k` refines `F`, freezes at most `2 ^ (stageTask k).weight` external queries,
and only commits strings in `F`, the newly frozen set, or `(stageTask k).block`. -/
theorem hellerStep_refines_and_card (F : PartialOracle) (k : ℕ) :
    Refines F (hellerStep F k).1 ∧
    (hellerStep F k).2.card ≤ 2 ^ (stageTask k).weight ∧
    (∀ w, ((hellerStep F k).1 w).isSome →
      (F w).isSome ∨ w ∈ (hellerStep F k).2 ∨ w ∈ (stageTask k).block) := by
  unfold hellerStep
  cases ht : stageTask k with
  | diag n =>
    simpa [StageTask.weight, StageTask.block] using diagStep_refines_and_card F n
  | encode u =>
    simp only [StageTask.weight, StageTask.block]
    split_ifs with h
    · set B := Classical.choose h
      set w0 := Classical.choose (Classical.choose_spec h).2
      set Q := (execSteps (enumProgram u.1).toExpMachine B u.2.1 w0 (2 ^ u.2.2.2)
        (enumProgram u.1).initState).2
      have hQle : Q.card ≤ 2 ^ queryWeight u := by
        have h1 : Q.card ≤ 2 ^ u.2.2.2 := card_execSteps_le _ _ _ _ _ _
        have h2 : u.2.2.2 ≤ queryWeight u := by unfold queryWeight; omega
        exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
      refine ⟨refines_trans (freezeSet_refines F Q B) (freezeBlockDefault_refines _ _ _),
        hQle, fun w hw => ?_⟩
      cases hF : F w with
      | some b => exact Or.inl (by simp)
      | none =>
        by_cases hq : w ∈ Q
        · exact Or.inr (Or.inl hq)
        · by_cases hb : w ∈ codeBlock u
          · exact Or.inr (Or.inr hb)
          · simp [freezeBlockDefault, freezeSet, hF, hq, hb] at hw
    · refine ⟨freezeBlockDefault_refines F (codeBlock u) false, by simp, fun w hw => ?_⟩
      cases hF : F w with
      | some b => exact Or.inl (by simp)
      | none =>
        by_cases hb : w ∈ codeBlock u
        · exact Or.inr (Or.inr hb)
        · simp [freezeBlockDefault, hF, hb] at hw

/-- Staged partial oracle and accumulated external frozen queries for `hellerOracle`. -/
noncomputable def hellerStagePair : ℕ → PartialOracle × Finset Word
  | 0 => (emptyPartial, ∅)
  | k + 1 =>
    let prev := hellerStagePair k
    let next := hellerStep prev.1 k
    (next.1, prev.2 ∪ next.2)

/-- Stage `k` partial oracle of `hellerOracle`. -/
noncomputable def hellerStage (k : ℕ) : PartialOracle := (hellerStagePair k).1

/-- Stage `k` accumulated external frozen query set of `hellerOracle`. -/
noncomputable def hellerExtFrozen (k : ℕ) : Finset Word := (hellerStagePair k).2

/-- Monotonicity of `hellerStage`. -/
theorem hellerStage_refines {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Refines (hellerStage k₁) (hellerStage k₂) := by
  induction h with
  | refl => exact refines_refl _
  | step _ ih => exact refines_trans ih (hellerStep_refines_and_card _ _).1

/-- Support and external-query budget invariants of `hellerStage k`. -/
theorem hellerStage_invariants (k : ℕ) :
    (hellerExtFrozen k).card ≤ ∑ j ∈ Finset.range k, 2 ^ (stageTask j).weight ∧
    ∀ w, (hellerStage k w).isSome →
      w ∈ hellerExtFrozen k ∨ ∃ j < k, w ∈ (stageTask j).block := by
  induction k with
  | zero =>
    refine ⟨by simp [hellerExtFrozen, hellerStagePair], fun w hw => ?_⟩
    simp [hellerStage, hellerStagePair, emptyPartial] at hw
  | succ k ih =>
    have hstep := hellerStep_refines_and_card (hellerStage k) k
    constructor
    · rw [Finset.sum_range_succ]
      have hu := Finset.card_union_le (hellerExtFrozen k) (hellerStep (hellerStage k) k).2
      exact le_trans hu (Nat.add_le_add ih.1 hstep.2.1)
    · intro w hw
      rcases hstep.2.2 w hw with hprev | hq | hblk
      · rcases ih.2 w hprev with hext | ⟨j, hj, hbj⟩
        · exact Or.inl (Finset.mem_union_left _ hext)
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hbj⟩
      · exact Or.inl (Finset.mem_union_right _ hq)
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hblk⟩

/-- Budget bound at stage `k`: total external frozen queries prior to stage `k` plus `2 ^ W`
uses at most `1/4` of `(stageTask k).block`. -/
theorem hellerStage_budget (k : ℕ) :
    4 * ((hellerExtFrozen k).card + 2 ^ (stageTask k).weight) ≤
      2 ^ blockCoins (stageTask k).weight := by
  set W := (stageTask k).weight
  have hInv := (hellerStage_invariants k).1
  have hSumLe : ∑ j ∈ Finset.range k, 2 ^ (stageTask j).weight ≤ k * 2 ^ W := by
    have hgen : ∀ m, m ≤ k → ∑ j ∈ Finset.range m, 2 ^ (stageTask j).weight ≤ m * 2 ^ W := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, Nat.succ_mul]
        exact Nat.add_le_add (ih (by omega))
          (Nat.pow_le_pow_right (by omega) (stageTask_weight_mono (by omega)))
    exact hgen k le_rfl
  have hkLt := stageIdx_lt_bound k
  have hExtLe : (hellerExtFrozen k).card ≤ 2 ^ (5 * W + 3) := by
    calc
      (hellerExtFrozen k).card ≤ k * 2 ^ W := le_trans hInv hSumLe
      _ ≤ 2 ^ (4 * W + 3) * 2 ^ W := Nat.mul_le_mul_right _ (le_of_lt hkLt)
      _ = 2 ^ (5 * W + 3) := by rw [← pow_add]; congr 1; omega
  have h2WLe : 2 ^ W ≤ 2 ^ (5 * W + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hAdd : (hellerExtFrozen k).card + 2 ^ W ≤ 2 * 2 ^ (5 * W + 3) := by omega
  have hMul : 4 * (2 * 2 ^ (5 * W + 3)) ≤ 2 ^ blockCoins W := by
    unfold blockCoins
    have hpow : 2 ^ (5 * W + 8) = 32 * 2 ^ (5 * W + 3) := by
      rw [show 5 * W + 8 = (5 * W + 3) + 5 by omega, Nat.pow_add]; ring
    rw [hpow]; omega
  exact le_trans (Nat.mul_le_mul_left 4 hAdd) hMul

/-- **Heller 1986 Priority-Freezing Majority-Block Oracle (`hellerOracle`):**
Limit total oracle of `hellerStage`. -/
noncomputable def hellerOracle : Oracle := fun w =>
  letI := Classical.dec (∃ k, (hellerStage k w).isSome)
  if h : ∃ k, (hellerStage k w).isSome then
    (hellerStage (Nat.find h) w).get (Nat.find_spec h)
  else false

/-- `hellerOracle` extends every stage `hellerStage k`. -/
theorem hellerOracle_extends_stage (k : ℕ) : Extends (hellerStage k) hellerOracle := by
  intro w b hw
  classical
  have hex : ∃ j, (hellerStage j w).isSome := ⟨k, by simp [hw]⟩
  unfold hellerOracle
  simp only [hex, ↓reduceDIte]
  set j0 := Nat.find hex
  have hj0Some : (hellerStage j0 w).isSome := Nat.find_spec hex
  have h1 : hellerStage (max j0 k) w = some ((hellerStage j0 w).get hj0Some) :=
    hellerStage_refines (le_max_left j0 k) w _ (Option.some_get hj0Some).symm
  have h2 : hellerStage (max j0 k) w = some b :=
    hellerStage_refines (le_max_right j0 k) w b hw
  rw [h1] at h2
  exact Option.some.inj h2

/-- Pre-frozen strings in `(stageTask k).block` at stage `k` are strictly contained in `hellerExtFrozen k`. -/
theorem hellerStage_prefrozen_in_ext (k : ℕ) :
    ∀ w ∈ (stageTask k).block, (hellerStage k w).isSome → w ∈ hellerExtFrozen k := by
  intro w hw hs
  rcases (hellerStage_invariants k).2 w hs with hext | ⟨j, hj, hbj⟩
  · exact hext
  · have hne : stageTask j ≠ stageTask k := fun h => (Nat.ne_of_lt hj) (stageTask_injective h)
    exact False.elim (Finset.disjoint_left.mp (StageTask.disjoint_block hne) hbj hw)

/-- **Core Coding Guarantee of `hellerOracle`:** For EVERY `NExpQuery u`:
- If `NExpAccepts hellerOracle u`, then `≥ 3/4` of `codeBlock u` belongs to `hellerOracle`.
- If `¬ NExpAccepts hellerOracle u`, then `≤ 1/4` of `codeBlock u` belongs to `hellerOracle`. -/
theorem hellerOracle_codeBlock_density (u : NExpQuery) :
    (NExpAccepts hellerOracle u →
      3 * 2 ^ blockCoins (queryWeight u) ≤
        4 * ((allWordsOfLen (blockCoins (queryWeight u))).filter
          (fun r => hellerOracle (codeTag u ++ r) = true)).card) ∧
    (¬ NExpAccepts hellerOracle u →
      4 * ((allWordsOfLen (blockCoins (queryWeight u))).filter
        (fun r => hellerOracle (codeTag u ++ r) = true)).card ≤
          2 ^ blockCoins (queryWeight u)) := by
  obtain ⟨k, _, htk⟩ := exists_stageIdx (.encode u)
  have hExtNext : Extends (hellerStep (hellerStage k) k).1 hellerOracle :=
    hellerOracle_extends_stage (k + 1)
  have hExtCur : Extends (hellerStage k) hellerOracle := hellerOracle_extends_stage k
  have hPre : ∀ w ∈ codeBlock u, (hellerStage k w).isSome → w ∈ hellerExtFrozen k := by
    intro w hw hs
    exact hellerStage_prefrozen_in_ext k w (by simpa [htk, StageTask.block] using hw) hs
  have hBud : 4 * ((hellerExtFrozen k).card + 2 ^ queryWeight u) ≤ 2 ^ blockCoins (queryWeight u) := by
    simpa [htk, StageTask.weight] using hellerStage_budget k
  have hCardEq : ((codeBlock u).filter (fun w => hellerOracle w = true)).card =
      ((allWordsOfLen (blockCoins (queryWeight u))).filter
        (fun r => hellerOracle (codeTag u ++ r) = true)).card := by
    symm
    refine Finset.card_bij (fun r _ => codeTag u ++ r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, mem_allWordsOfLen] at hr
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨r, (mem_allWordsOfLen _ r).mpr hr.1, rfl⟩, hr.2⟩
    · intro _ _ _ _ h; exact List.append_cancel_left h
    · intro w hw
      simp only [Finset.mem_filter, codeBlock, Finset.mem_image, mem_allWordsOfLen] at hw
      obtain ⟨⟨r, hr, rfl⟩, hA⟩ := hw
      exact ⟨r, Finset.mem_filter.mpr ⟨(mem_allWordsOfLen _ r).mpr hr, hA⟩, rfl⟩
  simp only [← hCardEq]
  by_cases hex : ∃ B : Oracle, Extends (hellerStage k) B ∧ NExpAccepts B u
  · set B := Classical.choose hex
    have hB := Classical.choose_spec hex
    set w0 := Classical.choose hB.2
    have hw0 := Classical.choose_spec hB.2
    set Q := (execSteps (enumProgram u.1).toExpMachine B u.2.1 w0 (2 ^ u.2.2.2)
      (enumProgram u.1).initState).2
    have hQle : Q.card ≤ 2 ^ queryWeight u := by
      have h1 : Q.card ≤ 2 ^ u.2.2.2 := card_execSteps_le _ _ _ _ _ _
      have h2 : u.2.2.2 ≤ queryWeight u := by unfold queryWeight; omega
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
    have hEt : Extends (freezeBlockDefault (freezeSet (hellerStage k) Q B) (codeBlock u) true)
        hellerOracle := by
      simpa [hellerStep, htk, hex, B, w0, Q] using hExtNext
    have hEfq : Extends (freezeSet (hellerStage k) Q B) hellerOracle :=
      extends_of_refines (freezeBlockDefault_refines _ _ _) hEt
    have hAgree : ∀ q ∈ Q, hellerOracle q = B q := agree_on_freezeSet hB.1 hEfq
    have hExecEq := execSteps_eq_of_oracle_agree (enumProgram u.1).toExpMachine B hellerOracle
      u.2.1 w0 (2 ^ u.2.2.2) (enumProgram u.1).initState hAgree
    have hAccH : NExpAccepts hellerOracle u := ⟨w0, hw0.1, by rw [hExecEq]; exact hw0.2⟩
    have hSubQ : ∀ w ∈ codeBlock u, (freezeSet (hellerStage k) Q B w).isSome →
        w ∈ hellerExtFrozen k ∪ Q := by
      intro w hw hs
      rcases freezeSet_isSome_mem hs with hFw | hq
      · exact Finset.mem_union_left Q (hPre w hw hFw)
      · exact Finset.mem_union_right _ hq
    have hGe := card_true_ge_of_freezeBlockDefault_true hEt hSubQ
    rw [card_codeBlock] at hGe
    have huCard := Finset.card_union_le (hellerExtFrozen k) Q
    exact ⟨fun _ => by omega, fun hnot => False.elim (hnot hAccH)⟩
  · have hEf : Extends (freezeBlockDefault (hellerStage k) (codeBlock u) false) hellerOracle := by
      simpa [hellerStep, htk, hex] using hExtNext
    have hNoH : ¬ NExpAccepts hellerOracle u := fun hAcc => hex ⟨hellerOracle, hExtCur, hAcc⟩
    have hLe := card_true_le_of_freezeBlockDefault_false hEf hPre
    have h4E : 4 * (hellerExtFrozen k).card ≤ 2 ^ blockCoins (queryWeight u) :=
      le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hBud
    exact ⟨fun hAcc => False.elim (hNoH hAcc), fun _ => by omega⟩

/-- `hellerOracle` satisfies the exact `3/4`-vs-`1/4` promise on EVERY diagonal block `n`. -/
theorem hellerOracle_diagBlock_promise (n : ℕ) :
    3 * 2 ^ blockCoins n ≤
      4 * ((allWordsOfLen (blockCoins n)).filter (fun r => hellerOracle (false :: r) = true)).card ∨
    4 * ((allWordsOfLen (blockCoins n)).filter (fun r => hellerOracle (false :: r) = true)).card ≤
      2 ^ blockCoins n := by
  obtain ⟨k, _, htk⟩ := exists_stageIdx (.diag n)
  have hExt : Extends (diagStep (hellerStage k) n).1 hellerOracle := by
    simpa [hellerStage, hellerStagePair, hellerStep, htk] using hellerOracle_extends_stage (k + 1)
  have hPre : ∀ w ∈ diagBlock n, (hellerStage k w).isSome → w ∈ hellerExtFrozen k := by
    intro w hw hs
    exact hellerStage_prefrozen_in_ext k w (by simpa [htk, StageTask.block] using hw) hs
  have hBud : 4 * ((hellerExtFrozen k).card + 2 ^ n) ≤ 2 ^ blockCoins n := by
    simpa [htk, StageTask.weight] using hellerStage_budget k
  exact (diagStep_density_and_kill hExt hPre hBud).1

/-- `hellerOracle` kills EVERY `NP` verifier against `MajLang hellerOracle`. -/
theorem hellerOracle_majLang_not_in_np : ¬ InNPA hellerOracle (MajLang hellerOracle) := by
  rintro ⟨P, wc, wd, _, hL⟩
  obtain ⟨e, he⟩ := enumDiagTarget_surjective (P, wc, wd, false)
  let n := diagWeight e
  obtain ⟨k, _, htk⟩ := exists_stageIdx (.diag n)
  have hExt : Extends (diagStep (hellerStage k) n).1 hellerOracle := by
    simpa [hellerStage, hellerStagePair, hellerStep, htk] using hellerOracle_extends_stage (k + 1)
  have hPre : ∀ w ∈ diagBlock n, (hellerStage k w).isSome → w ∈ hellerExtFrozen k := by
    intro w hw hs
    exact hellerStage_prefrozen_in_ext k w (by simpa [htk, StageTask.block] using hw) hs
  have hBud : 4 * ((hellerExtFrozen k).card + 2 ^ n) ≤ 2 ^ blockCoins n := by
    simpa [htk, StageTask.weight] using hellerStage_budget k
  have hKill := (diagStep_density_and_kill hExt hPre hBud).2 e (diagAssign_diagWeight e)
  simp only [he, ↓reduceIte] at hKill
  have hMatch := hL (unaryWord n)
  simp only [unaryWord_length] at hMatch
  have hc := hMatch.symm.trans hKill
  exact (fun hp => (hc.mp hp) hp) (hc.mpr fun hp => (hc.mp hp) hp)

/-- `hellerOracle` kills EVERY `co-NP` verifier against `MajLang hellerOracle`. -/
theorem hellerOracle_majLang_not_in_conp : ¬ InCoNPA hellerOracle (MajLang hellerOracle) := by
  rintro ⟨P, wc, wd, _, hL⟩
  obtain ⟨e, he⟩ := enumDiagTarget_surjective (P, wc, wd, true)
  let n := diagWeight e
  obtain ⟨k, _, htk⟩ := exists_stageIdx (.diag n)
  have hExt : Extends (diagStep (hellerStage k) n).1 hellerOracle := by
    simpa [hellerStage, hellerStagePair, hellerStep, htk] using hellerOracle_extends_stage (k + 1)
  have hPre : ∀ w ∈ diagBlock n, (hellerStage k w).isSome → w ∈ hellerExtFrozen k := by
    intro w hw hs
    exact hellerStage_prefrozen_in_ext k w (by simpa [htk, StageTask.block] using hw) hs
  have hBud : 4 * ((hellerExtFrozen k).card + 2 ^ n) ≤ 2 ^ blockCoins n := by
    simpa [htk, StageTask.weight] using hellerStage_budget k
  have hKill := (diagStep_density_and_kill hExt hPre hBud).2 e (diagAssign_diagWeight e)
  simp only [he, Bool.true_eq_false, ↓reduceIte] at hKill
  have hMatch := hL (unaryWord n)
  simp only [unaryWord_length] at hMatch
  have hc := hMatch.symm.trans hKill
  exact (fun hp => (hc.mp hp) hp) (hc.mpr fun hp => (hc.mp hp) hp)

end PNP.Heller86
