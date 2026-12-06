/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Non-Crossing Partitions, Free Cumulants, and the `R`-Transform

This module develops the combinatorial core of free probability in a form that the Lean kernel
can evaluate without choice: set partitions of `{0, …, n - 1}` are restricted growth words,
non-crossing partitions are those words without a crossing pattern `a < b < c < d` with
`a ~ c`, `b ~ d`, `a ≁ b`, and free cumulants are computed from moments by Möbius inversion over
the non-crossing lattice `NC(n)`.

1. **Restricted growth words and `NC(n)`.** `rgsWords n` lists every set partition of an
   `n`-element ordered set exactly once (Bell numbers `1, 1, 2, 5, 15, 52, 203, 877`), and
   `ncWords n` filters out the crossing ones. The kernel verifies `|NC(n)| = C_n` for `n ≤ 7`
   (`ncWords_card_eq_catalan`), where the Catalan numbers `catalanNum` satisfy the Segner
   recursion for every `n` (`catalanNum_succ`), and the Narayana refinement
   `n · N(n, k) = C(n, k) · C(n, k - 1)` for `n ≤ 6` (`narayana_closed_form`).
2. **Möbius function of `NC(n)`.** `mobiusBottomTop n` computes `μ_{NC}(0_n, 1_n)` by the
   defining recursion over the refinement order, and the kernel confirms Speicher's formula
   `μ_{NC}(0_n, 1_n) = (-1)^(n-1) C_{n-1}` for `1 ≤ n ≤ 6` (`speicher_mobius_values`).
3. **Free moment–cumulant formula.** `momentOfCumulants κ n = ∑_{π ∈ NC(n)} κ_π` and its
   inverse `freeCumulant`. The low-order identities are proved for symbolic sequences
   (`momentOfCumulants_two`, `_three`, `_four`, `freeCumulant_one`, `_two`, `_three`), and
   inversion `freeCumulant (momentOfCumulants κ) n = κ n` holds for every `κ` and `n ≤ 4`
   (`freeCumulant_momentOfCumulants`).
4. **`R`-transform linearization.** Free additive convolution `freeAdd` is defined by adding
   free cumulants; the truncated `R`-transform is additive for arbitrary moment sequences
   (`rTransform_freeAdd`). The semicircle law (`κ₂ = 1`, other cumulants `0`) has moments
   `1, 0, 1, 0, 2, 0, 5`, the free Poisson law of rate `λ` (`κ_k = λ`) has the Narayana
   polynomials as moments (proved symbolically up to order `4`), and the Wigner `⊞`
   Marchenko–Pastur moments are `1, 1, 3, 8, 26, 87, 308`.
5. **Kreweras complement and free multiplicative convolution.** `kreweras` computes the
   Kreweras complement by brute force; `|π| + |K(π)| = n + 1` for `n ≤ 4`, and the free
   multiplicative square of the free Poisson law has the Fuss–Catalan moments `1, 3, 12, 55`
   (`freePoisson_freeMul_fussCatalan`), matching the multiplicativity of the `S`-transform
   `S(z) = (1 + z)⁻¹ ↦ (1 + z)⁻²`.

## Scope

The bijection between `NC(n)` and Catalan objects is verified only for `n ≤ 7`; the general
Möbius formula, the general inversion theorem, and analytic properties of the `R`- and
`S`-transforms (Voiculescu's theorem that freeness linearizes `R`) are not formalized here.
Free convolution is defined at the level of moment sequences; no operator-algebraic notion of
freeness appears in this module.

## References

- Roland Speicher (1994), *"Multiplicative functions on the lattice of non-crossing partitions
  and free convolution"*, *Math. Ann.* 298:611–628 (`doi:10.1007/bf01459754`).
- Alexandru Nica and Roland Speicher (2006), *Lectures on the Combinatorics of Free
  Probability*, Cambridge University Press (`doi:10.1017/CBO9780511735127`).
- Dan Voiculescu (1986), *"Addition of certain non-commuting random variables"*,
  *J. Funct. Anal.* 66(3):323–346 (`doi:10.1016/0022-1236(86)90062-5`).
- Dan Voiculescu (1991), *"Limit laws for random matrices and free products"*,
  *Invent. Math.* 104:201–220 (`doi:10.1007/BF01245072`).

## Prior Art

The community library `https://github.com/cslib-community/cslib-frontier` contains related
Lean developments: planted-clique algorithms and probability (`Algorithms/PlantedClique/*`,
`Probability/PlantedClique/*`), tracial GNS and `C*`-algebra infrastructure (`TracialGNS.lean`,
`CStar.lean`), non-crossing polygonal partitions (`Polygonal/Noncrossing.lean`), and sub-Gaussian
tails (`SubGaussian.lean`). The present module is an independent, kernel-evaluable treatment.
-/

namespace PNP.FreeProbNonCrossingCumulantsCore

/-! ## Section 1: Restricted Growth Words -/

/-- The number of blocks of a restricted growth word, i.e. one more than its largest label
(`0` for the empty word). -/
def numBlocks (w : List ℕ) : ℕ := w.foldr (fun a b => max (a + 1) b) 0

/-- All restricted growth words of length `n`: word `w` labels position `i` by the index of its
block, and each new label is at most one more than every earlier label. These enumerate the set
partitions of `{0, …, n - 1}` exactly once. -/
def rgsWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (rgsWords n).flatMap fun w => (List.range (numBlocks w + 1)).map fun b => w ++ [b]

/-- Every restricted growth word in `rgsWords n` has length `n`. -/
theorem length_of_mem_rgsWords : ∀ {n : ℕ} {w : List ℕ}, w ∈ rgsWords n → w.length = n
  | 0, w, h => by
      simp only [rgsWords, List.mem_singleton] at h
      simp [h]
  | n + 1, w, h => by
      simp only [rgsWords, List.mem_flatMap, List.mem_map] at h
      obtain ⟨v, hv, b, -, rfl⟩ := h
      simp [length_of_mem_rgsWords hv]

/-- The Bell numbers `B_0, …, B_7` count the restricted growth words. -/
theorem rgsWords_card_values :
    (List.range 8).map (fun n => (rgsWords n).length) = [1, 1, 2, 5, 15, 52, 203, 877] := by
  decide +kernel

/-! ## Section 2: Crossings and the Non-Crossing Partitions `NC(n)` -/

/-- A word is crossing if there are positions `a < b < c < d` with `a, c` in one block and
`b, d` in a different block. -/
def isCrossing (w : List ℕ) : Bool :=
  let n := w.length
  (List.range n).any fun a => (List.range n).any fun b => decide (a < b) &&
    (List.range n).any fun c => decide (b < c) && (List.range n).any fun d => decide (c < d) &&
      (w.getD a 0 == w.getD c 0) && (w.getD b 0 == w.getD d 0) && (w.getD a 0 != w.getD b 0)

/-- The non-crossing partitions `NC(n)` as restricted growth words. -/
def ncWords (n : ℕ) : List (List ℕ) := (rgsWords n).filter fun w => !isCrossing w

/-- Membership in `ncWords n`: a restricted growth word of length `n` without crossings. -/
theorem mem_ncWords {n : ℕ} {w : List ℕ} :
    w ∈ ncWords n ↔ w ∈ rgsWords n ∧ isCrossing w = false := by
  simp [ncWords]

/-- Every non-crossing word in `ncWords n` has length `n`. -/
theorem length_of_mem_ncWords {n : ℕ} {w : List ℕ} (h : w ∈ ncWords n) : w.length = n :=
  length_of_mem_rgsWords (mem_ncWords.1 h).1

/-- `NC(n)` is a sublist of all set partitions, so `|NC(n)| ≤ B_n`. -/
theorem ncWords_card_le (n : ℕ) : (ncWords n).length ≤ (rgsWords n).length :=
  List.length_filter_le _ _

/-- The smallest crossing partition: `{{0, 2}, {1, 3}}` is a set partition of `4` points that is
not non-crossing. -/
theorem crossing_witness : [0, 1, 0, 1] ∈ rgsWords 4 ∧ isCrossing [0, 1, 0, 1] = true := by
  decide

/-! ### Catalan numbers -/

/-- The table `[C_0, …, C_n]` of Catalan numbers built by the Segner recursion. -/
def catalanTable : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let t := catalanTable n
    t ++ [((List.range (n + 1)).map fun i => t.getD i 0 * t.getD (n - i) 0).sum]

/-- The `n`-th Catalan number `C_n`. -/
def catalanNum (n : ℕ) : ℕ := (catalanTable n).getD n 0

/-- The Catalan table up to `n` has `n + 1` entries. -/
theorem length_catalanTable : ∀ n, (catalanTable n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [catalanTable, length_catalanTable n]

/-- Entries of every Catalan table agree with `catalanNum`. -/
theorem catalanTable_getD : ∀ {m i : ℕ}, i ≤ m → (catalanTable m).getD i 0 = catalanNum i
  | 0, i, h => by
      obtain rfl : i = 0 := by omega
      rfl
  | m + 1, i, h => by
      rcases Nat.lt_or_ge i (m + 1) with hi | hi
      · have hlen : i < (catalanTable m).length := by rw [length_catalanTable]; exact hi
        have hstep : (catalanTable (m + 1)).getD i 0 = (catalanTable m).getD i 0 := by
          simp only [catalanTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
        rw [hstep, catalanTable_getD (by omega)]
      · obtain rfl : i = m + 1 := by omega
        rfl

/-- **Segner recursion.** `C_{n+1} = ∑_{i ≤ n} C_i C_{n-i}` for every `n`. -/
theorem catalanNum_succ (n : ℕ) :
    catalanNum (n + 1) =
      ((List.range (n + 1)).map fun i => catalanNum i * catalanNum (n - i)).sum := by
  have hlen : (catalanTable n).length = n + 1 := length_catalanTable n
  have hlast : catalanNum (n + 1) =
      ((List.range (n + 1)).map fun i =>
        (catalanTable n).getD i 0 * (catalanTable n).getD (n - i) 0).sum := by
    simp only [catalanNum, catalanTable, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen]
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.1 hi)
  rw [catalanTable_getD hi', catalanTable_getD (Nat.sub_le n i)]

/-- The Catalan numbers `C_0, …, C_10`. -/
theorem catalanNum_values :
    (List.range 11).map catalanNum = [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796] := by
  decide +kernel

/-- Agreement with the closed form `C_n = binom(2n, n) / (n + 1)` for `n ≤ 7`. -/
theorem catalanNum_eq_centralBinom_div :
    (List.range 8).map catalanNum = (List.range 8).map fun n => n.centralBinom / (n + 1) := by
  decide +kernel

/-- **Catalan cardinality of `NC(n)`.** The kernel verifies `|NC(n)| = C_n` for `n ≤ 7`
(values `1, 1, 2, 5, 14, 42, 132, 429`). -/
theorem ncWords_card_eq_catalan :
    (List.range 8).map (fun n => (ncWords n).length) = (List.range 8).map catalanNum := by
  decide +kernel

/-- The explicit sizes `|NC(1)|, …, |NC(5)| = 1, 2, 5, 14, 42`. -/
theorem ncWords_card_one_to_five :
    (ncWords 1).length = 1 ∧ (ncWords 2).length = 2 ∧ (ncWords 3).length = 5 ∧
      (ncWords 4).length = 14 ∧ (ncWords 5).length = 42 := by
  decide +kernel

/-- The number of non-crossing partitions of `n` points with exactly `k` blocks
(the Narayana number `N(n, k)`). -/
def narayanaCount (n k : ℕ) : ℕ := ((ncWords n).filter fun w => numBlocks w == k).length

/-- **Narayana refinement.** `n · N(n, k) = binom(n, k) · binom(n, k - 1)` for `1 ≤ k ≤ n ≤ 6`. -/
theorem narayana_closed_form :
    (List.range 7).all (fun n => (List.range (n + 1)).all fun k =>
      k == 0 || n * narayanaCount n k == n.choose k * n.choose (k - 1)) = true := by
  decide +kernel

/-! ## Section 3: The Möbius Function of `NC(n)` -/

/-- Refinement order on words of equal length: `σ ≤ π` if every block of `σ` lies inside a block
of `π`. -/
def refines (σ π : List ℕ) : Bool :=
  (List.range σ.length).all fun a => (List.range σ.length).all fun b =>
    !(σ.getD a 0 == σ.getD b 0) || (π.getD a 0 == π.getD b 0)

/-- `NC(n)` listed by decreasing number of blocks, so that every partition appears after all
partitions strictly finer than it. -/
def ncByBlocksDesc (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).reverse.flatMap fun b => (ncWords n).filter fun w => numBlocks w == b

/-- One step of the Möbius recursion from the bottom `bot`: `μ(bot, bot) = 1` and
`μ(bot, ρ) = -∑_{bot ≤ σ < ρ} μ(bot, σ)`. -/
def mobiusStep (bot : List ℕ) (acc : List (List ℕ × ℤ)) (ρ : List ℕ) : List (List ℕ × ℤ) :=
  acc ++ [(ρ, if ρ == bot then 1 else -((acc.filter fun p => refines p.1 ρ).map Prod.snd).sum)]

/-- The table of values `μ_{NC}(0_n, ρ)` for all `ρ ∈ NC(n)`. -/
def ncMobiusTable (n : ℕ) : List (List ℕ × ℤ) :=
  (ncByBlocksDesc n).foldl (mobiusStep (List.range n)) []

/-- The Möbius value `μ_{NC}(0_n, 1_n)` between the finest and the coarsest partition. -/
def mobiusBottomTop (n : ℕ) : ℤ :=
  (((ncMobiusTable n).find? fun p => p.1 == List.replicate n 0).map Prod.snd).getD 0

/-- **Speicher's Möbius formula.** `μ_{NC}(0_n, 1_n) = (-1)^(n-1) C_{n-1}` for `1 ≤ n ≤ 6`,
with values `1, -1, 2, -5, 14, -42`. -/
theorem speicher_mobius_values :
    (List.range 6).map (fun n => mobiusBottomTop (n + 1)) =
      (List.range 6).map (fun n => (-1) ^ n * (catalanNum n : ℤ)) := by
  decide +kernel

/-- The explicit Möbius values `1, -1, 2, -5, 14, -42`. -/
theorem speicher_mobius_explicit :
    (List.range 6).map (fun n => mobiusBottomTop (n + 1)) = [1, -1, 2, -5, 14, -42] := by
  decide +kernel

/-! ## Section 4: The Free Moment–Cumulant Formula -/

/-- The block sizes of a restricted growth word, listed by block label. -/
def blockSizes (w : List ℕ) : List ℕ := (List.range (numBlocks w)).map fun b => w.count b

/-- The multiplicative extension `κ_π = ∏_{B ∈ π} κ_{|B|}`. -/
def partProd (κ : ℕ → ℤ) (w : List ℕ) : ℤ := ((blockSizes w).map κ).prod

/-- The free moment–cumulant formula `m_n = ∑_{π ∈ NC(n)} κ_π`. -/
def momentOfCumulants (κ : ℕ → ℤ) (n : ℕ) : ℤ := ((ncWords n).map (partProd κ)).sum

/-- Block sizes of all proper (at least two-block) non-crossing partitions of `n` points. -/
def properBlockSizes (n : ℕ) : List (List ℕ) :=
  ((ncWords n).filter fun w => numBlocks w != 1).map blockSizes

/-- The table `[κ_0, …, κ_N]` of free cumulants of a moment sequence `m`, defined by inverting
the moment–cumulant formula one order at a time: `κ_n = m_n - ∑_{π ∈ NC(n), π ≠ 1_n} κ_π`. -/
def cumulantTable (m : ℕ → ℤ) : ℕ → List ℤ
  | 0 => [0]
  | N + 1 =>
    let t := cumulantTable m N
    t ++ [m (N + 1) - ((properBlockSizes (N + 1)).map fun bs => (bs.map fun s => t.getD s 0).prod).sum]

/-- The `n`-th free cumulant `κ_n` of a moment sequence `m`. -/
def freeCumulant (m : ℕ → ℤ) (n : ℕ) : ℤ := (cumulantTable m n).getD n 0

/-- `momentOfCumulants` written in terms of the block-size lists of `NC(n)`. -/
theorem momentOfCumulants_eq_blockSizes (κ : ℕ → ℤ) (n : ℕ) :
    momentOfCumulants κ n = (((ncWords n).map blockSizes).map fun bs => (bs.map κ).prod).sum := by
  simp only [momentOfCumulants, List.map_map]
  rfl

/-- Block sizes of `NC(1)`. -/
theorem ncBlockSizes_one : (ncWords 1).map blockSizes = [[1]] := by decide

/-- Block sizes of `NC(2)`. -/
theorem ncBlockSizes_two : (ncWords 2).map blockSizes = [[2], [1, 1]] := by decide

/-- Block sizes of `NC(3)`. -/
theorem ncBlockSizes_three :
    (ncWords 3).map blockSizes = [[3], [2, 1], [2, 1], [1, 2], [1, 1, 1]] := by decide

/-- Block sizes of `NC(4)`. -/
theorem ncBlockSizes_four :
    (ncWords 4).map blockSizes =
      [[4], [3, 1], [3, 1], [2, 2], [2, 1, 1], [3, 1], [2, 1, 1], [2, 2], [1, 3], [1, 2, 1],
        [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]] := by
  decide +kernel

/-- Proper block sizes of `NC(1)`, `NC(2)`, `NC(3)`, and `NC(4)`. -/
theorem properBlockSizes_values :
    properBlockSizes 1 = [] ∧ properBlockSizes 2 = [[1, 1]] ∧
      properBlockSizes 3 = [[2, 1], [2, 1], [1, 2], [1, 1, 1]] ∧
      properBlockSizes 4 =
        [[3, 1], [3, 1], [2, 2], [2, 1, 1], [3, 1], [2, 1, 1], [2, 2], [1, 3], [1, 2, 1],
          [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]] := by
  decide +kernel

/-- `m_0 = 1` for every cumulant sequence. -/
theorem momentOfCumulants_zero (κ : ℕ → ℤ) : momentOfCumulants κ 0 = 1 :=
  rfl

/-- `m_1 = κ_1`. -/
theorem momentOfCumulants_one (κ : ℕ → ℤ) : momentOfCumulants κ 1 = κ 1 := by
  rw [momentOfCumulants_eq_blockSizes, ncBlockSizes_one]
  simp

/-- `m_2 = κ_2 + κ_1²`. -/
theorem momentOfCumulants_two (κ : ℕ → ℤ) : momentOfCumulants κ 2 = κ 2 + κ 1 ^ 2 := by
  rw [momentOfCumulants_eq_blockSizes, ncBlockSizes_two]
  simp
  ring

/-- `m_3 = κ_3 + 3 κ_2 κ_1 + κ_1³`. -/
theorem momentOfCumulants_three (κ : ℕ → ℤ) :
    momentOfCumulants κ 3 = κ 3 + 3 * κ 2 * κ 1 + κ 1 ^ 3 := by
  rw [momentOfCumulants_eq_blockSizes, ncBlockSizes_three]
  simp
  ring

/-- `m_4 = κ_4 + 4 κ_3 κ_1 + 2 κ_2² + 6 κ_2 κ_1² + κ_1⁴` (only non-crossing pairings of blocks
contribute, so the classical coefficient `3` of `κ_2²` drops to `2`). -/
theorem momentOfCumulants_four (κ : ℕ → ℤ) :
    momentOfCumulants κ 4 = κ 4 + 4 * κ 3 * κ 1 + 2 * κ 2 ^ 2 + 6 * κ 2 * κ 1 ^ 2 + κ 1 ^ 4 := by
  rw [momentOfCumulants_eq_blockSizes, ncBlockSizes_four]
  simp
  ring

/-- `κ_1 = m_1` (the mean). -/
theorem freeCumulant_one (m : ℕ → ℤ) : freeCumulant m 1 = m 1 := by
  simp [freeCumulant, cumulantTable, properBlockSizes_values.1]

/-- `κ_2 = m_2 - m_1²` (the variance). -/
theorem freeCumulant_two (m : ℕ → ℤ) : freeCumulant m 2 = m 2 - m 1 ^ 2 := by
  simp [freeCumulant, cumulantTable, properBlockSizes_values.1, properBlockSizes_values.2.1]
  ring

/-- `κ_3 = m_3 - 3 m_2 m_1 + 2 m_1³`. -/
theorem freeCumulant_three (m : ℕ → ℤ) :
    freeCumulant m 3 = m 3 - 3 * m 2 * m 1 + 2 * m 1 ^ 3 := by
  simp [freeCumulant, cumulantTable, properBlockSizes_values.1, properBlockSizes_values.2.1,
    properBlockSizes_values.2.2.1]
  ring

/-- `κ_4 = m_4 - 4 m_3 m_1 - 2 m_2² + 10 m_2 m_1² - 5 m_1⁴`. -/
theorem freeCumulant_four (m : ℕ → ℤ) :
    freeCumulant m 4 = m 4 - 4 * m 3 * m 1 - 2 * m 2 ^ 2 + 10 * m 2 * m 1 ^ 2 - 5 * m 1 ^ 4 := by
  simp [freeCumulant, cumulantTable, properBlockSizes_values.1, properBlockSizes_values.2.1,
    properBlockSizes_values.2.2.1, properBlockSizes_values.2.2.2]
  ring

/-- **Moment–cumulant inversion.** For every cumulant sequence `κ` and every `1 ≤ n ≤ 4`, the
free cumulants of the moments `∑_{π ∈ NC(n)} κ_π` are `κ` again. -/
theorem freeCumulant_momentOfCumulants (κ : ℕ → ℤ) :
    freeCumulant (momentOfCumulants κ) 1 = κ 1 ∧ freeCumulant (momentOfCumulants κ) 2 = κ 2 ∧
      freeCumulant (momentOfCumulants κ) 3 = κ 3 ∧
      freeCumulant (momentOfCumulants κ) 4 = κ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [freeCumulant_one, momentOfCumulants_one]
  · rw [freeCumulant_two, momentOfCumulants_two, momentOfCumulants_one]
    ring
  · rw [freeCumulant_three, momentOfCumulants_three, momentOfCumulants_two,
      momentOfCumulants_one]
    ring
  · rw [freeCumulant_four, momentOfCumulants_four, momentOfCumulants_three,
      momentOfCumulants_two, momentOfCumulants_one]
    ring

/-! ## Section 5: Free Additive Convolution and the `R`-Transform -/

/-- Free additive convolution at the level of moment sequences: add the free cumulants and
return to moments. -/
def freeAdd (m₁ m₂ : ℕ → ℤ) (n : ℕ) : ℤ :=
  momentOfCumulants (fun s => freeCumulant m₁ s + freeCumulant m₂ s) n

/-- The first `N` coefficients `κ_1, …, κ_N` of the `R`-transform `R(z) = ∑_{i ≥ 0} κ_{i+1} z^i`. -/
def rTransformCoeffs (m : ℕ → ℤ) (N : ℕ) : List ℤ :=
  (List.range N).map fun i => freeCumulant m (i + 1)

/-- **`R`-transform linearization (truncated at order `4`).** For arbitrary moment sequences
`m₁, m₂`, `R_{m₁ ⊞ m₂} = R_{m₁} + R_{m₂}` coefficientwise up to `z³`. -/
theorem rTransform_freeAdd (m₁ m₂ : ℕ → ℤ) :
    rTransformCoeffs (freeAdd m₁ m₂) 4 =
      List.zipWith (· + ·) (rTransformCoeffs m₁ 4) (rTransformCoeffs m₂ 4) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    freeCumulant_momentOfCumulants (fun s => freeCumulant m₁ s + freeCumulant m₂ s)
  have hadd : freeAdd m₁ m₂ = momentOfCumulants fun s => freeCumulant m₁ s + freeCumulant m₂ s :=
    rfl
  simp [rTransformCoeffs, hadd, List.range_succ, h1, h2, h3, h4]

/-- The free cumulants of the semicircle law: `κ_2 = 1` and all other cumulants vanish. -/
def semicircleCumulant (s : ℕ) : ℤ := if s = 2 then 1 else 0

/-- The free cumulants of the free Poisson (Marchenko–Pastur) law of rate `r`: `κ_k = r` for
every `k ≥ 1`. -/
def freePoissonCumulant (r : ℤ) (s : ℕ) : ℤ := if s = 0 then 0 else r

/-- **Wigner semicircle moments.** `m_0, …, m_6 = 1, 0, 1, 0, 2, 0, 5`; the even moments are the
Catalan numbers `C_0, C_1, C_2, C_3`. -/
theorem semicircle_moments :
    (List.range 7).map (momentOfCumulants semicircleCumulant) = [1, 0, 1, 0, 2, 0, 5] ∧
      (List.range 4).map (fun k => momentOfCumulants semicircleCumulant (2 * k)) =
        (List.range 4).map fun k => (catalanNum k : ℤ) := by
  decide +kernel

/-- **Free Poisson moments are Narayana polynomials.** For every rate `r`, the moments of the
free Poisson law are `r`, `r + r²`, `r + 3r² + r³`, and `r + 6r² + 6r³ + r⁴`. -/
theorem freePoisson_moments (r : ℤ) :
    momentOfCumulants (freePoissonCumulant r) 1 = r ∧
      momentOfCumulants (freePoissonCumulant r) 2 = r + r ^ 2 ∧
      momentOfCumulants (freePoissonCumulant r) 3 = r + 3 * r ^ 2 + r ^ 3 ∧
      momentOfCumulants (freePoissonCumulant r) 4 = r + 6 * r ^ 2 + 6 * r ^ 3 + r ^ 4 := by
  have hκ : ∀ s, 0 < s → freePoissonCumulant r s = r := fun s hs => by
    simp [freePoissonCumulant, Nat.pos_iff_ne_zero.1 hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [momentOfCumulants_one, hκ 1 (by norm_num)]
  · rw [momentOfCumulants_two, hκ 2 (by norm_num), hκ 1 (by norm_num)]
  · rw [momentOfCumulants_three, hκ 3 (by norm_num), hκ 2 (by norm_num), hκ 1 (by norm_num)]
    ring
  · rw [momentOfCumulants_four, hκ 4 (by norm_num), hκ 3 (by norm_num), hκ 2 (by norm_num),
      hκ 1 (by norm_num)]
    ring

/-- Free Poisson moments for rates `1` (Catalan numbers) and `2` (large Schröder numbers) up to
order `6`. -/
theorem freePoisson_moments_values :
    (List.range 7).map (momentOfCumulants (freePoissonCumulant 1)) =
        [1, 1, 2, 5, 14, 42, 132] ∧
      (List.range 7).map (momentOfCumulants (freePoissonCumulant 2)) =
        [1, 2, 6, 22, 90, 394, 1806] := by
  decide +kernel

/-- **Wigner `⊞` Marchenko–Pastur.** The free additive convolution of the semicircle law with
the free Poisson law of rate `1` has free cumulants `1, 2, 1, 1, …` and moments
`1, 1, 3, 8, 26, 87, 308`. -/
theorem wigner_freeAdd_freePoisson_moments :
    (List.range 7).map
        (momentOfCumulants fun s => semicircleCumulant s + freePoissonCumulant 1 s) =
      [1, 1, 3, 8, 26, 87, 308] := by
  decide +kernel

/-- The free cumulants of the semicircle moments are recovered exactly up to order `6`. -/
theorem semicircle_cumulants_recovered :
    (List.range 7).map (freeCumulant (momentOfCumulants semicircleCumulant)) =
      [0, 0, 1, 0, 0, 0, 0] := by
  decide +kernel

/-- **Free additivity on the Wigner and Marchenko–Pastur pair.** The free convolution of the
semicircle and rate-`1` free Poisson moment sequences has free cumulants equal to the sums of
their free cumulants, up to order `4`. -/
theorem wigner_freePoisson_rTransform :
    rTransformCoeffs (freeAdd (momentOfCumulants semicircleCumulant)
        (momentOfCumulants (freePoissonCumulant 1))) 4 = [1, 2, 1, 1] := by
  rw [rTransform_freeAdd]
  decide +kernel

/-! ## Section 6: Kreweras Complement and Free Multiplicative Convolution -/

/-- Interleave a partition `π` on odd points with a relabelled partition `σ` on even points of
a `2n`-gon. -/
def interleave (π σ : List ℕ) : List ℕ :=
  (List.range π.length).flatMap fun i => [π.getD i 0, σ.getD i 0 + π.length]

/-- The Kreweras complement `K(π)`: the coarsest `σ ∈ NC(n)` whose interleaving with `π` is
non-crossing. -/
def kreweras (π : List ℕ) : List ℕ :=
  ((ncWords π.length).filter fun σ => !isCrossing (interleave π σ)).foldl
    (fun best σ => if numBlocks σ < numBlocks best then σ else best) (List.range π.length)

/-- **Kreweras block count.** `|π| + |K(π)| = n + 1` for every `π ∈ NC(n)` and `n ≤ 4`. -/
theorem kreweras_numBlocks :
    (List.range 5).all (fun n => (ncWords n).all fun π =>
      numBlocks π + numBlocks (kreweras π) == n + 1 || n == 0) = true := by
  decide +kernel

/-- The multiplicative extension of a moment sequence over the blocks of a partition. -/
def partMoment (m : ℕ → ℤ) (w : List ℕ) : ℤ := ((blockSizes w).map m).prod

/-- Free multiplicative convolution `m_n(ab) = ∑_{π ∈ NC(n)} κ_π(a) m_{K(π)}(b)` from the free
cumulants of `a` and the moments of `b`. -/
def freeMulMoment (κa mb : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((ncWords n).map fun π => partProd κa π * partMoment mb (kreweras π)).sum

/-- **Fuss–Catalan moments.** The free multiplicative square of the rate-`1` free Poisson law has
moments `1, 3, 12, 55` (`binom(3n, n) / (2n + 1)`), as predicted by the multiplicativity of the
`S`-transform `S(z) = (1 + z)⁻¹`. -/
theorem freePoisson_freeMul_fussCatalan :
    (List.range 4).map (fun n =>
        freeMulMoment (freePoissonCumulant 1) (momentOfCumulants (freePoissonCumulant 1))
          (n + 1)) = [1, 3, 12, 55] ∧
      (List.range 4).map (fun n => ((3 * (n + 1)).choose (n + 1) / (2 * (n + 1) + 1) : ℕ)) =
        [1, 3, 12, 55] := by
  decide +kernel

/-- Free multiplicative convolution with the identity law `δ_1` (moments `1`) returns the moment
sequence of the semicircle factor through its cumulants, up to order `4`. -/
theorem freeMul_delta_one :
    (List.range 4).map (fun n => freeMulMoment semicircleCumulant (fun _ => 1) (n + 1)) =
      (List.range 4).map (fun n => momentOfCumulants semicircleCumulant (n + 1)) := by
  decide +kernel

end PNP.FreeProbNonCrossingCumulantsCore
