/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Chung–Graham–Wilson Four-Cycle / Box-Norm Quasirandomness Core (`P_box`)

This module formalizes the signed four-cycle / box-norm quasirandomness property `boxProp`
(`box(M_T) = tr((M_T M_T^T)^2) ≤ 3 N^{3/2}`, expressed in exact integer arithmetic as
`box(M_T)^2 ≤ 9 N^3`) over truth tables `T` of length `N = 2^m`, establishes its exact
combinatorial-rectangle discrepancy bound `|rectCorr| ≤ 3^{1/4} N^{7/8}`, proves direct
usefulness against depth-2 `MAJ ∘ LTF` threshold circuits, low-communication 2-party
rectangle partitions (cost `< m / 8`), and small `OracleCircuit`s, and proves that `IP_2`
satisfies `boxProp` at every input length (so `boxProp` stops sharply at depth-2 and fails
against depth-3 `TC^0`).

## Main Results

1. **Signed Matrix & Box Norm (`Section 1`):**
   - Splits `N = 2^m` into `r = 2^{⌊m/2⌋}` rows and `c = 2^{⌈m/2⌉}` columns (`r · c = N`),
     defines `signMatrix T c` in `{-1, +1}^{r × c}`, and defines `boxSum` and `boxNatRC`
     (`boxSum_eq_sum_rowCorr_sq`, `boxSum_eq_sum_colCorr_sq`, `boxNatRC_cast`).
   - Proves the exact four-cycle rectangle bound `(∑_{x ∈ A, y ∈ B} f x y)^4 ≤ (|A| |B|)^2 · boxSum f r c`
     (`rect_pow_four_le`).
2. **Row-Major Bridge to `rectCorr` & Discrepancy Upper Bound (`Section 2`):**
   - Proves that `wordsOfLen (m₁ + m₂)` orders concatenations `x ++ y` in exact row-major
     order (`wordIndex_append`, `evalTable_append_eq_entry`), yielding
     `rectCorr_pow_four_le_boxNorm`, `rectCorr_pow_eight_le_of_boxProp`, and
     `rectCorr_natAbs_lt_boxRectBound` (`|rectCorr| < 2^{(7m + 3)/8 + 1}`).
3. **Asymptotic Separation from `highDiscrepancyProp` & Parameterized Usefulness (`Section 3`):**
   - Proves explicitly that the `3^{1/4} N^{7/8}` rectangle bound from `boxProp` strictly
     exceeds `ThresholdAndNaturalProofsFrontier.rectThresh m` at `m = 38` and every `m ≥ 41`
     (`rectThresh_pow_eight_lt_box_at_38`, `rectThresh_pow_eight_lt_box_ge_41`). Thus
     `boxProp` does **not** imply `highDiscrepancyProp` asymptotically (e.g., an `r × r`
     matrix with top singular value `σ₁ = r^{3/4}` and remaining singular values `√r` has
     `box ≈ 2 N^{3/2} ≤ 3 N^{3/2}` yet full-rectangle correlation `N^{7/8} ≫ rectThresh m`).
   - Instead of routing through `highDiscrepancyProp`, proves a parameterized depth-2
     `MAJ ∘ LTF` usefulness lemma `rectBound_useful_against_depth2_tc0` for arbitrary
     rectangle discrepancy bound `B`, yielding unconditional exponential depth-2 usefulness
     (`boxProp_useful_against_depth2_tc0`, `boxProp_useful_against_depth2_exact`:
     `2^{2n} ≤ 9 · (1 + s · (4W + 3))^8`), 2-party rectangle-partition usefulness
     (`boxProp_useful_against_rect_partition`: cost `< m / 8` impossible for `m ≥ 8c + 4`),
     and `UsefulAgainstBitSize boxProp (fun m => m + m / 4)` (`boxProp_usefulAgainstBitSize`).
4. **Depth-3 `TC^0` Barrier Witness (`Section 4`):**
   - Proves `boxNorm (ip2Table n) = 2^{3n}` (`ip2_boxNorm_eq`) and
     `boxProp (2 * n) (ip2Table n) = true` (`ip2_satisfies_boxProp`) for all `n : Nat`,
     yielding `boxProp_fails_at_depth3_TC0`.
5. **Concrete `m = 8` (`16 × 16`) and `m = 4` (`4 × 4`) `decide` Witnesses (`Section 5`):**
   - Verifies `boxNorm ipTable8 = 4096` (passes `boxProp`), `boxNorm andTable8 = 32768` (fails),
     `boxNorm eqTable8 = 38656` (fails), and `boxNorm gtTable8 = 22016` (fails), alongside
     corresponding `m = 4` witnesses.

## Prior-Art Credits & References

- **Prior-art credits (distinct non-duplicated Lean 4 work):**
  - `atlas-lean` (`GraphLimits/SidorenkoFourCycle`, `GraphLimits/WeakRegularity`,
    `GrothendieckInequality`) formalizes analytic graphon four-cycle counts, weak regularity,
    and Grothendieck's inequality; our work targets finite Boolean truth tables and
    Razborov–Rudich natural-proof usefulness/constructivity/largeness.
  - `cslib-frontier` (`Smolensky/RankProperty` / `Razborov/{Natural,Useful}.lean`,
    `Computability/MCSP/PolynomialBarrier.lean` `isDeg` Reed–Muller test, and
    `Foundations/LinearAlgebra/Matrix/Grothendieck.lean` Grothendieck inequality &
    Alon–Naor cut-norm equivalence) formalizes independent natural-property and cut-norm
    frameworks; our positive `ConstructiveProperty ∧ LargeDensity ∧ Useful` triple is the
    first unconditional one within this repository.
- Fan R. K. Chung, Ronald L. Graham, and Richard M. Wilson, *Quasi-random graphs*,
  Combinatorica 9(4):345–362, 1989 (`doi:10.1007/BF02125347`).
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán,
  *Threshold circuits of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993
  (`doi:10.1016/0022-0000(93)90001-D`).
- Noga Alon and Assaf Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*,
  SIAM J. Comput. 35(4):787–803, 2006 (`doi:10.1137/S0097539704441629`).
- Alexander A. Razborov and Steven Rudich, *Natural proofs*, J. Comput. System Sci.
  55(1):24–35, 1997 (`doi:10.1006/jcss.1997.1494`).
-/

namespace PNP.CGW89FourCycleQuasirandomCore

open PNP.NaturalProofsBarrier PNP.ConstructiveKarpLipton PNP.ThresholdAndNaturalProofsFrontier
open Finset

/-- Binary words, shared with `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-- Row exponent `⌊n / 2⌋`. -/
def rowExp (n : Nat) : Nat := n / 2

/-- Column exponent `⌈n / 2⌉`. -/
def colExp (n : Nat) : Nat := n - n / 2

/-- Number of rows `r = 2 ^ ⌊n / 2⌋`. -/
def numRows (n : Nat) : Nat := 2 ^ rowExp n

/-- Number of columns `c = 2 ^ ⌈n / 2⌉`. -/
def numCols (n : Nat) : Nat := 2 ^ colExp n

/-- `r * c = 2 ^ n`. -/
theorem numRows_mul_numCols (n : Nat) : numRows n * numCols n = 2 ^ n := by
  rw [numRows, numCols, ← Nat.pow_add, rowExp, colExp, Nat.add_sub_cancel' (Nat.div_le_self n 2)]

/-- Slice exponent recovered from a table length. -/
def tableExp (T : Word) : Nat := Nat.log2 T.length

/-- On a `2 ^ n`-bit table the slice exponent is `n`. -/
theorem tableExp_of_length {T : Word} {n : Nat} (h : T.length = 2 ^ n) : tableExp T = n := by
  rw [tableExp, h, Nat.log2_two_pow]

/-- Signed encoding `false ↦ 1`, `true ↦ -1`. -/
def sgnB (b : Bool) : Int := if b then -1 else 1

/-- Row-major entry `(x, y)` of `T` with `c` columns. -/
def entry (T : Word) (c x y : Nat) : Bool := T.getD (x * c + y) false

/-- Signed `{±1}` matrix of `T` with `c` columns. -/
def signMatrix (T : Word) (c : Nat) : Nat → Nat → Int := fun x y => sgnB (entry T c x y)

/-- Signed four-cycle sum `∑ f(x,y) f(x,y') f(x',y) f(x',y')` over an `r × c` grid. -/
def boxSum (f : Nat → Nat → Int) (r c : Nat) : Int :=
  ∑ x ∈ range r, ∑ x' ∈ range r, ∑ y ∈ range c, ∑ y' ∈ range c,
    f x y * f x y' * f x' y * f x' y'

/-- Row correlation `∑_y f(x,y) f(x',y)`. -/
def rowCorrF (f : Nat → Nat → Int) (c x x' : Nat) : Int := ∑ y ∈ range c, f x y * f x' y

/-- Column correlation `∑_x f(x,y) f(x,y')`. -/
def colCorrF (f : Nat → Nat → Int) (r y y' : Nat) : Int := ∑ x ∈ range r, f x y * f x y'

/-- The four-cycle sum is the sum of squared row correlations. -/
theorem boxSum_eq_sum_rowCorr_sq (f : Nat → Nat → Int) (r c : Nat) :
    boxSum f r c = ∑ x ∈ range r, ∑ x' ∈ range r, rowCorrF f c x x' ^ 2 := by
  unfold boxSum rowCorrF
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  ring

/-- Reordering a quadruple sum from `(x, x', y, y')` to `(y, y', x, x')`. -/
theorem sum4_swap (G : Nat → Nat → Nat → Nat → Int) (r c : Nat) :
    ∑ x ∈ range r, ∑ x' ∈ range r, ∑ y ∈ range c, ∑ y' ∈ range c, G x x' y y' =
      ∑ y ∈ range c, ∑ y' ∈ range c, ∑ x ∈ range r, ∑ x' ∈ range r, G x x' y y' :=
  calc _ = ∑ x ∈ range r, ∑ y ∈ range c, ∑ x' ∈ range r, ∑ y' ∈ range c, G x x' y y' :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x ∈ range r, ∑ y ∈ range c, ∑ y' ∈ range c, ∑ x' ∈ range r, G x x' y y' :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ y ∈ range c, ∑ x ∈ range r, ∑ y' ∈ range c, ∑ x' ∈ range r, G x x' y y' := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The four-cycle sum is the sum of squared column correlations. -/
theorem boxSum_eq_sum_colCorr_sq (f : Nat → Nat → Int) (r c : Nat) :
    boxSum f r c = ∑ y ∈ range c, ∑ y' ∈ range c, colCorrF f r y y' ^ 2 := by
  unfold boxSum colCorrF
  rw [sum4_swap]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  ring

/-- Integer Cauchy–Schwarz `(∑ g)^2 ≤ |s| * ∑ g^2`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type} (s : Finset α) (g : α → Int) :
    (∑ a ∈ s, g a) ^ 2 ≤ (s.card : Int) * ∑ a ∈ s, g a ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : Int)) g
  simpa using h

/-- The four-cycle sum is nonnegative. -/
theorem boxSum_nonneg (f : Nat → Nat → Int) (r c : Nat) : 0 ≤ boxSum f r c := by
  rw [boxSum_eq_sum_rowCorr_sq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- **Rectangle bound from the four-cycle sum.** For every rectangle `A × B` inside the
`r × c` grid, `(∑_{x ∈ A, y ∈ B} f x y)^4 ≤ (|A| |B|)^2 * boxSum f r c`. -/
theorem rect_pow_four_le (f : Nat → Nat → Int) (r c : Nat) (A B : Finset Nat)
    (hA : A ⊆ range r) (hB : B ⊆ range c) :
    (∑ x ∈ A, ∑ y ∈ B, f x y) ^ 4 ≤ ((A.card : Int) * B.card) ^ 2 * boxSum f r c := by
  set Q : Int := ∑ y ∈ B, ∑ y' ∈ B, colCorrF f r y y' with hQdef
  have hQ : ∑ x ∈ range r, (∑ y ∈ B, f x y) ^ 2 = Q := by
    rw [hQdef]
    unfold colCorrF
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
  have hQnn : 0 ≤ Q := hQ ▸ sum_nonneg fun _ _ => sq_nonneg _
  have h1 := sq_sum_le_card_mul_sum_sq A (fun x => ∑ y ∈ B, f x y)
  have h2 : ∑ x ∈ A, (∑ y ∈ B, f x y) ^ 2 ≤ Q :=
    hQ ▸ sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  have h3 : (∑ x ∈ A, ∑ y ∈ B, f x y) ^ 2 ≤ (A.card : Int) * Q :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg _))
  have hQprod : Q = ∑ p ∈ B ×ˢ B, colCorrF f r p.1 p.2 := by rw [hQdef, sum_product']
  have h4 := sq_sum_le_card_mul_sum_sq (B ×ˢ B) (fun p => colCorrF f r p.1 p.2)
  have h5 : ∑ p ∈ B ×ˢ B, colCorrF f r p.1 p.2 ^ 2 ≤ boxSum f r c := by
    rw [boxSum_eq_sum_colCorr_sq, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (product_subset_product hB hB)
      fun _ _ _ => sq_nonneg _
  have h6 : Q ^ 2 ≤ (B.card : Int) ^ 2 * boxSum f r c := by
    rw [hQprod]
    refine le_trans h4 ?_
    rw [card_product, Nat.cast_mul, ← sq]
    exact mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  calc (∑ x ∈ A, ∑ y ∈ B, f x y) ^ 4 = ((∑ x ∈ A, ∑ y ∈ B, f x y) ^ 2) ^ 2 := by ring
    _ ≤ ((A.card : Int) * Q) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h3 2
    _ = (A.card : Int) ^ 2 * Q ^ 2 := by ring
    _ ≤ (A.card : Int) ^ 2 * ((B.card : Int) ^ 2 * boxSum f r c) :=
        mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
    _ = ((A.card : Int) * B.card) ^ 2 * boxSum f r c := by ring

/-- Number of columns `y < c` where rows `x` and `x'` of `T` agree. -/
def agreeCount (T : Word) (c x x' : Nat) : Nat :=
  ∑ y ∈ range c, if entry T c x y = entry T c x' y then 1 else 0

/-- Number of columns `y < c` where rows `x` and `x'` of `T` disagree. -/
def disagreeCount (T : Word) (c x x' : Nat) : Nat :=
  ∑ y ∈ range c, if entry T c x y = entry T c x' y then 0 else 1

/-- Natural-number distance `|a - b|`. -/
def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

/-- `|a - b|^2 = (a - b)^2` over `Int`. -/
theorem absDiff_mul_self_cast (a b : Nat) :
    ((absDiff a b * absDiff a b : Nat) : Int) = ((a : Int) - b) ^ 2 := by
  rcases le_total a b with h | h
  · rw [absDiff, Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_mul, Nat.cast_sub h]; ring
  · rw [absDiff, Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_mul, Nat.cast_sub h]; ring

/-- Row correlations of the sign matrix are agreements minus disagreements. -/
theorem rowCorrF_signMatrix (T : Word) (c x x' : Nat) :
    rowCorrF (signMatrix T c) c x x' = (agreeCount T c x x' : Int) - disagreeCount T c x x' := by
  unfold rowCorrF agreeCount disagreeCount signMatrix
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  cases entry T c x y <;> cases entry T c x' y <;> simp [sgnB]

/-- Natural-number four-cycle sum `∑_{x, x'} |agree - disagree|^2` of `T` on an `r × c` grid. -/
def boxNatRC (T : Word) (r c : Nat) : Nat :=
  ∑ x ∈ range r, ∑ x' ∈ range r,
    absDiff (agreeCount T c x x') (disagreeCount T c x x') *
      absDiff (agreeCount T c x x') (disagreeCount T c x x')

/-- `boxNatRC` is the signed four-cycle sum of the sign matrix. -/
theorem boxNatRC_cast (T : Word) (r c : Nat) :
    (boxNatRC T r c : Int) = boxSum (signMatrix T c) r c := by
  rw [boxSum_eq_sum_rowCorr_sq, boxNatRC]
  push_cast
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  rw [rowCorrF_signMatrix, ← absDiff_mul_self_cast]
  push_cast
  rfl

/-- **Box norm** `box(M_T) = tr((M_T M_T^T)^2)` of a truth table, on the
`2 ^ ⌊n/2⌋ × 2 ^ ⌈n/2⌉` row-major split with `n = log₂ |T|`. -/
def boxNorm (T : Word) : Nat := boxNatRC T (numRows (tableExp T)) (numCols (tableExp T))

/-- Exact integer test `box(M_T)^2 ≤ 9 N^3`, i.e. `box(M_T) ≤ 3 N^{3/2}` with `N = |T|`. -/
def boxDecide (T : Word) : Bool := decide (boxNorm T * boxNorm T ≤ 9 * T.length ^ 3)

/-- The four-cycle quasirandomness property `P_box`. -/
def boxProp : TruthTableProperty := fun _ T => boxDecide T

/-! ## Section 2: Row-Major Ordering of `wordsOfLen` and `rectCorr` Discrepancy Bounds -/

/-- `wordsOfLen (m₁ + m₂)` is the row-major flattening of `wordsOfLen m₁ × wordsOfLen m₂`. -/
theorem wordsOfLen_add_eq_flatMap (m₁ m₂ : Nat) :
    wordsOfLen (m₁ + m₂) =
      (wordsOfLen m₁).flatMap (fun x => (wordsOfLen m₂).map (fun y => x ++ y)) := by
  induction m₁ with
  | zero =>
    simp only [Nat.zero_add, wordsOfLen, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.map_id']
  | succ k ih =>
    rw [show k + 1 + m₂ = (k + m₂) + 1 by omega, wordsOfLen, wordsOfLen, ih,
      List.flatMap_append, List.flatMap_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    congr 1
    · refine List.flatMap_congr fun x _ => ?_
      rw [List.map_map]; rfl
    · refine List.flatMap_congr fun x _ => ?_
      rw [List.map_map]; rfl

private theorem wordPos_append_left {ws₁ ws₂ : List Word} {z : Word} (h : z ∈ ws₁) :
    wordPos (ws₁ ++ ws₂) z = wordPos ws₁ z := by
  induction ws₁ with
  | nil => cases h
  | cons a tl ih =>
    simp only [List.cons_append, wordPos]
    by_cases heq : z = a
    · simp only [heq, ↓reduceIte]
    · simp only [heq, ↓reduceIte]
      have htl : z ∈ tl := by rcases List.mem_cons.mp h with rfl | htl; exact absurd rfl heq; exact htl
      rw [ih htl]

private theorem wordPos_append_right {ws₁ ws₂ : List Word} {z : Word} (h : z ∉ ws₁) :
    wordPos (ws₁ ++ ws₂) z = ws₁.length + wordPos ws₂ z := by
  induction ws₁ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.cons_append, wordPos, List.length_cons]
    have hne : z ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have htl : z ∉ tl := fun hmem => h (List.mem_cons_of_mem a hmem)
    simp only [hne, ↓reduceIte, ih htl]
    omega

private theorem wordPos_map_inj {f : Word → Word} (hf : Function.Injective f)
    (ws : List Word) (z : Word) :
    wordPos (ws.map f) (f z) = wordPos ws z := by
  induction ws with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, wordPos]
    by_cases h : z = a
    · subst h; simp only [↓reduceIte]
    · have hne : f z ≠ f a := fun heq => h (hf heq)
      simp only [h, hne, ↓reduceIte, ih]

private theorem wordPos_flatMap_append {m₁ m₂ : Nat} (xs : List Word) (hxs : ∀ u ∈ xs, u.length = m₁)
    {x y : Word} (hx : x ∈ xs) (hy : y ∈ wordsOfLen m₂) :
    wordPos (xs.flatMap (fun u => (wordsOfLen m₂).map (fun v => u ++ v))) (x ++ y) =
      wordPos xs x * 2 ^ m₂ + wordPos (wordsOfLen m₂) y := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.flatMap_cons, wordPos]
    by_cases heq : x = a
    · subst heq
      simp only [↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have hmem : x ++ y ∈ (wordsOfLen m₂).map (fun v => x ++ v) :=
        List.mem_map.mpr ⟨y, hy, rfl⟩
      rw [wordPos_append_left hmem, wordPos_map_inj (fun _ _ h => List.append_cancel_left h)]
    · simp only [heq, ↓reduceIte]
      have htl : x ∈ tl := by
        rcases List.mem_cons.mp hx with rfl | htl; exact absurd rfl heq; exact htl
      have hnot : x ++ y ∉ (wordsOfLen m₂).map (fun v => a ++ v) := by
        intro hmem
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
        have ha_len : a.length = m₁ := hxs a List.mem_cons_self
        have hx_len : x.length = m₁ := hxs x (List.mem_cons_of_mem a htl)
        have htake := congrArg (List.take m₁) hv
        rw [List.take_left' ha_len, List.take_left' hx_len] at htake
        exact heq htake.symm
      rw [wordPos_append_right hnot, List.length_map, wordsOfLen_length,
        ih (fun u hu => hxs u (List.mem_cons_of_mem a hu)) htl]
      ring

/-- Row-major index identity: `wordIndex (m₁ + m₂) (x ++ y) = wordIndex m₁ x * 2 ^ m₂ + wordIndex m₂ y`. -/
theorem wordIndex_append {m₁ m₂ : Nat} {x y : Word} (hx : x.length = m₁) (hy : y.length = m₂) :
    wordIndex (m₁ + m₂) (x ++ y) = wordIndex m₁ x * 2 ^ m₂ + wordIndex m₂ y := by
  unfold wordIndex
  rw [wordsOfLen_add_eq_flatMap]
  exact wordPos_flatMap_append (wordsOfLen m₁) (fun u hu => (mem_wordsOfLen_iff m₁ u).mp hu)
    ((mem_wordsOfLen_iff m₁ x).mpr hx) ((mem_wordsOfLen_iff m₂ y).mpr hy)

/-- `evalTable (m₁ + m₂) T (x ++ y)` coincides with row-major `entry T (2 ^ m₂)`. -/
theorem evalTable_append_eq_entry {m₁ m₂ : Nat} (T : Word) {x y : Word}
    (hx : x.length = m₁) (hy : y.length = m₂) :
    evalTable (m₁ + m₂) T (x ++ y) = entry T (2 ^ m₂) (wordIndex m₁ x) (wordIndex m₂ y) := by
  unfold evalTable entry PNP.OracleCircuit.lookup
  rw [List.length_append, hx, hy, wordIndex_append hx hy, List.getD_eq_getElem?_getD]
  simp only [↓reduceIte]

private theorem wordPos_getElem_of_nodup' :
    ∀ (ws : List Word), ws.Nodup → ∀ (i : Nat) (hi : i < ws.length),
      wordPos ws (ws[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hnodup, 0, _ => by simp only [List.getElem_cons_zero, wordPos, ↓reduceIte]
  | a :: tl, hnodup, j + 1, hi => by
      obtain ⟨ha_not, htl_nodup⟩ := List.nodup_cons.mp hnodup
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hne : tl[j]'hj ≠ a := fun h => ha_not (h ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, wordPos, hne, ↓reduceIte,
        wordPos_getElem_of_nodup' tl htl_nodup j hj]

private theorem intSum_eq_finset_range {α : Type} (l : List α) (f : α → Int) (d : α) :
    intSum l f = ∑ i ∈ range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [intSum_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem wordIndex_wordsOfLen_getD (k i : Nat) (hi : i < 2 ^ k) :
    wordIndex k ((wordsOfLen k).getD i []) = i := by
  have hi' : i < (wordsOfLen k).length := by rw [wordsOfLen_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact wordPos_getElem_of_nodup' (wordsOfLen k) (wordsOfLen_nodup k) i hi'

private theorem length_wordsOfLen_getD (k i : Nat) (hi : i < 2 ^ k) :
    ((wordsOfLen k).getD i []).length = k := by
  have hi' : i < (wordsOfLen k).length := by rw [wordsOfLen_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact (mem_wordsOfLen_iff k _).mp (List.getElem_mem hi')

/-- Rewrites `rectCorr m₁ m₂ T A B` as a `Finset` rectangle sum over `signMatrix T (2 ^ m₂)`. -/
theorem rectCorr_eq_finset_sum (m₁ m₂ : Nat) (T : Word) (A B : Word → Bool) :
    rectCorr m₁ m₂ T A B =
      ∑ i ∈ (range (2 ^ m₁)).filter (fun i => A ((wordsOfLen m₁).getD i []) = true),
        ∑ j ∈ (range (2 ^ m₂)).filter (fun j => B ((wordsOfLen m₂).getD j []) = true),
          signMatrix T (2 ^ m₂) i j := by
  unfold rectCorr
  rw [intSum_eq_finset_range _ _ [], wordsOfLen_length]
  rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hi_lt : i < 2 ^ m₁ := mem_range.mp hi
  rw [intSum_eq_finset_range _ _ [], wordsOfLen_length, sum_filter]
  by_cases hA : A ((wordsOfLen m₁).getD i []) = true
  · simp only [hA, ↓reduceIte, Bool.true_and]
    refine sum_congr rfl fun j hj => ?_
    have hj_lt : j < 2 ^ m₂ := mem_range.mp hj
    by_cases hB : B ((wordsOfLen m₂).getD j []) = true
    · simp only [hB, ↓reduceIte]
      rw [evalTable_append_eq_entry T (length_wordsOfLen_getD m₁ i hi_lt)
        (length_wordsOfLen_getD m₂ j hj_lt),
        wordIndex_wordsOfLen_getD m₁ i hi_lt, wordIndex_wordsOfLen_getD m₂ j hj_lt]
      rfl
    · simp only [hB, Bool.false_eq_true, ↓reduceIte]
  · simp only [hA, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
    exact sum_eq_zero fun _ _ => rfl

/-- **Four-Cycle Rectangle Discrepancy Bound (`rectCorr^4 ≤ N^2 · boxNorm T`):**
For every `2^m`-bit truth table `T` and every combinatorial rectangle `(A, B)` across
`(⌊m/2⌋, ⌈m/2⌉)`, `(rectCorr A B)^4 ≤ N^2 · boxNorm T`. -/
theorem rectCorr_pow_four_le_boxNorm {m : Nat} {T : Word} (hT : T.length = 2 ^ m)
    (A B : Word → Bool) :
    (rectCorr (rowExp m) (colExp m) T A B) ^ 4 ≤
      ((2 ^ m : Nat) : Int) ^ 2 * (boxNorm T : Int) := by
  let Af : Finset Nat :=
    (range (numRows m)).filter (fun i => A ((wordsOfLen (rowExp m)).getD i []) = true)
  let Bf : Finset Nat :=
    (range (numCols m)).filter (fun j => B ((wordsOfLen (colExp m)).getD j []) = true)
  have hrect : rectCorr (rowExp m) (colExp m) T A B =
      ∑ i ∈ Af, ∑ j ∈ Bf, signMatrix T (numCols m) i j := rectCorr_eq_finset_sum _ _ T A B
  rw [hrect, boxNorm, tableExp_of_length hT, boxNatRC_cast]
  have h1 := rect_pow_four_le (signMatrix T (numCols m)) (numRows m) (numCols m) Af Bf
    (filter_subset _ _) (filter_subset _ _)
  have hAc : Af.card ≤ numRows m := by
    calc Af.card ≤ (range (numRows m)).card := card_le_card (filter_subset _ _)
      _ = numRows m := card_range _
  have hBc : Bf.card ≤ numCols m := by
    calc Bf.card ≤ (range (numCols m)).card := card_le_card (filter_subset _ _)
      _ = numCols m := card_range _
  have hprod : ((Af.card : Int) * Bf.card) ^ 2 ≤ ((2 ^ m : Nat) : Int) ^ 2 := by
    have hmul : Af.card * Bf.card ≤ 2 ^ m := by
      rw [← numRows_mul_numCols m]; exact Nat.mul_le_mul hAc hBc
    have hcast : (Af.card : Int) * Bf.card ≤ ((2 ^ m : Nat) : Int) := by exact_mod_cast hmul
    exact pow_le_pow_left₀ (by positivity) hcast 2
  exact le_trans h1 (mul_le_mul_of_nonneg_right hprod (boxSum_nonneg _ _ _))

/-- **Exact `N^{7/8}` Discrepancy Bound under `P_box`:**
If `boxProp m T = true` on a `2^m`-bit table `T`, then for every combinatorial rectangle `(A, B)`,
`(|rectCorr A B|)^8 ≤ 9 · N^7` (equivalently `|rectCorr A B| ≤ 3^{1/4} · N^{7/8}`). -/
theorem rectCorr_pow_eight_le_of_boxProp {m : Nat} {T : Word} (hT : T.length = 2 ^ m)
    (hP : boxProp m T = true) (A B : Word → Bool) :
    (rectCorr (rowExp m) (colExp m) T A B).natAbs ^ 8 ≤ 9 * (2 ^ m) ^ 7 := by
  have hbox : boxNorm T * boxNorm T ≤ 9 * (2 ^ m) ^ 3 := by
    simp only [boxProp, boxDecide, decide_eq_true_eq, hT] at hP; exact hP
  have h4 := rectCorr_pow_four_le_boxNorm hT A B
  have h4nn : (0 : Int) ≤ (rectCorr (rowExp m) (colExp m) T A B) ^ 4 := by
    rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
  have h8 : ((rectCorr (rowExp m) (colExp m) T A B) ^ 4) ^ 2 ≤
      (((2 ^ m : Nat) : Int) ^ 2 * (boxNorm T : Int)) ^ 2 :=
    pow_le_pow_left₀ h4nn h4 2
  have h8' : (rectCorr (rowExp m) (colExp m) T A B) ^ 8 ≤
      ((9 * (2 ^ m) ^ 7 : Nat) : Int) := by
    have hboxI : (boxNorm T : Int) ^ 2 ≤ 9 * ((2 ^ m : Nat) : Int) ^ 3 := by
      rw [sq]; exact_mod_cast hbox
    calc (rectCorr (rowExp m) (colExp m) T A B) ^ 8
        = ((rectCorr (rowExp m) (colExp m) T A B) ^ 4) ^ 2 := by ring
      _ ≤ (((2 ^ m : Nat) : Int) ^ 2 * (boxNorm T : Int)) ^ 2 := h8
      _ = ((2 ^ m : Nat) : Int) ^ 4 * (boxNorm T : Int) ^ 2 := by ring
      _ ≤ ((2 ^ m : Nat) : Int) ^ 4 * (9 * ((2 ^ m : Nat) : Int) ^ 3) :=
          mul_le_mul_of_nonneg_left hboxI (by positivity)
      _ = ((9 * (2 ^ m) ^ 7 : Nat) : Int) := by push_cast; ring
  have hcast : (((rectCorr (rowExp m) (colExp m) T A B).natAbs ^ 8 : Nat) : Int) =
      (rectCorr (rowExp m) (colExp m) T A B) ^ 8 := by
    rw [Nat.cast_pow, show (8 : Nat) = 2 * 4 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
  rw [← hcast] at h8'
  exact_mod_cast h8'

/-- Explicit integer power-of-two ceiling `2 ^ ((7 * m + 3) / 8 + 1)` strictly dominating
`3^{1/4} · N^{7/8}`. -/
def boxRectBound (m : Nat) : Nat := 2 ^ ((7 * m + 3) / 8 + 1)

/-- Strict integer rectangle-correlation bound `|rectCorr A B| < boxRectBound m` under `boxProp`. -/
theorem rectCorr_natAbs_lt_boxRectBound {m : Nat} {T : Word} (hT : T.length = 2 ^ m)
    (hP : boxProp m T = true) (A B : Word → Bool) :
    (rectCorr (rowExp m) (colExp m) T A B).natAbs < boxRectBound m := by
  have h8 := rectCorr_pow_eight_le_of_boxProp hT hP A B
  have hexp : 7 * m + 4 ≤ 8 * ((7 * m + 3) / 8 + 1) := by omega
  have hlt : 9 * (2 ^ m) ^ 7 < boxRectBound m ^ 8 := by
    unfold boxRectBound
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 7]
    calc 9 * 2 ^ (7 * m) < 16 * 2 ^ (7 * m) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (7 * m + 4) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ (((7 * m + 3) / 8 + 1) * 8) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.lt_of_not_ge fun hge => by
    have hpow := Nat.pow_le_pow_left hge 8
    omega

/-! ## Section 3: Asymptotic Separation from `highDiscrepancyProp` & Parameterized Usefulness -/

private theorem rectThresh_pow_eight_lt_of_bound {m q rem coeff : Nat}
    (hm : m = 4 * q + rem) (hq : 3 ≤ q) (hrem : rem < 4)
    (hcoeff : coeff = 1 + 2 ^ (rem / 2) + 2 ^ (rem - rem / 2))
    (hgap : 24 ≤ 4 * q + 7 * rem)
    (hnum : (2 * coeff + 1) ^ 8 < 9 * 2 ^ (4 * q + 7 * rem - 24)) :
    rectThresh m ^ 8 < 9 * 2 ^ (7 * m) := by
  have hm4 : m / 4 = q := by omega
  have hm2 : m / 2 = 2 * q + rem / 2 := by omega
  have hm2' : m - m / 2 = 2 * q + (rem - rem / 2) := by omega
  have h6 : 6 ≤ 2 ^ (2 * q) := by
    calc 6 ≤ 2 ^ 3 := by omega
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have hV2 : 2 * rectV m ≤ (2 * coeff + 1) * 2 ^ (2 * q) := by
    unfold rectV rectQ
    rw [hm4, hm2', hm2, Nat.pow_add, Nat.pow_add, hcoeff]
    have hmul : 2 * (2 ^ (2 * q) + 2 ^ (2 * q) * 2 ^ (rem / 2) +
        2 ^ (2 * q) * 2 ^ (rem - rem / 2) + 3) =
        2 * (1 + 2 ^ (rem / 2) + 2 ^ (rem - rem / 2)) * 2 ^ (2 * q) + 6 := by ring
    rw [hmul, Nat.add_mul, Nat.one_mul]
    omega
  have hT2 : 2 * rectThresh m ≤ (2 * coeff + 1) * 2 ^ (3 * q + 4) := by
    unfold rectThresh rectR
    rw [hm4]
    calc 2 * (rectV m * 2 ^ (q + 4)) = (2 * rectV m) * 2 ^ (q + 4) := by ring
      _ ≤ ((2 * coeff + 1) * 2 ^ (2 * q)) * 2 ^ (q + 4) := Nat.mul_le_mul_right _ hV2
      _ = (2 * coeff + 1) * 2 ^ (3 * q + 4) := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 2 * q + (q + 4) = 3 * q + 4 by omega]
  have hpow : 2 ^ 8 * rectThresh m ^ 8 < 2 ^ 8 * (9 * 2 ^ (7 * m)) := by
    have h1 : 2 ^ 8 * rectThresh m ^ 8 = (2 * rectThresh m) ^ 8 := (Nat.mul_pow _ _ _).symm
    have h2 : ((2 * coeff + 1) * 2 ^ (3 * q + 4)) ^ 8 =
        (2 * coeff + 1) ^ 8 * 2 ^ (24 * q + 32) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, show (3 * q + 4) * 8 = 24 * q + 32 by omega]
    have h3 : 2 ^ 8 * (9 * 2 ^ (7 * m)) =
        (9 * 2 ^ (4 * q + 7 * rem - 24)) * 2 ^ (24 * q + 32) := by
      rw [show 2 ^ 8 * (9 * 2 ^ (7 * m)) = 9 * (2 ^ 8 * 2 ^ (7 * m)) by ring,
        ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    calc 2 ^ 8 * rectThresh m ^ 8
        = (2 * rectThresh m) ^ 8 := h1
      _ ≤ ((2 * coeff + 1) * 2 ^ (3 * q + 4)) ^ 8 := Nat.pow_le_pow_left hT2 8
      _ = (2 * coeff + 1) ^ 8 * 2 ^ (24 * q + 32) := h2
      _ < (9 * 2 ^ (4 * q + 7 * rem - 24)) * 2 ^ (24 * q + 32) :=
          Nat.mul_lt_mul_of_pos_right hnum (by positivity)
      _ = 2 ^ 8 * (9 * 2 ^ (7 * m)) := h3.symm
  exact Nat.lt_of_mul_lt_mul_left hpow

/-- **Gap Witness at `m = 38`:** `rectThresh 38 ^ 8 < 9 * 2 ^ (7 * 38)`, showing the
`3^{1/4} N^{7/8}` rectangle bound from `P_box` strictly exceeds `highDiscrepancyProp`'s
`rectThresh 38` threshold (hence `P_box` does not imply `highDiscrepancyProp` via rectangle bounds). -/
theorem rectThresh_pow_eight_lt_box_at_38 : rectThresh 38 ^ 8 < 9 * 2 ^ (7 * 38) :=
  rectThresh_pow_eight_lt_of_bound (m := 38) (q := 9) (rem := 2) (coeff := 5)
    rfl (by omega) (by omega) rfl (by omega) (by decide)

/-- **Asymptotic Threshold Crossing (`m ≥ 41`, including every even `m ≥ 42`):**
For every `m ≥ 41`, `rectThresh m ^ 8 < 9 * 2 ^ (7 * m)`, proving that `highDiscrepancyProp`'s
`O(N^{3/4})` rectangle threshold falls strictly below the `3^{1/4} N^{7/8}` discrepancy ceiling
guaranteed by `boxProp`. -/
theorem rectThresh_pow_eight_lt_box_ge_41 (m : Nat) (hm : 41 ≤ m) :
    rectThresh m ^ 8 < 9 * 2 ^ (7 * m) := by
  let q := m / 4
  let rem := m % 4
  have hm_eq : m = 4 * q + rem := by omega
  have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
  rcases hrem_cases with h0 | h1 | h2 | h3
  · have hq11 : 11 ≤ q := by omega
    refine rectThresh_pow_eight_lt_of_bound hm_eq (by omega) (by omega)
      (by rw [h0]) (by omega) ?_
    calc (2 * 3 + 1) ^ 8 < 9 * 2 ^ 20 := by decide
      _ ≤ 9 * 2 ^ (4 * q + 7 * rem - 24) :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by omega))
  · have hq10 : 10 ≤ q := by omega
    refine rectThresh_pow_eight_lt_of_bound hm_eq (by omega) (by omega)
      (by rw [h1]) (by omega) ?_
    calc (2 * 4 + 1) ^ 8 < 9 * 2 ^ 23 := by decide
      _ ≤ 9 * 2 ^ (4 * q + 7 * rem - 24) :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by omega))
  · have hq10 : 10 ≤ q := by omega
    refine rectThresh_pow_eight_lt_of_bound hm_eq (by omega) (by omega)
      (by rw [h2]) (by omega) ?_
    calc (2 * 5 + 1) ^ 8 < 9 * 2 ^ 30 := by decide
      _ ≤ 9 * 2 ^ (4 * q + 7 * rem - 24) :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by omega))
  · have hq10 : 10 ≤ q := by omega
    refine rectThresh_pow_eight_lt_of_bound hm_eq (by omega) (by omega)
      (by rw [h3]) (by omega) ?_
    calc (2 * 7 + 1) ^ 8 < 9 * 2 ^ 37 := by decide
      _ ≤ 9 * 2 ^ (4 * q + 7 * rem - 24) :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by omega))

/-! ### Parameterized Depth-2 `MAJ ∘ LTF` Usefulness Lemma -/

private def pfxSum (n : Nat) (g : LTFGate (2 * n)) (x : Word) : Int :=
  intSum (List.finRange n) (fun i => if wordAssignment (m := n) x i then g.weights ⟨i.val, by omega⟩ else 0)

private def sfxSum (n : Nat) (g : LTFGate (2 * n)) (y : Word) : Int :=
  intSum (List.finRange n) (fun j => if wordAssignment (m := n) y j then g.weights ⟨n + j.val, by omega⟩ else 0)

private theorem weightedSum_split (n : Nat) (g : LTFGate (2 * n)) {x y : Word}
    (hx : x.length = n) :
    g.weightedSum (wordAssignment (m := 2 * n) (x ++ y)) = pfxSum n g x + sfxSum n g y := by
  have hrange : List.range (2 * n) = List.range n ++ (List.range n).map (n + ·) := by
    rw [show 2 * n = n + n by omega, List.range_add]
  unfold LTFGate.weightedSum pfxSum sfxSum
  rw [finRange_intSum_eq_range (2 * n), finRange_intSum_eq_range n, finRange_intSum_eq_range n,
    hrange, intSum_append, intSum_map]
  congr 1
  · refine intSum_congr fun k hk => ?_
    have hkn := List.mem_range.mp hk
    simp only [hkn, show k < 2 * n by omega, ↓reduceDIte, wordAssignment, PNP.OracleCircuit.lookup,
      List.getElem?_append_left (by rw [hx]; exact hkn)]
    rfl
  · refine intSum_congr fun k hk => ?_
    have hkn := List.mem_range.mp hk
    have hwa : wordAssignment (m := 2 * n) (x ++ y) ⟨n + k, by omega⟩ =
        wordAssignment (m := n) y ⟨k, hkn⟩ := by
      simp only [wordAssignment, PNP.OracleCircuit.lookup]
      rw [List.getElem?_append_right (by rw [hx]; exact Nat.le_add_right n k), hx,
        Nat.add_sub_cancel_left]
    simp only [hkn, show n + k < 2 * n by omega, ↓reduceDIte, hwa]

private theorem pfxSum_bounds (n : Nat) (g : LTFGate (2 * n)) (x : Word) :
    -(g.weightSum : Int) ≤ pfxSum n g x ∧ pfxSum n g x ≤ (g.weightSum : Int) := by
  let wAbs : Int := (natSum (List.finRange n) (fun i => (g.weights ⟨i.val, by omega⟩).natAbs) : Int)
  have hwAbs_le : natSum (List.finRange n) (fun i => (g.weights ⟨i.val, by omega⟩).natAbs) ≤ g.weightSum := by
    unfold LTFGate.weightSum
    rw [finRange_natSum_eq_range n, finRange_natSum_eq_range (2 * n),
      show List.range (2 * n) = List.range n ++ (List.range n).map (n + ·) by
        rw [show 2 * n = n + n by omega, List.range_add], natSum_append]
    exact Nat.le_trans (natSum_le_natSum fun k hk => by
      have hkn := List.mem_range.mp hk
      simp only [hkn, show k < 2 * n by omega, ↓reduceDIte, Nat.le_refl]) (Nat.le_add_right _ _)
  have hw_eq : wAbs = intSum (List.finRange n) (fun i => ((g.weights ⟨i.val, by omega⟩).natAbs : Int)) := by
    dsimp only [wAbs]; rw [intSum_natCast]
  have hlo : -wAbs ≤ pfxSum n g x := by
    rw [hw_eq, ← intSum_neg]
    exact intSum_le_intSum fun i _ => by
      cases wordAssignment (m := n) x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hhi : pfxSum n g x ≤ wAbs := by
    rw [hw_eq]
    exact intSum_le_intSum fun i _ => by
      have := Int.le_natAbs (a := g.weights ⟨i.val, by omega⟩)
      cases wordAssignment (m := n) x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  exact ⟨by omega, by omega⟩

private theorem ltf_signed_slice_decomp (n : Nat) (g : LTFGate (2 * n)) {x y : Word}
    (hx : x ∈ wordsOfLen n) :
    let W := g.weightSum
    let sA : Nat → Word → Bool := fun k w => decide (pfxSum n g w = (k : Int) - (W : Int))
    let sB : Nat → Word → Bool := fun k w => decide (g.threshold ≤ ((k : Int) - (W : Int)) + sfxSum n g w)
    ltfSigned n g x y =
      1 - 2 * intSum (List.range (2 * W + 1)) (fun k => if sA k x && sB k y then (1 : Int) else 0) := by
  intro W sA sB
  obtain ⟨hlo, hhi⟩ := pfxSum_bounds n g x
  let k0 : Nat := (pfxSum n g x + (W : Int)).toNat
  have hk0_lt : k0 < 2 * W + 1 := by dsimp only [k0, W]; omega
  have hk0_eq : pfxSum n g x = (k0 : Int) - (W : Int) := by dsimp only [k0, W]; omega
  have hcon : intSum (List.range (2 * W + 1)) (fun k => if sA k x && sB k y then (1 : Int) else 0) =
      intSum (List.range (2 * W + 1)) (fun k => if k0 = k then (if sB k y then (1 : Int) else 0) else 0) :=
    intSum_congr fun k _ => by
      by_cases hk : k0 = k
      · subst hk
        have hsA : sA k0 x = true := decide_eq_true hk0_eq
        simp only [hsA, Bool.true_and, ↓reduceIte]
      · have hsA : sA k x = false := decide_eq_false (by rw [hk0_eq]; omega)
        simp only [hsA, Bool.false_and, Bool.false_eq_true, hk, ↓reduceIte]
  rw [hcon, intSum_ite_eq_of_nodup_mem List.nodup_range (List.mem_range.mpr hk0_lt)]
  have hev : g.eval (wordAssignment (m := 2 * n) (x ++ y)) = sB k0 y := by
    simp only [LTFGate.eval, weightedSum_split n g ((mem_wordsOfLen_iff n x).mp hx), hk0_eq, sB, W]
  unfold ltfSigned
  rw [hev]
  cases sB k0 y <;> decide

private theorem intSum_ltfSigned_eq' (n : Nat) (gs : List (LTFGate (2 * n))) (x y : Word) :
    intSum gs (fun g => ltfSigned n g x y) =
      (gs.length : Int) - 2 * ((gs.filter (fun g => g.eval (wordAssignment (m := 2 * n) (x ++ y)))).length : Int) := by
  induction gs with
  | nil => rfl
  | cons g _ ih =>
    rw [intSum_cons, ih]
    simp only [List.length_cons, List.filter_cons, ltfSigned]
    cases g.eval (wordAssignment (m := 2 * n) (x ++ y)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem intSum_natAbs_le {α : Type} (l : List α) (f : α → Int) :
    (intSum l f).natAbs ≤ natSum l (fun a => (f a).natAbs) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    rw [intSum_cons, natSum_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem intSum_triple_comm (n : Nat) (gs : List (LTFGate (2 * n)))
    (f : LTFGate (2 * n) → Word → Word → Int) :
    intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => intSum gs (fun g => f g x y))) =
      intSum gs (fun g => intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => f g x y))) := by
  rw [intSum_congr fun x _ => intSum_comm (wordsOfLen n) gs (fun y g => f g x y), intSum_comm]

/-- **Parameterized Depth-2 `MAJ ∘ LTF` Usefulness Lemma:**
Generalizes `highDiscrepancyProp_useful_against_depth2_tc0` to an arbitrary combinatorial-rectangle
discrepancy threshold `B : Nat`. If every rectangle `(A, B')` on `(n, n)` has `|rectCorr| ≤ B`,
then every depth-2 `MAJ ∘ LTF` circuit of `s` gates and weight sum `≤ W` computing `T` satisfies
`2 ^ (2 * n) ≤ (1 + s * (4 * W + 3)) * B`. -/
theorem rectBound_useful_against_depth2_tc0 (n W B : Nat) (T : Word)
    (hrect : ∀ A B' : Word → Bool, (rectCorr n n T A B').natAbs ≤ B)
    (C : Depth2MAJLTFCircuit (2 * n)) (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
      C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) :
    2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) * B := by
  let tSigned : Word → Word → Int := fun x y => if evalTable (2 * n) T (x ++ y) then -1 else 1
  have hall : rectCorr n n T (fun _ => true) (fun _ => true) =
      intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => tSigned x y)) :=
    intSum_congr fun _ _ => intSum_congr fun _ _ => by
      dsimp only [tSigned]; simp only [Bool.true_and, ↓reduceIte, ← Nat.two_mul]
  have hltf_corr : ∀ g ∈ C.gates,
      (intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y))).natAbs ≤
        (4 * W + 3) * B := fun g hg => by
    let sA : Nat → Word → Bool := fun k w => decide (pfxSum n g w = (k : Int) - (g.weightSum : Int))
    let sB : Nat → Word → Bool := fun k w =>
      decide (g.threshold ≤ ((k : Int) - (g.weightSum : Int)) + sfxSum n g w)
    have hpt : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
        ltfSigned n g x y * tSigned x y =
          tSigned x y - 2 * intSum (List.range (2 * g.weightSum + 1))
            (fun k => if sA k x && sB k y then tSigned x y else 0) := fun x hx y _ => by
      rw [ltf_signed_slice_decomp n g hx, Int.sub_mul, Int.one_mul, Int.mul_assoc, intSum_mul_right]
      exact congrArg (fun z => tSigned x y - 2 * z)
        (intSum_congr fun k _ => by split_ifs <;> simp only [Int.one_mul, Int.zero_mul])
    have hsplit : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y)) =
        rectCorr n n T (fun _ => true) (fun _ => true) -
          2 * intSum (List.range (2 * g.weightSum + 1)) (fun k => rectCorr n n T (sA k) (sB k)) := by
      rw [intSum_congr fun x hx => intSum_congr fun y hy => hpt x hx y hy,
        intSum_congr fun x _ => by rw [intSum_sub, ← intSum_mul_left],
        intSum_sub, ← intSum_mul_left, hall]
      congr 2
      rw [intSum_congr fun x _ => intSum_comm (wordsOfLen n) (List.range (2 * g.weightSum + 1)) _,
        intSum_comm]
      exact intSum_congr fun _ _ => intSum_congr fun _ _ => intSum_congr fun _ _ => by
        dsimp only [tSigned]; rw [← Nat.two_mul]
    have hbsum : (intSum (List.range (2 * g.weightSum + 1)) (fun k => rectCorr n n T (sA k) (sB k))).natAbs ≤
        (2 * g.weightSum + 1) * B :=
      Nat.le_trans (intSum_natAbs_le _ _) <|
        Nat.le_trans (natSum_le_natSum fun k _ => hrect (sA k) (sB k))
          (by rw [natSum_const, List.length_range])
    rw [hsplit]
    calc (rectCorr n n T _ _ - 2 * intSum _ _).natAbs
        ≤ (rectCorr n n T _ _).natAbs + (2 * intSum _ _).natAbs := Int.natAbs_sub_le _ _
      _ ≤ B + 2 * ((2 * g.weightSum + 1) * B) :=
          Nat.add_le_add (hrect (fun _ => true) (fun _ => true))
            (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left 2 hbsum)
      _ = (4 * g.weightSum + 3) * B := by ring
      _ ≤ (4 * W + 3) * B :=
          Nat.mul_le_mul_right B (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hW g hg)) 3)
  have hagree : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
      (if C.gates.length % 2 = 0 then 1 - tSigned x y else (1 : Int)) ≤
        intSum C.gates (fun g => ltfSigned n g x y * tSigned x y) := by
    intro x hx y hy
    rw [← intSum_mul_right, intSum_ltfSigned_eq']
    have hev := hcomp x hx y hy
    dsimp only [Depth2MAJLTFCircuit.eval] at hev
    cases hf : evalTable (2 * n) T (x ++ y) <;> rw [hf] at hev
    · have := of_decide_eq_false hev
      dsimp only [tSigned]; simp only [hf, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    · have := of_decide_eq_true hev
      dsimp only [tSigned]; simp only [hf, ↓reduceIte]; split_ifs <;> omega
  let gCorr (g : LTFGate (2 * n)) : Int :=
    intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y))
  have hmaj : ((2 ^ (2 * n) : Nat) : Int) -
      (if C.gates.length % 2 = 0 then rectCorr n n T (fun _ => true) (fun _ => true) else 0) ≤
      intSum C.gates gCorr := by
    change _ ≤ intSum C.gates (fun g => intSum (wordsOfLen n)
      (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y)))
    rw [← intSum_triple_comm]
    have hsum := intSum_le_intSum (l := wordsOfLen n) fun x hx =>
      intSum_le_intSum (l := wordsOfLen n) fun y hy => hagree x hx y hy
    by_cases hpar : C.gates.length % 2 = 0
    · have hLHS : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n)
          (fun y => if C.gates.length % 2 = 0 then 1 - tSigned x y else (1 : Int))) =
          ((2 ^ (2 * n) : Nat) : Int) - rectCorr n n T (fun _ => true) (fun _ => true) := by
        simp only [hpar, ↓reduceIte]
        rw [intSum_congr fun x _ => by rw [intSum_sub, intSum_const, wordsOfLen_length, Int.mul_one],
          intSum_sub, intSum_const, wordsOfLen_length, hall, ← Int.natCast_mul, ← Nat.pow_add,
          ← Nat.two_mul]
      simp only [hpar, ↓reduceIte]; exact hLHS ▸ hsum
    · have hLHS : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n)
          (fun y => if C.gates.length % 2 = 0 then 1 - tSigned x y else (1 : Int))) =
          ((2 ^ (2 * n) : Nat) : Int) := by
        simp only [hpar, ↓reduceIte, intSum_const, wordsOfLen_length, Int.mul_one,
          ← Int.natCast_mul, ← Nat.pow_add, ← Nat.two_mul]
      simp only [hpar, ↓reduceIte, Int.sub_zero]; exact hLHS ▸ hsum
  have htotal_le : (if C.gates.length % 2 = 0 then rectCorr n n T (fun _ => true) (fun _ => true) else 0) ≤
      ((rectCorr n n T (fun _ => true) (fun _ => true)).natAbs : Int) := by
    split_ifs <;> [exact Int.le_natAbs; exact Int.natCast_nonneg _]
  have hsum_le : intSum C.gates gCorr ≤ ((natSum C.gates (fun g => (gCorr g).natAbs) : Nat) : Int) :=
    Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr (intSum_natAbs_le C.gates _))
  have h2n_le : 2 ^ (2 * n) ≤ (rectCorr n n T (fun _ => true) (fun _ => true)).natAbs +
      natSum C.gates (fun g => (gCorr g).natAbs) := by
    rw [← Int.ofNat_le, Int.natCast_add]
    omega
  calc 2 ^ (2 * n) ≤ (rectCorr n n T (fun _ => true) (fun _ => true)).natAbs + natSum C.gates _ := h2n_le
    _ ≤ B + C.gates.length * ((4 * W + 3) * B) :=
        Nat.add_le_add (hrect (fun _ => true) (fun _ => true))
          (Nat.le_trans (natSum_le_natSum hltf_corr) (le_of_eq (natSum_const C.gates _)))
    _ = (1 + C.gates.length * (4 * W + 3)) * B := by ring

/-- **Depth-2 `MAJ ∘ LTF` Usefulness of `boxProp` (Threshold Form):**
Every `2n`-variable truth table `T` accepted by `boxProp` satisfies
`2 ^ (2 * n) ≤ (1 + s * (4 * W + 3)) * boxRectBound (2 * n)` for any depth-2 `MAJ ∘ LTF`
circuit computing `T`. -/
theorem boxProp_useful_against_depth2_tc0 (n W : Nat) (T : Word)
    (hT : T.length = 2 ^ (2 * n)) (hP : boxProp (2 * n) T = true)
    (C : Depth2MAJLTFCircuit (2 * n)) (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
      C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) :
    2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) * boxRectBound (2 * n) := by
  have hr : rowExp (2 * n) = n := by unfold rowExp; omega
  have hc : colExp (2 * n) = n := by unfold colExp; omega
  refine rectBound_useful_against_depth2_tc0 n W (boxRectBound (2 * n)) T ?_ C hW hcomp
  intro A B'
  have hlt := rectCorr_natAbs_lt_boxRectBound hT hP A B'
  rw [hr, hc] at hlt
  exact Nat.le_of_lt hlt

private theorem evalTable_map_mem {k : Nat} (f : Word → Bool) {z : Word} (hz : z ∈ wordsOfLen k) :
    evalTable k ((wordsOfLen k).map f) z = f z := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have hi1 : i < ((wordsOfLen k).map (evalTable k ((wordsOfLen k).map f))).length := by
    rw [List.length_map]; exact hi
  have hi2 : i < ((wordsOfLen k).map f).length := by rw [List.length_map]; exact hi
  have hget := congrArg (fun l => l[i]?)
    (map_evalTable_eq_of_length (n := k) (T := (wordsOfLen k).map f)
      (by simp only [List.length_map, wordsOfLen_length]))
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, List.getElem_map] at hget
  exact Option.some.inj hget

private theorem foldl_max_ge_of_mem : ∀ (l : List Nat) (init x : Nat),
    x ∈ l → x ≤ l.foldl max init := by
  have hge_init : ∀ (xs : List Nat) (u : Nat), u ≤ xs.foldl max u := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.le_refl _
    | cons b ys ihy =>
      intro u; rw [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left u b) (ihy _)
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons a tl ih =>
    intro init x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init x) (hge_init tl _)
    · exact ih _ x htl

private theorem foldl_max_eq_or_mem : ∀ (l : List Nat) (init : Nat),
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  intro l
  induction l with
  | nil => intro init; exact Or.inl rfl
  | cons a tl ih =>
    intro init
    rw [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      rcases le_total init a with hle | hle
      · right; rw [Nat.max_eq_right hle]; exact List.mem_cons_self
      · left; exact Nat.max_eq_left hle
    · right; exact List.mem_cons_of_mem a h

/-- **Depth-2 `MAJ ∘ LTF` Usefulness of `boxProp` (Unrounded Exact Form):**
Any depth-2 `MAJ ∘ LTF` circuit of `s` gates and weight `≤ W` computing a `2n`-variable truth
table `T` with `boxProp (2 * n) T = true` must satisfy
`2 ^ (2 * n) ≤ 9 * (1 + s * (4 * W + 3)) ^ 8` (i.e., `1 + s (4W + 3) ≥ 3^{-1/4} · 2^{m/8}`). -/
theorem boxProp_useful_against_depth2_exact (n W : Nat) (T : Word)
    (hT : T.length = 2 ^ (2 * n)) (hP : boxProp (2 * n) T = true)
    (C : Depth2MAJLTFCircuit (2 * n)) (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
      C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) :
    2 ^ (2 * n) ≤ 9 * (1 + C.gates.length * (4 * W + 3)) ^ 8 := by
  have hr : rowExp (2 * n) = n := by unfold rowExp; omega
  have hc : colExp (2 * n) = n := by unfold colExp; omega
  let allA := (allTruthTables n).map (evalTable n)
  let allRectVals : List Nat :=
    allA.flatMap (fun A => allA.map (fun B' => (rectCorr n n T A B').natAbs))
  let Bmax : Nat := allRectVals.foldl max 0
  have hrect_le : ∀ A B' : Word → Bool, (rectCorr n n T A B').natAbs ≤ Bmax := by
    intro A B'
    have hA : (wordsOfLen n).map A ∈ allTruthTables n :=
      (mem_allTruthTables_iff n _).mpr (by simp)
    have hB : (wordsOfLen n).map B' ∈ allTruthTables n :=
      (mem_allTruthTables_iff n _).mpr (by simp)
    have hAm : evalTable n ((wordsOfLen n).map A) ∈ allA := List.mem_map.mpr ⟨_, hA, rfl⟩
    have hBm : evalTable n ((wordsOfLen n).map B') ∈ allA := List.mem_map.mpr ⟨_, hB, rfl⟩
    have heq : rectCorr n n T (evalTable n ((wordsOfLen n).map A))
        (evalTable n ((wordsOfLen n).map B')) = rectCorr n n T A B' :=
      intSum_congr fun x hx => intSum_congr fun y hy => by
        rw [evalTable_map_mem A hx, evalTable_map_mem B' hy]
    rw [← heq]
    refine foldl_max_ge_of_mem allRectVals 0 _ ?_
    exact List.mem_flatMap.mpr ⟨_, hAm, List.mem_map.mpr ⟨_, hBm, rfl⟩⟩
  have hBmax8 : Bmax ^ 8 ≤ 9 * (2 ^ (2 * n)) ^ 7 := by
    have hall8 : ∀ x ∈ allRectVals, x ^ 8 ≤ 9 * (2 ^ (2 * n)) ^ 7 := by
      intro x hx
      obtain ⟨A, _, hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨B', _, rfl⟩ := List.mem_map.mp hx'
      have h8 := rectCorr_pow_eight_le_of_boxProp hT hP A B'
      rw [hr, hc] at h8
      exact h8
    rcases foldl_max_eq_or_mem allRectVals 0 with h0 | hmem
    · change (allRectVals.foldl max 0) ^ 8 ≤ _; rw [h0]; simp
    · exact hall8 Bmax hmem
  have hlin := rectBound_useful_against_depth2_tc0 n W Bmax T hrect_le C hW hcomp
  have hpow8 : (2 ^ (2 * n)) ^ 8 ≤ (1 + C.gates.length * (4 * W + 3)) ^ 8 * (9 * (2 ^ (2 * n)) ^ 7) := by
    calc (2 ^ (2 * n)) ^ 8
        ≤ ((1 + C.gates.length * (4 * W + 3)) * Bmax) ^ 8 := Nat.pow_le_pow_left hlin 8
      _ = (1 + C.gates.length * (4 * W + 3)) ^ 8 * Bmax ^ 8 := Nat.mul_pow _ _ _
      _ ≤ (1 + C.gates.length * (4 * W + 3)) ^ 8 * (9 * (2 ^ (2 * n)) ^ 7) :=
          Nat.mul_le_mul_left _ hBmax8
  have hpos : 0 < (2 ^ (2 * n)) ^ 7 := by positivity
  have hsplit : (2 ^ (2 * n)) ^ 8 = 2 ^ (2 * n) * (2 ^ (2 * n)) ^ 7 := by ring
  rw [hsplit, show (1 + C.gates.length * (4 * W + 3)) ^ 8 * (9 * (2 ^ (2 * n)) ^ 7) =
    (9 * (1 + C.gates.length * (4 * W + 3)) ^ 8) * (2 ^ (2 * n)) ^ 7 by ring] at hpow8
  exact Nat.le_of_mul_le_mul_right hpow8 hpos

/-- **2-Party Monochromatic Rectangle Partition Lower Bound (`cost ≥ (m - 3) / 8`):**
If `T` (`|T| = 2^m`) satisfies `boxProp m T = true` and is partitioned into `L` monochromatic
combinatorial rectangles `(A_i, B_i)` across `(⌊m/2⌋, ⌈m/2⌉)`, then `2 ^ m ≤ 9 * L ^ 8`.
In particular, any deterministic 2-party protocol of communication cost `c` (inducing `L ≤ 2 ^ c`
leaves) must satisfy `m ≤ 8 * c + 3`. -/
theorem boxProp_useful_against_rect_partition {m : Nat} {T : Word} (hT : T.length = 2 ^ m)
    (hP : boxProp m T = true) (rects : List ((Word → Bool) × (Word → Bool) × Bool))
    (hcover : ∀ x ∈ wordsOfLen (rowExp m), ∀ y ∈ wordsOfLen (colExp m),
      ∃ r ∈ rects, r.1 x = true ∧ r.2.1 y = true)
    (hmono : ∀ r ∈ rects, ∀ x ∈ wordsOfLen (rowExp m), ∀ y ∈ wordsOfLen (colExp m),
      r.1 x = true → r.2.1 y = true → evalTable m T (x ++ y) = r.2.2) :
    2 ^ m ≤ 9 * rects.length ^ 8 := by
  let m₁ := rowExp m
  let m₂ := colExp m
  have hm12 : m₁ + m₂ = m := Nat.add_sub_cancel' (Nat.div_le_self m 2)
  have hrect_card : ∀ r ∈ rects,
      natSum (wordsOfLen m₁) (fun x => natSum (wordsOfLen m₂)
        (fun y => if r.1 x && r.2.1 y then 1 else 0)) =
      (rectCorr m₁ m₂ T r.1 r.2.1).natAbs := by
    intro r hr
    have heq : rectCorr m₁ m₂ T r.1 r.2.1 =
        (if r.2.2 then (-1 : Int) else 1) *
          ((natSum (wordsOfLen m₁) (fun x => natSum (wordsOfLen m₂)
            (fun y => if r.1 x && r.2.1 y then 1 else 0)) : Nat) : Int) := by
      unfold rectCorr
      rw [← intSum_natCast, intSum_mul_left]
      refine intSum_congr fun x hx => ?_
      rw [← intSum_natCast, intSum_mul_left]
      refine intSum_congr fun y hy => ?_
      by_cases hxy : (r.1 x && r.2.1 y) = true
      · have h1 : r.1 x = true := (Bool.and_eq_true _ _).mp hxy |>.1
        have h2 : r.2.1 y = true := (Bool.and_eq_true _ _).mp hxy |>.2
        have hv := hmono r hr x hx y hy h1 h2
        rw [hm12, hv]
        simp only [hxy, ↓reduceIte]
        cases r.2.2 <;> simp
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Int.mul_zero]
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
    cases r.2.2 <;> simp
  have hcover_sum : 2 ^ m ≤ natSum rects (fun r => (rectCorr m₁ m₂ T r.1 r.2.1).natAbs) := by
    have hpt : ∀ x ∈ wordsOfLen m₁, ∀ y ∈ wordsOfLen m₂,
        1 ≤ natSum rects (fun r => if r.1 x && r.2.1 y then 1 else 0) := by
      intro x hx y hy
      obtain ⟨r, hr, h1, h2⟩ := hcover x hx y hy
      have hmem_le : ∀ (l : List ((Word → Bool) × (Word → Bool) × Bool))
          (f : (Word → Bool) × (Word → Bool) × Bool → Nat),
          ∀ a ∈ l, f a ≤ natSum l f := by
        intro l f
        induction l with
        | nil => intro _ h; cases h
        | cons b tl ih =>
          intro a ha
          rw [natSum_cons]
          rcases List.mem_cons.mp ha with rfl | htl
          · exact Nat.le_add_right _ _
          · exact Nat.le_trans (ih a htl) (Nat.le_add_left _ _)
      have hpos := hmem_le rects (fun r => if r.1 x && r.2.1 y then 1 else 0) r hr
      simp only [h1, h2, Bool.and_self, ↓reduceIte] at hpos
      exact hpos
    have hswap : natSum (wordsOfLen m₁) (fun x => natSum (wordsOfLen m₂)
        (fun y => natSum rects (fun r => if r.1 x && r.2.1 y then 1 else 0))) =
        natSum rects (fun r => natSum (wordsOfLen m₁) (fun x => natSum (wordsOfLen m₂)
          (fun y => if r.1 x && r.2.1 y then 1 else 0))) := by
      have hcomm : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat),
          natSum l₁ (fun a => natSum l₂ (fun b => f a b)) =
          natSum l₂ (fun b => natSum l₁ (fun a => f a b)) := by
        intro α β l₁
        induction l₁ with
        | nil =>
          intro l₂ f
          simp only [natSum_nil]
          induction l₂ with
          | nil => rfl
          | cons _ _ ih2 => rw [natSum_cons, ← ih2]
        | cons a tl ih =>
          intro l₂ f
          rw [natSum_cons, ih l₂ f]
          simp_rw [natSum_cons]
          rw [natSum_add]
      rw [natSum_congr fun x _ => hcomm (wordsOfLen m₂) rects (fun y r => if r.1 x && r.2.1 y then 1 else 0),
        hcomm]
    have htot : 2 ^ m = natSum (wordsOfLen m₁) (fun _ => natSum (wordsOfLen m₂) (fun _ => 1)) := by
      simp only [natSum_const, wordsOfLen_length, Nat.mul_one, ← Nat.pow_add, hm12]
    calc 2 ^ m = natSum (wordsOfLen m₁) (fun _ => natSum (wordsOfLen m₂) (fun _ => 1)) := htot
      _ ≤ natSum (wordsOfLen m₁) (fun x => natSum (wordsOfLen m₂)
          (fun y => natSum rects (fun r => if r.1 x && r.2.1 y then 1 else 0))) :=
          natSum_le_natSum fun x hx => natSum_le_natSum fun y hy => hpt x hx y hy
      _ = natSum rects (fun r => natSum (wordsOfLen m₁) (fun x => natSum (wordsOfLen m₂)
          (fun y => if r.1 x && r.2.1 y then 1 else 0))) := hswap
      _ = natSum rects (fun r => (rectCorr m₁ m₂ T r.1 r.2.1).natAbs) :=
          natSum_congr hrect_card
  have hmax_le : ∀ r ∈ rects, (rectCorr m₁ m₂ T r.1 r.2.1).natAbs ^ 8 ≤ 9 * (2 ^ m) ^ 7 :=
    fun r _ => rectCorr_pow_eight_le_of_boxProp hT hP r.1 r.2.1
  let vals : List Nat := rects.map (fun r => (rectCorr m₁ m₂ T r.1 r.2.1).natAbs)
  let Bmax : Nat := vals.foldl max 0
  have hBmax_ge : ∀ r ∈ rects, (rectCorr m₁ m₂ T r.1 r.2.1).natAbs ≤ Bmax := fun r hr =>
    foldl_max_ge_of_mem vals 0 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hBmax8 : Bmax ^ 8 ≤ 9 * (2 ^ m) ^ 7 := by
    rcases foldl_max_eq_or_mem vals 0 with h0 | hm
    · change (vals.foldl max 0) ^ 8 ≤ _; rw [h0]; simp
    · obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hm
      change (vals.foldl max 0) ^ 8 ≤ _
      rw [← hreq]; exact hmax_le r hr
  have hlin : 2 ^ m ≤ rects.length * Bmax :=
    Nat.le_trans hcover_sum
      (Nat.le_trans (natSum_le_natSum hBmax_ge) (le_of_eq (natSum_const rects Bmax)))
  have hpow8 : (2 ^ m) ^ 8 ≤ (9 * rects.length ^ 8) * (2 ^ m) ^ 7 := by
    calc (2 ^ m) ^ 8 ≤ (rects.length * Bmax) ^ 8 := Nat.pow_le_pow_left hlin 8
      _ = rects.length ^ 8 * Bmax ^ 8 := Nat.mul_pow _ _ _
      _ ≤ rects.length ^ 8 * (9 * (2 ^ m) ^ 7) := Nat.mul_le_mul_left _ hBmax8
      _ = (9 * rects.length ^ 8) * (2 ^ m) ^ 7 := by ring
  have hsplit : (2 ^ m) ^ 8 = 2 ^ m * (2 ^ m) ^ 7 := by ring
  rw [hsplit] at hpow8
  exact Nat.le_of_mul_le_mul_right hpow8 (by positivity)

/-! ### Unconditional `OracleCircuit` Bit-Size Usefulness (`UsefulAgainstBitSize`) -/

private theorem unary_len (n : Nat) : (PNP.OracleCircuit.unary n).length = n + 1 := by
  simp only [PNP.OracleCircuit.unary, List.length_append, List.length_replicate, List.length_singleton]

private theorem encodeGate_le_encodeGates (g : PNP.OracleCircuit.Gate)
    (gs : List PNP.OracleCircuit.Gate) (h : g ∈ gs) :
    (PNP.OracleCircuit.encodeGate g).length ≤ (PNP.OracleCircuit.encodeGates gs).length := by
  induction gs with
  | nil => cases h
  | cons g' gs ih =>
    simp only [PNP.OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

private theorem evalGates_eq_of_prefix {A : Word → Bool} {a₁ a₂ : List Bool} {k : Nat}
    (ha : ∀ i < k, PNP.OracleCircuit.lookup a₁ i = PNP.OracleCircuit.lookup a₂ i)
    (gs : List PNP.OracleCircuit.Gate) (vals : List Bool)
    (hgs : ∀ i, PNP.OracleCircuit.Gate.input i ∈ gs → i < k) :
    PNP.OracleCircuit.evalGates A a₁ gs vals = PNP.OracleCircuit.evalGates A a₂ gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.eval A a₁ vals = g.eval A a₂ vals := by
      cases g with
      | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
      | input i => exact ha i (hgs i List.mem_cons_self)
    rw [PNP.OracleCircuit.evalGates, PNP.OracleCircuit.evalGates, hg]
    exact ih _ fun i hi => hgs i (List.mem_cons_of_mem g hi)

/-- **Usefulness of `boxProp` Against `OracleCircuit` Bit-Size (`UsefulAgainstBitSize`):**
For every `m ≥ 4`, any well-formed `m`-input `OracleCircuit` of encoded bit-size `≤ m + m / 4`
cannot read any variable `i ≥ m / 2`, so every row of its truth matrix is constant, forcing
`boxNorm (circuitTable m C) = (2 ^ m) ^ 2 > 3 · (2 ^ m)^{3/2}` and hence
`boxProp m (circuitTable m C) = false`. -/
theorem boxProp_usefulAgainstBitSize : UsefulAgainstBitSize boxProp (fun m => m + m / 4) := by
  refine ⟨4, fun m hm C _ hvc henc => ?_⟩
  dsimp only at henc
  have henc_gates : (PNP.OracleCircuit.encodeGates C.gates).length ≤ m / 4 := by
    have hl : (PNP.OracleCircuit.encode C).length =
        (PNP.OracleCircuit.unary C.varCount).length +
        (PNP.OracleCircuit.unary C.gates.length).length +
        (PNP.OracleCircuit.unary C.output).length +
        (PNP.OracleCircuit.encodeGates C.gates).length := by
      simp only [PNP.OracleCircuit.encode, List.length_append, Nat.add_assoc]
    rw [hl, hvc, unary_len, unary_len, unary_len] at henc
    omega
  have hinputs : ∀ i, PNP.OracleCircuit.Gate.input i ∈ C.gates → i < m / 2 := fun i hi => by
    have hg := encodeGate_le_encodeGates (.input i) C.gates hi
    have hgi : (PNP.OracleCircuit.encodeGate (.input i)).length = 3 + (i + 1) := by
      simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, unary_len]
    omega
  let m₁ := rowExp m
  let m₂ := colExp m
  have hm12 : m₁ + m₂ = m := Nat.add_sub_cancel' (Nat.div_le_self m 2)
  let zeros := List.replicate m₂ false
  have hindep : ∀ x y : Word, x.length = m₁ → y.length = m₂ →
      evalTable m (circuitTable m C) (x ++ y) = evalPure C (x ++ zeros) := by
    intro x y hx hy
    have hmem : x ++ y ∈ wordsOfLen m :=
      (mem_wordsOfLen_iff m (x ++ y)).mpr (by rw [List.length_append, hx, hy, hm12])
    have hev : evalTable m (circuitTable m C) (x ++ y) = evalPure C (x ++ y) :=
      evalTable_map_mem (evalPure C) hmem
    rw [hev]
    unfold evalPure PNP.OracleCircuit.evaluate
    congr 1
    exact evalGates_eq_of_prefix
      (fun i hi => by simp only [PNP.OracleCircuit.lookup, List.getElem?_append_left (by rw [hx]; exact hi)])
      C.gates [] hinputs
  have hent_const : ∀ x < numRows m, ∀ y < numCols m,
      entry (circuitTable m C) (numCols m) x y =
        evalPure C ((wordsOfLen m₁).getD x [] ++ zeros) := by
    intro x hx y hy
    have hxlen := length_wordsOfLen_getD m₁ x hx
    have hylen := length_wordsOfLen_getD m₂ y hy
    have hwi_x := wordIndex_wordsOfLen_getD m₁ x hx
    have hwi_y := wordIndex_wordsOfLen_getD m₂ y hy
    have he := evalTable_append_eq_entry (m₁ := m₁) (m₂ := m₂) (circuitTable m C) hxlen hylen
    rw [hm12, hwi_x, hwi_y] at he
    change entry (circuitTable m C) (2 ^ m₂) x y = _
    rw [← he, hindep _ _ hxlen hylen]
  have hbox_eq : (boxNorm (circuitTable m C) : Int) = ((2 ^ m : Nat) : Int) ^ 2 := by
    rw [boxNorm, tableExp_of_length (circuitTable_length m C), boxNatRC_cast,
      boxSum_eq_sum_rowCorr_sq]
    have hrc_sq : ∀ x ∈ range (numRows m), ∀ x' ∈ range (numRows m),
        rowCorrF (signMatrix (circuitTable m C) (numCols m)) (numCols m) x x' ^ 2 =
          ((numCols m : Nat) : Int) ^ 2 := by
      intro x hx x' hx'
      unfold rowCorrF signMatrix
      have hconst : ∀ y ∈ range (numCols m),
          sgnB (entry (circuitTable m C) (numCols m) x y) *
          sgnB (entry (circuitTable m C) (numCols m) x' y) =
          sgnB (evalPure C ((wordsOfLen m₁).getD x [] ++ zeros)) *
          sgnB (evalPure C ((wordsOfLen m₁).getD x' [] ++ zeros)) := fun y hy => by
        rw [hent_const x (mem_range.mp hx) y (mem_range.mp hy),
          hent_const x' (mem_range.mp hx') y (mem_range.mp hy)]
      rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul, mul_pow]
      have hsq : (sgnB (evalPure C ((wordsOfLen m₁).getD x [] ++ zeros)) *
          sgnB (evalPure C ((wordsOfLen m₁).getD x' [] ++ zeros))) ^ 2 = 1 := by
        cases evalPure C ((wordsOfLen m₁).getD x [] ++ zeros) <;>
          cases evalPure C ((wordsOfLen m₁).getD x' [] ++ zeros) <;> rfl
      rw [hsq, mul_one]
    rw [sum_congr rfl fun x hx => sum_congr rfl fun x' hx' => hrc_sq x hx x' hx']
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← numRows_mul_numCols m]
    push_cast
    ring
  have hbn : boxNorm (circuitTable m C) = (2 ^ m) ^ 2 := by exact_mod_cast hbox_eq
  simp only [boxProp, boxDecide, decide_eq_false_iff_not, not_le, circuitTable_length, hbn]
  have hN16 : 16 ≤ 2 ^ m := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hpow4 : (2 ^ m) ^ 2 * (2 ^ m) ^ 2 = 2 ^ m * (2 ^ m) ^ 3 := by ring
  rw [hpow4]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-! ## Section 4: `IP_2` Passes `boxProp` at Every Slice (Depth-3 `TC^0` Barrier Witness) -/

/-- **Exact Box Norm of `IP_2` (`box(IP_2) = 2^{3n} = N^{3/2}`):**
By Walsh–Hadamard row orthogonality (`ip2_row_orthogonality`), the `2^n × 2^n` sign matrix of
`ip2Table n` satisfies `M M^T = 2^n I`, so `boxNorm (ip2Table n) = 2 ^ (3 * n)`. -/
theorem ip2_boxNorm_eq (n : Nat) : boxNorm (ip2Table n) = 2 ^ (3 * n) := by
  have hcast : (boxNorm (ip2Table n) : Int) = ((2 ^ (3 * n) : Nat) : Int) := by
    rw [boxNorm, tableExp_of_length (ip2Table_length n), boxNatRC_cast, boxSum_eq_sum_rowCorr_sq]
    have hr : numRows (2 * n) = 2 ^ n := by unfold numRows rowExp; congr 1; omega
    have hc : numCols (2 * n) = 2 ^ n := by unfold numCols colExp; congr 1; omega
    rw [hr, hc]
    have hent : ∀ i < 2 ^ n, ∀ j < 2 ^ n,
        signMatrix (ip2Table n) (2 ^ n) i j =
          hadamardEntry ((wordsOfLen n).getD i []) ((wordsOfLen n).getD j []) := by
      intro i hi j hj
      unfold signMatrix hadamardEntry
      have hil := length_wordsOfLen_getD n i hi
      have hjl := length_wordsOfLen_getD n j hj
      have he := evalTable_append_eq_entry (m₁ := n) (m₂ := n) (ip2Table n) hil hjl
      rw [wordIndex_wordsOfLen_getD n i hi, wordIndex_wordsOfLen_getD n j hj] at he
      have hmem : (wordsOfLen n).getD i [] ++ (wordsOfLen n).getD j [] ∈ wordsOfLen (2 * n) :=
        (mem_wordsOfLen_iff (2 * n) _).mpr (by rw [List.length_append, hil, hjl]; omega)
      have hev : evalTable (2 * n) (ip2Table n)
          ((wordsOfLen n).getD i [] ++ (wordsOfLen n).getD j []) =
          ip2 ((wordsOfLen n).getD i []) ((wordsOfLen n).getD j []) := by
        rw [show ip2Table n = (wordsOfLen (2 * n)).map ip2Word from rfl,
          evalTable_map_mem ip2Word hmem, ip2Word_append_eq hil hjl]
      rw [← Nat.two_mul] at he
      rw [← he, hev]; rfl
    have hrow : ∀ i ∈ range (2 ^ n), ∀ i' ∈ range (2 ^ n),
        rowCorrF (signMatrix (ip2Table n) (2 ^ n)) (2 ^ n) i i' =
          if i = i' then ((2 ^ n : Nat) : Int) else 0 := by
      intro i hi i' hi'
      have hi_lt := mem_range.mp hi
      have hi'_lt := mem_range.mp hi'
      unfold rowCorrF
      have hcon : ∑ y ∈ range (2 ^ n),
            signMatrix (ip2Table n) (2 ^ n) i y * signMatrix (ip2Table n) (2 ^ n) i' y =
          intSum (wordsOfLen n) (fun y =>
            hadamardEntry ((wordsOfLen n).getD i []) y *
            hadamardEntry ((wordsOfLen n).getD i' []) y) := by
        rw [intSum_eq_finset_range _ _ [], wordsOfLen_length]
        exact sum_congr rfl fun y hy => by
          rw [hent i hi_lt y (mem_range.mp hy), hent i' hi'_lt y (mem_range.mp hy)]
      rw [hcon, ip2_row_orthogonality n (length_wordsOfLen_getD n i hi_lt)
        (length_wordsOfLen_getD n i' hi'_lt)]
      by_cases heq : i = i'
      · subst heq; simp only [↓reduceIte]
      · have hne : (wordsOfLen n).getD i [] ≠ (wordsOfLen n).getD i' [] := fun h => by
          have := congrArg (wordIndex n) h
          rw [wordIndex_wordsOfLen_getD n i hi_lt, wordIndex_wordsOfLen_getD n i' hi'_lt] at this
          exact heq this
        simp only [heq, hne, ↓reduceIte]
    rw [sum_congr rfl fun i hi => sum_congr rfl fun i' hi' => by rw [hrow i hi i' hi']]
    have hinner : ∀ i ∈ range (2 ^ n),
        ∑ i' ∈ range (2 ^ n), (if i = i' then ((2 ^ n : Nat) : Int) else 0) ^ 2 =
          ((2 ^ n : Nat) : Int) ^ 2 := fun i hi => by
      have hite : ∀ i' ∈ range (2 ^ n),
          (if i = i' then ((2 ^ n : Nat) : Int) else 0) ^ 2 =
            if i' = i then ((2 ^ n : Nat) : Int) ^ 2 else 0 := fun i' _ => by
        by_cases h : i = i'
        · subst h; simp
        · have h' : i' ≠ i := Ne.symm h; simp [h, h']
      rw [sum_congr rfl hite, sum_ite_eq' (range (2 ^ n)) i]
      simp only [hi, ↓reduceIte]
    rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [show 3 * n = n + 2 * n by omega, pow_add, show 2 * n = n * 2 by omega, pow_mul]
  exact_mod_cast hcast

/-- **`IP_2` Passes `boxProp` at Every `n : Nat`:**
`box(IP_2) = 2^{3n} = N^{3/2} ≤ 3 N^{3/2}`, so `boxProp (2 * n) (ip2Table n) = true`. -/
theorem ip2_satisfies_boxProp (n : Nat) : boxProp (2 * n) (ip2Table n) = true := by
  simp only [boxProp, boxDecide, decide_eq_true_eq, ip2_boxNorm_eq, ip2Table_length]
  have h1 : 2 ^ (3 * n) * 2 ^ (3 * n) = (2 ^ (2 * n)) ^ 3 := by
    rw [← Nat.pow_add, ← Nat.pow_mul]; congr 1; omega
  rw [h1]
  omega

/-- **Depth-3 `TC^0` Barrier Witness for `boxProp`:**
For every `n : Nat`, `ip2TC0Depth3Circuit (2 * n)` is a well-formed depth-`≤ 3`, linear-size
(`≤ 4 * n + 2`), unit-weight `TC^0` circuit computing `ip2Table n`, yet `boxProp` accepts
`ip2Table n`. Hence `boxProp` is provably useless against depth-3 `TC^0`. -/
theorem boxProp_fails_at_depth3_TC0 (n : Nat) :
    (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
    (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
    (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
    (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
    (∀ z ∈ wordsOfLen (2 * n),
      (ip2TC0Depth3Circuit (2 * n)).eval z = evalTable (2 * n) (ip2Table n) z) ∧
    boxProp (2 * n) (ip2Table n) = true := by
  have h := highDiscrepancyProp_fails_at_depth3_TC0 n
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ip2_satisfies_boxProp n⟩

/-! ## Section 5: Concrete `m = 8` (`16 × 16`) and `m = 4` (`4 × 4`) `decide` Witnesses -/

/-- `m = 8` (`16 × 16`) inner-product mod 2 (`IP_4`) truth table. -/
def ipTable8 : Word := (List.range 256).map fun k =>
  (List.range 4).foldl (fun acc t => xor acc ((k / 16).testBit t && (k % 16).testBit t)) false

/-- `m = 8` (`16 × 16`) first-coordinate conjunction (`x₁ ∧ y₁`) truth table. -/
def andTable8 : Word := (List.range 256).map fun k =>
  (k / 16).testBit 3 && (k % 16).testBit 3

/-- `m = 8` (`16 × 16`) equality (`EQ_4`) truth table. -/
def eqTable8 : Word := (List.range 256).map fun k => decide (k / 16 = k % 16)

/-- `m = 8` (`16 × 16`) greater-than (`GT_4`) truth table. -/
def gtTable8 : Word := (List.range 256).map fun k => decide (k % 16 < k / 16)

/-- `m = 4` (`4 × 4`) inner-product mod 2 (`IP_2`) truth table. -/
def ipTable4 : Word := (List.range 16).map fun k =>
  (List.range 2).foldl (fun acc t => xor acc ((k / 4).testBit t && (k % 4).testBit t)) false

/-- `m = 4` (`4 × 4`) first-coordinate conjunction (`x₁ ∧ y₁`) truth table. -/
def andTable4 : Word := (List.range 16).map fun k => (k / 4).testBit 1 && (k % 4).testBit 1

/-- `m = 4` (`4 × 4`) equality (`EQ_2`) truth table. -/
def eqTable4 : Word := (List.range 16).map fun k => decide (k / 4 = k % 4)

/-- `m = 4` (`4 × 4`) greater-than (`GT_2`) truth table. -/
def gtTable4 : Word := (List.range 16).map fun k => decide (k % 4 < k / 4)

/-- **Concrete `m = 8` (`16 × 16`) `decide` Witnesses:**
- `box(IP_4) = 4096 = N^{3/2}` -> **PASSES** `P_box` (`4096^2 = 16,777,216 ≤ 9 · 256^3`);
- `box(x₁ ∧ y₁) = 32768` -> **FAILS** `P_box`;
- `box(EQ_4) = 38656` -> **FAILS** `P_box`;
- `box(GT_4) = 22016` -> **FAILS** `P_box`. -/
theorem concrete_m8_witnesses :
    (boxNorm ipTable8 = 4096 ∧ boxProp 8 ipTable8 = true) ∧
    (boxNorm andTable8 = 32768 ∧ boxProp 8 andTable8 = false) ∧
    (boxNorm eqTable8 = 38656 ∧ boxProp 8 eqTable8 = false) ∧
    (boxNorm gtTable8 = 22016 ∧ boxProp 8 gtTable8 = false) := by
  decide +kernel

/-- **Concrete `m = 4` (`4 × 4`) `decide` Witnesses:**
`box(IP_2) = 64` (passes), `box(x₁ ∧ y₁) = 128` (passes at `m = 4` where `3 N^{3/2} = 192`),
`box(EQ_2) = 64`, `box(GT_2) = 96`. -/
theorem concrete_m4_witnesses :
    (boxNorm ipTable4 = 64 ∧ boxProp 4 ipTable4 = true) ∧
    boxNorm andTable4 = 128 ∧
    boxNorm eqTable4 = 64 ∧
    boxNorm gtTable4 = 96 := by
  decide +kernel

end PNP.CGW89FourCycleQuasirandomCore
