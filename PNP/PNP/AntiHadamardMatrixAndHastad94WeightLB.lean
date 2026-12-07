/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GHRWeightBoundMurogaCore

/-!
# Anti-Hadamard Matrices and Håstad's `2^{Ω(n log n)}` LTF Weight Lower Bound

This module constructs an explicit unimodular `{-1, 0, 1}` anti-Hadamard matrix family and proves
Håstad's optimal `2^{Ω(n log n)}` integer weight lower bound for linear threshold functions (`LT_1`),
matching Muroga's `2^{O(n log n)}` upper bound up to the leading constant in the exponent:

1. **Matrix Norms, Inverse Growth, and Anti-Hadamard Duality (`Section 1`):**
   - Defines row-sum `∞`-norm (`matInfNorm`) and squared Euclidean norm (`vecNormSq`).
   - Proves the anti-Hadamard duality (`antiHadamard_inverse_duality`): a large inverse entry
     `|B x j| ≥ M` of a matrix `A` with `A * B = 1` forces both `matInfNorm B ≥ M` and a
     unit-image vector `u` with `‖A u‖_2^2 = 1` and `‖u‖_2^2 ≥ M^2` (so `σ_min(A) ≤ 1 / M`).
2. **Cardinality-Ordered Subsets and Walsh–Hadamard Orthogonality (`Section 2`):**
   - Constructs a computable cardinality-sorted bijection `popOrder k : Fin (2 ^ k) → Finset (Fin k)`
     with `popOrder k 0 = ∅` and `popOrder k last = Finset.univ`.
   - Defines the symmetric `2^k × 2^k` Walsh–Hadamard matrix `walshH k` over `ℤ`, proves
     `walshH k * walshH k = (2 ^ k : ℤ) • 1`, and evaluates subset-indicator and parity-indicator
     products against `walshH k`.
3. **Unimodular `{-1, 0, 1}` Anti-Hadamard Family `hastadMat k` (`Section 3`):**
   - Constructs the explicit `2^k × 2^k` matrix `hastadMat k` whose every row is `p_i - q_i` for
     two `{0, 1}` Boolean vectors (`entries ∈ {-1, 0, 1}`), proves `P_k = hastadMat k * walshH k`
     is strictly lower-triangular with diagonal `(-1)^{|S_i|} 2^{k - |S_i|}`, deduces unimodularity
     `|(hastadMat k).det| = 1`, and proves via a positive-dominance forward recurrence that
     `hastadY k last ≥ 2 ^ (k * 2 ^ (k - 1) - 2 ^ k + 1)` and hence
     `max_{x, j} |(hastadMat k)⁻¹_{x, j}| ≥ 2 ^ (k * 2 ^ (k - 1) - 2 ^ k - k + 2)`.
4. **Håstad's `2^{Ω(n log n)}` `LT_1` Weight Lower Bound and Witnesses (`Section 4`):**
   - Proves the general difference-matrix-to-`LT_1` weight reduction (`ltf_weight_lb_of_diff_matrix`)
     and instantiates it with `hastadMat k` to exhibit for every `k ≥ 2` (`n = 2 * 2^k`) a real
     linear threshold gate `hastadLTF k : RealLTF (2 * 2 ^ k)` whose every equivalent integer
     `LTFGate (2 * 2 ^ k)` requires
     `2 ^ (k * 2 ^ (k - 1) - 2 ^ k - k + 2) ≤ ltfMaxWeight g` (`= 2^{(1/4) n log₂ n - O(n)}`),
     strictly beating `comparisonFn`'s `2^{n/2 - 1}` for all `k ≥ 5` (`n ≥ 64`).
   - Includes concrete witnesses: the `n = 4` LTF `[3, 2, 2, 1] ≥ 4` requiring
     `ltfMaxWeight g ≥ 3`, and decidable checks for `k = 2, 3`.

## Attribution & References

- Johan Håstad, *On the Size of Weights for Threshold Gates*, SIAM J. Discrete Math. 7(3):484–492,
  1994, `doi:10.1137/S0895480192235878`.
- Saburo Muroga, *Threshold Logic and Its Applications*, Wiley-Interscience, 1971.
- Prior Lean 4 threshold-weight formalizations credited for design inspiration:
  `https://github.com/cslib-community/cslib-frontier` (`WeightedThreshold/{KaneWilliamsB,SmallWeights}.lean`)
  and `https://github.com/open-goat/pequalnp-proofs` (`WeightBound.lean`).
-/

namespace PNP.AntiHadamardMatrixAndHastad94WeightLB

open scoped BigOperators Matrix
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate)
open PNP.GHRWeightBoundMurogaCore (BoolVec bitInt bitReal RealLTF ltfMaxWeight
  ltf_weight_natAbs_le_maxWeight ltfGate_weightedSum_eq_sum pairVec)

/-! ## Section 1: Matrix Norms, Inverse Growth, and Anti-Hadamard Duality -/

/-- Helper: entrywise integer-to-real matrix cast preserves matrix multiplication. -/
theorem intMatCast_mul {m : Nat} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Helper: entrywise integer-to-real matrix cast sends `1` to `1`. -/
theorem intMatCast_one (m : Nat) :
    (1 : Matrix (Fin m) (Fin m) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Row-sum `∞`-norm `max_i ∑_j |A i j|` of a real `m × m` matrix (`0` when `m = 0`). -/
noncomputable def matInfNorm {m : Nat} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin m => ∑ j : Fin m, |A i j|
  else 0

/-- Squared Euclidean norm `∑_i (v i)^2` of a real vector. -/
def vecNormSq {m : Nat} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

/-- Every entry `|A i j|` is bounded by `matInfNorm A`. -/
theorem abs_entry_le_matInfNorm {m : Nat} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |A i j| ≤ matInfNorm A := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  unfold matInfNorm
  simp only [hm, ↓reduceDIte]
  have h1 : |A i j| ≤ ∑ k : Fin m, |A i k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (A i k)) (Finset.mem_univ j)
  exact le_trans h1 (Finset.le_sup' (fun r : Fin m => ∑ k : Fin m, |A r k|) (Finset.mem_univ i))

/-- `matInfNorm` is always nonnegative. -/
theorem matInfNorm_nonneg {m : Nat} (A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ matInfNorm A := by
  unfold matInfNorm
  split_ifs with hm
  · exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.le_sup' (fun r : Fin m => ∑ k : Fin m, |A r k|) (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl

/-- `matInfNorm A` of a `{-1, 0, 1}` matrix is at most `m`. -/
theorem matInfNorm_le_of_abs_le_one {m : Nat} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) : matInfNorm A ≤ m := by
  unfold matInfNorm
  split_ifs with hm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    calc ∑ j : Fin m, |A i j| ≤ ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hA i j
      _ = m := by simp
  · positivity

/-- Every coordinate squared is bounded by `vecNormSq v`. -/
theorem sq_entry_le_vecNormSq {m : Nat} (v : Fin m → ℝ) (i : Fin m) :
    (v i) ^ 2 ≤ vecNormSq v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

/-- **Anti-Hadamard Duality (`antiHadamard_inverse_duality`):** if `A * B = 1` and `B` has an
entry `|B x j| ≥ M ≥ 0`, then `matInfNorm B ≥ M` and `u = B *ᵥ e_j` satisfies `A *ᵥ u = e_j`,
`vecNormSq (A *ᵥ u) = 1`, and `M ^ 2 ≤ vecNormSq u` (exhibiting `σ_min(A) ≤ 1 / M`). -/
theorem antiHadamard_inverse_duality {m : Nat} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hAB : A * B = 1) (x j : Fin m) (M : ℝ) (hM0 : 0 ≤ M) (hBxj : M ≤ |B x j|) :
    M ≤ matInfNorm B ∧
      (∃ u : Fin m → ℝ,
        A.mulVec u = Pi.single j 1 ∧
        vecNormSq (A.mulVec u) = 1 ∧
        M ^ 2 ≤ vecNormSq u) := by
  refine ⟨le_trans hBxj (abs_entry_le_matInfNorm B x j), ?_⟩
  let u : Fin m → ℝ := B.mulVec (Pi.single j 1)
  have hAu : A.mulVec u = Pi.single j 1 := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hAuNorm : vecNormSq (A.mulVec u) = 1 := by
    rw [hAu]
    unfold vecNormSq
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hux : u x = B x j := by
    dsimp only [u]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have huNorm : M ^ 2 ≤ vecNormSq u := by
    have hsq : M ^ 2 ≤ (u x) ^ 2 := by
      rw [hux, ← sq_abs (B x j)]
      nlinarith
    exact le_trans hsq (sq_entry_le_vecNormSq u x)
  exact ⟨u, hAu, hAuNorm, huNorm⟩

/-! ## Section 2: Cardinality-Ordered Subsets and Walsh–Hadamard Orthogonality -/

/-- Convert a natural number `x` to the subset of bit positions `< k` set to `1` in `x`. -/
def bitsOf (k : Nat) (x : Nat) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k => x.testBit j.val

/-- Convert a subset `S ⊆ Fin k` back to its binary natural-number encoding `∑_{j ∈ S} 2^j`. -/
def ofBits {k : Nat} (S : Finset (Fin k)) : Nat :=
  ∑ j ∈ S, 2 ^ j.val

/-- Helper: `∑_{j : Fin k} 2 ^ j.val = 2 ^ k - 1`, hence `ofBits S < 2 ^ k`. -/
theorem ofBits_lt {k : Nat} (S : Finset (Fin k)) : ofBits S < 2 ^ k := by
  have hsum : ∀ n : Nat, (∑ j : Fin n, 2 ^ j.val) = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
  have hle : ofBits S ≤ ∑ j : Fin k, 2 ^ j.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [hsum k] at hle
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- Shifting a subset of `Fin (k + 1)` down by `Fin.succ` drops bit `0`. -/
private def tailBits {k : Nat} (S : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k => j.succ ∈ S

/-- Decomposition `ofBits S = (if 0 ∈ S then 1 else 0) + 2 * ofBits (tailBits S)`. -/
private theorem ofBits_succ {k : Nat} (S : Finset (Fin (k + 1))) :
    ofBits S = (if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * ofBits (tailBits S) := by
  unfold ofBits tailBits
  have hL : (∑ j ∈ S, 2 ^ j.val) = ∑ j : Fin (k + 1), if j ∈ S then 2 ^ j.val else 0 := by
    symm
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [hL, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.pow_succ, Nat.mul_comm _ 2]
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]

/-- `bitsOf k (ofBits S) = S` for every `S : Finset (Fin k)`. -/
theorem bitsOf_ofBits {k : Nat} (S : Finset (Fin k)) : bitsOf k (ofBits S) = S := by
  induction k with
  | zero =>
    ext j
    exact Fin.elim0 j
  | succ k ih =>
    ext j
    rw [bitsOf, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [ofBits_succ S]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.val_zero, Nat.testBit_zero]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv :
          ((if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * ofBits (tailBits S)) / 2 =
            ofBits (tailBits S) := by
        split_ifs <;> omega
      rw [hdiv]
      have hmem : i ∈ bitsOf k (ofBits (tailBits S)) ↔ i ∈ tailBits S := by
        rw [ih (tailBits S)]
      rw [bitsOf, Finset.mem_filter] at hmem
      simp only [Finset.mem_univ, true_and] at hmem
      rw [hmem, tailBits, Finset.mem_filter]
      simp

/-- `ofBits (bitsOf k x) = x` for every `x < 2 ^ k`. -/
theorem ofBits_bitsOf {k : Nat} {x : Nat} (hx : x < 2 ^ k) : ofBits (bitsOf k x) = x := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [ofBits, bitsOf]
  | succ k ih =>
    rw [ofBits_succ]
    have htail : tailBits (bitsOf (k + 1) x) = bitsOf k (x / 2) := by
      ext j
      simp [tailBits, bitsOf, Nat.testBit_succ]
    rw [htail, ih (by rw [Nat.pow_succ] at hx; omega)]
    have h0 : (0 : Fin (k + 1)) ∈ bitsOf (k + 1) x ↔ x % 2 = 1 := by
      simp [bitsOf, Nat.testBit_zero]
    by_cases hmod : x % 2 = 1
    · have hm : (0 : Fin (k + 1)) ∈ bitsOf (k + 1) x := h0.mpr hmod
      simp only [hm, ↓reduceIte]; omega
    · have hm : (0 : Fin (k + 1)) ∉ bitsOf (k + 1) x := fun h => hmod (h0.mp h)
      simp only [hm, ↓reduceIte]; omega

/-- `bitsOf k` is injective on `Fin (2 ^ k)`. -/
theorem bitsOf_injective (k : Nat) :
    Function.Injective (fun x : Fin (2 ^ k) => bitsOf k x.val) := by
  intro x y hxy
  dsimp only at hxy
  ext
  have hx := ofBits_bitsOf x.isLt
  have hy := ofBits_bitsOf y.isLt
  rw [← hx, ← hy, hxy]

/-- All `2^k` subsets of `Fin k` in standard binary order. -/
def allSubsetsList (k : Nat) : List (Finset (Fin k)) :=
  (List.finRange (2 ^ k)).map fun x => bitsOf k x.val

/-- Every subset `S : Finset (Fin k)` belongs to `allSubsetsList k`. -/
theorem mem_allSubsetsList {k : Nat} (S : Finset (Fin k)) : S ∈ allSubsetsList k := by
  unfold allSubsetsList
  rw [List.mem_map]
  refine ⟨⟨ofBits S, ofBits_lt S⟩, List.mem_finRange _, bitsOf_ofBits S⟩

/-- `allSubsetsList k` has no duplicates. -/
theorem nodup_allSubsetsList (k : Nat) : (allSubsetsList k).Nodup :=
  (List.nodup_finRange (2 ^ k)).map (bitsOf_injective k)

/-- All `2^k` subsets of `Fin k`, sorted by non-decreasing cardinality `0, 1, ..., k`. -/
def popOrderList (k : Nat) : List (Finset (Fin k)) :=
  (List.range (k + 1)).flatMap fun s =>
    (allSubsetsList k).filter fun S => S.card == s

/-- Every subset `S : Finset (Fin k)` appears in `popOrderList k`. -/
theorem mem_popOrderList {k : Nat} (S : Finset (Fin k)) : S ∈ popOrderList k := by
  unfold popOrderList
  rw [List.mem_flatMap]
  refine ⟨S.card, List.mem_range.mpr ?_, ?_⟩
  · have hle : S.card ≤ k := by simpa using S.card_le_univ
    omega
  · rw [List.mem_filter]
    exact ⟨mem_allSubsetsList S, by simp⟩

/-- `popOrderList k` has no duplicates. -/
theorem nodup_popOrderList (k : Nat) : (popOrderList k).Nodup := by
  unfold popOrderList
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => (nodup_allSubsetsList k).filter _, ?_⟩
  refine List.Pairwise.imp (fun {s t} hst => ?_) List.pairwise_lt_range
  dsimp only [Function.onFun]
  rw [List.disjoint_iff_ne]
  intro A hA B hB hEq
  rw [List.mem_filter] at hA hB
  subst hEq
  have h1 : A.card = s := by simpa using hA.2
  have h2 : A.card = t := by simpa using hB.2
  omega

/-- `popOrderList k` has length `2 ^ k`. -/
theorem length_popOrderList (k : Nat) : (popOrderList k).length = 2 ^ k := by
  have hto : (popOrderList k).toFinset = Finset.univ := by
    ext S
    simp [mem_popOrderList S]
  have hcard := List.toFinset_card_of_nodup (nodup_popOrderList k)
  rw [hto] at hcard
  have huniv : (Finset.univ : Finset (Finset (Fin k))).card = 2 ^ k := by
    simp
  omega

/-- `popOrderList k` is pairwise sorted by non-decreasing cardinality. -/
theorem pairwise_card_popOrderList (k : Nat) :
    (popOrderList k).Pairwise (fun A B => A.card ≤ B.card) := by
  unfold popOrderList
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {A B} hA hB _ => ?_)
      ((nodup_allSubsetsList k).filter _)
    rw [List.mem_filter] at hA hB
    have h1 : A.card = s := by simpa using hA.2
    have h2 : B.card = s := by simpa using hB.2
    omega
  · refine List.Pairwise.imp (fun {s t} hst A hA B hB => ?_) List.pairwise_lt_range
    rw [List.mem_filter] at hA hB
    have h1 : A.card = s := by simpa using hA.2
    have h2 : B.card = t := by simpa using hB.2
    omega

/-- The `i`-th subset of `Fin k` in non-decreasing cardinality order. -/
def popOrder (k : Nat) (i : Fin (2 ^ k)) : Finset (Fin k) :=
  (popOrderList k).get ⟨i.val, by rw [length_popOrderList]; exact i.isLt⟩

/-- `popOrder k` is injective. -/
theorem popOrder_injective (k : Nat) : Function.Injective (popOrder k) := by
  intro i j hij
  have hnd := (List.nodup_iff_injective_get (l := popOrderList k)).mp (nodup_popOrderList k)
  have hEq := hnd hij
  exact Fin.ext (by simpa using congrArg Fin.val hEq)

/-- `popOrder k` is surjective. -/
theorem popOrder_surjective (k : Nat) : Function.Surjective (popOrder k) := by
  intro S
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp (mem_popOrderList S)
  refine ⟨⟨idx, by rw [length_popOrderList] at hlt; exact hlt⟩, ?_⟩
  simpa [popOrder] using hget

/-- Noncomputable equivalence `Fin (2 ^ k) ≃ Finset (Fin k)` ordered by cardinality. -/
noncomputable def popOrderEquiv (k : Nat) : Fin (2 ^ k) ≃ Finset (Fin k) :=
  Equiv.ofBijective (popOrder k) ⟨popOrder_injective k, popOrder_surjective k⟩

/-- Cardinality is monotonically non-decreasing along `popOrder k`. -/
theorem popOrder_card_mono {k : Nat} {i j : Fin (2 ^ k)} (hij : i ≤ j) :
    (popOrder k i).card ≤ (popOrder k j).card := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := (List.pairwise_iff_getElem.mp (pairwise_card_popOrderList k)) i.val j.val
      (by rw [length_popOrderList]; exact i.isLt)
      (by rw [length_popOrderList]; exact j.isLt) hlt
    simpa [popOrder] using h

/-- Index `0` in `popOrder k` is always the empty set `∅`. -/
theorem popOrder_zero (k : Nat) : popOrder k ⟨0, Nat.one_le_two_pow⟩ = ∅ := by
  obtain ⟨i, hi⟩ := popOrder_surjective k ∅
  have hle : (popOrder k ⟨0, Nat.one_le_two_pow⟩).card ≤ (popOrder k i).card :=
    popOrder_card_mono (Nat.zero_le i.val)
  rw [hi, Finset.card_empty] at hle
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)

/-- `popOrder k i = ∅` iff `i.val = 0`. -/
theorem popOrder_eq_empty_iff {k : Nat} (i : Fin (2 ^ k)) :
    popOrder k i = ∅ ↔ i.val = 0 := by
  constructor
  · intro h
    have hi : i = ⟨0, Nat.one_le_two_pow⟩ := popOrder_injective k (h.trans (popOrder_zero k).symm)
    exact congrArg Fin.val hi
  · intro h
    have hi : i = ⟨0, Nat.one_le_two_pow⟩ := Fin.ext h
    rw [hi]
    exact popOrder_zero k

/-- The last index `2^k - 1` in `popOrder k` is always `Finset.univ`. -/
theorem popOrder_last (k : Nat) :
    popOrder k ⟨2 ^ k - 1, Nat.sub_lt Nat.one_le_two_pow (by decide)⟩ = Finset.univ := by
  obtain ⟨i, hi⟩ := popOrder_surjective k Finset.univ
  have hle : (popOrder k i).card ≤
      (popOrder k ⟨2 ^ k - 1, Nat.sub_lt Nat.one_le_two_pow (by decide)⟩).card :=
    popOrder_card_mono (by show i.val ≤ 2 ^ k - 1; omega)
  rw [hi, Finset.card_univ] at hle
  exact Finset.eq_univ_of_card _
    (le_antisymm (popOrder k _).card_le_univ hle)

/-- For `k ≥ 1`, index `1` in `popOrder k` has cardinality `1`. -/
theorem popOrder_one_card {k : Nat} (hk : 1 ≤ k) :
    (popOrder k ⟨1, by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega⟩).card = 1 := by
  let i1 : Fin (2 ^ k) := ⟨1, by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega⟩
  have hne : popOrder k i1 ≠ ∅ := by
    intro h
    have := (popOrder_eq_empty_iff i1).mp h
    simp [i1] at this
  have hge1 : 1 ≤ (popOrder k i1).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨j, hj⟩ := popOrder_surjective k ({⟨0, hk⟩} : Finset (Fin k))
  have hjne : j.val ≠ 0 := by
    intro h0
    have h1 := (popOrder_eq_empty_iff j).mpr h0
    rw [hj] at h1
    exact Finset.singleton_ne_empty _ h1
  have hjge : i1 ≤ j := Fin.mk_le_mk.mpr (by omega)
  have hle1 : (popOrder k i1).card ≤ (popOrder k j).card := popOrder_card_mono hjge
  rw [hj, Finset.card_singleton] at hle1
  exact le_antisymm hle1 hge1

/-- Strict subset implies strictly smaller index in `popOrder k`. -/
theorem popOrder_lt_of_ssubset {k : Nat} {i j : Fin (2 ^ k)}
    (hsub : popOrder k i ⊂ popOrder k j) : i < j := by
  by_contra hge
  have hle : j ≤ i := le_of_not_gt hge
  have hcard : (popOrder k j).card ≤ (popOrder k i).card := popOrder_card_mono hle
  have hlt : (popOrder k i).card < (popOrder k j).card := Finset.card_lt_card hsub
  omega

/-- Subset implies `i ≤ j` in `popOrder k`. -/
theorem popOrder_le_of_subset {k : Nat} {i j : Fin (2 ^ k)}
    (hsub : popOrder k i ⊆ popOrder k j) : i ≤ j := by
  by_cases heq : popOrder k i = popOrder k j
  · rw [popOrder_injective k heq]
  · exact le_of_lt (popOrder_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩))

/-- Complement equivalence on `Finset (Fin k)`. -/
private def finsetComplEquiv (k : Nat) : Finset (Fin k) ≃ Finset (Fin k) where
  toFun S := Sᶜ
  invFun S := Sᶜ
  left_inv S := compl_compl S
  right_inv S := compl_compl S

/-- Sum of `|S|` over all `S : Finset (Fin k)` equals `k * 2 ^ (k - 1)` for `1 ≤ k`. -/
theorem sum_card_finset_fin {k : Nat} (hk : 1 ≤ k) :
    (∑ S : Finset (Fin k), S.card) = k * 2 ^ (k - 1) := by
  have h2 : 2 * ∑ S : Finset (Fin k), S.card = k * 2 ^ k := by
    have hcomp : ∑ S : Finset (Fin k), Sᶜ.card = ∑ S : Finset (Fin k), S.card :=
      Fintype.sum_equiv (finsetComplEquiv k) _ _ fun _ => rfl
    calc 2 * ∑ S : Finset (Fin k), S.card
        = (∑ S : Finset (Fin k), S.card) + ∑ S : Finset (Fin k), Sᶜ.card := by omega
      _ = ∑ S : Finset (Fin k), (S.card + Sᶜ.card) := (Finset.sum_add_distrib).symm
      _ = ∑ _S : Finset (Fin k), k := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp [Finset.card_add_card_compl S]
      _ = k * 2 ^ k := by simp [Nat.mul_comm]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', Nat.pow_succ, Nat.mul_comm]
  have hmul : k * 2 ^ k = 2 * (k * 2 ^ (k - 1)) := by rw [hpow]; ring
  omega

/-- Sum of `k - |S|` over all `S : Finset (Fin k)` equals `k * 2 ^ (k - 1)` for `1 ≤ k`. -/
theorem sum_compl_card_finset_fin {k : Nat} (hk : 1 ≤ k) :
    (∑ S : Finset (Fin k), (k - S.card)) = k * 2 ^ (k - 1) := by
  have h := sum_card_finset_fin hk
  have hcomp : ∑ S : Finset (Fin k), Sᶜ.card = ∑ S : Finset (Fin k), S.card :=
    Fintype.sum_equiv (finsetComplEquiv k) _ _ fun _ => rfl
  calc ∑ S : Finset (Fin k), (k - S.card)
      = ∑ S : Finset (Fin k), Sᶜ.card := by
          refine Finset.sum_congr rfl fun S _ => ?_
          have := Finset.card_compl S
          simpa using this.symm
    _ = ∑ S : Finset (Fin k), S.card := hcomp
    _ = k * 2 ^ (k - 1) := h

/-- Helper: toggling element `a` in `T` is an involution on `Finset (Fin k)`. -/
private def toggleElem {k : Nat} (a : Fin k) (T : Finset (Fin k)) : Finset (Fin k) :=
  if a ∈ T then T.erase a else insert a T

/-- `toggleElem a` is an involution. -/
private theorem toggleElem_involutive {k : Nat} (a : Fin k) :
    Function.Involutive (toggleElem a) := by
  intro T
  unfold toggleElem
  by_cases ha : a ∈ T
  · simp only [ha, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase]
  · simp only [ha, ↓reduceIte, Finset.mem_insert_self]
    exact Finset.erase_insert ha

/-- Toggling `a ∈ U` flips the sign `(-1) ^ (T ∩ U).card`. -/
private theorem neg_one_pow_inter_toggle {k : Nat} {a : Fin k} {T U : Finset (Fin k)}
    (haU : a ∈ U) :
    (-1 : ℤ) ^ (toggleElem a T ∩ U).card = - ((-1 : ℤ) ^ (T ∩ U).card) := by
  unfold toggleElem
  by_cases haT : a ∈ T
  · simp only [haT, ↓reduceIte]
    have hEq : T.erase a ∩ U = (T ∩ U).erase a := by
      ext x; simp
    rw [hEq]
    have hmem : a ∈ T ∩ U := Finset.mem_inter.mpr ⟨haT, haU⟩
    have hcard := Finset.card_erase_add_one hmem
    have hpow : (-1 : ℤ) ^ ((T ∩ U).erase a).card * (-1 : ℤ) = (-1 : ℤ) ^ (T ∩ U).card := by
      rw [← pow_succ, hcard]
    linarith
  · simp only [haT, ↓reduceIte]
    have hEq : insert a T ∩ U = insert a (T ∩ U) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxT, hxU⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxT, hxU⟩
      · rintro (rfl | ⟨hxT, hxU⟩)
        · exact ⟨Or.inl rfl, haU⟩
        · exact ⟨Or.inr hxT, hxU⟩
    rw [hEq]
    have hnot : a ∉ T ∩ U := fun h => haT (Finset.mem_inter.mp h).1
    rw [Finset.card_insert_of_notMem hnot, pow_succ]
    ring

/-- Toggling `a ∉ S` preserves the supersets of `S`. -/
private theorem subset_toggleElem_iff {k : Nat} {a : Fin k} {S T : Finset (Fin k)}
    (haS : a ∉ S) : S ⊆ toggleElem a T ↔ S ⊆ T := by
  unfold toggleElem
  by_cases haT : a ∈ T
  · simp only [haT, ↓reduceIte]
    constructor
    · intro h x hx; exact (Finset.mem_erase.mp (h hx)).2
    · intro h x hx
      refine Finset.mem_erase.mpr ⟨?_, h hx⟩
      rintro rfl
      exact haS hx
  · simp only [haT, ↓reduceIte]
    constructor
    · intro h x hx
      rcases Finset.mem_insert.mp (h hx) with rfl | hxT
      · exact absurd hx haS
      · exact hxT
    · intro h x hx; exact Finset.mem_insert_of_mem (h hx)

/-- **Subset Walsh-Sum Identity (`sum_neg_one_pow_inter_of_subset`):**
`∑_{T ⊇ S} (-1)^{|T ∩ U|} = (-1)^{|U|} 2^{k - |S|}` if `U ⊆ S`, and `0` otherwise. -/
theorem sum_neg_one_pow_inter_of_subset {k : Nat} (S U : Finset (Fin k)) :
    (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T),
        (-1 : ℤ) ^ (T ∩ U).card) =
      if U ⊆ S then (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (k - S.card) else 0 := by
  by_cases hUS : U ⊆ S
  · simp only [hUS, ↓reduceIte]
    have hconst : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T),
        (-1 : ℤ) ^ (T ∩ U).card = (-1 : ℤ) ^ U.card := by
      intro T hT
      have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
      rw [Finset.inter_eq_right.mpr (le_trans hUS hST)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : (Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T)).card =
        2 ^ (k - S.card) := by
      have hbij : (Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T)).card =
          (Sᶜ.powerset).card := by
        refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
        · intro T _
          rw [Finset.mem_powerset]
          intro x hx
          exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        · intro T₁ hT₁ T₂ hT₂ hEq
          have h1 : S ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
          have h2 : S ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
          have := congrArg (S ∪ ·) hEq
          simpa [Finset.union_sdiff_of_subset h1, Finset.union_sdiff_of_subset h2] using this
        · intro R hR
          refine ⟨S ∪ R, ?_, ?_⟩
          · simp [Finset.subset_union_left]
          · have hR' : R ⊆ Sᶜ := Finset.mem_powerset.mp hR
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxS | hxR, hnxS⟩
              · exact absurd hxS hnxS
              · exact hxR
            · intro hxR
              exact ⟨Or.inr hxR, Finset.mem_compl.mp (hR' hxR)⟩
      rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
    exact_mod_cast hcard
  · simp only [hUS, ↓reduceIte]
    have hex : ∃ a, a ∈ U ∧ a ∉ S := by
      by_contra h
      push Not at h
      exact hUS h
    obtain ⟨a, haU, haS⟩ := hex
    let F := Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T)
    have hsum : (∑ T ∈ F, (-1 : ℤ) ^ (T ∩ U).card) =
        ∑ T ∈ F, (-1 : ℤ) ^ (toggleElem a T ∩ U).card := by
      refine Finset.sum_bij (fun T _ => toggleElem a T) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact (subset_toggleElem_iff haS).mpr hT
      · intro T₁ _ T₂ _ hEq
        have := congrArg (toggleElem a) hEq
        simpa [toggleElem_involutive a _] using this
      · intro T hT
        refine ⟨toggleElem a T, ?_, toggleElem_involutive a T⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact (subset_toggleElem_iff haS).mpr hT
      · intro T _; rw [toggleElem_involutive a T]
    have hneg : (∑ T ∈ F, (-1 : ℤ) ^ (toggleElem a T ∩ U).card) =
        - ∑ T ∈ F, (-1 : ℤ) ^ (T ∩ U).card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => neg_one_pow_inter_toggle haU
    linarith

/-- Parity identity `(-1)^|A ∩ T| * (-1)^|B ∩ T| = (-1)^|(symmDiff A B) ∩ T|`. -/
theorem neg_one_pow_inter_mul {k : Nat} (A B T : Finset (Fin k)) :
    (-1 : ℤ) ^ (A ∩ T).card * (-1 : ℤ) ^ (B ∩ T).card =
      (-1 : ℤ) ^ (symmDiff A B ∩ T).card := by
  rw [← pow_add]
  have hcard : (A ∩ T).card + (B ∩ T).card =
      (symmDiff A B ∩ T).card + 2 * (A ∩ B ∩ T).card := by
    have h1 : (A ∩ T).card = ((A \ B) ∩ T).card + (A ∩ B ∩ T).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.2
    have h2 : (B ∩ T).card = ((B \ A) ∩ T).card + (A ∩ B ∩ T).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
    have h3 : (symmDiff A B ∩ T).card = ((A \ B) ∩ T).card + ((B \ A) ∩ T).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_sdiff]
        tauto
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
    omega
  rw [hcard, pow_add, pow_mul]
  norm_num

/-- Symmetric `2^k × 2^k` Walsh–Hadamard matrix indexed by `popOrder k`. -/
def walshH (k : Nat) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
  fun i j => (-1 : ℤ) ^ (popOrder k i ∩ popOrder k j).card

/-- `walshH k` is symmetric. -/
theorem walshH_transpose (k : Nat) : (walshH k)ᵀ = walshH k := by
  ext i j
  simp [walshH, Finset.inter_comm]

/-- **Walsh–Hadamard Orthogonality (`walshH_mul_self`):**
`walshH k * walshH k = (2 ^ k : ℤ) • 1`. -/
theorem walshH_mul_self (k : Nat) : walshH k * walshH k = ((2 ^ k : ℤ)) • (1 : Matrix _ _ ℤ) := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ x : Fin (2 ^ k), walshH k i x * walshH k x j) =
      ∑ T : Finset (Fin k), (-1 : ℤ) ^ (symmDiff (popOrder k i) (popOrder k j) ∩ T).card := by
    calc ∑ x : Fin (2 ^ k), walshH k i x * walshH k x j
        = ∑ x : Fin (2 ^ k),
            (-1 : ℤ) ^ (symmDiff (popOrder k i) (popOrder k j) ∩ popOrder k x).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold walshH
          rw [Finset.inter_comm (popOrder k x) (popOrder k j)]
          exact neg_one_pow_inter_mul (popOrder k i) (popOrder k j) (popOrder k x)
      _ = ∑ T : Finset (Fin k),
            (-1 : ℤ) ^ (symmDiff (popOrder k i) (popOrder k j) ∩ T).card :=
          Fintype.sum_equiv (popOrderEquiv k) _ _ fun _ => rfl
  rw [hsum]
  have h0 := sum_neg_one_pow_inter_of_subset (∅ : Finset (Fin k))
    (symmDiff (popOrder k i) (popOrder k j))
  simp only [Finset.empty_subset, Finset.filter_true, Finset.card_empty, Nat.sub_zero,
    Finset.subset_empty] at h0
  have hcomm : (∑ T : Finset (Fin k),
      (-1 : ℤ) ^ (symmDiff (popOrder k i) (popOrder k j) ∩ T).card) =
      ∑ T : Finset (Fin k),
        (-1 : ℤ) ^ (T ∩ symmDiff (popOrder k i) (popOrder k j)).card :=
    Finset.sum_congr rfl fun T _ => by rw [Finset.inter_comm]
  rw [hcomm, h0]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : symmDiff (popOrder k i) (popOrder k j) ≠ ∅ := by
      intro h
      have heq : popOrder k i = popOrder k j := symmDiff_eq_bot.mp h
      exact hij (popOrder_injective k heq)
    simp [hij, hne]

/-- Exact determinant magnitude of `walshH k`: `|(walshH k).det| = 2 ^ (k * 2 ^ (k - 1))`. -/
theorem walshH_det_natAbs {k : Nat} (hk : 1 ≤ k) :
    (walshH k).det.natAbs = 2 ^ (k * 2 ^ (k - 1)) := by
  have hsq : ((walshH k).det) ^ 2 = ((2 ^ k : ℤ)) ^ (2 ^ k) := by
    calc ((walshH k).det) ^ 2 = (walshH k).det * (walshH k).det := sq _
      _ = (walshH k * walshH k).det := (Matrix.det_mul _ _).symm
      _ = (((2 ^ k : ℤ)) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ)).det := by
            rw [walshH_mul_self]
      _ = ((2 ^ k : ℤ)) ^ (2 ^ k) := by
            rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hnat : ((walshH k).det.natAbs) ^ 2 = (2 ^ (k * 2 ^ (k - 1))) ^ 2 := by
    have h1 : (((walshH k).det.natAbs : ℤ)) ^ 2 = ((walshH k).det) ^ 2 := Int.natAbs_sq _
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk', Nat.pow_succ, Nat.mul_comm]
    have h2 : ((2 ^ k : ℤ)) ^ (2 ^ k) = (((2 ^ (k * 2 ^ (k - 1)) : Nat) : ℤ)) ^ 2 := by
      push_cast
      rw [← pow_mul, ← pow_mul, hpow]
      ring
    have h3 : (((walshH k).det.natAbs : ℤ)) ^ 2 = (((2 ^ (k * 2 ^ (k - 1)) : Nat) : ℤ)) ^ 2 := by
      rw [h1, hsq, h2]
    exact_mod_cast h3
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hnat

/-! ## Section 3: Unimodular `{-1, 0, 1}` Anti-Hadamard Family `hastadMat k` -/

/-- Positive Boolean indicator vector `p_i(x) = [S_i ⊆ S_x]` for row `i` of `hastadMat k`. -/
def hastadP (k : Nat) (i : Fin (2 ^ k)) : BoolVec (2 ^ k) :=
  fun x => decide (popOrder k i ⊆ popOrder k x)

/-- Negative Boolean indicator vector `q_i(x)` for row `i` of `hastadMat k`:
all `false` at `i = 0`, and parity of `|S_{i - 1} ∩ S_x|` matching `|S_i| mod 2` for `i ≥ 1`. -/
def hastadQ (k : Nat) (i : Fin (2 ^ k)) : BoolVec (2 ^ k) :=
  fun x =>
    if 1 ≤ i.val then
      let prev : Fin (2 ^ k) := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      decide ((popOrder k prev ∩ popOrder k x).card % 2 = 0) ==
        decide ((popOrder k i).card % 2 = 0)
    else false

/-- Explicit `2^k × 2^k` `{-1, 0, 1}` anti-Hadamard matrix `hastadMat k`: row `i` is
`bitInt (hastadP k i) - bitInt (hastadQ k i)`. -/
def hastadMat (k : Nat) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
  fun i x => bitInt (hastadP k i x) - bitInt (hastadQ k i x)

/-- Every entry of `hastadMat k` lies in `{-1, 0, 1}`. -/
theorem hastadMat_entry_abs_le_one (k : Nat) (i x : Fin (2 ^ k)) :
    |hastadMat k i x| ≤ 1 := by
  unfold hastadMat
  cases hastadP k i x <;> cases hastadQ k i x <;> norm_num [bitInt]

/-- Walsh transform of `hastadP k`: `(∑_x bitInt (hastadP k i x) * walshH k x j)`. -/
theorem sum_hastadP_mul_walshH (k : Nat) (i j : Fin (2 ^ k)) :
    (∑ x : Fin (2 ^ k), bitInt (hastadP k i x) * walshH k x j) =
      if popOrder k j ⊆ popOrder k i then
        (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - (popOrder k i).card)
      else 0 := by
  have h1 : (∑ x : Fin (2 ^ k), bitInt (hastadP k i x) * walshH k x j) =
      ∑ T : Finset (Fin k),
        if popOrder k i ⊆ T then (-1 : ℤ) ^ (T ∩ popOrder k j).card else 0 := by
    calc ∑ x : Fin (2 ^ k), bitInt (hastadP k i x) * walshH k x j
        = ∑ x : Fin (2 ^ k),
            if popOrder k i ⊆ popOrder k x then
              (-1 : ℤ) ^ (popOrder k x ∩ popOrder k j).card
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold hastadP bitInt walshH
          by_cases h : popOrder k i ⊆ popOrder k x <;> simp [h]
      _ = ∑ T : Finset (Fin k),
            if popOrder k i ⊆ T then (-1 : ℤ) ^ (T ∩ popOrder k j).card else 0 :=
          Fintype.sum_equiv (popOrderEquiv k) _ _ fun _ => rfl
  rw [h1, ← Finset.sum_filter]
  exact sum_neg_one_pow_inter_of_subset (popOrder k i) (popOrder k j)

/-- Exact identity `2 * bitInt (decide (m % 2 = 0) == decide (s % 2 = 0)) = 1 + (-1)^s * (-1)^m`. -/
private theorem two_mul_parity_indicator (m s : Nat) :
    2 * bitInt (decide (m % 2 = 0) == decide (s % 2 = 0)) =
      1 + (-1 : ℤ) ^ s * (-1 : ℤ) ^ m := by
  have hm : (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h2 : (-1 : ℤ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
      have h1 : (r + r) % 2 = 0 := by omega
      simp [h1, h2]
    · have h2 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [h2]
  have hs : (-1 : ℤ) ^ s = if s % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h2 : (-1 : ℤ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
      have h1 : (r + r) % 2 = 0 := by omega
      simp [h1, h2]
    · have h2 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [h2]
  rw [hm, hs]
  by_cases hme : m % 2 = 0 <;> by_cases hse : s % 2 = 0 <;> simp [bitInt, hme, hse]

/-- Walsh transform of `hastadQ k` for `i ≥ 1` and `k ≥ 1`. -/
theorem sum_hastadQ_mul_walshH {k : Nat} (hk : 1 ≤ k) (i j : Fin (2 ^ k)) (hi : 1 ≤ i.val) :
    (∑ x : Fin (2 ^ k), bitInt (hastadQ k i x) * walshH k x j) =
      (2 : ℤ) ^ (k - 1) *
        ((if j.val = 0 then (1 : ℤ) else 0) +
          (-1 : ℤ) ^ (popOrder k i).card * (if j.val = i.val - 1 then (1 : ℤ) else 0)) := by
  let prev : Fin (2 ^ k) := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let z0 : Fin (2 ^ k) := ⟨0, Nat.one_le_two_pow⟩
  have h2 : 2 * (∑ x : Fin (2 ^ k), bitInt (hastadQ k i x) * walshH k x j) =
      (2 : ℤ) ^ k *
        ((if j.val = 0 then (1 : ℤ) else 0) +
          (-1 : ℤ) ^ (popOrder k i).card * (if j.val = i.val - 1 then (1 : ℤ) else 0)) := by
    rw [Finset.mul_sum]
    have hstep : (∑ x : Fin (2 ^ k), 2 * (bitInt (hastadQ k i x) * walshH k x j)) =
        (∑ x : Fin (2 ^ k), walshH k z0 x * walshH k x j) +
        (-1 : ℤ) ^ (popOrder k i).card * (∑ x : Fin (2 ^ k), walshH k prev x * walshH k x j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hq : 2 * bitInt (hastadQ k i x) =
          walshH k z0 x + (-1 : ℤ) ^ (popOrder k i).card * walshH k prev x := by
        unfold hastadQ
        simp only [hi, ↓reduceIte]
        have hz : walshH k z0 x = 1 := by
          unfold walshH
          rw [popOrder_zero k]
          simp
        rw [hz]
        exact two_mul_parity_indicator (popOrder k prev ∩ popOrder k x).card (popOrder k i).card
      calc 2 * (bitInt (hastadQ k i x) * walshH k x j)
          = (2 * bitInt (hastadQ k i x)) * walshH k x j := by ring
        _ = (walshH k z0 x + (-1 : ℤ) ^ (popOrder k i).card * walshH k prev x) * walshH k x j := by
              rw [hq]
        _ = walshH k z0 x * walshH k x j +
              (-1 : ℤ) ^ (popOrder k i).card * (walshH k prev x * walshH k x j) := by ring
    rw [hstep]
    have hmul0 : (∑ x : Fin (2 ^ k), walshH k z0 x * walshH k x j) =
        (walshH k * walshH k) z0 j := rfl
    have hmulP : (∑ x : Fin (2 ^ k), walshH k prev x * walshH k x j) =
        (walshH k * walshH k) prev j := rfl
    rw [hmul0, hmulP, walshH_mul_self k]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hz_eq : (z0 = j) ↔ (j.val = 0) := by
      constructor
      · intro h; rw [← h]
      · intro h; ext; exact h.symm
    have hp_eq : (prev = j) ↔ (j.val = i.val - 1) := by
      constructor
      · intro h; rw [← h]
      · intro h; ext; exact h.symm
    simp only [hz_eq, hp_eq]
    split_ifs <;> ring
  have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', pow_succ, mul_comm]
  rw [hpow] at h2
  linarith

/-- Lower-triangular transformed matrix `hastadProd k := hastadMat k * walshH k`. -/
def hastadProd (k : Nat) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
  hastadMat k * walshH k

/-- Closed-form entry formula for `hastadProd k = hastadMat k * walshH k`. -/
theorem hastadProd_apply {k : Nat} (hk : 1 ≤ k) (i j : Fin (2 ^ k)) :
    hastadProd k i j =
      (if popOrder k j ⊆ popOrder k i then
          (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - (popOrder k i).card)
        else 0) -
      (if 1 ≤ i.val then
          (2 : ℤ) ^ (k - 1) *
            ((if j.val = 0 then (1 : ℤ) else 0) +
              (-1 : ℤ) ^ (popOrder k i).card * (if j.val = i.val - 1 then (1 : ℤ) else 0))
        else 0) := by
  unfold hastadProd
  rw [Matrix.mul_apply]
  have hsplit : (∑ x : Fin (2 ^ k), hastadMat k i x * walshH k x j) =
      (∑ x : Fin (2 ^ k), bitInt (hastadP k i x) * walshH k x j) -
      (∑ x : Fin (2 ^ k), bitInt (hastadQ k i x) * walshH k x j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold hastadMat
    ring
  rw [hsplit, sum_hastadP_mul_walshH]
  congr 1
  by_cases hi : 1 ≤ i.val
  · simp only [hi, ↓reduceIte]
    exact sum_hastadQ_mul_walshH hk i j hi
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    unfold hastadQ
    simp [hi, bitInt]

/-- `hastadProd k` is strictly lower-triangular: `hastadProd k i j = 0` whenever `i < j`. -/
theorem hastadProd_lowerTriangular {k : Nat} (hk : 1 ≤ k) {i j : Fin (2 ^ k)} (hij : i < j) :
    hastadProd k i j = 0 := by
  rw [hastadProd_apply hk i j]
  have hnsub : ¬ (popOrder k j ⊆ popOrder k i) := by
    intro hsub
    have hle := popOrder_le_of_subset hsub
    exact not_le_of_gt hij hle
  have hj0 : j.val ≠ 0 := by omega
  have hjprev : j.val ≠ i.val - 1 := by omega
  simp [hnsub, hj0, hjprev]

/-- Determinant of any lower-triangular integer matrix (`A i j = 0` for `i < j`) equals the
product of its diagonal entries. -/
theorem det_of_lower_triangular {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ)
    (hL : ∀ i j : Fin n, i < j → A i j = 0) :
    A.det = ∏ i : Fin n, A i i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    have hmoved : (Finset.univ.filter fun j : Fin n => σ j ≠ j).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hσ
      ext j
      by_contra hne
      have hne' : σ j ≠ j := fun heq => hne (by simpa using congrArg Fin.val heq)
      have hmem : j ∈ Finset.univ.filter (fun j : Fin n => σ j ≠ j) := by simp [hne']
      rw [h] at hmem
      exact Finset.notMem_empty j hmem
    let jMax := (Finset.univ.filter fun j : Fin n => σ j ≠ j).max' hmoved
    have hjMem : jMax ∈ Finset.univ.filter (fun j : Fin n => σ j ≠ j) := Finset.max'_mem _ hmoved
    have hjNe : σ jMax ≠ jMax := (Finset.mem_filter.mp hjMem).2
    have hjLt : σ jMax < jMax := by
      rcases lt_trichotomy (σ jMax) jMax with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hjNe
      · exfalso
        have hfix : σ (σ jMax) = σ jMax := by
          by_contra hne
          have hmem : σ jMax ∈ Finset.univ.filter (fun j : Fin n => σ j ≠ j) := by simp [hne]
          exact not_lt_of_ge (Finset.le_max' _ _ hmem) hgt
        exact hjNe (σ.injective hfix)
    have hprod0 : (∏ i : Fin n, A (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ jMax) (hL (σ jMax) jMax hjLt)
    simp [hprod0]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Exact diagonal entries of `hastadProd k`: `(-1)^{|S_i|} 2^{k - |S_i|}`. -/
theorem hastadProd_diag {k : Nat} (hk : 1 ≤ k) (i : Fin (2 ^ k)) :
    hastadProd k i i = (-1 : ℤ) ^ (popOrder k i).card * (2 : ℤ) ^ (k - (popOrder k i).card) := by
  rw [hastadProd_apply hk i i]
  by_cases hi : 1 ≤ i.val
  · have hi0 : i.val ≠ 0 := by omega
    have hiprev : i.val ≠ i.val - 1 := by omega
    simp [hi, hi0, hiprev]
  · simp [hi]

/-- Determinant magnitude of `hastadProd k`: `|(hastadProd k).det| = 2 ^ (k * 2 ^ (k - 1))`. -/
theorem hastadProd_det_natAbs {k : Nat} (hk : 1 ≤ k) :
    (hastadProd k).det.natAbs = 2 ^ (k * 2 ^ (k - 1)) := by
  have hdet : (hastadProd k).det = ∏ i : Fin (2 ^ k), hastadProd k i i :=
    det_of_lower_triangular (hastadProd k) (fun _ _ h => hastadProd_lowerTriangular hk h)
  rw [hdet]
  have habs : (∏ i : Fin (2 ^ k), hastadProd k i i).natAbs =
      ∏ i : Fin (2 ^ k), (hastadProd k i i).natAbs := by
    have hhom : ∀ s : Finset (Fin (2 ^ k)),
        (∏ i ∈ s, hastadProd k i i).natAbs = ∏ i ∈ s, (hastadProd k i i).natAbs := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]
    exact hhom Finset.univ
  rw [habs]
  have hterm : (∏ i : Fin (2 ^ k), (hastadProd k i i).natAbs) =
      ∏ i : Fin (2 ^ k), 2 ^ (k - (popOrder k i).card) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hastadProd_diag hk i, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_pow]
    rfl
  rw [hterm, Finset.prod_pow_eq_pow_sum]
  congr 1
  calc ∑ i : Fin (2 ^ k), (k - (popOrder k i).card)
      = ∑ S : Finset (Fin k), (k - S.card) :=
          Fintype.sum_equiv (popOrderEquiv k) _ _ fun _ => rfl
    _ = k * 2 ^ (k - 1) := sum_compl_card_finset_fin hk

/-- **Unimodularity (`hastadMat_det_natAbs`):** `hastadMat k` is unimodular (`|det| = 1`) for
every `k ≥ 1`. -/
theorem hastadMat_det_natAbs {k : Nat} (hk : 1 ≤ k) : (hastadMat k).det.natAbs = 1 := by
  have hmul : (hastadMat k).det.natAbs * (walshH k).det.natAbs = (hastadProd k).det.natAbs := by
    rw [← Int.natAbs_mul, ← Matrix.det_mul]
    rfl
  rw [walshH_det_natAbs hk, hastadProd_det_natAbs hk] at hmul
  have hpos : 0 < 2 ^ (k * 2 ^ (k - 1)) := Nat.pow_pos (by decide)
  exact Nat.eq_of_mul_eq_mul_right hpos (by simpa using hmul)

/-- Explicit integer inverse of `hastadMat k` via `det • adjugate`. -/
def hastadMatInv (k : Nat) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
  (hastadMat k).det • (hastadMat k).adjugate

/-- `hastadMat k * hastadMatInv k = 1` for every `k ≥ 1`. -/
theorem hastadMat_mul_inv {k : Nat} (hk : 1 ≤ k) : hastadMat k * hastadMatInv k = 1 := by
  unfold hastadMatInv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  have hsq : (hastadMat k).det * (hastadMat k).det = 1 := by
    have h1 := Int.natAbs_sq (hastadMat k).det
    rw [hastadMat_det_natAbs hk] at h1
    norm_num at h1
    rw [← sq]
    exact h1.symm
  rw [hsq, one_smul]

/-- `hastadMatInv k * hastadMat k = 1` for every `k ≥ 1`. -/
theorem hastadMatInv_mul {k : Nat} (hk : 1 ≤ k) : hastadMatInv k * hastadMat k = 1 := by
  unfold hastadMatInv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
  have hsq : (hastadMat k).det * (hastadMat k).det = 1 := by
    have h1 := Int.natAbs_sq (hastadMat k).det
    rw [hastadMat_det_natAbs hk] at h1
    norm_num at h1
    rw [← sq]
    exact h1.symm
  rw [hsq, one_smul]

/-- Structurally recursive fuel-bounded evaluator for the forward-substitution vector `hastadY`. -/
def hastadYFuel (k : Nat) : Nat → Nat → ℤ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 =>
    if hlt : n + 2 < 2 ^ k then
      let i : Fin (2 ^ k) := ⟨n + 2, hlt⟩
      let s := (popOrder k i).card
      (2 : ℤ) ^ (s - 1) * hastadYFuel k fuel (n + 1) -
        ∑ j : Fin (n + 2),
          let jFin : Fin (2 ^ k) := ⟨j.val, Nat.lt_trans j.isLt hlt⟩
          if 1 ≤ j.val ∧ popOrder k jFin ⊆ popOrder k i then
            (-1 : ℤ) ^ (s - (popOrder k jFin).card) * hastadYFuel k fuel j.val
          else 0
    else 0

/-- Fuel independence: `hastadYFuel k fuel n` is independent of `fuel` whenever `n < fuel`. -/
private theorem hastadYFuel_eq {k : Nat} :
    ∀ fuel₁ fuel₂ n, n < fuel₁ → n < fuel₂ → hastadYFuel k fuel₁ n = hastadYFuel k fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ n h1 _; omega
  | succ f₁ ih =>
    intro fuel₂ n h1 h2
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
        simp only [hastadYFuel]
        split_ifs with hlt
        · congr 1
          · congr 1
            exact ih f₂ (m + 1) (by omega) (by omega)
          · refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · congr 1
              exact ih f₂ j.val (by omega) (by omega)
            · rfl
        · rfl

/-- Forward-substitution vector `hastadYRaw k n` solving `hastadProd k *ᵥ y = -2^{k-1} • e_1`. -/
def hastadYRaw (k : Nat) (n : Nat) : ℤ :=
  hastadYFuel k (n + 1) n

/-- The forward-substitution vector indexed by `Fin (2 ^ k)`. -/
def hastadY (k : Nat) (i : Fin (2 ^ k)) : ℤ :=
  hastadYRaw k i.val

/-- Unfolding equation for `hastadY k i` at `2 ≤ i.val`. -/
theorem hastadY_rec {k : Nat} (i : Fin (2 ^ k)) (hi : 2 ≤ i.val) :
    hastadY k i =
      (2 : ℤ) ^ ((popOrder k i).card - 1) * hastadY k ⟨i.val - 1, by omega⟩ -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
            1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
          (-1 : ℤ) ^ ((popOrder k i).card - (popOrder k j).card) * hastadY k j := by
  rcases i with ⟨iv, ilt⟩
  dsimp only at hi
  obtain ⟨m, rfl⟩ : ∃ m, iv = m + 2 := ⟨iv - 2, by omega⟩
  unfold hastadY hastadYRaw
  dsimp only
  rw [hastadYFuel]
  simp only [ilt, ↓reduceDIte]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, Nat.lt_trans j.isLt ilt⟩) ?_ ?_ ?_ ?_
  · intro j _ _; exact Finset.mem_univ _
  · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _ hb
    by_cases hltb : b.val < m + 2
    · refine ⟨⟨b.val, hltb⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
      intro hz
      apply hb
      simp only [hltb, true_and]
      rw [← hastadYFuel_eq (m + 2) (b.val + 1) b.val hltb (by omega)]
      exact hz
    · exfalso
      apply hb
      simp [hltb]
  · intro j _ _
    simp only [j.isLt, true_and]
    split_ifs
    · congr 1
      exact hastadYFuel_eq (m + 2) (j.val + 1) j.val j.isLt (by omega)
    · rfl

/-- **Exact Forward-Substitution Identity (`hastadProd_mulVec_hastadY`):**
`(hastadProd k *ᵥ hastadY k) i = - 2^{k - 1}` at `i = 1`, and `0` everywhere else. -/
theorem hastadProd_mulVec_hastadY {k : Nat} (hk : 1 ≤ k) (i : Fin (2 ^ k)) :
    ((hastadProd k).mulVec (hastadY k)) i = if i.val = 1 then - (2 : ℤ) ^ (k - 1) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, Nat.one_le_two_pow⟩ := Fin.ext hi0
    rw [hi]
    simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj0 : j.val = 0
    · simp [hastadY, hastadYRaw, hastadYFuel, hj0]
    · have hlt : (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ k)) < j := by
        show 0 < j.val; omega
      have hzero := hastadProd_lowerTriangular hk hlt
      rw [hzero, zero_mul]
  · by_cases hi1 : i.val = 1
    · simp only [hi1, ↓reduceIte]
      have hsum : (∑ j : Fin (2 ^ k), hastadProd k i j * hastadY k j) =
          hastadProd k i i * hastadY k i := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          by_cases hj0 : j.val = 0
          · simp [hastadY, hastadYRaw, hastadYFuel, hj0]
          · have hlt : i < j := by
              show i.val < j.val
              have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            have hzero := hastadProd_lowerTriangular hk hlt
            rw [hzero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, hastadProd_diag hk i]
      have hcard : (popOrder k i).card = 1 := by
        have hEq : i = ⟨1, by have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega⟩ :=
          Fin.ext hi1
        rw [hEq]
        exact popOrder_one_card hk
      have hy1 : hastadY k i = 1 := by simp [hastadY, hastadYRaw, hastadYFuel, hi1]
      rw [hcard, hy1]
      ring
    · simp only [hi1, ↓reduceIte]
      have hi2 : 2 ≤ i.val := by omega
      have hi1' : 1 ≤ i.val := by omega
      let s := (popOrder k i).card
      have hs1 : 1 ≤ s := by
        have hne : popOrder k i ≠ ∅ := fun h => hi0 ((popOrder_eq_empty_iff i).mp h)
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hsk : s ≤ k := by simpa [s] using (popOrder k i).card_le_univ
      let prev : Fin (2 ^ k) := ⟨i.val - 1, by omega⟩
      have hsplit : (∑ j : Fin (2 ^ k), hastadProd k i j * hastadY k j) =
          hastadProd k i i * hastadY k i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) => 1 ≤ j.val ∧ j.val < i.val),
            hastadProd k i j * hastadY k j := by
        have hsub :
            (Finset.univ.filter (fun j : Fin (2 ^ k) => 1 ≤ j.val ∧ j.val < i.val)) ⊆
              Finset.univ.erase i := by
          intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hj.2.2, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        symm
        refine Finset.sum_subset hsub fun j hj hnot => ?_
        rw [Finset.mem_erase] at hj
        rw [Finset.mem_filter] at hnot
        by_cases hj0 : j.val = 0
        · simp [hastadY, hastadYRaw, hastadYFuel, hj0]
        · have hlt : i < j := by
            show i.val < j.val
            have hne : j.val ≠ i.val := fun h => hj.1 (Fin.ext h)
            have : ¬ (1 ≤ j.val ∧ j.val < i.val) := fun h => hnot ⟨Finset.mem_univ j, h⟩
            omega
          have hzero := hastadProd_lowerTriangular hk hlt
          rw [hzero, zero_mul]
      rw [hsplit]
      let F := Finset.univ.filter (fun j : Fin (2 ^ k) => 1 ≤ j.val ∧ j.val < i.val)
      have hF : (∑ j ∈ F, hastadProd k i j * hastadY k j) =
          (∑ j ∈ F.filter (fun j => popOrder k j ⊆ popOrder k i),
              (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - s) * hastadY k j) -
          (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - 1) * hastadY k prev := by
        have hexpand : ∀ j ∈ F, hastadProd k i j * hastadY k j =
            (if popOrder k j ⊆ popOrder k i then
                (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - s) * hastadY k j
              else 0) -
            (if j = prev then (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - 1) * hastadY k j else 0) := by
          intro j hj
          have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2.1
          have hj0 : j.val ≠ 0 := by omega
          rw [hastadProd_apply hk i j]
          simp only [hi1', hj0, ↓reduceIte]
          have hjp : (j.val = i.val - 1) ↔ (j = prev) := by
            constructor
            · intro h; exact Fin.ext h
            · intro h; rw [h]
          simp only [hjp, s]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hexpand, Finset.sum_sub_distrib, ← Finset.sum_filter]
        congr 1
        rw [Finset.sum_ite_eq' F prev]
        have hpmem : prev ∈ F := by
          simp only [F, prev, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        simp only [hpmem, ↓reduceIte]
      rw [hF, hastadProd_diag hk i, hastadY_rec i hi2]
      have hFfilt : F.filter (fun j => popOrder k j ⊆ popOrder k i) =
          Finset.univ.filter (fun j : Fin (2 ^ k) =>
            1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i) := by
        ext j; simp [F, and_assoc]
      rw [hFfilt]
      have hpow1 : (2 : ℤ) ^ (k - s) * (2 : ℤ) ^ (s - 1) = (2 : ℤ) ^ (k - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hsum_eq :
          (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - s) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
                1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
              (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
              1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
            (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - s) * hastadY k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsub : popOrder k j ⊆ popOrder k i := (Finset.mem_filter.mp hj).2.2.2
        have hcard : (popOrder k j).card ≤ s := Finset.card_le_card hsub
        have hsign : (-1 : ℤ) ^ s * (-1 : ℤ) ^ (s - (popOrder k j).card) =
            (-1 : ℤ) ^ (popOrder k j).card := by
          rw [← pow_add]
          have hadd : s + (s - (popOrder k j).card) =
              (popOrder k j).card + 2 * (s - (popOrder k j).card) := by omega
          rw [hadd, pow_add, pow_mul]
          norm_num
        calc (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - s) *
              ((-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j)
            = ((-1 : ℤ) ^ s * (-1 : ℤ) ^ (s - (popOrder k j).card)) *
                (2 : ℤ) ^ (k - s) * hastadY k j := by ring
          _ = (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - s) * hastadY k j := by rw [hsign]
      calc (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - s) *
            ((2 : ℤ) ^ (s - 1) * hastadY k prev -
              ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
                1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
                (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) +
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
                1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
                (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - s) * hastadY k j) -
              (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - 1) * hastadY k prev)
          = (-1 : ℤ) ^ s * ((2 : ℤ) ^ (k - s) * (2 : ℤ) ^ (s - 1)) * hastadY k prev -
            (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - s) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
                1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
                (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
                1 ≤ j.val ∧ j.val < i.val ∧ popOrder k j ⊆ popOrder k i),
                (-1 : ℤ) ^ (popOrder k j).card * (2 : ℤ) ^ (k - s) * hastadY k j) -
            (-1 : ℤ) ^ s * (2 : ℤ) ^ (k - 1) * hastadY k prev := by ring
        _ = 0 := by rw [hpow1, hsum_eq]; ring

/-- Helper: if `f` grows by at least `c ≥ 1` on every step `a < t ≤ b`, then
`c ^ (b - a) * f a ≤ f b`. -/
private theorem int_step_growth {N : Nat} (f : Fin N → ℤ) (a b : Nat) (hab : a ≤ b) (hb : b < N)
    (c : ℤ) (hc : 1 ≤ c) (hfa : 0 ≤ f ⟨a, Nat.lt_of_le_of_lt hab hb⟩)
    (hstep : ∀ t (ht1 : a < t) (ht2 : t ≤ b),
      c * f ⟨t - 1, by omega⟩ ≤ f ⟨t, by omega⟩) :
    c ^ (b - a) * f ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ≤ f ⟨b, hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmN : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_of_lt hb)
    have hprev := ih hmN hfa fun t ht1 ht2 => hstep t ht1 (Nat.le_succ_of_le ht2)
    have hcur := hstep (m + 1) (by omega) le_rfl
    have hsub : m + 1 - a = (m - a) + 1 := by omega
    rw [hsub, pow_succ']
    calc c * c ^ (m - a) * f ⟨a, Nat.lt_of_le_of_lt hm hmN⟩
        = c * (c ^ (m - a) * f ⟨a, Nat.lt_of_le_of_lt hm hmN⟩) := by ring
      _ ≤ c * f ⟨m, hmN⟩ := mul_le_mul_of_nonneg_left hprev (by omega)
      _ ≤ f ⟨m + 1, hb⟩ := by simpa using hcur

/-- **Positive Dominance Recurrence (`hastadY_growth`):** for all `k ≥ 1` and all `i : Fin (2^k)`,
(1) `1 ≤ i.val → 1 ≤ hastadY k i`, and
(2) `2 ≤ i.val → 2 ^ ((popOrder k i).card - 1) * hastadY k (i - 1) ≤ hastadY k i`. -/
theorem hastadY_growth {k : Nat} (_hk : 1 ≤ k) :
    ∀ n (hn : n < 2 ^ k),
      (1 ≤ n → 1 ≤ hastadY k ⟨n, hn⟩) ∧
      (∀ (hn2 : 2 ≤ n),
        (2 : ℤ) ^ ((popOrder k ⟨n, hn⟩).card - 1) * hastadY k ⟨n - 1, by omega⟩ ≤
          hastadY k ⟨n, hn⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hmono : ∀ a b (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < n),
        hastadY k ⟨a, Nat.lt_trans (Nat.lt_of_le_of_lt hab hb) hn⟩ ≤
          hastadY k ⟨b, Nat.lt_trans hb hn⟩ := by
      intro a b ha hab hb
      have h1 := int_step_growth (hastadY k) a b hab (Nat.lt_trans hb hn) 1 le_rfl
        (by
          have := (ih a (Nat.lt_of_le_of_lt hab hb) (Nat.lt_trans (Nat.lt_of_le_of_lt hab hb) hn)).1 ha
          omega)
        (fun t ht1 ht2 => by
          have htlt : t < n := Nat.lt_of_le_of_lt ht2 hb
          have hst := (ih t htlt (Nat.lt_trans htlt hn)).2 (by omega)
          have hpos : 0 ≤ hastadY k ⟨t - 1, by omega⟩ := by
            have := (ih (t - 1) (by omega) (by omega)).1 (by omega)
            omega
          have h2ge : (1 : ℤ) ≤ (2 : ℤ) ^ ((popOrder k ⟨t, Nat.lt_trans htlt hn⟩).card - 1) :=
            one_le_pow₀ (by norm_num)
          have hmul : 1 * hastadY k ⟨t - 1, by omega⟩ ≤
              (2 : ℤ) ^ ((popOrder k ⟨t, Nat.lt_trans htlt hn⟩).card - 1) *
                hastadY k ⟨t - 1, by omega⟩ :=
            mul_le_mul_of_nonneg_right h2ge hpos
          exact le_trans hmul hst)
      simpa using h1
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨fun h => by omega, fun h => by omega⟩
    · by_cases hn1 : n = 1
      · subst hn1
        refine ⟨fun _ => by simp [hastadY, hastadYRaw, hastadYFuel], fun h => by omega⟩
      · have hn2 : 2 ≤ n := by omega
        let i : Fin (2 ^ k) := ⟨n, hn⟩
        let S := popOrder k i
        let s := S.card
        have hstep_main :
            (2 : ℤ) ^ (s - 1) * hastadY k ⟨n - 1, by omega⟩ ≤ hastadY k i := by
          rw [hastadY_rec i hn2]
          suffices hsum_le :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) =>
                  1 ≤ j.val ∧ j.val < n ∧ popOrder k j ⊆ S),
                (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) ≤ 0 by
            linarith
          let Sub := Finset.univ.filter (fun j : Fin (2 ^ k) =>
            1 ≤ j.val ∧ j.val < n ∧ popOrder k j ⊆ S)
          change (∑ j ∈ Sub, (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) ≤ 0
          by_cases hs2 : s ≤ 2
          · refine Finset.sum_nonpos fun j hj => ?_
            have hjmem := (Finset.mem_filter.mp hj).2
            have hjge1 : 1 ≤ j.val := hjmem.1
            have hjlt : j.val < n := hjmem.2.1
            have hjsub : popOrder k j ⊆ S := hjmem.2.2
            have hjne : popOrder k j ≠ S := fun h =>
              ne_of_lt hjlt (congrArg Fin.val (popOrder_injective k h))
            have hjcard_lt : (popOrder k j).card < s :=
              Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hjsub, hjne⟩)
            have hjcard_pos : 1 ≤ (popOrder k j).card := by
              have hne0 : popOrder k j ≠ ∅ := fun h => by
                have := (popOrder_eq_empty_iff j).mp h
                omega
              exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
            have hdiff : s - (popOrder k j).card = 1 := by omega
            have hypos : 1 ≤ hastadY k j := (ih j.val hjlt j.isLt).1 hjge1
            rw [hdiff]
            linarith
          · have hs3 : 3 ≤ s := by omega
            let Top := Sub.filter fun j => (popOrder k j).card = s - 1
            let Low := Sub.filter fun j => (popOrder k j).card ≤ s - 2
            have hSub_eq : Sub = Top ∪ Low := by
              ext j
              simp only [Top, Low, Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hj
                have hjmem := (Finset.mem_filter.mp hj).2
                have hjne : popOrder k j ≠ S := fun h =>
                  ne_of_lt hjmem.2.1 (congrArg Fin.val (popOrder_injective k h))
                have hltc : (popOrder k j).card < s :=
                  Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hjmem.2.2, hjne⟩)
                by_cases heq : (popOrder k j).card = s - 1
                · exact Or.inl ⟨hj, heq⟩
                · exact Or.inr ⟨hj, by omega⟩
              · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
            have hdisj : Disjoint Top Low := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              have c1 := (Finset.mem_filter.mp h1).2
              have c2 := (Finset.mem_filter.mp h2).2
              omega
            rw [hSub_eq, Finset.sum_union hdisj]
            let fTop : Fin k → Fin (2 ^ k) := fun a => (popOrderEquiv k).symm (S.erase a)
            have hfTop_sub : S.image fTop ⊆ Top := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨a, haS, rfl⟩
              have hpop : popOrder k (fTop a) = S.erase a :=
                (popOrderEquiv k).apply_symm_apply (S.erase a)
              have hcard : (popOrder k (fTop a)).card = s - 1 := by
                rw [hpop, Finset.card_erase_of_mem haS]
              have hne0 : (fTop a).val ≠ 0 := by
                intro h0
                have hemp := (popOrder_eq_empty_iff (fTop a)).mpr h0
                rw [hemp, Finset.card_empty] at hcard
                omega
              have hssub : popOrder k (fTop a) ⊂ S := by
                rw [hpop]
                exact Finset.erase_ssubset haS
              have hlt : (fTop a).val < n := popOrder_lt_of_ssubset hssub
              simp only [Top, Sub, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨by omega, hlt, Finset.Subset.trans (le_of_lt hssub) le_rfl⟩, hcard⟩
            have hfTop_inj : Set.InjOn fTop S := by
              intro a ha b hb hEq
              have h1 : S.erase a = S.erase b := by
                have := congrArg (popOrderEquiv k) hEq
                simpa [fTop] using this
              by_contra hne
              have ha_in : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
              rw [← h1] at ha_in
              exact Finset.notMem_erase a S ha_in
            have hTop_ge : s ≤ Top.card := by
              calc s = S.card := rfl
                _ = (S.image fTop).card := (Finset.card_image_of_injOn hfTop_inj).symm
                _ ≤ Top.card := Finset.card_le_card hfTop_sub
            have hTop_ne : Top.Nonempty := Finset.card_pos.mp (by omega)
            let jStar : Fin (2 ^ k) := Top.max' hTop_ne
            have hjStar_mem : jStar ∈ Top := Finset.max'_mem Top hTop_ne
            have hjStar_sub : jStar ∈ Sub := (Finset.mem_filter.mp hjStar_mem).1
            have hjStar_lt : jStar.val < n := (Finset.mem_filter.mp hjStar_sub).2.2.1
            have hjStar_ge1 : 1 ≤ jStar.val := (Finset.mem_filter.mp hjStar_sub).2.1
            have hTop_sum :
                (∑ j ∈ Top, (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) ≤
                  - hastadY k jStar := by
              have hneg : ∀ j ∈ Top, (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j =
                  - hastadY k j := by
                intro j hj
                have hc : (popOrder k j).card = s - 1 := (Finset.mem_filter.mp hj).2
                have hdiff : s - (popOrder k j).card = 1 := by omega
                rw [hdiff]
                ring
              rw [Finset.sum_congr rfl hneg]
              have hle : hastadY k jStar ≤ ∑ j ∈ Top, hastadY k j :=
                Finset.single_le_sum (fun j hj => by
                  have hjs := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                  have hy : 1 ≤ hastadY k j := by simpa using (ih j.val hjs.2.1 j.isLt).1 hjs.1
                  omega) hjStar_mem
              rw [Finset.sum_neg_distrib]
              linarith
            by_cases hLow_empty : Low = ∅
            · rw [hLow_empty, Finset.sum_empty, add_zero]
              have hypos : 1 ≤ hastadY k jStar := by
                simpa using (ih jStar.val hjStar_lt jStar.isLt).1 hjStar_ge1
              linarith
            · have hLow_ne : Low.Nonempty := Finset.nonempty_iff_ne_empty.mpr hLow_empty
              let AllLow := Finset.univ.filter fun j : Fin (2 ^ k) => (popOrder k j).card ≤ s - 2
              have hLow_sub_All : Low ⊆ AllLow := fun j hj => by
                simp only [AllLow, Finset.mem_filter, Finset.mem_univ, true_and]
                exact (Finset.mem_filter.mp hj).2
              have hAll_ne : AllLow.Nonempty := hLow_ne.mono hLow_sub_All
              let L : Fin (2 ^ k) := AllLow.max' hAll_ne
              have hL_mem : L ∈ AllLow := Finset.max'_mem AllLow hAll_ne
              have hL_card : (popOrder k L).card ≤ s - 2 := (Finset.mem_filter.mp hL_mem).2
              have hL_ge1 : 1 ≤ L.val := by
                obtain ⟨j0, hj0⟩ := hLow_ne
                have hj0_ge1 : 1 ≤ j0.val :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hj0).1).2.1
                have hj0_le : j0 ≤ L := Finset.le_max' AllLow j0 (hLow_sub_All hj0)
                exact le_trans hj0_ge1 hj0_le
              have hL_lt_Top : ∀ j ∈ Top, L < j := by
                intro j hj
                by_contra hge
                have hle : j ≤ L := le_of_not_gt hge
                have hcm := popOrder_card_mono hle
                have hjc : (popOrder k j).card = s - 1 := (Finset.mem_filter.mp hj).2
                omega
              have hL_lt_jStar : L < jStar := hL_lt_Top jStar hjStar_mem
              have hL_lt_n : L.val < n := lt_trans hL_lt_jStar hjStar_lt
              have hLow_card : Low.card ≤ 2 ^ s := by
                have hsubP : Low.image (popOrder k) ⊆ S.powerset := by
                  intro T hT
                  rcases Finset.mem_image.mp hT with ⟨j, hj, rfl⟩
                  rw [Finset.mem_powerset]
                  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.2.2
                have hinj : Set.InjOn (popOrder k) Low := fun a _ b _ h => popOrder_injective k h
                calc Low.card = (Low.image (popOrder k)).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ S.powerset.card := Finset.card_le_card hsubP
                  _ = 2 ^ s := Finset.card_powerset S
              have hLow_sum :
                  (∑ j ∈ Low, (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j) ≤
                    (2 : ℤ) ^ s * hastadY k L := by
                have hL_pos : 0 ≤ hastadY k L := by
                  have hy : 1 ≤ hastadY k L := by simpa using (ih L.val hL_lt_n L.isLt).1 hL_ge1
                  omega
                calc (∑ j ∈ Low, (-1 : ℤ) ^ (s - (popOrder k j).card) * hastadY k j)
                    ≤ ∑ j ∈ Low, hastadY k L := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hjs := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                      have hyj_pos : 0 ≤ hastadY k j := by
                        have hy : 1 ≤ hastadY k j := by simpa using (ih j.val hjs.2.1 j.isLt).1 hjs.1
                        omega
                      have hyj_le : hastadY k j ≤ hastadY k L :=
                        hmono j.val L.val hjs.1 (Finset.le_max' AllLow j (hLow_sub_All hj)) hL_lt_n
                      have hsign : (-1 : ℤ) ^ (s - (popOrder k j).card) ≤ 1 := by
                        rcases neg_one_pow_eq_or ℤ (s - (popOrder k j).card) with h1 | hm1 <;> omega
                      nlinarith
                  _ = (Low.card : ℤ) * hastadY k L := by simp
                  _ ≤ (2 : ℤ) ^ s * hastadY k L := by
                      have hcast : (Low.card : ℤ) ≤ (2 : ℤ) ^ s := by exact_mod_cast hLow_card
                      exact mul_le_mul_of_nonneg_right hcast hL_pos
              have hgap : s ≤ jStar.val - L.val := by
                have hsubIoc : Top.image Fin.val ⊆ Finset.Ioc L.val jStar.val := by
                  intro x hx
                  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                  rw [Finset.mem_Ioc]
                  exact ⟨hL_lt_Top j hj, Finset.le_max' Top j hj⟩
                have hinj : Set.InjOn Fin.val (Top : Set (Fin (2 ^ k))) := fun a _ b _ h => Fin.ext h
                calc s ≤ Top.card := hTop_ge
                  _ = (Top.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.Ioc L.val jStar.val).card := Finset.card_le_card hsubIoc
                  _ = jStar.val - L.val := Nat.card_Ioc L.val jStar.val
              have hgrow := int_step_growth (hastadY k) L.val jStar.val (le_of_lt hL_lt_jStar)
                jStar.isLt ((2 : ℤ) ^ (s - 2)) (one_le_pow₀ (by norm_num))
                (by have := (ih L.val hL_lt_n L.isLt).1 hL_ge1; omega)
                (fun t ht1 ht2 => by
                  have htlt : t < n := lt_of_le_of_lt ht2 hjStar_lt
                  have ht2k : t < 2 ^ k := Nat.lt_trans htlt hn
                  have hstep_t := (ih t htlt ht2k).2 (by omega)
                  have ht_card : s - 1 ≤ (popOrder k ⟨t, ht2k⟩).card := by
                    by_contra hlt_c
                    have hmemA : (⟨t, ht2k⟩ : Fin (2 ^ k)) ∈ AllLow := by
                      simp only [AllLow, Finset.mem_filter, Finset.mem_univ, true_and]
                      omega
                    have hleL : (⟨t, ht2k⟩ : Fin (2 ^ k)) ≤ L := Finset.le_max' AllLow _ hmemA
                    exact not_lt_of_ge hleL ht1
                  have hpow_le : (2 : ℤ) ^ (s - 2) ≤ (2 : ℤ) ^ ((popOrder k ⟨t, ht2k⟩).card - 1) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  have hyprev : 0 ≤ hastadY k ⟨t - 1, by omega⟩ := by
                    have := (ih (t - 1) (by omega) (by omega)).1 (by omega); omega
                  exact le_trans (mul_le_mul_of_nonneg_right hpow_le hyprev) hstep_t)
              have hexp_ge : s ≤ (s - 2) * (jStar.val - L.val) := by
                have h1 : 1 ≤ s - 2 := by omega
                calc s = 1 * s := (Nat.one_mul s).symm
                  _ ≤ (s - 2) * (jStar.val - L.val) := Nat.mul_le_mul h1 hgap
              have h2s_le : (2 : ℤ) ^ s ≤ ((2 : ℤ) ^ (s - 2)) ^ (jStar.val - L.val) := by
                rw [← pow_mul]
                exact pow_le_pow_right₀ (by norm_num) hexp_ge
              have hL_pos : 0 ≤ hastadY k L := by
                have hy : 1 ≤ hastadY k L := by simpa using (ih L.val hL_lt_n L.isLt).1 hL_ge1
                omega
              have hgrow' : ((2 : ℤ) ^ (s - 2)) ^ (jStar.val - L.val) * hastadY k L ≤ hastadY k jStar := by
                simpa using hgrow
              have hdom : (2 : ℤ) ^ s * hastadY k L ≤ hastadY k jStar :=
                le_trans (mul_le_mul_of_nonneg_right h2s_le hL_pos) hgrow'
              linarith
        refine ⟨fun _ => ?_, fun _ => hstep_main⟩
        have hprev : 1 ≤ hastadY k ⟨n - 1, by omega⟩ :=
          (ih (n - 1) (by omega) (by omega)).1 (by omega)
        have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ (s - 1) := one_le_pow₀ (by norm_num)
        nlinarith

/-- **Super-Exponential Growth of `hastadY` (`hastadY_last_ge`):** for every `k ≥ 1`,
`2 ^ (k * 2 ^ (k - 1) - (2 ^ k - 1)) ≤ hastadY k (last)`. -/
theorem hastadY_last_ge {k : Nat} (hk : 1 ≤ k) :
    (2 : ℤ) ^ (k * 2 ^ (k - 1) - (2 ^ k - 1)) ≤
      hastadY k ⟨2 ^ k - 1, Nat.sub_lt Nat.one_le_two_pow (by decide)⟩ := by
  let cardPred (t : Nat) : Nat :=
    if ht : t < 2 ^ k then (popOrder k ⟨t, ht⟩).card - 1 else 0
  have hprod : ∀ m (hm : 1 ≤ m) (hmlt : m < 2 ^ k),
      (2 : ℤ) ^ (∑ t ∈ Finset.Icc 1 m, cardPred t) ≤
        hastadY k ⟨m, hmlt⟩ := by
    intro m hm hmlt
    induction m, hm using Nat.le_induction with
    | base =>
      have hc := popOrder_one_card hk
      have hy : hastadY k ⟨1, hmlt⟩ = 1 := by simp [hastadY, hastadYRaw, hastadYFuel]
      simp [cardPred, hmlt, hc, hy]
    | succ r hr ih =>
      have hrlt : r < 2 ^ k := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_of_lt hmlt)
      have hprev := ih hrlt
      have hstep := (hastadY_growth hk (r + 1) hmlt).2 (by omega)
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
      rw [hIcc, Finset.sum_insert hnot, pow_add]
      have hcp : cardPred (r + 1) = (popOrder k ⟨r + 1, hmlt⟩).card - 1 := by
        simp [cardPred, hmlt]
      rw [hcp]
      have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ ((popOrder k ⟨r + 1, hmlt⟩).card - 1) := by positivity
      calc (2 : ℤ) ^ ((popOrder k ⟨r + 1, hmlt⟩).card - 1) *
              (2 : ℤ) ^ (∑ t ∈ Finset.Icc 1 r, cardPred t)
          ≤ (2 : ℤ) ^ ((popOrder k ⟨r + 1, hmlt⟩).card - 1) * hastadY k ⟨r, hrlt⟩ :=
              mul_le_mul_of_nonneg_left hprev h2pos
        _ ≤ hastadY k ⟨r + 1, hmlt⟩ := by simpa using hstep
  have h1le : 1 ≤ 2 ^ k - 1 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt Nat.one_le_two_pow (by decide)
  have hmain := hprod (2 ^ k - 1) h1le hlt
  have hexp : (∑ t ∈ Finset.Icc 1 (2 ^ k - 1), cardPred t) = k * 2 ^ (k - 1) - (2 ^ k - 1) := by
    let cardAt (t : Nat) : Nat := if ht : t < 2 ^ k then (popOrder k ⟨t, ht⟩).card else 0
    have hsum_all : (∑ t ∈ Finset.Icc 1 (2 ^ k - 1), cardAt t) = k * 2 ^ (k - 1) := by
      have h1 : (∑ i : Fin (2 ^ k), (popOrder k i).card) = k * 2 ^ (k - 1) := by
        calc ∑ i : Fin (2 ^ k), (popOrder k i).card
            = ∑ S : Finset (Fin k), S.card := Fintype.sum_equiv (popOrderEquiv k) _ _ fun _ => rfl
          _ = k * 2 ^ (k - 1) := sum_card_finset_fin hk
      rw [← h1]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ k)))]
      rw [popOrder_zero k, Finset.card_empty, zero_add]
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_erase] at hi
        rw [Finset.mem_Icc]
        have hne : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        omega
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro t ht
        rw [Finset.mem_Icc] at ht
        refine ⟨⟨t, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
      · intro i _; simp [cardAt, i.isLt]
    have hadd : (∑ t ∈ Finset.Icc 1 (2 ^ k - 1), cardPred t) + (Finset.Icc 1 (2 ^ k - 1)).card =
        ∑ t ∈ Finset.Icc 1 (2 ^ k - 1), cardAt t := by
      have hcard_sum : (Finset.Icc 1 (2 ^ k - 1)).card =
          ∑ _t ∈ Finset.Icc 1 (2 ^ k - 1), 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      have htlt : t < 2 ^ k := by omega
      have hne : popOrder k ⟨t, htlt⟩ ≠ ∅ := fun h => by
        have hval := (popOrder_eq_empty_iff ⟨t, htlt⟩).mp h
        dsimp only at hval
        omega
      have hge1 : 1 ≤ (popOrder k ⟨t, htlt⟩).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp only [cardPred, cardAt, htlt, ↓reduceDIte]
      omega
    have hcard : (Finset.Icc 1 (2 ^ k - 1)).card = 2 ^ k - 1 := by
      rw [Nat.card_Icc]; omega
    rw [hcard, hsum_all] at hadd
    omega
  rw [hexp] at hmain
  exact hmain

/-- The Håstad '94 exponent `k * 2 ^ (k - 1) - 2 ^ k - k + 2` (in `ℕ`), nonnegative for `k ≥ 2`. -/
def hastadWeightExp (k : Nat) : Nat :=
  k * 2 ^ (k - 1) - (2 ^ k - 1) - (k - 1)

/-- Exact arithmetic identity for `hastadWeightExp k` when `k ≥ 2`. -/
theorem hastadWeightExp_add {k : Nat} (hk : 2 ≤ k) :
    hastadWeightExp k + (k - 1) = k * 2 ^ (k - 1) - (2 ^ k - 1) := by
  unfold hastadWeightExp
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', Nat.pow_succ, Nat.mul_comm]
  have hlin : k - 1 ≤ 2 ^ (k - 1) := le_of_lt Nat.lt_two_pow_self
  have hge : k - 1 ≤ k * 2 ^ (k - 1) - (2 ^ k - 1) := by
    by_cases hk2 : k = 2
    · subst hk2; norm_num
    · have hk3 : 3 ≤ k := by omega
      have h1 : 2 ^ k + 2 ^ (k - 1) ≤ k * 2 ^ (k - 1) := by nlinarith
      omega
  omega

/-- **Anti-Hadamard Inverse Entry Lower Bound (`hastadMat_inv_entry_ge`):** for every `k ≥ 2`,
the exact integer inverse `hastadMatInv k` has an entry in column `1` of magnitude at least
`2 ^ (hastadWeightExp k)`. -/
theorem hastadMat_inv_entry_ge {k : Nat} (hk : 2 ≤ k) :
    ∃ x : Fin (2 ^ k),
      (2 : ℤ) ^ (hastadWeightExp k) ≤
        |hastadMatInv k x ⟨1, by
          have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega⟩| := by
  have hk1 : 1 ≤ k := by omega
  let i1 : Fin (2 ^ k) := ⟨1, by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega⟩
  let last : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt Nat.one_le_two_pow (by decide)⟩
  let u : Fin (2 ^ k) → ℤ := fun x => hastadMatInv k x i1
  have hHu : (walshH k).mulVec u = fun i => (-2 : ℤ) * hastadY k i := by
    have hstep1 : (hastadMat k).mulVec ((walshH k).mulVec (hastadY k)) =
        fun i => if i = i1 then -(2 : ℤ) ^ (k - 1) else 0 := by
      rw [Matrix.mulVec_mulVec]
      funext i
      have h1 := hastadProd_mulVec_hastadY hk1 i
      have heq : (i.val = 1) ↔ (i = i1) := by
        constructor
        · intro h; exact Fin.ext h
        · intro h; rw [h]
      simpa [hastadProd, heq] using h1
    have hstep2 : (walshH k).mulVec (hastadY k) = (-(2 : ℤ) ^ (k - 1)) • u := by
      have hmul := congrArg (hastadMatInv k).mulVec hstep1
      rw [Matrix.mulVec_mulVec, hastadMatInv_mul hk1, Matrix.one_mulVec] at hmul
      rw [hmul]
      funext x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i1]
      · simp [u, Pi.smul_apply, mul_comm]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hstep3 := congrArg (walshH k).mulVec hstep2
    rw [Matrix.mulVec_mulVec, walshH_mul_self k, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hstep3
    have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk', pow_succ, mul_comm]
    funext i
    have hi := congrFun hstep3 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
    rw [hpow] at hi
    nlinarith
  have hlast : 2 * hastadY k last ≤ ∑ x : Fin (2 ^ k), |u x| := by
    have h1 := congrFun hHu last
    have h2 : |((walshH k).mulVec u) last| ≤ ∑ x : Fin (2 ^ k), |u x| := by
      rw [Matrix.mulVec, dotProduct]
      calc |∑ x : Fin (2 ^ k), walshH k last x * u x|
          ≤ ∑ x : Fin (2 ^ k), |walshH k last x * u x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin (2 ^ k), |u x| := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [abs_mul]
              have hw : |walshH k last x| = 1 := by
                unfold walshH
                rw [abs_pow, abs_neg, abs_one, one_pow]
              rw [hw, one_mul]
    rw [h1] at h2
    have hypos : 0 ≤ hastadY k last := by
      have h1le : 1 ≤ 2 ^ k - 1 := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
        omega
      have hy := (hastadY_growth hk1 (2 ^ k - 1) last.isLt).1 h1le
      change 1 ≤ hastadY k last at hy
      omega
    have habs : |(-2 : ℤ) * hastadY k last| = 2 * hastadY k last := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), abs_of_nonneg hypos]
    rw [habs] at h2
    exact h2
  by_contra hlt
  push Not at hlt
  have hsum_lt : (∑ x : Fin (2 ^ k), |u x|) < (2 : ℤ) ^ k * (2 : ℤ) ^ (hastadWeightExp k) := by
    have hle : (∑ x : Fin (2 ^ k), |u x|) ≤
        ∑ _x : Fin (2 ^ k), ((2 : ℤ) ^ (hastadWeightExp k) - 1) :=
      Finset.sum_le_sum fun x _ => by
        have hx := hlt x
        change |u x| < (2 : ℤ) ^ (hastadWeightExp k) at hx
        omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    push_cast at hle
    nlinarith
  have hylast := hastadY_last_ge hk1
  have hpow_eq : (2 : ℤ) ^ k * (2 : ℤ) ^ (hastadWeightExp k) =
      2 * (2 : ℤ) ^ (k * 2 ^ (k - 1) - (2 ^ k - 1)) := by
    have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk', pow_succ, mul_comm]
    rw [hpow, mul_assoc, ← pow_add, add_comm, hastadWeightExp_add hk]
  linarith

/-- **Explicit Anti-Hadamard Theorem (`hastadMat_antiHadamard`):** for every `k ≥ 2`, the
`2^k × 2^k` `{-1, 0, 1}` unimodular matrix `A_k = hastadMat k` has exact integer inverse `B_k`
satisfying `matInfNorm B_k ≥ 2 ^ (hastadWeightExp k)` and a witness vector `u` with
`‖A_k u‖_2^2 = 1` and `‖u‖_2^2 ≥ (2 ^ (hastadWeightExp k)) ^ 2`. -/
theorem hastadMat_antiHadamard {k : Nat} (hk : 2 ≤ k) :
    let A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ := (hastadMat k).map (Int.cast : ℤ → ℝ)
    let B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ := (hastadMatInv k).map (Int.cast : ℤ → ℝ)
    (∀ i x, |A i x| ≤ 1) ∧
    (hastadMat k).det.natAbs = 1 ∧
    A * B = 1 ∧
    ((2 : ℝ) ^ (hastadWeightExp k)) ≤ matInfNorm B ∧
    (∃ u : Fin (2 ^ k) → ℝ,
      vecNormSq (A.mulVec u) = 1 ∧
      ((2 : ℝ) ^ (hastadWeightExp k)) ^ 2 ≤ vecNormSq u) := by
  have hk1 : 1 ≤ k := by omega
  intro A B
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [← intMatCast_mul, hastadMat_mul_inv hk1, intMatCast_one]
  obtain ⟨x, hx⟩ := hastadMat_inv_entry_ge hk
  let i1 : Fin (2 ^ k) := ⟨1, by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega⟩
  have hBx : (2 : ℝ) ^ (hastadWeightExp k) ≤ |B x i1| := by
    have hcast : ((2 : ℤ) ^ (hastadWeightExp k) : ℝ) ≤ (|hastadMatInv k x i1| : ℝ) := by
      exact_mod_cast hx
    simpa [B, Int.cast_abs] using hcast
  have hdual := antiHadamard_inverse_duality A B hAB x i1 ((2 : ℝ) ^ (hastadWeightExp k))
    (by positivity) hBx
  refine ⟨fun i j => by
    have h := hastadMat_entry_abs_le_one k i j
    have hcast : (|hastadMat k i j| : ℝ) ≤ (1 : ℝ) := by exact_mod_cast h
    simpa [A, Int.cast_abs] using hcast,
    hastadMat_det_natAbs hk1, hAB, hdual.1, ?_⟩
  obtain ⟨u, _, hAu, hu⟩ := hdual.2
  exact ⟨u, hAu, hu⟩

/-! ## Section 4: Håstad's `2^{Ω(n log n)}` `LT_1` Weight Lower Bound and Witnesses -/

/-- General difference-matrix reduction to `LT_1` integer weight lower bounds:
given an `m × m` invertible integer matrix `A` (`A * B = 1`) whose rows are `p_i - q_i` for
Boolean vectors `p_i, q_i : BoolVec m`, and any real dual vector `r : Fin m → ℝ`, there exists
an explicit `RealLTF (2 * m)` whose every equivalent integer `LTFGate (2 * m)` satisfies
`∑_i |r i| ≤ (∑_x |(Aᵀ *ᵥ r) x|) * ltfMaxWeight g`. -/
theorem ltf_weight_lb_of_diff_matrix {m : Nat}
    (A B : Matrix (Fin m) (Fin m) ℤ) (hAB : A * B = 1)
    (p q : Fin m → BoolVec m) (hA : ∀ i x, A i x = bitInt (p i x) - bitInt (q i x))
    (r : Fin m → ℝ) :
    ∃ gStar : RealLTF (2 * m),
      ∀ g : LTFGate (2 * m), (∀ z : BoolVec (2 * m), g.eval z = gStar.eval z) →
        (∑ i : Fin m, |r i|) ≤
          (∑ x : Fin m, |∑ i : Fin m, (A i x : ℝ) * r i|) * (ltfMaxWeight g : ℝ) := by
  let s : Fin m → ℝ := fun i => if 0 ≤ r i then 1 else -1
  let BReal : Matrix (Fin m) (Fin m) ℝ := B.map (Int.cast : ℤ → ℝ)
  let AReal : Matrix (Fin m) (Fin m) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hABReal : AReal * BReal = 1 := by
    dsimp only [AReal, BReal]
    rw [← intMatCast_mul, hAB, intMatCast_one]
  let wStar : Fin m → ℝ := BReal.mulVec s
  have hAw : AReal.mulVec wStar = s := by
    dsimp only [wStar]
    rw [Matrix.mulVec_mulVec, hABReal, Matrix.one_mulVec]
  let gStar : RealLTF (2 * m) :=
    { weights := fun idx =>
        if h : idx.val < m then wStar ⟨idx.val, h⟩
        else - wStar ⟨idx.val - m, by omega⟩
      threshold := 1 }
  refine ⟨gStar, fun g hcomp => ?_⟩
  have hgStar_pair : ∀ u v : BoolVec m,
      gStar.weightedSum (pairVec u v) =
        ∑ x : Fin m, wStar x * (bitReal (u x) - bitReal (v x)) := by
    intro u v
    unfold RealLTF.weightedSum
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      finSumFinEquiv.trans (finCongr (by omega : m + m = 2 * m))
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (e (Sum.inl x)).val = x.val := by simp [e, finSumFinEquiv]
    have h2 : (e (Sum.inr x)).val = m + x.val := by
      simp [e, finSumFinEquiv, Nat.add_comm]
    have hlt1 : (e (Sum.inl x)).val < m := by rw [h1]; exact x.isLt
    have hlt2 : ¬ ((e (Sum.inr x)).val < m) := by rw [h2]; omega
    have hsub2 : (e (Sum.inr x)).val - m = x.val := by rw [h2]; omega
    have hp1 : pairVec u v (e (Sum.inl x)) = u x := by
      unfold pairVec
      simp only [hlt1, ↓reduceDIte]
      have : (⟨(e (Sum.inl x)).val, hlt1⟩ : Fin m) = x := Fin.ext h1
      rw [this]
    have hp2 : pairVec u v (e (Sum.inr x)) = v x := by
      unfold pairVec
      simp only [hlt2, ↓reduceDIte]
      have : (⟨(e (Sum.inr x)).val - m, by omega⟩ : Fin m) = x := Fin.ext hsub2
      rw [this]
    simp only [gStar, hlt1, hlt2, ↓reduceDIte, hp1, hp2]
    have hx1 : (⟨(e (Sum.inl x)).val, hlt1⟩ : Fin m) = x := Fin.ext h1
    have hx2 : (⟨(e (Sum.inr x)).val - m, by omega⟩ : Fin m) = x := Fin.ext hsub2
    rw [hx1, hx2]
    ring
  let uInt : Fin m → ℤ := fun x => g.weights ⟨x.val, by omega⟩
  have hg_diff : ∀ u v : BoolVec m,
      g.weightedSum (pairVec u v) - g.weightedSum (pairVec v v) =
        ∑ x : Fin m, uInt x * (bitInt (u x) - bitInt (v x)) := by
    intro u v
    rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum, ← Finset.sum_sub_distrib]
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      finSumFinEquiv.trans (finCongr (by omega : m + m = 2 * m))
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_sum_type]
    have hright : (∑ x : Fin m,
        (g.weights (e (Sum.inr x)) * bitInt (pairVec u v (e (Sum.inr x))) -
         g.weights (e (Sum.inr x)) * bitInt (pairVec v v (e (Sum.inr x))))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h2 : (e (Sum.inr x)).val = m + x.val := by
        simp [e, finSumFinEquiv, Nat.add_comm]
      have hlt2 : ¬ ((e (Sum.inr x)).val < m) := by rw [h2]; omega
      simp [pairVec, hlt2]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (e (Sum.inl x)).val = x.val := by simp [e, finSumFinEquiv]
    have hlt1 : (e (Sum.inl x)).val < m := by rw [h1]; exact x.isLt
    have hp1 : pairVec u v (e (Sum.inl x)) = u x := by
      unfold pairVec; simp only [hlt1, ↓reduceDIte]
      have : (⟨(e (Sum.inl x)).val, hlt1⟩ : Fin m) = x := Fin.ext h1
      rw [this]
    have hp2 : pairVec v v (e (Sum.inl x)) = v x := by
      unfold pairVec; simp only [hlt1, ↓reduceDIte]
      have : (⟨(e (Sum.inl x)).val, hlt1⟩ : Fin m) = x := Fin.ext h1
      rw [this]
    have heqW : g.weights (e (Sum.inl x)) = uInt x := by
      dsimp only [uInt]
      have : e (Sum.inl x) = ⟨x.val, by omega⟩ := Fin.ext h1
      rw [this]
    rw [hp1, hp2, heqW]
    ring
  have hrow : ∀ i : Fin m, 1 ≤ s i * (((A.mulVec uInt) i : ℤ) : ℝ) := by
    intro i
    have hsum_pq : gStar.weightedSum (pairVec (p i) (q i)) = s i := by
      rw [hgStar_pair]
      have h1 := congrFun hAw i
      rw [Matrix.mulVec, dotProduct] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hAx : AReal i x = bitReal (p i x) - bitReal (q i x) := by
        have := congrArg (Int.cast : ℤ → ℝ) (hA i x)
        simpa [AReal] using this
      rw [hAx, mul_comm]
    have hsum_qp : gStar.weightedSum (pairVec (q i) (p i)) = - s i := by
      rw [hgStar_pair]
      have h1 : (∑ x : Fin m, wStar x * (bitReal (q i x) - bitReal (p i x))) =
          - ∑ x : Fin m, wStar x * (bitReal (p i x) - bitReal (q i x)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, ← hgStar_pair, hsum_pq]
    have hdiag_lt : ∀ v : BoolVec m, g.weightedSum (pairVec v v) < g.threshold := by
      intro v
      have hvv : gStar.weightedSum (pairVec v v) = 0 := by rw [hgStar_pair]; simp
      have hfalse : g.eval (pairVec v v) = false := by
        rw [hcomp, RealLTF.eval_eq_false_iff, RealLTF.fires, hvv]
        norm_num [gStar]
      unfold LTFGate.eval at hfalse
      simp only [decide_eq_false_iff_not, not_le] at hfalse
      exact hfalse
    by_cases hr : 0 ≤ r i
    · have hsi : s i = 1 := by simp only [s, hr, ↓reduceIte]
      have hpq_true : g.eval (pairVec (p i) (q i)) = true := by
        rw [hcomp, RealLTF.eval_eq_true_iff, RealLTF.fires, hsum_pq, hsi]
      have hpq_ge : g.threshold ≤ g.weightedSum (pairVec (p i) (q i)) := by
        unfold LTFGate.eval at hpq_true
        simpa using hpq_true
      have hqq_lt := hdiag_lt (q i)
      have hge1 : (1 : ℤ) ≤ (A.mulVec uInt) i := by
        have hd := hg_diff (p i) (q i)
        have hAu : (A.mulVec uInt) i = ∑ x : Fin m, uInt x * (bitInt (p i x) - bitInt (q i x)) := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun x _ => by rw [hA i x, mul_comm]
        rw [hAu, ← hd]
        omega
      rw [hsi, one_mul]
      exact_mod_cast hge1
    · have hsi : s i = -1 := by simp only [s, hr, ↓reduceIte]
      have hqp_true : g.eval (pairVec (q i) (p i)) = true := by
        rw [hcomp, RealLTF.eval_eq_true_iff, RealLTF.fires, hsum_qp, hsi]
        norm_num [gStar]
      have hqp_ge : g.threshold ≤ g.weightedSum (pairVec (q i) (p i)) := by
        unfold LTFGate.eval at hqp_true
        simpa using hqp_true
      have hpp_lt := hdiag_lt (p i)
      have hle_neg1 : (A.mulVec uInt) i ≤ -1 := by
        have hd := hg_diff (q i) (p i)
        have hAu : -(A.mulVec uInt) i = ∑ x : Fin m, uInt x * (bitInt (q i x) - bitInt (p i x)) := by
          rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by rw [hA i x]; ring
        have h1 : (1 : ℤ) ≤ -(A.mulVec uInt) i := by
          rw [hAu, ← hd]; omega
        omega
      rw [hsi]
      have hcast : (((A.mulVec uInt) i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle_neg1
      linarith
  have hpair : (∑ i : Fin m, |r i|) ≤ ∑ x : Fin m, (∑ i : Fin m, (A i x : ℝ) * r i) * (uInt x : ℝ) := by
    calc ∑ i : Fin m, |r i|
        ≤ ∑ i : Fin m, |r i| * (s i * (((A.mulVec uInt) i : ℤ) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hrow i
          have h2 := abs_nonneg (r i)
          nlinarith
      _ = ∑ i : Fin m, r i * (((A.mulVec uInt) i : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrs : |r i| * s i = r i := by
            dsimp only [s]
            by_cases hr : 0 ≤ r i
            · simp only [hr, ↓reduceIte, abs_of_nonneg hr, mul_one]
            · simp only [hr, ↓reduceIte, abs_of_neg (lt_of_not_ge hr)]; ring
          calc |r i| * (s i * (((A.mulVec uInt) i : ℤ) : ℝ))
              = (|r i| * s i) * (((A.mulVec uInt) i : ℤ) : ℝ) := by ring
            _ = r i * (((A.mulVec uInt) i : ℤ) : ℝ) := by rw [hrs]
      _ = ∑ i : Fin m, ∑ x : Fin m, (A i x : ℝ) * r i * (uInt x : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec, dotProduct]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : Fin m, ∑ i : Fin m, (A i x : ℝ) * r i * (uInt x : ℝ) := Finset.sum_comm
      _ = ∑ x : Fin m, (∑ i : Fin m, (A i x : ℝ) * r i) * (uInt x : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  calc ∑ i : Fin m, |r i|
      ≤ ∑ x : Fin m, (∑ i : Fin m, (A i x : ℝ) * r i) * (uInt x : ℝ) := hpair
    _ ≤ ∑ x : Fin m, |(∑ i : Fin m, (A i x : ℝ) * r i) * (uInt x : ℝ)| :=
          Finset.sum_le_sum fun x _ => le_abs_self _
    _ = ∑ x : Fin m, |∑ i : Fin m, (A i x : ℝ) * r i| * |(uInt x : ℝ)| := by
          refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x : Fin m, |∑ i : Fin m, (A i x : ℝ) * r i| * (ltfMaxWeight g : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hu : |(uInt x : ℝ)| ≤ (ltfMaxWeight g : ℝ) := by
            have hnat := ltf_weight_natAbs_le_maxWeight g ⟨x.val, by omega⟩
            have hcast : ((uInt x).natAbs : ℝ) ≤ (ltfMaxWeight g : ℝ) := by exact_mod_cast hnat
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    _ = (∑ x : Fin m, |∑ i : Fin m, (A i x : ℝ) * r i|) * (ltfMaxWeight g : ℝ) :=
          (Finset.sum_mul _ _ _).symm

/-- **Håstad's `2^{Ω(n log n)}` `LT_1` Weight Lower Bound (`hastad94_ltf_weight_lb`):**
for every `k ≥ 2` (`n = 2 * 2^k`), there exists a real linear threshold gate
`gStar : RealLTF (2 * 2 ^ k)` such that EVERY equivalent integer-weight `LTFGate (2 * 2 ^ k)`
requires `2 ^ (hastadWeightExp k) ≤ ltfMaxWeight g`, where
`hastadWeightExp k = k * 2 ^ (k - 1) - 2 ^ k - k + 2 = (1/4) n log₂ n - O(n)`. -/
theorem hastad94_ltf_weight_lb {k : Nat} (hk : 2 ≤ k) :
    ∃ gStar : RealLTF (2 * 2 ^ k),
      ∀ g : LTFGate (2 * 2 ^ k), (∀ z : BoolVec (2 * 2 ^ k), g.eval z = gStar.eval z) →
        2 ^ (hastadWeightExp k) ≤ ltfMaxWeight g := by
  have hk1 : 1 ≤ k := by omega
  let m := 2 ^ k
  let i1 : Fin m := ⟨1, by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega⟩
  let last : Fin m := ⟨m - 1, Nat.sub_lt Nat.one_le_two_pow (by decide)⟩
  let A := hastadMat k
  let B := hastadMatInv k
  let H := walshH k
  let AReal : Matrix (Fin m) (Fin m) ℝ := A.map (Int.cast : ℤ → ℝ)
  let BReal : Matrix (Fin m) (Fin m) ℝ := B.map (Int.cast : ℤ → ℝ)
  let HReal : Matrix (Fin m) (Fin m) ℝ := H.map (Int.cast : ℤ → ℝ)
  have hABReal : AReal * BReal = 1 := by
    dsimp only [AReal, BReal, A, B]
    rw [← intMatCast_mul, hastadMat_mul_inv hk1, intMatCast_one]
  have hBAReal : BReal * AReal = 1 := by
    dsimp only [AReal, BReal, A, B]
    rw [← intMatCast_mul, hastadMatInv_mul hk1, intMatCast_one]
  have hHHReal : HReal * HReal = ((m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    dsimp only [HReal, H]
    rw [← intMatCast_mul, walshH_mul_self k]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, m]
    by_cases h : i = j <;> simp [h]
  let r : Fin m → ℝ := fun i => ((m : ℝ)⁻¹) * (HReal * BReal) last i
  obtain ⟨gStar, hgStar⟩ := ltf_weight_lb_of_diff_matrix A B (hastadMat_mul_inv hk1)
    (hastadP k) (hastadQ k) (fun _ _ => rfl) r
  refine ⟨gStar, fun g hcomp => ?_⟩
  have hlb := hgStar g hcomp
  have hATr : ∀ x : Fin m, (∑ i : Fin m, (A i x : ℝ) * r i) = ((m : ℝ)⁻¹) * HReal last x := by
    intro x
    have h1 : (∑ i : Fin m, (A i x : ℝ) * r i) =
        ((m : ℝ)⁻¹) * ((HReal * BReal) * AReal) last x := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hAix : AReal i x = (A i x : ℝ) := rfl
      rw [hAix]
      dsimp only [r]
      ring
    rw [h1, Matrix.mul_assoc, hBAReal, Matrix.mul_one]
  have hnorm1 : (∑ x : Fin m, |∑ i : Fin m, (A i x : ℝ) * r i|) = 1 := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    calc ∑ x : Fin m, |∑ i : Fin m, (A i x : ℝ) * r i|
        = ∑ x : Fin m, |((m : ℝ)⁻¹) * HReal last x| :=
            Finset.sum_congr rfl fun x _ => by rw [hATr x]
      _ = ∑ _x : Fin m, (m : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
            have hw : |HReal last x| = 1 := by
              have hZ : |H last x| = 1 := by
                unfold H walshH
                rw [abs_pow, abs_neg, abs_one, one_pow]
              have hcast : (|H last x| : ℝ) = (1 : ℝ) := by exact_mod_cast hZ
              simpa [HReal, Int.cast_abs] using hcast
            rw [hw, mul_one]
      _ = (m : ℝ) * (m : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hmpos)
  rw [hnorm1, one_mul] at hlb
  have hr1 : |r i1| = ((hastadY k last : ℤ) : ℝ) / ((2 : ℝ) ^ (k - 1)) := by
    let yReal : Fin m → ℝ := fun i => (hastadY k i : ℝ)
    have hPy : (AReal * HReal).mulVec yReal =
        (-(2 : ℝ) ^ (k - 1)) • Pi.single i1 (1 : ℝ) := by
      funext i
      have hZ := hastadProd_mulVec_hastadY hk1 i
      have hcast := congrArg (Int.cast : ℤ → ℝ) hZ
      have heq : (i.val = 1) ↔ (i = i1) := by
        constructor
        · intro h; exact Fin.ext h
        · intro h; rw [h]
      have hLHS : ((AReal * HReal).mulVec yReal) i =
          (((hastadProd k).mulVec (hastadY k) i : ℤ) : ℝ) := by
        unfold hastadProd
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : (AReal * HReal) i j = (((A * H) i j : ℤ) : ℝ) := by
          rw [← intMatCast_mul]; rfl
        rw [hmul]
      rw [hLHS, hcast]
      by_cases hi : i = i1
      · subst hi
        simp [heq.mpr rfl]
      · have hni : i.val ≠ 1 := fun h => hi (heq.mp h)
        simp [hni, Pi.single_eq_of_ne hi]
    have hmul := congrArg (HReal * BReal).mulVec hPy
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc BReal AReal HReal,
      hBAReal, Matrix.one_mul, hHHReal, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
    have hlast_eq := congrFun hmul last
    have hHB1 : ((HReal * BReal).mulVec (Pi.single i1 1)) last = (HReal * BReal) last i1 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i1]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i1) h
    simp only [Pi.smul_apply, smul_eq_mul, hHB1] at hlast_eq
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hylast_pos : (0 : ℝ) ≤ yReal last := by
      have h1le : 1 ≤ m - 1 := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
        omega
      have hy : 1 ≤ hastadY k last := by
        simpa [last, m] using (hastadY_growth hk1 (m - 1) last.isLt).1 h1le
      have hyR : (1 : ℝ) ≤ yReal last := by dsimp only [yReal]; exact_mod_cast hy
      linarith
    have hr1_val : r i1 = - (yReal last / (2 : ℝ) ^ (k - 1)) := by
      dsimp only [r]
      have hmul_r : (-(2 : ℝ) ^ (k - 1)) * (((m : ℝ)⁻¹) * (HReal * BReal) last i1) =
          yReal last := by
        have hstep : (-(2 : ℝ) ^ (k - 1)) * ((m : ℝ)⁻¹ * (HReal * BReal) last i1) =
            (m : ℝ)⁻¹ * (-(2 : ℝ) ^ (k - 1) * (HReal * BReal) last i1) := by ring
        rw [hstep, ← hlast_eq, inv_mul_cancel_left₀ (ne_of_gt hmpos)]
      have hne2 : (2 : ℝ) ^ (k - 1) ≠ 0 := ne_of_gt h2pos
      field_simp [hne2]
      linarith
    rw [hr1_val, abs_neg, abs_of_nonneg (div_nonneg hylast_pos (le_of_lt h2pos))]
  have hge_real : ((2 : ℝ) ^ (hastadWeightExp k)) ≤ (ltfMaxWeight g : ℝ) := by
    have hsingle : |r i1| ≤ ∑ i : Fin m, |r i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (r i)) (Finset.mem_univ i1)
    have hylast_real : ((2 : ℝ) ^ (k * 2 ^ (k - 1) - (2 ^ k - 1))) ≤ (hastadY k last : ℝ) := by
      exact_mod_cast hastadY_last_ge hk1
    have hdiv : ((2 : ℝ) ^ (hastadWeightExp k)) ≤ (hastadY k last : ℝ) / ((2 : ℝ) ^ (k - 1)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1)), ← pow_add,
        hastadWeightExp_add hk]
      exact hylast_real
    linarith [hdiv, hr1, hsingle, hlb]
  exact_mod_cast hge_real

/-- **Strict Asymptotic Dominance over Binary Comparison (`hastad94_beats_comparison`):**
for every `k ≥ 5` (`n = 2 * 2^k ≥ 64`), Håstad's `LT_1` weight lower bound
`2 ^ (hastadWeightExp k)` strictly exceeds the `2 ^ (2 ^ k - 1)` weight bound of `comparisonFn`
on the same input width `2 * 2 ^ k`. -/
theorem hastad94_beats_comparison {k : Nat} (hk : 5 ≤ k) :
    2 ^ (2 ^ k - 1) < 2 ^ (hastadWeightExp k) := by
  refine Nat.pow_lt_pow_right (by decide : 1 < 2) ?_
  unfold hastadWeightExp
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', Nat.pow_succ, Nat.mul_comm]
  have hlin : k < 2 ^ (k - 1) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hm1 : m = (m - 1) + 1 := by omega
      have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [hm1, Nat.pow_succ, Nat.mul_comm]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, h1]
      omega
  have h5 : 5 * 2 ^ (k - 1) ≤ k * 2 ^ (k - 1) := Nat.mul_le_mul_right _ hk
  omega

/-- Concrete `n = 4` linear threshold gate `3 x_0 + 2 x_1 + 2 x_2 + x_3 ≥ 4`. -/
def minWeightLTF4 : LTFGate 4 where
  weights
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
  threshold := 4

/-- **Concrete `n = 4` Weight Lower Bound Witness (`minWeightLTF4_weight_ge_three`):**
every integer `LTFGate 4` computing `minWeightLTF4.eval` requires `3 ≤ ltfMaxWeight g`
(and `ltfMaxWeight minWeightLTF4 = 4`). -/
theorem minWeightLTF4_weight_ge_three (g : LTFGate 4)
    (hcomp : ∀ x : BoolVec 4, g.eval x = minWeightLTF4.eval x) :
    3 ≤ ltfMaxWeight g := by
  let x1 : BoolVec 4 := fun i => i.val == 0 || i.val == 3
  let x2 : BoolVec 4 := fun i => i.val == 1 || i.val == 2
  let x3 : BoolVec 4 := fun i => i.val == 0
  let x4 : BoolVec 4 := fun i => i.val == 1 || i.val == 3
  let x5 : BoolVec 4 := fun i => i.val == 2 || i.val == 3
  have hx1 : g.threshold ≤ g.weightedSum x1 := by
    have h := hcomp x1
    have ht : minWeightLTF4.eval x1 = true := by decide
    rw [ht] at h; unfold LTFGate.eval at h; simpa using h
  have hx2 : g.threshold ≤ g.weightedSum x2 := by
    have h := hcomp x2
    have ht : minWeightLTF4.eval x2 = true := by decide
    rw [ht] at h; unfold LTFGate.eval at h; simpa using h
  have hx3 : g.weightedSum x3 < g.threshold := by
    have h := hcomp x3
    have hf : minWeightLTF4.eval x3 = false := by decide
    rw [hf] at h; unfold LTFGate.eval at h; simpa using h
  have hx4 : g.weightedSum x4 < g.threshold := by
    have h := hcomp x4
    have hf : minWeightLTF4.eval x4 = false := by decide
    rw [hf] at h; unfold LTFGate.eval at h; simpa using h
  have hx5 : g.weightedSum x5 < g.threshold := by
    have h := hcomp x5
    have hf : minWeightLTF4.eval x5 = false := by decide
    rw [hf] at h; unfold LTFGate.eval at h; simpa using h
  rw [ltfGate_weightedSum_eq_sum] at hx1 hx2 hx3 hx4 hx5
  simp only [Fin.sum_univ_four, x1, x2, x3, x4, x5, bitInt] at hx1 hx2 hx3 hx4 hx5
  norm_num at hx1 hx2 hx3 hx4 hx5
  have hw0 : (3 : ℤ) ≤ g.weights 0 := by omega
  have hle := ltf_weight_natAbs_le_maxWeight g 0
  omega

/-- Concrete decidable witnesses for `hastadY` at `k = 2` (`hastadY 2 3 = 4`) and `k = 3`
(`hastadY 3 7 = 121`), verifying the exact super-exponential recurrence values. -/
theorem hastadY_concrete_witnesses :
    hastadY 2 ⟨3, by decide⟩ = 4 ∧
      hastadY 3 ⟨7, by decide⟩ = 121 ∧
      hastadWeightExp 5 = 45 := by
  decide

end PNP.AntiHadamardMatrixAndHastad94WeightLB
