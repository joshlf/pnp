/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.TensorSliceAndPartitionRankCore
import PNP.CrootLevPachEllenbergGijswijtCapSet

/-!
# Naslund–Sawin (2017) Sunflowers, Naslund (2020) `k`-Right Corners, and ASU (2013) Barriers

This module develops three major applications of the slice-rank and partition-rank machinery built
in `PNP.TensorSliceAndPartitionRankCore` and `PNP.CrootLevPachEllenbergGijswijtCapSet`:

1. **Naslund–Sawin (2017) `3`-Sunflower-Free Upper Bound (`Section 1`):**
   Following **Eric Naslund & Will Sawin**, *"Upper bounds for sunflower-free sets"*, *Forum of
   Mathematics, Sigma* 5:e15 (2017), `doi:10.1017/fms.2017.12`, every `3`-sunflower-free family
   `ℱ ⊆ 𝒫(Fin n)` satisfies
   `|ℱ| ≤ 3 (n + 1) ∑_{j ≤ ⌊n/3⌋} C(n, j) ≤ 3 (n + 1) (3 / 2^{2/3})ⁿ`,
   giving an exponential improvement over the trivial `2ⁿ` bound (compare the Erdős–Rado (1960)
   sunflower lemma, `doi:10.1112/jlms/s1-35.1.85`).
2. **Exact Small-Universe `3`-Sunflower-Free Maxima (`Section 2`):**
   Verified tight lower witnesses and exhaustive branch-and-bound upper bounds on `𝒫(Fin n)` for
   `n = 1, 2, 3, 4`: exact maxima `2, 3, 5, 8`.
3. **Naslund (2020) `k`-Right Corners via Partition Rank (`Section 3`):**
   Following **Eric Naslund**, *"The partition rank of a tensor and `k`-right corners in `𝔽_qⁿ`"*,
   *Journal of Combinatorial Theory, Series A* 174:105190 (2020), `doi:10.1016/j.jcta.2019.105190`,
   every `k`-right-corner-free subset `A ⊆ 𝔽_qⁿ` over a finite field `F` with `(k! : F) ≠ 0`
   (`char F > k`, `k ≥ 2`) satisfies the polynomial-in-`n` partition-rank bound
   `|A| ≤ 2^{k(k+1)/2} · egMonomialCount q n (k(k-1)(q-1)) ≤ 2^{k(k+1)/2} · C(n + D, D)`.
   The connected-graph inclusion–exclusion sign sum `∑_{E connected on K_{k+1}} (-1)^{|E|} = (-1)^k k!`
   is proved from first principles via the chromatic polynomial of `K_{k+1}` in `ℤ[X]`.
4. **Alon–Shpilka–Umans (2013) Conditional Sunflower & Matrix-Multiplication Barrier (`Section 4`):**
   Following **Noga Alon, Amir Shpilka, & Christopher Umans**, *"On sunflowers and matrix
   multiplication"*, *Computational Complexity* 22(2):219–243 (2013),
   `doi:10.1007/s00037-013-0060-1`, we formalize Strong Uniquely Solvable Puzzles (Strong USPs),
   prove the unconditional slice-rank capacity ceiling `|U| ≤ 3 · (3 / 2^{2/3})^k`, prove the
   conditional barrier showing that any multicolored sunflower conjecture with base `c < 3 / 2^{2/3}`
   refutes the high-capacity Strong-USP route to `ω = 2`, and derive from Ellenberg–Gijswijt that
   the `𝔽₃ⁿ` large-cap-set hypothesis is unconditionally false — while explicitly preserving the
   open status of `ω = 2` itself.

## Prior Formalization Credits

Concurrent and related Lean 4 formalizations include `google-deepmind/formal-papers`
(`91adefe6`, 2026-12-05, containing `SliceRank.lean`, `PartitionRank.lean`, `CrootLevPach.lean`)
and `mathlib4`. The Naslund–Sawin sunflower theorem, exact `𝒫(Fin 1..4)` sunflower maxima,
Naslund `k`-right-corner partition-rank theorem (with chromatic-polynomial sign sum), and
Alon–Shpilka–Umans Strong-USP / `ω = 2` barrier formalizations here are non-duplicated deltas
built directly on our `EGOW` `SubadditiveMeasure` slice/partition-rank core.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PNP.NaslundSawinSunflowerAndKRightCorners

open PNP.TensorSliceAndPartitionRankCore
open PNP.CrootLevPachEllenbergGijswijtCapSet

/-! ## Section 1: Naslund–Sawin (2017) `3`-Sunflower-Free Bound -/

/-- Three sets `A, B, C : Finset (Fin n)` form a `3`-sunflower (delta-system) if they are pairwise
distinct and all pairwise intersections coincide (`A ∩ B = A ∩ C = B ∩ C`). -/
def IsThreeSunflower {n : Nat} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

/-- A set family `ℱ ⊆ 𝒫(Fin n)` is `3`-sunflower-free if no three members form a `3`-sunflower. -/
def IsThreeSunflowerFree {n : Nat} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, ¬ IsThreeSunflower A B C

/-- Indicator `{0, 1}` in `ℚ` for membership `i ∈ A`. -/
def setIndQ {n : Nat} (A : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ A then 1 else 0

/-- Three sets `A, B, C : Finset (Fin n)` fail the common-intersection condition
`A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C` if and only if some coordinate `i : Fin n` belongs to *exactly
two* of `A, B, C`, i.e., `setIndQ A i + setIndQ B i + setIndQ C i = 2`. -/
theorem not_common_inter_iff_exists_two {n : Nat} (A B C : Finset (Fin n)) :
    ¬ (A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C) ↔
      ∃ i : Fin n, setIndQ A i + setIndQ B i + setIndQ C i = 2 := by
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    have hmem : ∀ i : Fin n, (i ∈ A ∧ i ∈ B ↔ i ∈ A ∧ i ∈ C) ∧ (i ∈ A ∧ i ∈ B ↔ i ∈ B ∧ i ∈ C) := by
      intro i
      have hi := hall i
      dsimp only [setIndQ] at hi
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;>
        (simp_all; try norm_num at hi)
    constructor
    · ext i; simp only [Finset.mem_inter]; exact (hmem i).1
    · ext i; simp only [Finset.mem_inter]; exact (hmem i).2
  · rintro ⟨i, hi⟩ ⟨h1, h2⟩
    have h1i : i ∈ A ∩ B ↔ i ∈ A ∩ C := by rw [h1]
    have h2i : i ∈ A ∩ B ↔ i ∈ B ∩ C := by rw [h2]
    simp only [Finset.mem_inter] at h1i h2i
    dsimp only [setIndQ] at hi
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;>
      (simp_all; try norm_num at hi)

/-- The Naslund–Sawin 3-tensor on a uniform-cardinality family `ℱ ⊆ 𝒫(Fin n)` over `ℚ`:
`T(A, B, C) = ∏ i : Fin n, (2 - (1_A(i) + 1_B(i) + 1_C(i)))`. -/
def sunflowerLayerTensor (n : Nat) (ℱ : Finset (Finset (Fin n))) : KTensor ℚ 3 ℱ :=
  fun x => ∏ i : Fin n, (2 - (setIndQ (x 0).1 i + setIndQ (x 1).1 i + setIndQ (x 2).1 i))

/-- On any `3`-sunflower-free uniform layer `ℱ` (all sets of cardinality `k`), the Naslund–Sawin
tensor `sunflowerLayerTensor n ℱ` is strictly diagonal: every diagonal entry is nonzero and every
off-diagonal entry is zero. -/
theorem sunflowerLayerTensor_isDiagonal {n k : Nat} (ℱ : Finset (Finset (Fin n)))
    (hfree : IsThreeSunflowerFree ℱ) (hunif : ∀ A ∈ ℱ, A.card = k) :
    (∀ A : ℱ, sunflowerLayerTensor n ℱ (fun _ => A) ≠ 0) ∧
      (∀ x : Fin 3 → ℱ, ¬ (x 0 = x 1 ∧ x 1 = x 2) → sunflowerLayerTensor n ℱ x = 0) := by
  constructor
  · intro A
    dsimp only [sunflowerLayerTensor]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    dsimp only [setIndQ]
    by_cases hi : i ∈ A.1 <;> (simp [hi]; try norm_num)
  · intro x hnd
    dsimp only [sunflowerLayerTensor]
    rw [Finset.prod_eq_zero_iff]
    have hex_pair_diff : ∀ U V : ℱ, U ≠ V → ∃ i : Fin n, i ∈ U.1 ∧ i ∉ V.1 := by
      intro U V hne
      by_contra hsub
      push Not at hsub
      have hUV : U.1 ⊆ V.1 := fun i hi => hsub i hi
      have hcard : U.1.card = V.1.card := by rw [hunif U.1 U.2, hunif V.1 V.2]
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hUV hcard.ge))
    by_cases h01 : x 0 = x 1
    · have h12 : x 1 ≠ x 2 := fun h => hnd ⟨h01, h⟩
      obtain ⟨i, hi1, hi2⟩ := hex_pair_diff (x 1) (x 2) h12
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [h01]
      simp only [setIndQ, hi1, hi2, ↓reduceIte]
      norm_num
    · by_cases h02 : x 0 = x 2
      · obtain ⟨i, hi0, hi1⟩ := hex_pair_diff (x 0) (x 1) h01
        refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [← h02]
        simp only [setIndQ, hi0, hi1, ↓reduceIte]
        norm_num
      · by_cases h12 : x 1 = x 2
        · obtain ⟨i, hi1, hi0⟩ := hex_pair_diff (x 1) (x 0) (Ne.symm h01)
          refine ⟨i, Finset.mem_univ i, ?_⟩
          rw [← h12]
          simp only [setIndQ, hi1, hi0, ↓reduceIte]
          norm_num
        · have hnot : ¬ ((x 0).1 ∩ (x 1).1 = (x 0).1 ∩ (x 2).1 ∧
              (x 0).1 ∩ (x 1).1 = (x 1).1 ∩ (x 2).1) := fun h =>
            hfree (x 0).1 (x 0).2 (x 1).1 (x 1).2 (x 2).1 (x 2).2
              ⟨fun e => h01 (Subtype.ext e), fun e => h02 (Subtype.ext e),
               fun e => h12 (Subtype.ext e), h.1, h.2⟩
          obtain ⟨i, hi⟩ := (not_common_inter_iff_exists_two (x 0).1 (x 1).1 (x 2).1).mp hnot
          refine ⟨i, Finset.mem_univ i, ?_⟩
          rw [hi, sub_self]

/-- **Reusable `∏ (2 - (ϕ₀ + ϕ₁ + ϕ₂))` Slice-Rank Bound:**
For any finite type `α` and three coordinate maps `ϕ₀, ϕ₁, ϕ₂ : α → Fin n → ℚ`, the 3-tensor
`T(x₀, x₁, x₂) = ∏ i : Fin n, (2 - (ϕ₀ x₀ i + ϕ₁ x₁ i + ϕ₂ x₂ i))` has
`sliceRank T ≤ 3 * binomSum n (n / 3)`. -/
theorem sliceRank_two_sub_sum3_prod_le {α : Type*} [Fintype α] [DecidableEq α]
    (n : Nat) (ϕ₀ ϕ₁ ϕ₂ : α → Fin n → ℚ) :
    sliceRank (by omega : 1 ≤ 3)
      (fun x : Fin 3 → α => ∏ i : Fin n, (2 - (ϕ₀ (x 0) i + ϕ₁ (x 1) i + ϕ₂ (x 2) i))) ≤
      3 * binomSum n (n / 3) := by
  rw [← egMonomialCount_two_eq_binomSum n (n / 3)]
  let c : (Fin n → Fin 4) → ℚ :=
    fun f => ∏ i : Fin n, if f i = 0 then (2 : ℚ) else (-1 : ℚ)
  let a : (Fin n → Fin 4) → Fin n → Fin 2 :=
    fun f i => if f i = 1 then (1 : Fin 2) else 0
  let b : (Fin n → Fin 4) → Fin n → Fin 2 :=
    fun f i => if f i = 2 then (1 : Fin 2) else 0
  let e : (Fin n → Fin 4) → Fin n → Fin 2 :=
    fun f i => if f i = 3 then (1 : Fin 2) else 0
  have hle1 : ∀ r : Fin 4,
      (if r = 1 then (1 : Fin 2) else 0).val +
      (if r = 2 then (1 : Fin 2) else 0).val +
      (if r = 3 then (1 : Fin 2) else 0).val ≤ 1 := by decide
  have hdeg : ∀ f ∈ (Finset.univ : Finset (Fin n → Fin 4)),
      (∑ i : Fin n, (a f i).val) + (∑ i : Fin n, (b f i).val) + (∑ i : Fin n, (e f i).val) ≤ n := by
    intro f _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ i : Fin n, ((a f i).val + (b f i).val + (e f i).val)
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hle1 (f i)
      _ = n := by simp
  have hT : ∀ x : Fin 3 → α,
      (∏ i : Fin n, (2 - (ϕ₀ (x 0) i + ϕ₁ (x 1) i + ϕ₂ (x 2) i))) =
      ∑ f ∈ (Finset.univ : Finset (Fin n → Fin 4)), c f *
        (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a f i).val) *
        (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b f i).val) *
        (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e f i).val) := by
    intro x
    let g : Fin n → Fin 4 → ℚ := fun i r =>
      if r = 0 then 2
      else if r = 1 then -ϕ₀ (x 0) i
      else if r = 2 then -ϕ₁ (x 1) i
      else -ϕ₂ (x 2) i
    have hfac : ∀ i : Fin n,
        2 - (ϕ₀ (x 0) i + ϕ₁ (x 1) i + ϕ₂ (x 2) i) = ∑ r : Fin 4, g i r := by
      intro i
      rw [Fin.sum_univ_four]
      dsimp only [g]
      have h01 : (1 : Fin 4) ≠ 0 := by decide
      have h02 : (2 : Fin 4) ≠ 0 := by decide
      have h12 : (2 : Fin 4) ≠ 1 := by decide
      have h03 : (3 : Fin 4) ≠ 0 := by decide
      have h13 : (3 : Fin 4) ≠ 1 := by decide
      have h23 : (3 : Fin 4) ≠ 2 := by decide
      simp only [↓reduceIte, h01, h02, h12, h03, h13, h23]
      ring
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [c, a, b, e]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [g]
    have hpt : ∀ (r : Fin 4) (u v w : ℚ),
        (if r = 0 then (2 : ℚ) else if r = 1 then -u else if r = 2 then -v else -w) =
        (if r = 0 then (2 : ℚ) else -1) *
          u ^ (if r = 1 then (1 : Fin 2) else 0).val *
          v ^ (if r = 2 then (1 : Fin 2) else 0).val *
          w ^ (if r = 3 then (1 : Fin 2) else 0).val := by
      intro r u v w
      fin_cases r <;> simp
    exact hpt (f i) (ϕ₀ (x 0) i) (ϕ₁ (x 1) i) (ϕ₂ (x 2) i)
  exact sliceRank_bounded_monomial_sum_le (Finset.univ : Finset (Fin n → Fin 4)) c a b e hdeg
    ϕ₀ ϕ₁ ϕ₂ _ hT

/-- Slice-rank upper bound on the Naslund–Sawin layer tensor via trivariate degree-`n` expansion
into `{0, 1}`-exponent monomials: `sliceRank (sunflowerLayerTensor n ℱ) ≤ 3 * binomSum n (n / 3)`. -/
theorem sliceRank_sunflowerLayerTensor_le (n : Nat) (ℱ : Finset (Finset (Fin n))) :
    sliceRank (by omega : 1 ≤ 3) (sunflowerLayerTensor n ℱ) ≤ 3 * binomSum n (n / 3) := by
  let ϕ : ℱ → Fin n → ℚ := fun A => setIndQ A.1
  have hEq : sunflowerLayerTensor n ℱ =
      (fun x : Fin 3 → ℱ => ∏ i : Fin n, (2 - (ϕ (x 0) i + ϕ (x 1) i + ϕ (x 2) i))) := rfl
  rw [hEq]
  exact sliceRank_two_sub_sum3_prod_le (α := ℱ) n ϕ ϕ ϕ

/-- **Naslund–Sawin Uniform-Layer Bound:**
Every `3`-sunflower-free family `ℱ ⊆ 𝒫(Fin n)` whose sets all have the same cardinality `k`
satisfies `ℱ.card ≤ 3 * binomSum n (n / 3)`. -/
theorem naslund_sawin_uniform_layer_bound {n k : Nat} (ℱ : Finset (Finset (Fin n)))
    (hfree : IsThreeSunflowerFree ℱ) (hunif : ∀ A ∈ ℱ, A.card = k) :
    ℱ.card ≤ 3 * binomSum n (n / 3) := by
  have hdiag := sunflowerLayerTensor_isDiagonal ℱ hfree hunif
  have hoff : ∀ x : Fin 3 → ℱ, (∃ i j : Fin 3, x i ≠ x j) → sunflowerLayerTensor n ℱ x = 0 := by
    rintro x ⟨i, j, hij⟩
    exact hdiag.2 x fun ⟨h01, h12⟩ => hij (by fin_cases i <;> fin_cases j <;> simp_all)
  have hsr_eq : sliceRank (by omega : 1 ≤ 3) (sunflowerLayerTensor n ℱ) = Fintype.card ℱ :=
    (rank_eq_card_of_isDiagonal (by omega : 2 ≤ 3) (sunflowerLayerTensor n ℱ) hdiag.1 hoff).2
  have hcard : Fintype.card ℱ = ℱ.card := Fintype.card_coe ℱ
  calc ℱ.card = sliceRank (by omega : 1 ≤ 3) (sunflowerLayerTensor n ℱ) := by rw [hsr_eq, hcard]
    _ ≤ 3 * binomSum n (n / 3) := sliceRank_sunflowerLayerTensor_le n ℱ

/-- **Naslund–Sawin (2017) Exact `3`-Sunflower-Free Theorem (`doi:10.1017/fms.2017.12`):**
Every `3`-sunflower-free family `ℱ ⊆ 𝒫(Fin n)` satisfies
`ℱ.card ≤ 3 * (n + 1) * binomSum n (n / 3)`. -/
theorem naslund_sawin_sunflower_exact {n : Nat} (ℱ : Finset (Finset (Fin n)))
    (hfree : IsThreeSunflowerFree ℱ) :
    ℱ.card ≤ 3 * (n + 1) * binomSum n (n / 3) := by
  let layer : Fin (n + 1) → Finset (Finset (Fin n)) := fun k => ℱ.filter (fun A => A.card = k.val)
  have hunion : ℱ = (Finset.univ : Finset (Fin (n + 1))).biUnion layer := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, layer, Finset.mem_filter]
    constructor
    · intro hA
      have hle : A.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ A
      exact ⟨⟨A.card, by omega⟩, hA, rfl⟩
    · rintro ⟨_, hA, _⟩; exact hA
  have hlayer_le : ∀ k : Fin (n + 1), (layer k).card ≤ 3 * binomSum n (n / 3) := by
    intro k
    refine naslund_sawin_uniform_layer_bound (k := k.val) (layer k) ?_ ?_
    · intro A hA B hB C hC
      exact hfree A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
        C (Finset.mem_filter.mp hC).1
    · intro A hA; exact (Finset.mem_filter.mp hA).2
  calc ℱ.card = ((Finset.univ : Finset (Fin (n + 1))).biUnion layer).card := by rw [hunion]
    _ ≤ ∑ k : Fin (n + 1), (layer k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin (n + 1), (3 * binomSum n (n / 3)) := Finset.sum_le_sum fun k _ => hlayer_le k
    _ = 3 * (n + 1) * binomSum n (n / 3) := by simp [Finset.sum_const]; ring

/-- **Naslund–Sawin Exponential Integer Inequality:**
`4ⁿ · |ℱ|³ ≤ (3 (n + 1))³ · 27ⁿ` for every `3`-sunflower-free family `ℱ ⊆ 𝒫(Fin n)`. -/
theorem naslund_sawin_sunflower_exp_nat {n : Nat} (ℱ : Finset (Finset (Fin n)))
    (hfree : IsThreeSunflowerFree ℱ) :
    4 ^ n * ℱ.card ^ 3 ≤ (3 * (n + 1)) ^ 3 * 27 ^ n := by
  have hex := naslund_sawin_sunflower_exact ℱ hfree
  have hcube : ℱ.card ^ 3 ≤ (3 * (n + 1)) ^ 3 * binomSum n (n / 3) ^ 3 := by
    calc ℱ.card ^ 3 ≤ (3 * (n + 1) * binomSum n (n / 3)) ^ 3 := Nat.pow_le_pow_left hex 3
      _ = (3 * (n + 1)) ^ 3 * binomSum n (n / 3) ^ 3 := by ring
  calc 4 ^ n * ℱ.card ^ 3
      ≤ 4 ^ n * ((3 * (n + 1)) ^ 3 * binomSum n (n / 3) ^ 3) := Nat.mul_le_mul_left _ hcube
    _ = (3 * (n + 1)) ^ 3 * (binomSum n (n / 3) ^ 3 * 4 ^ n) := by ring
    _ ≤ (3 * (n + 1)) ^ 3 * 27 ^ n := Nat.mul_le_mul_left _ (binomSum_div_three_cubed_le n)

/-- **Naslund–Sawin Real Exponential Bound (`(3 / 2^{2/3})ⁿ`):**
Every `3`-sunflower-free family `ℱ ⊆ 𝒫(Fin n)` satisfies
`(ℱ.card : ℝ) ≤ 3 * (n + 1) * (3 / 2^{2/3})ⁿ`, where `3 / 2^{2/3} < 1.89 < 2`. -/
theorem naslund_sawin_sunflower_exp_real {n : Nat} (ℱ : Finset (Finset (Fin n)))
    (hfree : IsThreeSunflowerFree ℱ) :
    (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n ∧
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3) < 189 / 100) := by
  constructor
  · have hex : (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * (binomSum n (n / 3) : ℝ) := by
      exact_mod_cast naslund_sawin_sunflower_exact ℱ hfree
    have hreal := binomSum_div_three_real_le n
    calc (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * (binomSum n (n / 3) : ℝ) := hex
      _ ≤ 3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    rw [div_lt_iff₀ hpos]
    have hcube : (3 : ℝ) ^ 3 < ((189 / 100 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
      have hp3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : Nat) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [mul_pow, hp3]
      norm_num
    by_contra hge
    push Not at hge
    have hle : ((189 / 100 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    linarith

/-! ## Section 2: Exhaustive Small-Universe `3`-Sunflower-Free Maxima (`𝒫(Fin 1..4)`) -/

/-- Binary bitmask encoding of a subset `A : Finset (Fin n)` into `ℕ`. -/
def setToMask {n : Nat} (A : Finset (Fin n)) : Nat :=
  ∑ i ∈ A, 2 ^ i.val

/-- Extracting bit `j` of `setToMask A` recovers membership `j ∈ A`. -/
theorem setToMask_bit {n : Nat} (A : Finset (Fin n)) (j : Fin n) :
    (setToMask A / 2 ^ j.val) % 2 = if j ∈ A then 1 else 0 := by
  dsimp only [setToMask]
  have hsplit : ∑ i ∈ A, 2 ^ i.val =
      (∑ i ∈ A.filter (fun i => i.val < j.val), 2 ^ i.val) +
      (∑ i ∈ A.filter (fun i => j.val ≤ i.val), 2 ^ i.val) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun i : Fin n => i.val < j.val)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, not_lt]
  have hlo_lt : ∑ i ∈ A.filter (fun i => i.val < j.val), 2 ^ i.val < 2 ^ j.val := by
    have hsub : A.filter (fun i => i.val < j.val) ⊆
        Finset.univ.filter (fun i : Fin n => i.val < j.val) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hle : ∑ i ∈ A.filter (fun i => i.val < j.val), 2 ^ i.val ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), 2 ^ i.val :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ m : Nat, ∑ r ∈ Finset.range m, 2 ^ r < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), 2 ^ i.val =
        ∑ r ∈ Finset.range j.val, 2 ^ r := by
      refine Finset.sum_nbij (fun i => i.val) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ h; exact Fin.ext h
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_trans hr' j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
      · intro _ _; rfl
    rw [hsum_eq] at hle
    exact lt_of_le_of_lt hle (hgeom j.val)
  have hhi_split : ∑ i ∈ A.filter (fun i => j.val ≤ i.val), 2 ^ i.val =
      (if j ∈ A then 2 ^ j.val else 0) +
        2 ^ (j.val + 1) * (∑ i ∈ A.filter (fun i => j.val < i.val), 2 ^ (i.val - (j.val + 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (A.filter (fun i => j.val ≤ i.val))
      (fun i : Fin n => i = j)]
    congr 1
    · by_cases hj : j ∈ A
      · have heq : (A.filter (fun i => j.val ≤ i.val)).filter (fun i => i = j) = {j} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, _⟩, rfl⟩; rfl
          · rintro rfl; exact ⟨⟨hj, le_rfl⟩, rfl⟩
        rw [heq, Finset.sum_singleton]; simp only [hj, ↓reduceIte]
      · have heq : (A.filter (fun i => j.val ≤ i.val)).filter (fun i => i = j) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hiA, _⟩, rfl⟩; exact hj hiA
        rw [heq, Finset.sum_empty]; simp only [hj, ↓reduceIte]
    · have hfilt : (A.filter (fun i => j.val ≤ i.val)).filter (fun i => ¬ i = j) =
          A.filter (fun i => j.val < i.val) := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hiA, hle⟩, hne⟩
          exact ⟨hiA, lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))⟩
        · rintro ⟨hiA, hlt⟩
          exact ⟨⟨hiA, le_of_lt hlt⟩, fun h => by subst h; exact lt_irrefl _ hlt⟩
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt := (Finset.mem_filter.mp hi).2
      rw [← pow_add]
      congr 1; omega
  rw [hsplit, hhi_split]
  set lo := ∑ i ∈ A.filter (fun i => i.val < j.val), 2 ^ i.val
  set hi := ∑ i ∈ A.filter (fun i => j.val < i.val), 2 ^ (i.val - (j.val + 1))
  have h2pos : 0 < 2 ^ j.val := by positivity
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte]
    have hre : lo + (2 ^ j.val + 2 ^ (j.val + 1) * hi) = lo + 2 ^ j.val * (1 + 2 * hi) := by
      rw [pow_succ]; ring
    rw [hre, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt hlo_lt, zero_add]
    omega
  · simp only [hj, ↓reduceIte]
    have hre : lo + (0 + 2 ^ (j.val + 1) * hi) = lo + 2 ^ j.val * (2 * hi) := by
      rw [pow_succ]; ring
    rw [hre, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt hlo_lt, zero_add]
    omega

/-- `setToMask` is injective on `Finset (Fin n)` and lands in `{0, ..., 2ⁿ - 1}`. -/
theorem setToMask_injective {n : Nat} : Function.Injective (@setToMask n) := by
  intro A B h
  ext j
  have hbit := congrArg (fun m => (m / 2 ^ j.val) % 2) h
  rw [setToMask_bit A j, setToMask_bit B j] at hbit
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all

/-- Every subset of `Fin n` has bitmask strictly less than `2ⁿ`. -/
theorem setToMask_lt {n : Nat} (A : Finset (Fin n)) : setToMask A < 2 ^ n := by
  dsimp only [setToMask]
  have hle : ∑ i ∈ A, 2 ^ i.val ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  have hgeom : ∀ m : Nat, ∑ r ∈ Finset.range m, 2 ^ r < 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hsum_eq : ∑ i : Fin n, 2 ^ i.val = ∑ r ∈ Finset.range n, 2 ^ r := by
    refine Finset.sum_nbij (fun i => i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.isLt
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_eq] at hle
  exact lt_of_le_of_lt hle (hgeom n)

/-- Bitmask predicate: `true` iff bitmasks `a, b, c` have no bit in `0..n-1` set in exactly two of
them (equivalently, their decoded subsets satisfy `A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C`). -/
def isSFMask (n a b c : Nat) : Bool :=
  (List.range n).all fun i => !(((a / 2 ^ i) % 2 + (b / 2 ^ i) % 2 + (c / 2 ^ i) % 2) == 2)

/-- `isSFMask` agrees with the common-intersection condition on decoded subsets. -/
theorem isSFMask_setToMask_iff {n : Nat} (A B C : Finset (Fin n)) :
    isSFMask n (setToMask A) (setToMask B) (setToMask C) = true ↔
      A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C := by
  rw [← not_iff_not, not_common_inter_iff_exists_two]
  dsimp only [isSFMask]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨i, hi, h2⟩ := hnot
    refine ⟨⟨i, hi⟩, ?_⟩
    have hA := setToMask_bit A ⟨i, hi⟩
    have hB := setToMask_bit B ⟨i, hi⟩
    have hC := setToMask_bit C ⟨i, hi⟩
    rw [hA, hB, hC] at h2
    dsimp only [setIndQ]
    by_cases ha : (⟨i, hi⟩ : Fin n) ∈ A <;> by_cases hb : (⟨i, hi⟩ : Fin n) ∈ B <;>
      by_cases hc : (⟨i, hi⟩ : Fin n) ∈ C <;> (simp_all; try norm_num)
  · rintro ⟨⟨i, hi⟩, h2⟩ hall
    have hne := hall i hi
    have hA := setToMask_bit A ⟨i, hi⟩
    have hB := setToMask_bit B ⟨i, hi⟩
    have hC := setToMask_bit C ⟨i, hi⟩
    rw [hA, hB, hC] at hne
    dsimp only [setIndQ] at h2
    by_cases ha : (⟨i, hi⟩ : Fin n) ∈ A <;> by_cases hb : (⟨i, hi⟩ : Fin n) ∈ B <;>
      by_cases hc : (⟨i, hi⟩ : Fin n) ∈ C <;> (simp_all; try norm_num at h2)

/-- Check whether adding bitmask `x` to `cur` completes a `3`-sunflower with two distinct elements
of `cur`. -/
def hasSFWith (n x : Nat) : List Nat → Bool
  | [] => false
  | a :: rest => rest.any (fun b => isSFMask n a b x) || hasSFWith n x rest

/-- Soundness of `hasSFWith`: if `hasSFWith n x cur = true` and `cur.Nodup`, then there exist
distinct `a, b ∈ cur` with `isSFMask n a b x = true`. -/
theorem hasSFWith_sound {n x : Nat} : ∀ {cur : List Nat}, cur.Nodup →
    hasSFWith n x cur = true →
      ∃ a ∈ cur, ∃ b ∈ cur, a ≠ b ∧ isSFMask n a b x = true
  | [], _, h => by simp [hasSFWith] at h
  | a :: rest, hnd, h => by
      simp only [hasSFWith, Bool.or_eq_true, List.any_eq_true] at h
      rw [List.nodup_cons] at hnd
      rcases h with ⟨b, hb, hsf⟩ | hrec
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb,
          fun heq => hnd.1 (heq ▸ hb), hsf⟩
      · obtain ⟨u, hu, v, hv, hne, hsf⟩ := hasSFWith_sound hnd.2 hrec
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, hne, hsf⟩

/-- Verified branch-and-bound decision procedure certifying that every `3`-sunflower-free subset of
`cur ∪ rem` containing `cur` has cardinality at most `bound`. -/
def sfBoundOk (n bound : Nat) : List Nat → List Nat → Bool
  | [], cur => cur.length ≤ bound
  | x :: rest, cur =>
      if cur.length + (x :: rest).length ≤ bound then true
      else
        sfBoundOk n bound rest cur &&
        (hasSFWith n x cur || sfBoundOk n bound rest (x :: cur))

/-- Soundness of `sfBoundOk`: whenever `sfBoundOk n bound rem cur = true`, every `3`-sunflower-free
bitmask finset `T` containing `cur` and contained in `cur ∪ rem` satisfies `T.card ≤ bound`. -/
theorem sfBoundOk_sound {n bound : Nat} :
    ∀ (rem cur : List Nat),
      cur.Nodup → rem.Nodup → (∀ y ∈ cur, y ∉ rem) →
      sfBoundOk n bound rem cur = true →
      ∀ (T : Finset Nat),
        (∀ y ∈ cur, y ∈ T) →
        (∀ y ∈ T, y ∈ cur ∨ y ∈ rem) →
        (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → isSFMask n a b c = false) →
        T.card ≤ bound
  | [], cur, hcur_nd, _, _, hok, T, _, hcov, _ => by
      simp only [sfBoundOk, decide_eq_true_eq] at hok
      have hsub : T ⊆ cur.toFinset := fun y hy => by
        rcases hcov y hy with h | h
        · exact List.mem_toFinset.mpr h
        · cases h
      calc T.card ≤ cur.toFinset.card := Finset.card_le_card hsub
        _ ≤ cur.length := List.toFinset_card_le cur
        _ ≤ bound := hok
  | x :: rest, cur, hcur_nd, hrem_nd, hdisj, hok, T, hcur_sub, hcov, hfree => by
      dsimp only [sfBoundOk] at hok
      by_cases htriv : cur.length + (x :: rest).length ≤ bound
      · have hsub : T ⊆ (cur ++ (x :: rest)).toFinset := fun y hy => by
          rw [List.mem_toFinset, List.mem_append]; exact hcov y hy
        calc T.card ≤ (cur ++ (x :: rest)).toFinset.card := Finset.card_le_card hsub
          _ ≤ (cur ++ (x :: rest)).length := List.toFinset_card_le _
          _ = cur.length + (x :: rest).length := List.length_append
          _ ≤ bound := htriv
      · simp only [htriv, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hok
        rw [List.nodup_cons] at hrem_nd
        have hdisj_rest : ∀ y ∈ cur, y ∉ rest := fun y hy hmem =>
          hdisj y hy (List.mem_cons_of_mem _ hmem)
        by_cases hxT : x ∈ T
        · rcases hok.2 with hsf | hrec
          · obtain ⟨a, ha, b, hb, hab, hmask⟩ := hasSFWith_sound hcur_nd hsf
            have hax : a ≠ x := fun heq => hdisj a ha (heq ▸ List.mem_cons_self)
            have hbx : b ≠ x := fun heq => hdisj b hb (heq ▸ List.mem_cons_self)
            have hfalse := hfree a (hcur_sub a ha) b (hcur_sub b hb) x hxT hab hax hbx
            rw [hmask] at hfalse; cases hfalse
          · have hx_not_cur : x ∉ cur := fun hxc => hdisj x hxc List.mem_cons_self
            refine sfBoundOk_sound rest (x :: cur) (List.nodup_cons.mpr ⟨hx_not_cur, hcur_nd⟩)
              hrem_nd.2 ?_ hrec T ?_ ?_ hfree
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hyc
              · exact hrem_nd.1
              · exact hdisj_rest y hyc
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hyc
              · exact hxT
              · exact hcur_sub y hyc
            · intro y hy
              rcases hcov y hy with hyc | hyr
              · left; exact List.mem_cons_of_mem _ hyc
              · rcases List.mem_cons.mp hyr with rfl | hyrest
                · left; exact List.mem_cons_self
                · right; exact hyrest
        · refine sfBoundOk_sound rest cur hcur_nd hrem_nd.2 hdisj_rest hok.1 T hcur_sub ?_ hfree
          intro y hy
          rcases hcov y hy with hyc | hyr
          · left; exact hyc
          · rcases List.mem_cons.mp hyr with rfl | hyrest
            · exact absurd hy hxT
            · right; exact hyrest

/-- Corollary lifting `sfBoundOk` directly to `IsThreeSunflowerFree` set families on `Fin n`. -/
theorem card_le_of_sfBoundOk {n bound : Nat}
    (hok : sfBoundOk n bound (List.range (2 ^ n)) [] = true)
    (ℱ : Finset (Finset (Fin n))) (hfree : IsThreeSunflowerFree ℱ) :
    ℱ.card ≤ bound := by
  let T : Finset Nat := ℱ.image setToMask
  have hcard : T.card = ℱ.card :=
    Finset.card_image_of_injective ℱ setToMask_injective
  rw [← hcard]
  refine sfBoundOk_sound (List.range (2 ^ n)) [] List.nodup_nil List.nodup_range
    (by simp) hok T (by simp) ?_ ?_
  · intro y hy
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hy
    right; exact List.mem_range.mpr (setToMask_lt A)
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hc
    cases hval : isSFMask n (setToMask A) (setToMask B) (setToMask C) with
    | false => rfl
    | true =>
        have hsf := (isSFMask_setToMask_iff A B C).mp hval
        exact absurd ⟨fun e => hab (congrArg setToMask e),
          fun e => hac (congrArg setToMask e),
          fun e => hbc (congrArg setToMask e), hsf.1, hsf.2⟩ (hfree A hA B hB C hC)

/-- Helper: decode a bitmask `m : Nat` into a subset of `Fin n`. -/
def maskToSet (n m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => (m / 2 ^ i.val) % 2 = 1)

/-- Decoding and re-encoding a bitmask `< 2ⁿ` is the identity. -/
theorem setToMask_maskToSet {n m : Nat} (hm : m < 2 ^ n) :
    setToMask (maskToSet n m) = m := by
  have hnat : ∀ k a b : Nat, a < 2 ^ k → b < 2 ^ k →
      (∀ i < k, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
    intro k
    induction k with
    | zero => intro a b ha hb _; omega
    | succ k ih =>
        intro a b ha hb hbits
        have h0 := hbits 0 (Nat.zero_lt_succ k)
        simp only [pow_zero, Nat.div_one] at h0
        have ha2 : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
        have hb2 : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
        have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) ha2 hb2 fun i hi => by
          have hi1 := hbits (i + 1) (Nat.succ_lt_succ hi)
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi1
          exact hi1
        omega
  refine hnat n _ m (setToMask_lt _) hm fun i hi => ?_
  rw [setToMask_bit (maskToSet n m) ⟨i, hi⟩]
  simp only [maskToSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmod : (m / 2 ^ i) % 2 = 0 ∨ (m / 2 ^ i) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

/-- Helper: a list of distinct bitmasks `< 2ⁿ` with no `3`-sunflower lifts to a `3`-sunflower-free
`Finset (Finset (Fin n))` of the exact same cardinality. -/
theorem exists_sfFree_of_maskList {n : Nat} (L : List Nat)
    (hnd : L.Nodup)
    (hlt : ∀ m ∈ L, m < 2 ^ n)
    (hfree : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → isSFMask n a b c = false) :
    ∃ ℱ : Finset (Finset (Fin n)), IsThreeSunflowerFree ℱ ∧ ℱ.card = L.length := by
  let ℱ : Finset (Finset (Fin n)) := L.toFinset.image (maskToSet n)
  have hinj : Set.InjOn (maskToSet n) (L.toFinset : Set Nat) := by
    intro a ha b hb heq
    have haL := List.mem_toFinset.mp ha
    have hbL := List.mem_toFinset.mp hb
    have := congrArg setToMask heq
    rwa [setToMask_maskToSet (hlt a haL), setToMask_maskToSet (hlt b hbL)] at this
  refine ⟨ℱ, ?_, ?_⟩
  · intro A hA B hB C hC hsf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    have haL := List.mem_toFinset.mp ha
    have hbL := List.mem_toFinset.mp hb
    have hcL := List.mem_toFinset.mp hc
    have htrue := (isSFMask_setToMask_iff (maskToSet n a) (maskToSet n b) (maskToSet n c)).mpr
      ⟨hsf.2.2.2.1, hsf.2.2.2.2⟩
    rw [setToMask_maskToSet (hlt a haL), setToMask_maskToSet (hlt b hbL),
        setToMask_maskToSet (hlt c hcL)] at htrue
    have hfalse := hfree a haL b hbL c hcL
      (fun e => hsf.1 (congrArg (maskToSet n) e))
      (fun e => hsf.2.1 (congrArg (maskToSet n) e))
      (fun e => hsf.2.2.1 (congrArg (maskToSet n) e))
    rw [htrue] at hfalse; cases hfalse
  · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]

/-- Exact `3`-sunflower-free maximum on `𝒫(Fin 1)`: `max = 2`. -/
theorem sunflower3_max_dim1 :
    (∃ ℱ : Finset (Finset (Fin 1)), IsThreeSunflowerFree ℱ ∧ ℱ.card = 2) ∧
      (∀ ℱ : Finset (Finset (Fin 1)), IsThreeSunflowerFree ℱ → ℱ.card ≤ 2) := by
  refine ⟨?_, card_le_of_sfBoundOk (by decide)⟩
  exact exists_sfFree_of_maskList [0, 1] (by decide) (by decide) (by decide)

/-- Exact `3`-sunflower-free maximum on `𝒫(Fin 2)`: `max = 3`. -/
theorem sunflower3_max_dim2 :
    (∃ ℱ : Finset (Finset (Fin 2)), IsThreeSunflowerFree ℱ ∧ ℱ.card = 3) ∧
      (∀ ℱ : Finset (Finset (Fin 2)), IsThreeSunflowerFree ℱ → ℱ.card ≤ 3) := by
  refine ⟨?_, card_le_of_sfBoundOk (by decide)⟩
  exact exists_sfFree_of_maskList [0, 1, 3] (by decide) (by decide) (by decide)

/-- Exact `3`-sunflower-free maximum on `𝒫(Fin 3)`: `max = 5`. -/
theorem sunflower3_max_dim3 :
    (∃ ℱ : Finset (Finset (Fin 3)), IsThreeSunflowerFree ℱ ∧ ℱ.card = 5) ∧
      (∀ ℱ : Finset (Finset (Fin 3)), IsThreeSunflowerFree ℱ → ℱ.card ≤ 5) := by
  refine ⟨?_, card_le_of_sfBoundOk (by decide)⟩
  exact exists_sfFree_of_maskList [0, 3, 5, 6, 7] (by decide) (by decide) (by decide)

/-- Exact `3`-sunflower-free maximum on `𝒫(Fin 4)`: `max = 8`. -/
theorem sunflower3_max_dim4 :
    (∃ ℱ : Finset (Finset (Fin 4)), IsThreeSunflowerFree ℱ ∧ ℱ.card = 8) ∧
      (∀ ℱ : Finset (Finset (Fin 4)), IsThreeSunflowerFree ℱ → ℱ.card ≤ 8) := by
  refine ⟨?_, card_le_of_sfBoundOk (by decide)⟩
  exact exists_sfFree_of_maskList [0, 3, 5, 6, 11, 13, 14, 15] (by decide) (by decide) (by decide)

/-! ## Section 3: Naslund (2020) `k`-Right Corners via Partition Rank -/

/-- Standard coordinate dot product on `Fin n → F`. -/
def vecDot {F : Type*} [CommSemiring F] {n : Nat} (u v : Fin n → F) : F :=
  ∑ r : Fin n, u r * v r

/-- A `k`-right corner in `Fⁿ` is an injective `(k + 1)`-tuple `x : Fin (k + 1) → (Fin n → F)`
whose `k` legs `x i - x 0` (`1 ≤ i ≤ k`) are pairwise orthogonal under `vecDot`. -/
def IsKRightCorner {F : Type*} [CommRing F] {n : Nat} (k : Nat)
    (x : Fin (k + 1) → (Fin n → F)) : Prop :=
  Function.Injective x ∧
    ∀ i j : Fin (k + 1), 0 < i.val → i.val < j.val → vecDot (x i - x 0) (x j - x 0) = 0

/-- A subset `A ⊆ Fⁿ` is `k`-right-corner-free if it contains no `k`-right corner. -/
def IsKRightCornerFree {F : Type*} [CommRing F] {n : Nat} (k : Nat)
    (A : Finset (Fin n → F)) : Prop :=
  ∀ x : Fin (k + 1) → (Fin n → F), (∀ i, x i ∈ A) → ¬ IsKRightCorner k x

/-- All unordered pairs `(i, j)` with `i < j` in `Fin m` (the edge set of `K_m`). -/
def upperPairs (m : Nat) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

/-- Cardinality of `upperPairs m`: `m * (m - 1) / 2`. -/
theorem card_upperPairs (m : Nat) : (upperPairs m).card = m * (m - 1) / 2 := by
  have h2 : 2 * (upperPairs m).card = m * (m - 1) := by
    let lower : Finset (Fin m × Fin m) := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)
    let diag : Finset (Fin m × Fin m) := Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)
    have hlow_card : lower.card = (upperPairs m).card := by
      refine Finset.card_nbij Prod.swap ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro a _ b _ h; exact Prod.swap_injective h
      · intro p hp
        exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          Prod.swap_swap p⟩
    have hdiag_card : diag.card = m := by
      have hbi : diag = Finset.univ.image (fun i : Fin m => (i, i)) := by
        ext ⟨a, b⟩
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; exact ⟨a, h.symm ▸ rfl⟩
        · rintro ⟨i, hi⟩; cases hi; rfl
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
    have hunion : (Finset.univ : Finset (Fin m × Fin m)) = upperPairs m ∪ lower ∪ diag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, upperPairs, lower, diag, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · left; left; exact h
      · right; exact h
      · left; right; exact h
    have hd1 : Disjoint (upperPairs m) lower := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (upperPairs m ∪ lower) diag := by
      rw [Finset.disjoint_left]; intro p h12 h3
      have heq := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact ne_of_lt (Finset.mem_filter.mp h1).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp h2).2 heq
    have htot := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hlow_card, hdiag_card] at htot
    cases m with
    | zero => simp at htot; omega
    | succ m' =>
        simp only [Nat.add_sub_cancel]
        have : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by ring
        omega
  omega

/-- Undirected connectivity equivalence relation on `Fin m` generated by an edge set `E`. -/
def graphRel {m : Nat} (E : Finset (Fin m × Fin m)) : Fin m → Fin m → Prop :=
  Relation.EqvGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E)

/-- Setoid of connected components of `(Fin m, E)`. -/
def graphSetoid {m : Nat} (E : Finset (Fin m × Fin m)) : Setoid (Fin m) :=
  ⟨graphRel E, Relation.EqvGen.is_equivalence _⟩

/-- Number of connected components of the graph `(Fin m, E)`. -/
noncomputable def compCount (m : Nat) (E : Finset (Fin m × Fin m)) : Nat := by
  let _ : DecidableRel (graphSetoid E).r := Classical.decRel _
  exact Fintype.card (Quotient (graphSetoid E))

/-- An edge set `E` on `Fin m` is connected iff every two vertices lie in the same `graphRel E`
component. -/
def IsConnectedEdges {m : Nat} (E : Finset (Fin m × Fin m)) : Prop :=
  ∀ u v : Fin m, graphRel E u v

/-- For `m ≥ 1`, `compCount m E = 1` iff `IsConnectedEdges E`. -/
theorem compCount_eq_one_iff {m : Nat} (hm : 0 < m) (E : Finset (Fin m × Fin m)) :
    compCount m E = 1 ↔ IsConnectedEdges E := by
  classical
  dsimp only [compCount, IsConnectedEdges]
  have : Nonempty (Quotient (graphSetoid E)) := ⟨Quotient.mk (graphSetoid E) ⟨0, hm⟩⟩
  rw [Fintype.card_eq_one_iff_nonempty_unique]
  constructor
  · rintro ⟨huniq⟩ u v
    exact Quotient.exact (huniq.uniq _ |>.trans (huniq.uniq _).symm)
  · intro hall
    refine ⟨⟨⟨Quotient.mk (graphSetoid E) ⟨0, hm⟩⟩, fun q => ?_⟩⟩
    refine Quotient.inductionOn q fun u => Quotient.sound (hall u ⟨0, hm⟩)

/-- For any `m ≥ 1`, a function `f : Fin m → β` is constant along every edge of `E` iff it is
constant on every `graphRel E` equivalence class. -/
theorem edge_const_iff_graphRel {m : Nat} {β : Type*} (E : Finset (Fin m × Fin m))
    (f : Fin m → β) :
    (∀ e ∈ E, f e.1 = f e.2) ↔ (∀ u v : Fin m, graphRel E u v → f u = f v) := by
  constructor
  · intro hE u v huv
    induction huv with
    | rel a b hab =>
        rcases hab with h | h
        · exact hE (a, b) h
        · exact (hE (b, a) h).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hrel e he
    exact hrel e.1 e.2 (Relation.EqvGen.rel _ _ (Or.inl he))

/-- The number of functions `f : Fin m → Fin t` constant along every edge of `E` equals
`t ^ compCount m E`. -/
theorem card_edge_const_eq_pow {m t : Nat} (E : Finset (Fin m × Fin m)) :
    Fintype.card {f : Fin m → Fin t // ∀ e ∈ E, f e.1 = f e.2} = t ^ compCount m E := by
  classical
  let e : {f : Fin m → Fin t // ∀ e ∈ E, f e.1 = f e.2} ≃ (Quotient (graphSetoid E) → Fin t) :=
    { toFun := fun f => Quotient.lift f.1 (fun u v huv =>
        (edge_const_iff_graphRel E f.1).mp f.2 u v huv)
      invFun := fun g => ⟨fun u => g (Quotient.mk (graphSetoid E) u), fun ed hed =>
        congrArg g (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hed)))⟩
      left_inv := fun f => by ext u; rfl
      right_inv := fun g => by
        funext q
        refine Quotient.inductionOn q fun u => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  rfl

/-- **Chromatic-Polynomial Connected-Graph Sign Sum:**
For every `k : Nat`, the alternating sum of `(-1)^|E|` over all connected spanning subgraphs
`E ⊆ E(K_{k+1})` equals `(-1)^k * k!`. -/
theorem connected_graph_sign_sum (k : Nat) :
    ∑ E ∈ (upperPairs (k + 1)).powerset.filter (fun E => compCount (k + 1) E = 1),
        (-1 : ℤ) ^ E.card =
      (-1 : ℤ) ^ k * (k.factorial : ℤ) := by
  let m := k + 1
  let P : Polynomial ℤ := ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (i : ℤ))
  let Q : Polynomial ℤ :=
    ∑ E ∈ (upperPairs m).powerset,
      Polynomial.C ((-1 : ℤ) ^ E.card) * Polynomial.X ^ (compCount m E)
  -- For every `t ≥ m`, `P.eval t = Q.eval t` since both count injective maps `Fin m ↪ Fin t`.
  have heval_eq : ∀ t : Nat, m ≤ t → P.eval (t : ℤ) = Q.eval (t : ℤ) := by
    intro t ht
    have hP : P.eval (t : ℤ) = (Fintype.card (Fin m ↪ Fin t) : ℤ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
          Nat.descFactorial_eq_prod_range]
      dsimp only [P]
      rw [Polynomial.eval_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hilt : i < m := Finset.mem_range.mp hi
      have hile : i ≤ t := by omega
      simp [Polynomial.eval_sub, Polynomial.eval_X, Nat.cast_sub hile]
    have hQ : Q.eval (t : ℤ) = (Fintype.card (Fin m ↪ Fin t) : ℤ) := by
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum]
      have hterm : ∀ E ∈ (upperPairs m).powerset,
          (Polynomial.C ((-1 : ℤ) ^ E.card) * Polynomial.X ^ compCount m E).eval (t : ℤ) =
            ∑ f : Fin m → Fin t,
              if ∀ e ∈ E, f e.1 = f e.2 then (-1 : ℤ) ^ E.card else 0 := by
        intro E _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hcard : (Finset.univ.filter (fun f : Fin m → Fin t => ∀ e ∈ E, f e.1 = f e.2)).card =
            Fintype.card {f : Fin m → Fin t // ∀ e ∈ E, f e.1 = f e.2} := by
          rw [Fintype.card_subtype]
        rw [hcard, card_edge_const_eq_pow E]
        push_cast; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ f : Fin m → Fin t,
          (∑ E ∈ (upperPairs m).powerset,
            if ∀ e ∈ E, f e.1 = f e.2 then (-1 : ℤ) ^ E.card else 0) =
            if Function.Injective f then (1 : ℤ) else 0 := by
        intro f
        have hprod : ∏ e ∈ upperPairs m, (1 + (if f e.1 = f e.2 then (-1 : ℤ) else 0)) =
            ∑ E ∈ (upperPairs m).powerset,
              if ∀ e ∈ E, f e.1 = f e.2 then (-1 : ℤ) ^ E.card else 0 := by
          rw [Finset.prod_one_add]
          refine Finset.sum_congr rfl fun E _ => ?_
          by_cases hE : ∀ e ∈ E, f e.1 = f e.2
          · rw [ite_eq_left_iff.mpr (fun h => absurd hE h)]
            calc ∏ e ∈ E, (if f e.1 = f e.2 then (-1 : ℤ) else 0)
                = ∏ _e ∈ E, (-1 : ℤ) := Finset.prod_congr rfl fun e he => by simp [hE e he]
              _ = (-1 : ℤ) ^ E.card := Finset.prod_const _
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hE)]
            push Not at hE
            obtain ⟨e, heE, hne⟩ := hE
            exact Finset.prod_eq_zero heE (by simp [hne])
        rw [← hprod]
        by_cases hinj : Function.Injective f
        · rw [ite_eq_left_iff.mpr (fun h => absurd hinj h)]
          refine Finset.prod_eq_one fun e he => ?_
          have hlt := (Finset.mem_filter.mp he).2
          have hne : f e.1 ≠ f e.2 := fun h => ne_of_lt hlt (hinj h)
          simp [hne]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hinj)]
          have hex : ∃ e ∈ upperPairs m, f e.1 = f e.2 := by
            unfold Function.Injective at hinj
            push Not at hinj
            obtain ⟨a, b, hab, hne⟩ := hinj
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hab⟩
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hab.symm⟩
          obtain ⟨e, he, hfe⟩ := hex
          exact Finset.prod_eq_zero he (by simp [hfe])
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_inj :
          (Finset.univ.filter (fun f : Fin m → Fin t => Function.Injective f)).card =
            Fintype.card (Fin m ↪ Fin t) := by
        let e : {f : Fin m → Fin t // Function.Injective f} ≃ (Fin m ↪ Fin t) :=
          { toFun := fun f => ⟨f.1, f.2⟩
            invFun := fun f => ⟨f.1, f.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.card_congr e, Fintype.card_subtype]
      exact_mod_cast hcard_inj
    rw [hP, hQ]
  -- Two polynomials in `ℤ[X]` agreeing on all integers `t ≥ m` are identically equal.
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    let N := (P - Q).natDegree + 1
    let S : Finset ℤ := (Finset.range N).image (fun r : Nat => ((m + r : Nat) : ℤ))
    have hScard : S.card = N := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
            have hab : m + a = m + b := by exact_mod_cast h
            omega),
          Finset.card_range]
    have hSsub : S ⊆ (P - Q).roots.toFinset := by
      intro z hz
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, heval_eq (m + r) (by omega), sub_self]
    have hle : N ≤ (P - Q).natDegree := by
      calc N = S.card := hScard.symm
        _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hSsub
        _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  -- Compare the coefficient of `X^1` on both sides!
  have hcoeff1 := congrArg (fun R : Polynomial ℤ => R.coeff 1) hPQ
  have hP1 : P.coeff 1 = (-1 : ℤ) ^ k * (k.factorial : ℤ) := by
    dsimp only [P, m]
    have hsplit : ∏ i ∈ Finset.range (k + 1), (Polynomial.X - Polynomial.C (i : ℤ)) =
        Polynomial.X * ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C ((i + 1 : Nat) : ℤ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, map_zero, sub_zero, mul_comm]
    rw [hsplit, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    have hfac : ∀ j : Nat,
        ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C ((i + 1 : Nat) : ℤ)).eval 0 =
          (-1 : ℤ) ^ j * (j.factorial : ℤ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          rw [Finset.prod_range_succ, ih, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, Nat.factorial_succ]
          push_cast; ring
    exact hfac k
  have hQ1 : Q.coeff 1 =
      ∑ E ∈ (upperPairs m).powerset.filter (fun E => compCount m E = 1), (-1 : ℤ) ^ E.card := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hterm : ∀ E : Finset (Fin m × Fin m),
        (-1 : ℤ) ^ E.card * (if 1 = compCount m E then 1 else 0) =
          if compCount m E = 1 then (-1 : ℤ) ^ E.card else 0 := fun E => by
      by_cases h : compCount m E = 1
      · simp [h]
      · have h' : 1 ≠ compCount m E := Ne.symm h
        simp [h, h']
    simp_rw [hterm]
    rw [Finset.sum_filter]
  rw [hP1, hQ1] at hcoeff1
  exact hcoeff1.symm

/-- Reduce a nonnegative exponent `e : Nat` modulo `q - 1` into `Fin q` (for `2 ≤ q`) without
increasing the exponent, preserving `a ^ e = a ^ (reduceExp q e).val` over `𝔽_q`. -/
def reduceExp (q : Nat) (hq : 2 ≤ q) (e : Nat) : Fin q :=
  if h : e < q then ⟨e, h⟩
  else reduceExp q hq (e - (q - 1))
termination_by e
decreasing_by omega

/-- `reduceExp` never increases the exponent. -/
theorem reduceExp_le (q : Nat) (hq : 2 ≤ q) (e : Nat) : (reduceExp q hq e).val ≤ e := by
  unfold reduceExp
  split_ifs with h
  · exact le_rfl
  · exact (reduceExp_le q hq (e - (q - 1))).trans (Nat.sub_le e (q - 1))
termination_by e
decreasing_by omega

/-- Over any finite field `F` of size `q`, `a ^ e = a ^ (reduceExp q e).val`. -/
theorem pow_reduceExp {F : Type*} [Field F] [Fintype F] (a : F) (e : Nat) :
    a ^ e = a ^ (reduceExp (Fintype.card F) Fintype.one_lt_card e).val := by
  unfold reduceExp
  split_ifs with h
  · rfl
  · have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hstep : a ^ e = a ^ (e - (Fintype.card F - 1)) := by
      have he : e = (e - Fintype.card F) + Fintype.card F := by omega
      have he2 : e - (Fintype.card F - 1) = (e - Fintype.card F) + 1 := by omega
      rw [he2, pow_add, pow_one]
      conv_lhs => rw [he, pow_add, FiniteField.pow_card]
    rw [hstep]
    exact pow_reduceExp a (e - (Fintype.card F - 1))
termination_by e
decreasing_by
  have _hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  omega

/-- Helper predicate: a tensor `P : (Fin m → Fin n → F) → F` expands as a polynomial of total
degree at most `d` in the single vector coordinate `x i₀ ∈ Fⁿ` whose coefficients depend only on
the complementary modes `Sᶜ`. -/
def IsPolyInCoordOfDeg {F : Type*} [Field F] [Fintype F] {m n : Nat}
    (S : Finset (Fin m)) (i₀ : Fin m) (d : Nat) (P : (Fin m → Fin n → F) → F) : Prop :=
  ∃ c : (Fin n → Fin (Fintype.card F)) → (Fin m → Fin n → F) → F,
    (∀ e, DependsOnlyOn (c e) Sᶜ) ∧
    (∀ e, d < (∑ r : Fin n, (e r).val) → ∀ x, c e x = 0) ∧
    (∀ x, P x = ∑ e : Fin n → Fin (Fintype.card F),
      c e x * ∏ r : Fin n, (x i₀ r) ^ (e r).val)

/-- Monotonicity of `IsPolyInCoordOfDeg` in the degree bound `d`. -/
theorem isPolyInCoordOfDeg_mono {F : Type*} [Field F] [Fintype F] {m n d₁ d₂ : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} {P : (Fin m → Fin n → F) → F}
    (hd : d₁ ≤ d₂) (hP : IsPolyInCoordOfDeg S i₀ d₁ P) :
    IsPolyInCoordOfDeg S i₀ d₂ P := by
  obtain ⟨c, hdep, hdeg, heq⟩ := hP
  exact ⟨c, hdep, fun e hgt => hdeg e (lt_of_le_of_lt hd hgt), heq⟩

/-- Any function depending only on `Sᶜ` has degree `0` in `x i₀`. -/
theorem isPolyInCoordOfDeg_of_dependsOnlyOn {F : Type*} [Field F] [Fintype F] {m n : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} {P : (Fin m → Fin n → F) → F}
    (hdep : DependsOnlyOn P Sᶜ) :
    IsPolyInCoordOfDeg S i₀ 0 P := by
  classical
  let e0 : Fin n → Fin (Fintype.card F) := fun _ => ⟨0, Fintype.card_pos⟩
  refine ⟨fun e x => if e = e0 then P x else 0, ?_, ?_, ?_⟩
  · intro e x y hxy
    by_cases he : e = e0
    · simp only [he, ↓reduceIte]; exact hdep x y hxy
    · simp only [he, ↓reduceIte]
  · intro e hgt x
    have hne : e ≠ e0 := by
      intro he; subst he; simp [e0] at hgt
    simp only [hne, ↓reduceIte]
  · intro x
    rw [Finset.sum_eq_single e0]
    · simp [e0]
    · intro e _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ e0) h

/-- A single coordinate `x i₀ r` has degree `1` in `x i₀`. -/
theorem isPolyInCoordOfDeg_coord {F : Type*} [Field F] [Fintype F] {m n : Nat}
    (S : Finset (Fin m)) (i₀ : Fin m) (r₀ : Fin n) :
    IsPolyInCoordOfDeg S i₀ 1 (fun x : Fin m → Fin n → F => x i₀ r₀) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let er : Fin n → Fin (Fintype.card F) :=
    fun r => if r = r₀ then ⟨1, hq⟩ else ⟨0, Fintype.card_pos⟩
  refine ⟨fun e _ => if e = er then (1 : F) else 0, ?_, ?_, ?_⟩
  · intro e _ _ _; rfl
  · intro e hgt _
    have hne : e ≠ er := by
      intro he; subst he
      have hsum : ∑ r : Fin n, (er r).val = 1 := by
        rw [Finset.sum_eq_single r₀]
        · simp [er]
        · intro r _ hr; simp [er, hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      omega
    simp only [hne, ↓reduceIte]
  · intro x
    rw [Finset.sum_eq_single er]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.prod_eq_single r₀]
      · simp [er]
      · intro r _ hr; simp [er, hr]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · intro e _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ er) h

/-- Closure of `IsPolyInCoordOfDeg` under addition. -/
theorem isPolyInCoordOfDeg_add {F : Type*} [Field F] [Fintype F] {m n d : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} {P Q : (Fin m → Fin n → F) → F}
    (hP : IsPolyInCoordOfDeg S i₀ d P) (hQ : IsPolyInCoordOfDeg S i₀ d Q) :
    IsPolyInCoordOfDeg S i₀ d (fun x => P x + Q x) := by
  obtain ⟨c₁, hdep₁, hdeg₁, heq₁⟩ := hP
  obtain ⟨c₂, hdep₂, hdeg₂, heq₂⟩ := hQ
  refine ⟨fun e x => c₁ e x + c₂ e x, ?_, ?_, ?_⟩
  · intro e x y hxy; dsimp only; rw [hdep₁ e x y hxy, hdep₂ e x y hxy]
  · intro e hgt x; dsimp only; rw [hdeg₁ e hgt x, hdeg₂ e hgt x, add_zero]
  · intro x
    dsimp only
    rw [heq₁ x, heq₂ x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring

/-- Closure of `IsPolyInCoordOfDeg` under subtraction. -/
theorem isPolyInCoordOfDeg_sub {F : Type*} [Field F] [Fintype F] {m n d : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} {P Q : (Fin m → Fin n → F) → F}
    (hP : IsPolyInCoordOfDeg S i₀ d P) (hQ : IsPolyInCoordOfDeg S i₀ d Q) :
    IsPolyInCoordOfDeg S i₀ d (fun x => P x - Q x) := by
  obtain ⟨c₁, hdep₁, hdeg₁, heq₁⟩ := hP
  obtain ⟨c₂, hdep₂, hdeg₂, heq₂⟩ := hQ
  refine ⟨fun e x => c₁ e x - c₂ e x, ?_, ?_, ?_⟩
  · intro e x y hxy; dsimp only; rw [hdep₁ e x y hxy, hdep₂ e x y hxy]
  · intro e hgt x; dsimp only; rw [hdeg₁ e hgt x, hdeg₂ e hgt x, sub_zero]
  · intro x
    dsimp only
    rw [heq₁ x, heq₂ x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring

/-- Closure of `IsPolyInCoordOfDeg` under multiplication (degrees add, exponents reduced via
`reduceExp`). -/
theorem isPolyInCoordOfDeg_mul {F : Type*} [Field F] [Fintype F] {m n d₁ d₂ : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} {P Q : (Fin m → Fin n → F) → F}
    (hP : IsPolyInCoordOfDeg S i₀ d₁ P) (hQ : IsPolyInCoordOfDeg S i₀ d₂ Q) :
    IsPolyInCoordOfDeg S i₀ (d₁ + d₂) (fun x => P x * Q x) := by
  classical
  obtain ⟨c₁, hdep₁, hdeg₁, heq₁⟩ := hP
  obtain ⟨c₂, hdep₂, hdeg₂, heq₂⟩ := hQ
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let addRed : (Fin n → Fin q) → (Fin n → Fin q) → (Fin n → Fin q) :=
    fun e₁ e₂ r => reduceExp q hq ((e₁ r).val + (e₂ r).val)
  let c : (Fin n → Fin q) → (Fin m → Fin n → F) → F :=
    fun e x => ∑ p : (Fin n → Fin q) × (Fin n → Fin q),
      if addRed p.1 p.2 = e then c₁ p.1 x * c₂ p.2 x else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro e x y hxy
    dsimp only [c]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [hdep₁ p.1 x y hxy, hdep₂ p.2 x y hxy]
    · rfl
  · intro e hgt x
    dsimp only [c]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hred
    · have hle : ∑ r : Fin n, (e r).val ≤
          (∑ r : Fin n, (p.1 r).val) + (∑ r : Fin n, (p.2 r).val) := by
        rw [← hred, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun r _ => reduceExp_le q hq ((p.1 r).val + (p.2 r).val)
      by_cases h1 : d₁ < ∑ r : Fin n, (p.1 r).val
      · rw [hdeg₁ p.1 h1 x, zero_mul]
      · have h2 : d₂ < ∑ r : Fin n, (p.2 r).val := by omega
        rw [hdeg₂ p.2 h2 x, mul_zero]
    · rfl
  · intro x
    dsimp only
    rw [heq₁ x, heq₂ x, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    have hpart : ∀ p : (Fin n → Fin q) × (Fin n → Fin q),
        (c₁ p.1 x * ∏ r : Fin n, (x i₀ r) ^ (p.1 r).val) *
          (c₂ p.2 x * ∏ r : Fin n, (x i₀ r) ^ (p.2 r).val) =
          (c₁ p.1 x * c₂ p.2 x) * ∏ r : Fin n, (x i₀ r) ^ (addRed p.1 p.2 r).val := by
      intro p
      have hprod : (∏ r : Fin n, (x i₀ r) ^ (p.1 r).val) *
          (∏ r : Fin n, (x i₀ r) ^ (p.2 r).val) =
          ∏ r : Fin n, (x i₀ r) ^ (addRed p.1 p.2 r).val := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← pow_add]
        exact pow_reduceExp (x i₀ r) ((p.1 r).val + (p.2 r).val)
      calc (c₁ p.1 x * ∏ r : Fin n, (x i₀ r) ^ (p.1 r).val) *
              (c₂ p.2 x * ∏ r : Fin n, (x i₀ r) ^ (p.2 r).val)
          = (c₁ p.1 x * c₂ p.2 x) *
              ((∏ r : Fin n, (x i₀ r) ^ (p.1 r).val) *
                (∏ r : Fin n, (x i₀ r) ^ (p.2 r).val)) := by ring
        _ = (c₁ p.1 x * c₂ p.2 x) * ∏ r : Fin n, (x i₀ r) ^ (addRed p.1 p.2 r).val := by
              rw [hprod]
    simp_rw [hpart]
    dsimp only [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (addRed p.1 p.2)]
    · simp
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Closure of `IsPolyInCoordOfDeg` under finite sums. -/
theorem isPolyInCoordOfDeg_sum {F ι : Type*} [Field F] [Fintype F] {m n d : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} (t : Finset ι) (P : ι → (Fin m → Fin n → F) → F)
    (hP : ∀ a ∈ t, IsPolyInCoordOfDeg S i₀ d (P a)) :
    IsPolyInCoordOfDeg S i₀ d (fun x => ∑ a ∈ t, P a x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using isPolyInCoordOfDeg_mono (Nat.zero_le d)
        (isPolyInCoordOfDeg_of_dependsOnlyOn (S := S) (i₀ := i₀) (P := fun _ => (0 : F))
          (fun _ _ _ => rfl))
  | insert a s ha ih =>
      have h1 := hP a (Finset.mem_insert_self a s)
      have h2 := ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
      simpa [Finset.sum_insert ha] using isPolyInCoordOfDeg_add h1 h2

/-- Closure of `IsPolyInCoordOfDeg` under powers. -/
theorem isPolyInCoordOfDeg_pow {F : Type*} [Field F] [Fintype F] {m n d : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} {P : (Fin m → Fin n → F) → F}
    (hP : IsPolyInCoordOfDeg S i₀ d P) (r : Nat) :
    IsPolyInCoordOfDeg S i₀ (r * d) (fun x => (P x) ^ r) := by
  induction r with
  | zero =>
      simpa using isPolyInCoordOfDeg_of_dependsOnlyOn (S := S) (i₀ := i₀) (P := fun _ => (1 : F))
        (fun _ _ _ => rfl)
  | succ r ih =>
      have hmul := isPolyInCoordOfDeg_mul ih hP
      have hdeg : r * d + d = (r + 1) * d := by ring
      rw [hdeg] at hmul
      simpa [pow_succ] using hmul

/-- Closure of `IsPolyInCoordOfDeg` under finite products. -/
theorem isPolyInCoordOfDeg_prod {F ι : Type*} [Field F] [Fintype F] {m n d : Nat}
    {S : Finset (Fin m)} {i₀ : Fin m} (t : Finset ι) (P : ι → (Fin m → Fin n → F) → F)
    (hP : ∀ a ∈ t, IsPolyInCoordOfDeg S i₀ d (P a)) :
    IsPolyInCoordOfDeg S i₀ (t.card * d) (fun x => ∏ a ∈ t, P a x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using isPolyInCoordOfDeg_of_dependsOnlyOn (S := S) (i₀ := i₀) (P := fun _ => (1 : F))
        (fun _ _ _ => rfl)
  | insert a s ha ih =>
      have h1 := hP a (Finset.mem_insert_self a s)
      have h2 := ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
      have hmul := isPolyInCoordOfDeg_mul h1 h2
      have hdeg : d + s.card * d = (insert a s).card * d := by
        rw [Finset.card_insert_of_notMem ha]; ring
      rw [hdeg] at hmul
      simpa [Finset.prod_insert ha] using hmul

/-- Finite-sum subadditivity of `partitionRank`. -/
theorem partitionRank_sum_le {F α ι : Type*} [CommSemiring F] [Fintype α] [DecidableEq α]
    {k : Nat} (hk : 2 ≤ k) (s : Finset ι) (T : ι → KTensor F k α) :
    partitionRank hk (fun x => ∑ a ∈ s, T a x) ≤ ∑ a ∈ s, partitionRank hk (T a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun x : Fin k → α => ∑ a ∈ (∅ : Finset ι), T a x) = (0 : KTensor F k α) := by
        funext x; simp
      rw [h0, partitionRank_zero hk, Finset.sum_empty]
  | insert a s ha ih =>
      have hadd : (fun x : Fin k → α => ∑ b ∈ insert a s, T b x) =
          T a + (fun x => ∑ b ∈ s, T b x) := by
        funext x; simp [Finset.sum_insert ha, Pi.add_apply]
      rw [hadd, Finset.sum_insert ha]
      exact (partitionRank_add_le hk _ _).trans (Nat.add_le_add_left ih _)

/-- Stars-and-bars upper bound: the number of `n`-tuples in `(Fin q)ⁿ` of coordinate sum at most
`D` is bounded above by the polynomial-in-`n` binomial coefficient `Nat.choose (n + D) D`. -/
theorem egMonomialCount_le_choose (q n D : Nat) :
    egMonomialCount q n D ≤ Nat.choose (n + D) D := by
  have hhockey : ∀ a b : Nat, ∑ j ∈ Finset.range (b + 1), Nat.choose (a + j) j =
      Nat.choose (a + 1 + b) b := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
        have h2 : a + (b + 1) = a + 1 + b := by omega
        rw [h1, h2, Nat.choose_succ_succ]
  induction n generalizing D with
  | zero =>
      cases q with
      | zero =>
          dsimp only [egMonomialCount, boundedExps]
          simp [Nat.choose_self]
      | succ q' =>
          dsimp only [egMonomialCount, boundedExps]
          have hcard : (Finset.univ.filter (fun e : Fin 0 → Fin (q' + 1) =>
              ∑ i : Fin 0, (e i).val ≤ D)).card ≤ 1 := by
            calc _ ≤ (Finset.univ : Finset (Fin 0 → Fin (q' + 1))).card :=
                  Finset.card_filter_le _ _
              _ = 1 := by simp
          simp only [Nat.zero_add, Nat.choose_self]
          exact hcard
  | succ n ih =>
      cases q with
      | zero =>
          have hempty : boundedExps 0 (n + 1) D = ∅ := by
            ext e; exact (Fin.elim0 (e ⟨0, Nat.zero_lt_succ n⟩))
          simp [egMonomialCount, hempty]
      | succ q' =>
          let slice : Nat → Finset (Fin (n + 1) → Fin (q' + 1)) :=
            fun r => (boundedExps (q' + 1) (n + 1) D).filter (fun e => (e (Fin.last n)).val = r)
          have hcov : boundedExps (q' + 1) (n + 1) D ⊆
              (Finset.range (D + 1)).biUnion slice := by
            intro e he
            rw [Finset.mem_biUnion]
            have hsum := (Finset.mem_filter.mp he).2
            have hlast : (e (Fin.last n)).val ≤ D := by
              rw [Fin.sum_univ_castSucc] at hsum; omega
            exact ⟨(e (Fin.last n)).val, Finset.mem_range.mpr (by omega),
              Finset.mem_filter.mpr ⟨he, rfl⟩⟩
          have hslice_le : ∀ r ∈ Finset.range (D + 1),
              (slice r).card ≤ egMonomialCount (q' + 1) n (D - r) := by
            intro r _
            let proj : (Fin (n + 1) → Fin (q' + 1)) → (Fin n → Fin (q' + 1)) :=
              fun e i => e i.castSucc
            have hinj : Set.InjOn proj (slice r : Set _) := by
              intro e₁ h₁ e₂ h₂ hEq
              have hr₁ := (Finset.mem_filter.mp h₁).2
              have hr₂ := (Finset.mem_filter.mp h₂).2
              funext i
              refine Fin.lastCases ?_ ?_ i
              · exact Fin.ext (hr₁.trans hr₂.symm)
              · intro j; exact congrFun hEq j
            have himg : (slice r).image proj ⊆ boundedExps (q' + 1) n (D - r) := by
              intro g hg
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hg
              have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              have hr := (Finset.mem_filter.mp he).2
              rw [Fin.sum_univ_castSucc, hr] at hsum
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [proj]; omega⟩
            calc (slice r).card = ((slice r).image proj).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (boundedExps (q' + 1) n (D - r)).card := Finset.card_le_card himg
          calc egMonomialCount (q' + 1) (n + 1) D
              ≤ ((Finset.range (D + 1)).biUnion slice).card := Finset.card_le_card hcov
            _ ≤ ∑ r ∈ Finset.range (D + 1), (slice r).card := Finset.card_biUnion_le
            _ ≤ ∑ r ∈ Finset.range (D + 1), Nat.choose (n + (D - r)) (D - r) :=
                Finset.sum_le_sum fun r hr => (hslice_le r hr).trans (ih (D - r))
            _ = ∑ j ∈ Finset.range (D + 1), Nat.choose (n + j) j := by
                refine Finset.sum_nbij (fun r => D - r) ?_ ?_ ?_ ?_
                · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
                · intro a ha b hb h
                  dsimp only at h
                  have ha' := Finset.mem_range.mp ha
                  have hb' := Finset.mem_range.mp hb
                  omega
                · intro j hj
                  have hj' := Finset.mem_range.mp hj
                  exact ⟨D - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
                · intro _ _; rfl
            _ = Nat.choose (n + 1 + D) D := hhockey n D

/-- **Naslund (2020) `k`-Right-Corner Partition-Rank Theorem (`doi:10.1016/j.jcta.2019.105190`):**
Let `k ≥ 2`, let `F` be a finite field of cardinality `q` with `(k! : F) ≠ 0` (i.e., `char F > k`),
and let `A ⊆ Fⁿ` contain no `k`-right corner. Then
`A.card ≤ 2 ^ (k * (k + 1) / 2) * egMonomialCount q n (k * (k - 1) * (q - 1))`. -/
theorem naslund_kRightCorner_partitionRank_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : Nat} (hk : 2 ≤ k) (hchar : (k.factorial : F) ≠ 0)
    (A : Finset (Fin n → F)) (hfree : IsKRightCornerFree k A) :
    A.card ≤ 2 ^ (k * (k + 1) / 2) *
      egMonomialCount (Fintype.card F) n (k * (k - 1) * (Fintype.card F - 1)) := by
  classical
  let m := k + 1
  have hm2 : 2 ≤ m := by omega
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let D := k * (k - 1) * (q - 1)
  -- Pairs of leg indices `(i, j)` with `1 ≤ i < j ≤ k`.
  let legPairs : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => 0 < p.1.val ∧ p.1.val < p.2.val)
  have hleg_card : legPairs.card ≤ k * (k - 1) / 2 := by
    have hinj : legPairs.card ≤ (upperPairs k).card := by
      let emb : Fin m × Fin m → Fin k × Fin k := fun p =>
        if h : 0 < p.1.val ∧ p.1.val < p.2.val then
          (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)
      have hto : legPairs.image emb ⊆ upperPairs k := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        have hp' := (Finset.mem_filter.mp hp).2
        simp only [emb, hp', and_self, ↓reduceDIte, upperPairs, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.lt_def]
        omega
      have hinjOn : Set.InjOn emb (legPairs : Set _) := by
        intro p hp r hr hEq
        have hp' := (Finset.mem_filter.mp hp).2
        have hr' := (Finset.mem_filter.mp hr).2
        simp only [emb, hp', hr', and_self, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      calc legPairs.card = (legPairs.image emb).card := (Finset.card_image_of_injOn hinjOn).symm
        _ ≤ (upperPairs k).card := Finset.card_le_card hto
    exact hinj.trans (card_upperPairs k).le
  -- Orthogonality indicator polynomial `F_orth` on `(Fin m → Fin n → F)` (value `1` iff all legs
  -- are pairwise orthogonal; `0` otherwise).
  let Forth : (Fin m → Fin n → F) → F := fun x =>
    ∏ p ∈ legPairs, (1 - (vecDot (x p.1 - x 0) (x p.2 - x 0)) ^ (q - 1))
  -- Edge equality indicator for a subset `E ⊆ upperPairs m` on `A`.
  let deltaE : Finset (Fin m × Fin m) → KTensor F m A := fun E x =>
    if ∀ e ∈ E, x e.1 = x e.2 then (1 : F) else 0
  let termE : Finset (Fin m × Fin m) → KTensor F m A := fun E x =>
    ((-1 : F) ^ E.card) * deltaE E x * Forth (fun i => (x i).1)
  -- Step 1: Inclusion–exclusion identity `∑_{E ⊆ E(K_m)} termE E x = 0` identically on `A^m`.
  have hsum_zero : ∀ x : Fin m → A, ∑ E ∈ (upperPairs m).powerset, termE E x = 0 := by
    intro x
    have hH : (∏ e ∈ upperPairs m, (1 + (if x e.1 = x e.2 then (-1 : F) else 0))) *
        Forth (fun i => (x i).1) = ∑ E ∈ (upperPairs m).powerset, termE E x := by
      rw [Finset.prod_one_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => ?_
      dsimp only [termE, deltaE]
      by_cases hE : ∀ e ∈ E, x e.1 = x e.2
      · rw [ite_eq_left_iff.mpr (fun h => absurd hE h), mul_one]
        congr 1
        calc ∏ e ∈ E, (if x e.1 = x e.2 then (-1 : F) else 0)
            = ∏ _e ∈ E, (-1 : F) := Finset.prod_congr rfl fun e he => by simp [hE e he]
          _ = (-1 : F) ^ E.card := Finset.prod_const _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hE), mul_zero, zero_mul]
        push Not at hE
        obtain ⟨e, heE, hne⟩ := hE
        rw [Finset.prod_eq_zero heE (by simp [hne]), zero_mul]
    rw [← hH]
    by_cases hinj : Function.Injective x
    · -- All `m` points in `A` are distinct, so by `hfree`, some pair of legs is non-orthogonal!
      have hnot : ¬ IsKRightCorner k (fun i => (x i).1) :=
        hfree (fun i => (x i).1) (fun i => (x i).2)
      have hinj_val : Function.Injective (fun i => (x i).1) := fun a b h =>
        hinj (Subtype.ext h)
      have hnonorth : ∃ p ∈ legPairs, vecDot ((x p.1).1 - (x 0).1) ((x p.2).1 - (x 0).1) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hnot
        exact ⟨hinj_val, fun i j hi hij =>
          hall (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hij⟩)⟩
      obtain ⟨p, hp, hne⟩ := hnonorth
      have hF0 : Forth (fun i => (x i).1) = 0 := by
        dsimp only [Forth, q]
        refine Finset.prod_eq_zero hp ?_
        rw [FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]
      rw [hF0, mul_zero]
    · -- Some `a < b` has `x a = x b`, so the `H` factor vanishes!
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      have hex : ∃ e ∈ upperPairs m, x e.1 = x e.2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hab⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hab.symm⟩
      obtain ⟨e, he, hxe⟩ := hex
      rw [Finset.prod_eq_zero he (by simp [hxe]), zero_mul]
  -- Step 2: Split `powerset` into connected (`compCount = 1`) and disconnected (`compCount ≠ 1`).
  let connSet := (upperPairs m).powerset.filter (fun E => compCount m E = 1)
  let discSet := (upperPairs m).powerset.filter (fun E => compCount m E ≠ 1)
  have hForth_diag : ∀ a : A, Forth (fun _ => a.1) = 1 := by
    intro a
    dsimp only [Forth]
    refine Finset.prod_eq_one fun p _ => ?_
    have hdot : vecDot (a.1 - a.1) (a.1 - a.1) = 0 := by
      simp [vecDot, sub_self]
    rw [hdot, zero_pow (by omega : q - 1 ≠ 0), sub_zero]
  let cConn : F := (-1 : F) ^ k * (k.factorial : F)
  have hcConn_ne : cConn ≠ 0 := by
    dsimp only [cConn]
    refine mul_ne_zero (pow_ne_zero k (by norm_num : (-1 : F) ≠ 0)) hchar
  have hm1 : 1 ≤ m := by omega
  have hconn_eq : ∀ x : Fin m → A,
      ∑ E ∈ connSet, termE E x =
        cConn * diagTensor hm1 (Finset.univ : Finset A) (fun _ : A => (1 : F)) x := by
    intro x
    have hterm_conn : ∀ E ∈ connSet,
        termE E x = ((-1 : F) ^ E.card) *
          diagTensor hm1 (Finset.univ : Finset A) (fun _ : A => (1 : F)) x := by
      intro E hE
      have hconn : IsConnectedEdges E :=
        (compCount_eq_one_iff (by omega : 0 < m) E).mp (Finset.mem_filter.mp hE).2
      dsimp only [termE, deltaE, diagTensor]
      by_cases hconst : ∀ i j : Fin m, x i = x j
      · have hEall : ∀ e ∈ E, x e.1 = x e.2 := fun e _ => hconst e.1 e.2
        have hx0 : (fun i : Fin m => (x i).1) = (fun _ : Fin m => (x ⟨0, by omega⟩).1) := by
          funext i; exact congrArg Subtype.val (hconst i ⟨0, by omega⟩)
        have hdiag_cond : x ⟨0, hm1⟩ ∈ (Finset.univ : Finset A) ∧ ∀ i : Fin m, x i = x ⟨0, hm1⟩ :=
          ⟨Finset.mem_univ _, fun i => hconst i ⟨0, hm1⟩⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hEall h),
            ite_eq_left_iff.mpr (fun h => absurd hdiag_cond h),
            mul_one, hx0, hForth_diag, mul_one]
      · have hEnot : ¬ ∀ e ∈ E, x e.1 = x e.2 := by
          intro hEall
          apply hconst
          intro i j
          exact (edge_const_iff_graphRel E x).mp hEall i j (hconn i j)
        have hconst0 : ¬ (x ⟨0, hm1⟩ ∈ (Finset.univ : Finset A) ∧ ∀ i : Fin m, x i = x ⟨0, hm1⟩) :=
          fun h => hconst fun i j => (h.2 i).trans (h.2 j).symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hEnot),
            ite_eq_right_iff.mpr (fun h => absurd h hconst0),
            mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm_conn, ← Finset.sum_mul]
    congr 1
    have hZ := congrArg (Int.cast (R := F)) (connected_graph_sign_sum k)
    push_cast at hZ
    exact hZ
  -- Step 3: Bound `partitionRank (termE E) ≤ egMonomialCount q n D` for every disconnected `E`.
  have hdisc_pr : ∀ E ∈ discSet,
      partitionRank hm2 (termE E) ≤ egMonomialCount q n D := by
    intro E hE
    have hne1 : compCount m E ≠ 1 := (Finset.mem_filter.mp hE).2
    have hnotconn : ¬ IsConnectedEdges E := fun hc =>
      hne1 ((compCount_eq_one_iff (by omega : 0 < m) E).mpr hc)
    let i0 : Fin m := ⟨0, by omega⟩
    let S : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => graphRel E i0 v)
    have hi0S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
    have hSne : S.Nonempty := ⟨i0, hi0S⟩
    have hScne : Sᶜ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnotconn
      intro u v
      have hu : u ∈ S := by
        by_contra h; exact Finset.notMem_empty u (hempty ▸ Finset.mem_compl.mpr h)
      have hv : v ∈ S := by
        by_contra h; exact Finset.notMem_empty v (hempty ▸ Finset.mem_compl.mpr h)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mp hv).2
    -- Split `E` into edges inside `S` and edges inside `Sᶜ` (no edge crosses the cut!).
    let E_S : Finset (Fin m × Fin m) := E.filter (fun e => e.1 ∈ S)
    let E_Sc : Finset (Fin m × Fin m) := E.filter (fun e => e.1 ∉ S)
    have hno_cross : ∀ e ∈ E, (e.1 ∈ S ↔ e.2 ∈ S) := by
      intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1; exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ (Or.inl he))
      · intro h2; exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.rel _ _ (Or.inr he))
    -- Filtered leg pairs `(i, j)` with BOTH `i ∉ S` and `j ∉ S`.
    let outLegs : Finset (Fin m × Fin m) := legPairs.filter (fun p => p.1 ∉ S ∧ p.2 ∉ S)
    let ForthOut : (Fin m → Fin n → F) → F := fun x =>
      ∏ p ∈ outLegs, (1 - (vecDot (x p.1 - x 0) (x p.2 - x 0)) ^ (q - 1))
    -- When `deltaE E_S x = 1`, every `i ∈ S` satisfies `x i = x 0`, so `Forth = ForthOut`!
    have hForth_eq_out : ∀ x : Fin m → A, (∀ e ∈ E_S, x e.1 = x e.2) →
        Forth (fun i => (x i).1) = ForthOut (fun i => (x i).1) := by
      intro x hES
      have hrelS : ∀ v ∈ S, x i0 = x v := by
        intro v hv
        have hrel := (Finset.mem_filter.mp hv).2
        -- Every step in a path from `i0` stays inside `S`, so uses only edges of `E_S`!
        have hstep : ∀ a b : Fin m, graphRel E a b → a ∈ S → x a = x b := by
          intro a b hab
          induction hab with
          | rel u w huw =>
              intro huS
              rcases huw with h | h
              · exact hES (u, w) (Finset.mem_filter.mpr ⟨h, huS⟩)
              · have hwS : w ∈ S := (hno_cross (w, u) h).mpr huS
                exact (hES (w, u) (Finset.mem_filter.mpr ⟨h, hwS⟩)).symm
          | refl _ => intro _; rfl
          | symm u w huw ih =>
              intro hwS
              have huS : u ∈ S := by
                have h0w := (Finset.mem_filter.mp hwS).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Relation.EqvGen.trans _ _ _ h0w (Relation.EqvGen.symm _ _ huw)⟩
              exact (ih huS).symm
          | trans u w z huw hwz ih1 ih2 =>
              intro huS
              have hwS : w ∈ S := by
                have h0u := (Finset.mem_filter.mp huS).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Relation.EqvGen.trans _ _ _ h0u huw⟩
              exact (ih1 huS).trans (ih2 hwS)
        exact hstep i0 v hrel hi0S
      dsimp only [Forth, ForthOut]
      rw [← Finset.prod_filter_mul_prod_filter_not legPairs (fun p => p.1 ∉ S ∧ p.2 ∉ S)]
      have hin1 : ∏ p ∈ legPairs.filter (fun p => ¬ (p.1 ∉ S ∧ p.2 ∉ S)),
          (1 - (vecDot ((x p.1).1 - (x 0).1) ((x p.2).1 - (x 0).1)) ^ (q - 1)) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        have hnot := (Finset.mem_filter.mp hp).2
        have hor : p.1 ∈ S ∨ p.2 ∈ S := by
          by_contra h; push Not at h; exact hnot h
        have hdot0 : vecDot ((x p.1).1 - (x 0).1) ((x p.2).1 - (x 0).1) = 0 := by
          rcases hor with h1 | h2
          · have heq : x p.1 = x 0 := (hrelS p.1 h1).symm
            rw [heq, sub_self]; simp [vecDot]
          · have heq : x p.2 = x 0 := (hrelS p.2 h2).symm
            rw [heq, sub_self]; simp [vecDot]
        rw [hdot0, zero_pow (by omega : q - 1 ≠ 0), sub_zero]
      rw [hin1, mul_one]
    -- Show `ForthOut` is a polynomial of degree `≤ D` in `x 0` with `Sᶜ`-dependent coefficients!
    have hpoly : IsPolyInCoordOfDeg S (0 : Fin m) D ForthOut := by
      have hfac : ∀ p ∈ outLegs,
          IsPolyInCoordOfDeg S (0 : Fin m) (2 * (q - 1))
            (fun x : Fin m → Fin n → F => 1 - (vecDot (x p.1 - x 0) (x p.2 - x 0)) ^ (q - 1)) := by
        intro p hp
        have hp1 : p.1 ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp hp).2.1
        have hp2 : p.2 ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp hp).2.2
        have hdot_deg : IsPolyInCoordOfDeg S (0 : Fin m) 2
            (fun x : Fin m → Fin n → F => vecDot (x p.1 - x 0) (x p.2 - x 0)) := by
          refine isPolyInCoordOfDeg_sum (Finset.univ : Finset (Fin n))
            (fun r x => (x p.1 r - x 0 r) * (x p.2 r - x 0 r)) fun r _ => ?_
          have h1 : IsPolyInCoordOfDeg S (0 : Fin m) 1
              (fun x : Fin m → Fin n → F => x p.1 r - x 0 r) :=
            isPolyInCoordOfDeg_sub
              (isPolyInCoordOfDeg_mono (Nat.zero_le 1)
                (isPolyInCoordOfDeg_of_dependsOnlyOn (fun x y hxy => by rw [hxy p.1 hp1])))
              (isPolyInCoordOfDeg_coord S 0 r)
          have h2 : IsPolyInCoordOfDeg S (0 : Fin m) 1
              (fun x : Fin m → Fin n → F => x p.2 r - x 0 r) :=
            isPolyInCoordOfDeg_sub
              (isPolyInCoordOfDeg_mono (Nat.zero_le 1)
                (isPolyInCoordOfDeg_of_dependsOnlyOn (fun x y hxy => by rw [hxy p.2 hp2])))
              (isPolyInCoordOfDeg_coord S 0 r)
          exact isPolyInCoordOfDeg_mul h1 h2
        have hpow_deg : IsPolyInCoordOfDeg S (0 : Fin m) (2 * (q - 1))
            (fun x : Fin m → Fin n → F => (vecDot (x p.1 - x 0) (x p.2 - x 0)) ^ (q - 1)) := by
          simpa [mul_comm] using isPolyInCoordOfDeg_pow hdot_deg (q - 1)
        exact isPolyInCoordOfDeg_sub
          (isPolyInCoordOfDeg_mono (Nat.zero_le _)
            (isPolyInCoordOfDeg_of_dependsOnlyOn (fun _ _ _ => rfl)))
          hpow_deg
      have hprod_deg := isPolyInCoordOfDeg_prod outLegs
        (fun p x => 1 - (vecDot (x p.1 - x 0) (x p.2 - x 0)) ^ (q - 1)) hfac
      have hcard_out : outLegs.card * (2 * (q - 1)) ≤ D := by
        have h1 : outLegs.card ≤ k * (k - 1) / 2 :=
          (Finset.card_filter_le _ _).trans hleg_card
        have h2 : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
        calc outLegs.card * (2 * (q - 1))
            = (2 * outLegs.card) * (q - 1) := by ring
          _ ≤ (2 * (k * (k - 1) / 2)) * (q - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
          _ ≤ (k * (k - 1)) * (q - 1) := Nat.mul_le_mul_right _ h2
      exact isPolyInCoordOfDeg_mono hcard_out hprod_deg
    obtain ⟨c, hdep, hdeg, heq⟩ := hpoly
    -- Express `termE E` as a sum of `egMonomialCount q n D` partition tensors along cut `(S, Sᶜ)`!
    let B : Finset (Fin n → Fin q) := boundedExps q n D
    let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let partTerm : (Fin n → Fin q) → KTensor F m A := fun e x =>
      (((-1 : F) ^ E.card) * deltaE E_S x * ∏ r : Fin n, ((x 0).1 r) ^ (e r).val) *
        (deltaE E_Sc x * c e (fun i => (x i).1))
    have hterm_eq : termE E = ∑ i : Fin B.card, partTerm (eB i).1 := by
      funext x
      rw [Finset.sum_apply,
          Fintype.sum_equiv eB (fun i => partTerm (eB i).1 x) (fun e => partTerm e.1 x) (fun _ => rfl),
          Finset.sum_coe_sort B (fun e => partTerm e x)]
      have hdelta_split : deltaE E x = deltaE E_S x * deltaE E_Sc x := by
        dsimp only [deltaE, E_S, E_Sc]
        by_cases h1 : ∀ e ∈ E, x e.1 = x e.2
        · have hS : ∀ e ∈ E.filter (fun e => e.1 ∈ S), x e.1 = x e.2 :=
            fun e he => h1 e (Finset.mem_filter.mp he).1
          have hSc : ∀ e ∈ E.filter (fun e => e.1 ∉ S), x e.1 = x e.2 :=
            fun e he => h1 e (Finset.mem_filter.mp he).1
          rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
              ite_eq_left_iff.mpr (fun h => absurd hS h),
              ite_eq_left_iff.mpr (fun h => absurd hSc h), mul_one]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
          push Not at h1
          obtain ⟨e, he, hne⟩ := h1
          by_cases heS : e.1 ∈ S
          · have hnotS : ¬ ∀ e ∈ E.filter (fun e => e.1 ∈ S), x e.1 = x e.2 :=
              fun hall => hne (hall e (Finset.mem_filter.mpr ⟨he, heS⟩))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnotS), zero_mul]
          · have hnotSc : ¬ ∀ e ∈ E.filter (fun e => e.1 ∉ S), x e.1 = x e.2 :=
              fun hall => hne (hall e (Finset.mem_filter.mpr ⟨he, heS⟩))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnotSc), mul_zero]
      dsimp only [termE]
      rw [hdelta_split]
      by_cases hES : ∀ e ∈ E_S, x e.1 = x e.2
      · rw [hForth_eq_out x hES, heq (fun i => (x i).1)]
        have hhi : ∑ e ∈ Finset.univ.filter (fun e : Fin n → Fin q => ¬ ∑ r : Fin n, (e r).val ≤ D),
            c e (fun i => (x i).1) * ∏ r : Fin n, ((x 0).1 r) ^ (e r).val = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hgt : D < ∑ r : Fin n, (e r).val := by
            have := (Finset.mem_filter.mp he).2; omega
          rw [hdeg e hgt (fun i => (x i).1), zero_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun e : Fin n → Fin q => ∑ r : Fin n, (e r).val ≤ D), hhi, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [partTerm]; ring
      · have h0 : deltaE E_S x = 0 := by
          dsimp only [deltaE]; exact ite_eq_right_iff.mpr (fun h => absurd h hES)
        simp only [h0, zero_mul, mul_zero]
        symm
        exact Finset.sum_eq_zero fun e _ => by simp [partTerm, h0]
    change partitionRank hm2 (termE E) ≤ B.card
    rw [partitionRank_le_iff]
    refine ⟨fun i => partTerm (eB i).1, ?_, hterm_eq⟩
    intro i
    refine ⟨S, hSne, hScne,
      (fun x => ((-1 : F) ^ E.card) * deltaE E_S x * ∏ r : Fin n, ((x 0).1 r) ^ ((eB i).1 r).val),
      (fun x => deltaE E_Sc x * c (eB i).1 (fun j => (x j).1)), ?_, ?_, fun _ => rfl⟩
    · intro x y hxy
      have h0 : x 0 = y 0 := hxy 0 hi0S
      have hES_eq : deltaE E_S x = deltaE E_S y := by
        dsimp only [deltaE]
        have hiff : (∀ e ∈ E_S, x e.1 = x e.2) ↔ (∀ e ∈ E_S, y e.1 = y e.2) := by
          refine forall₂_congr fun e he => ?_
          have heE := (Finset.mem_filter.mp he).1
          have h1S := (Finset.mem_filter.mp he).2
          have h2S := (hno_cross e heE).mp h1S
          rw [hxy e.1 h1S, hxy e.2 h2S]
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      dsimp only
      rw [hES_eq, h0]
    · intro x y hxy
      have hESc_eq : deltaE E_Sc x = deltaE E_Sc y := by
        dsimp only [deltaE]
        have hiff : (∀ e ∈ E_Sc, x e.1 = x e.2) ↔ (∀ e ∈ E_Sc, y e.1 = y e.2) := by
          refine forall₂_congr fun e he => ?_
          have heE := (Finset.mem_filter.mp he).1
          have h1Sc : e.1 ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp he).2
          have h2Sc : e.2 ∈ Sᶜ := Finset.mem_compl.mpr (fun h2 =>
            (Finset.mem_filter.mp he).2 ((hno_cross e heE).mpr h2))
          rw [hxy e.1 h1Sc, hxy e.2 h2Sc]
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      have hc_eq : c (eB i).1 (fun j => (x j).1) = c (eB i).1 (fun j => (y j).1) :=
        hdep (eB i).1 _ _ (fun j hj => congrArg Subtype.val (hxy j hj))
      dsimp only
      rw [hESc_eq, hc_eq]
  -- Step 4: Combine Tao–Naslund diagonal partition rank with subadditivity over `discSet`.
  have hdiag_eq : cConn • diagTensor hm1 (Finset.univ : Finset A) (fun _ : A => (1 : F)) =
      (-1 : F) • (fun x => ∑ E ∈ discSet, termE E x) := by
    funext x
    have hsplit := Finset.sum_filter_add_sum_filter_not (upperPairs m).powerset
      (fun E => compCount m E = 1) (f := fun E => termE E x)
    have htot := hsum_zero x
    rw [← hsplit] at htot
    change (∑ E ∈ connSet, termE E x) + (∑ E ∈ discSet, termE E x) = 0 at htot
    rw [hconn_eq x] at htot
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination htot
  have hpr_lhs : partitionRank hm2
      (cConn • diagTensor hm1 (Finset.univ : Finset A) (fun _ : A => (1 : F))) = A.card := by
    rw [partitionRank_smul_eq hm2 hcConn_ne,
        partitionRank_diagTensor_eq_card hm2 (Finset.univ : Finset A) (fun _ : A => (1 : F))
          (fun _ _ => one_ne_zero),
        Finset.card_univ, Fintype.card_coe]
  have hdisc_card : discSet.card ≤ 2 ^ (k * (k + 1) / 2) := by
    calc discSet.card ≤ (upperPairs m).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ (upperPairs m).card := Finset.card_powerset _
      _ = 2 ^ (k * (k + 1) / 2) := by
          rw [card_upperPairs m]; dsimp only [m]; simp [Nat.mul_comm]
  calc A.card = partitionRank hm2
        (cConn • diagTensor hm1 (Finset.univ : Finset A) (fun _ : A => (1 : F))) :=
        hpr_lhs.symm
    _ = partitionRank hm2 ((-1 : F) • (fun x => ∑ E ∈ discSet, termE E x)) := by rw [hdiag_eq]
    _ ≤ partitionRank hm2 (fun x => ∑ E ∈ discSet, termE E x) := partitionRank_smul_le hm2 _ _
    _ ≤ ∑ E ∈ discSet, partitionRank hm2 (termE E) := partitionRank_sum_le hm2 discSet termE
    _ ≤ ∑ _E ∈ discSet, egMonomialCount q n D := Finset.sum_le_sum fun E hE => hdisc_pr E hE
    _ = discSet.card * egMonomialCount q n D := by simp
    _ ≤ 2 ^ (k * (k + 1) / 2) * egMonomialCount q n D := Nat.mul_le_mul_right _ hdisc_card

/-- **Naslund (2020) Polynomial-in-`n` Corollary:**
For `k ≥ 2` and `(k! : F) ≠ 0`, every `k`-right-corner-free `A ⊆ Fⁿ` has cardinality bounded by
a polynomial in `n` of degree `D = k (k - 1) (|F| - 1)`:
`A.card ≤ 2 ^ (k * (k + 1) / 2) * Nat.choose (n + D) D`. -/
theorem naslund_kRightCorner_poly_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : Nat} (hk : 2 ≤ k) (hchar : (k.factorial : F) ≠ 0)
    (A : Finset (Fin n → F)) (hfree : IsKRightCornerFree k A) :
    A.card ≤ 2 ^ (k * (k + 1) / 2) *
      Nat.choose (n + k * (k - 1) * (Fintype.card F - 1)) (k * (k - 1) * (Fintype.card F - 1)) :=
  (naslund_kRightCorner_partitionRank_bound hk hchar A hfree).trans
    (Nat.mul_le_mul_left _ (egMonomialCount_le_choose (Fintype.card F) n _))

/-- **Concrete `k = 2` (Right-Angle-Free) Specialization:**
Over any odd-characteristic finite field `F` (`(2 : F) ≠ 0`), every right-angle-free set `A ⊆ Fⁿ`
satisfies `A.card ≤ 8 * egMonomialCount |F| n (2 * (|F| - 1)) ≤ 8 * C(n + 2(|F|-1), 2(|F|-1))`. -/
theorem naslund_rightAngle_free_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar2 : (2 : F) ≠ 0) {n : Nat}
    (A : Finset (Fin n → F)) (hfree : IsKRightCornerFree 2 A) :
    A.card ≤ 8 * egMonomialCount (Fintype.card F) n (2 * (Fintype.card F - 1)) ∧
      A.card ≤ 8 * Nat.choose (n + 2 * (Fintype.card F - 1)) (2 * (Fintype.card F - 1)) := by
  have hfac2 : ((Nat.factorial 2 : Nat) : F) ≠ 0 := by simpa using hchar2
  have h1 := naslund_kRightCorner_partitionRank_bound (k := 2) le_rfl hfac2 A hfree
  have h2 := naslund_kRightCorner_poly_bound (k := 2) le_rfl hfac2 A hfree
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! ## Section 4: Alon–Shpilka–Umans (2013) Conditional Sunflower & `ω = 2` Barrier -/

/-- A **Strong Uniquely Solvable Puzzle (Strong USP)** of width `k` (Cohn–Kleinberg–Szegedy–Umans
2005; Alon–Shpilka–Umans 2013, `doi:10.1007/s00037-013-0060-1`) is a subset `U ⊆ (Fin k → Fin 3)`
such that for every triple `(u, v, w) ∈ U³` that is not constant (`¬ (u = v ∧ v = w)`), there
exists a coordinate `i : Fin k` where *exactly two* of the three events `u i = 0`, `v i = 1`,
`w i = 2` hold. -/
def IsStrongUSP {k : Nat} (U : Finset (Fin k → Fin 3)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, ¬ (u = v ∧ v = w) →
    ∃ i : Fin k,
      (if u i = 0 then (1 : Nat) else 0) +
      (if v i = 1 then (1 : Nat) else 0) +
      (if w i = 2 then (1 : Nat) else 0) = 2

/-- A **Tri-Colored `3`-Sunflower-Free** family of partitions of `Fin k`: a finite family of triples
`(A_t, B_t, C_t)` of subsets of `Fin k` that pairwise partition `Fin k` (`A_t, B_t, C_t` cover
`Fin k` disjointly) and satisfy that for every non-constant triple of indices `(r, s, t)`, some
coordinate `i : Fin k` lies in *exactly two* of `A_r, B_s, C_t`. -/
def IsTriColoredSunflowerFree {k : Nat}
    (ℱ : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k))) : Prop :=
  (∀ t ∈ ℱ, ∀ i : Fin k,
    (if i ∈ t.1 then (1 : Nat) else 0) +
    (if i ∈ t.2.1 then (1 : Nat) else 0) +
    (if i ∈ t.2.2 then (1 : Nat) else 0) = 1) ∧
  (∀ r ∈ ℱ, ∀ s ∈ ℱ, ∀ t ∈ ℱ, ¬ (r = s ∧ s = t) →
    ∃ i : Fin k,
      (if i ∈ r.1 then (1 : Nat) else 0) +
      (if i ∈ s.2.1 then (1 : Nat) else 0) +
      (if i ∈ t.2.2 then (1 : Nat) else 0) = 2)

/-- Every Strong USP `U ⊆ (Fin k → Fin 3)` induces a tri-colored `3`-sunflower-free family of the
exact same cardinality by taking the `0`-, `1`-, and `2`-support sets of each row. -/
theorem strongUSP_to_triColoredSunflowerFree {k : Nat} (U : Finset (Fin k → Fin 3))
    (hU : IsStrongUSP U) :
    ∃ ℱ : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k)),
      IsTriColoredSunflowerFree ℱ ∧ ℱ.card = U.card := by
  let encode : (Fin k → Fin 3) → Finset (Fin k) × Finset (Fin k) × Finset (Fin k) :=
    fun u => (Finset.univ.filter (fun i => u i = 0),
              Finset.univ.filter (fun i => u i = 1),
              Finset.univ.filter (fun i => u i = 2))
  have hinj : Function.Injective encode := by
    intro u v hEq
    have h0 := congrArg Prod.fst hEq
    have h1 := congrArg (fun p => p.2.1) hEq
    funext i
    have hi0 : u i = 0 ↔ v i = 0 := by
      have := Finset.ext_iff.mp h0 i; simpa [encode] using this
    have hi1 : u i = 1 ↔ v i = 1 := by
      have := Finset.ext_iff.mp h1 i; simpa [encode] using this
    generalize hu : u i = a at hi0 hi1
    generalize hv : v i = b at hi0 hi1
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨U.image encode, ⟨?_, ?_⟩, Finset.card_image_of_injective U hinj⟩
  · intro t ht i
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    simp only [encode, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hu : u i = a
    fin_cases a <;> decide
  · intro r hr s hs t ht hnd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    have hnd' : ¬ (u = v ∧ v = w) := fun h =>
      hnd ⟨congrArg encode h.1, congrArg encode h.2⟩
    obtain ⟨i, hi⟩ := hU u hu v hv w hw hnd'
    exact ⟨i, by simpa [encode] using hi⟩

/-- **Unconditional Slice-Rank Capacity Bound for Strong USPs:**
Every Strong USP `U ⊆ (Fin k → Fin 3)` satisfies
`U.card ≤ 3 * binomSum k (k / 3)` and `(U.card : ℝ) ≤ 3 * (3 / 2^{2/3})^k`.
Notably, `3 / 2^{2/3}` is *also* the exact threshold capacity needed for the CKSU approach to
`ω = 2` (so slice rank sits right at the capacity threshold without refuting it). -/
theorem strongUSP_card_le_naslund_sawin {k : Nat} (U : Finset (Fin k → Fin 3))
    (hU : IsStrongUSP U) :
    U.card ≤ 3 * binomSum k (k / 3) ∧
      (U.card : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
  let ϕ₀ : U → Fin k → ℚ := fun u i => if u.1 i = 0 then 1 else 0
  let ϕ₁ : U → Fin k → ℚ := fun v i => if v.1 i = 1 then 1 else 0
  let ϕ₂ : U → Fin k → ℚ := fun w i => if w.1 i = 2 then 1 else 0
  let T : KTensor ℚ 3 U :=
    fun x => ∏ i : Fin k, (2 - (ϕ₀ (x 0) i + ϕ₁ (x 1) i + ϕ₂ (x 2) i))
  have hdiag : (∀ u : U, T (fun _ => u) ≠ 0) ∧
      (∀ x : Fin 3 → U, ¬ (x 0 = x 1 ∧ x 1 = x 2) → T x = 0) := by
    constructor
    · intro u
      have h1 : T (fun _ => u) = 1 := by
        dsimp only [T]
        refine Finset.prod_eq_one fun i _ => ?_
        dsimp only [ϕ₀, ϕ₁, ϕ₂]
        generalize hu : u.1 i = a
        fin_cases a <;> norm_num
      rw [h1]; exact one_ne_zero
    · intro x hnd
      dsimp only [T]
      rw [Finset.prod_eq_zero_iff]
      have hnd' : ¬ ((x 0).1 = (x 1).1 ∧ (x 1).1 = (x 2).1) := fun h =>
        hnd ⟨Subtype.ext h.1, Subtype.ext h.2⟩
      obtain ⟨i, hi⟩ := hU (x 0).1 (x 0).2 (x 1).1 (x 1).2 (x 2).1 (x 2).2 hnd'
      refine ⟨i, Finset.mem_univ i, ?_⟩
      dsimp only [ϕ₀, ϕ₁, ϕ₂]
      have hiQ : (if (x 0).1 i = 0 then (1 : ℚ) else 0) +
          (if (x 1).1 i = 1 then (1 : ℚ) else 0) +
          (if (x 2).1 i = 2 then (1 : ℚ) else 0) = 2 := by
        split_ifs at hi ⊢ <;> (try omega) <;> (try norm_num)
      linarith
  have hoff : ∀ x : Fin 3 → U, (∃ i j : Fin 3, x i ≠ x j) → T x = 0 := by
    rintro x ⟨i, j, hij⟩
    exact hdiag.2 x fun ⟨h01, h12⟩ => hij (by fin_cases i <;> fin_cases j <;> simp_all)
  have hsr_eq : sliceRank (by omega : 1 ≤ 3) T = U.card := by
    rw [(rank_eq_card_of_isDiagonal (by omega : 2 ≤ 3) T hdiag.1 hoff).2, Fintype.card_coe]
  have hsr_le : sliceRank (by omega : 1 ≤ 3) T ≤ 3 * binomSum k (k / 3) :=
    sliceRank_two_sub_sum3_prod_le k ϕ₀ ϕ₁ ϕ₂
  have h1 : U.card ≤ 3 * binomSum k (k / 3) := by omega
  refine ⟨h1, ?_⟩
  have h1R : (U.card : ℝ) ≤ 3 * (binomSum k (k / 3) : ℝ) := by exact_mod_cast h1
  exact h1R.trans (mul_le_mul_of_nonneg_left (binomSum_div_three_real_le k) (by norm_num))

/-- The CKSU/ASU threshold capacity base `3 / 2^{2/3} ≈ 1.88988`. -/
noncomputable def cksuCapacityBase : ℝ :=
  3 / (2 : ℝ) ^ ((2 : ℝ) / 3)

/-- The **Alon–Shpilka–Umans (2013) Multicolored Sunflower Conjecture** with strict base `c`
(`c < cksuCapacityBase`): there exists a constant `C > 0` such that every Strong USP (equivalently
tri-colored `3`-sunflower-free partition family) of width `k` has size at most `C · c^k`. -/
def MulticoloredSunflowerConjectureBelow (c : ℝ) : Prop :=
  0 < c ∧ c < cksuCapacityBase ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Nat) (U : Finset (Fin k → Fin 3)),
      IsStrongUSP U → (U.card : ℝ) ≤ C * c ^ k

/-- The **CKSU Full-Capacity Strong-USP Hypothesis**: for every `ε > 0` and every threshold `K`,
there exist `k ≥ K` and a Strong USP `U ⊆ (Fin k → Fin 3)` of size `> (3 / 2^{2/3} - ε)^k`. -/
def HasCKSUFullCapacityUSPs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : Nat, ∃ k : Nat, K ≤ k ∧
    ∃ U : Finset (Fin k → Fin 3), IsStrongUSP U ∧ (cksuCapacityBase - ε) ^ k < (U.card : ℝ)

/-- The **ASU `𝔽₃ⁿ` Large-Cap-Set Hypothesis** (existence of cap sets in `𝔽₃ⁿ` of size
`(3 - o(1))ⁿ`, which Alon–Shpilka–Umans noted would follow from one avenue toward `ω = 2` via
cyclic/abelian group embeddings). -/
def HasLargeF3CapSets : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
    ∃ A : Finset (Fin n → ZMod 3), IsCapSet A ∧ ((3 : ℝ) - ε) ^ n < (A.card : ℝ)

/-- Helper: if `0 < a < b` and `0 < C`, then `C * a^k ≤ b^k` for sufficiently large `k`. -/
private theorem exists_pow_dominates_const_mul {a b C : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → C * a ^ k ≤ b ^ k := by
  have hb : 0 < b := lt_trans ha hab
  have hr : 1 < b / a := (one_lt_div ha).mpr hab
  have hδ : 0 < b / a - 1 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (b / a - 1))
  refine ⟨K, fun k hk => ?_⟩
  have hbern : ∀ m : Nat, 1 + (m : ℝ) * (b / a - 1) ≤ (b / a) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : (1 + (m : ℝ) * (b / a - 1)) * (b / a) ≤ (b / a) ^ m * (b / a) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        have h2 : 1 + ((m : ℝ) + 1) * (b / a - 1) ≤ (1 + (m : ℝ) * (b / a - 1)) * (b / a) := by
          have : 0 ≤ (m : ℝ) * (b / a - 1) ^ 2 := by positivity
          nlinarith
        linarith
  have hCk : C ≤ (b / a) ^ k := by
    have hK' : C < (K : ℝ) * (b / a - 1) := (div_lt_iff₀ hδ).mp hK
    have hkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmul : (K : ℝ) * (b / a - 1) ≤ (k : ℝ) * (b / a - 1) :=
      mul_le_mul_of_nonneg_right hkR hδ.le
    linarith [hbern k]
  calc C * a ^ k ≤ (b / a) ^ k * a ^ k := mul_le_mul_of_nonneg_right hCk (by positivity)
    _ = b ^ k := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k ha.ne')]

/-- **Alon–Shpilka–Umans (2013) Conditional Strong-USP Barrier (`doi:10.1007/s00037-013-0060-1`):**
If the Multicolored Sunflower Conjecture holds for some base `c < 3 / 2^{2/3}`, then Strong USPs
cannot achieve the full `3 / 2^{2/3}` CKSU capacity (`¬ HasCKSUFullCapacityUSPs`).
**Open-problem discipline:** This conditional barrier constrains the CKSU Strong-USP route; it
does *not* settle whether `ω = 2` (which remains OPEN). -/
theorem asu_multicolored_sunflower_blocks_cksu {c : ℝ}
    (hconj : MulticoloredSunflowerConjectureBelow c) :
    ¬ HasCKSUFullCapacityUSPs := by
  rcases hconj with ⟨hc0, hclt, C, _, hbound⟩
  intro hfull
  let ε : ℝ := (cksuCapacityBase - c) / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hlt_mid : c < cksuCapacityBase - ε := by dsimp only [ε]; linarith
  obtain ⟨K, hK⟩ := exists_pow_dominates_const_mul (C := C) hc0 hlt_mid
  obtain ⟨k, hkK, U, hU, hUgt⟩ := hfull ε hε0 K
  have hUle := hbound k U hU
  have hdom := hK k hkK
  linarith

/-- **Unconditional Refutation of the ASU `𝔽₃ⁿ` Large-Cap-Set Hypothesis:**
By Ellenberg–Gijswijt (`ellenberg_gijswijt_f3_exp`, `|A| ≤ 3 * 2.756ⁿ`), cap sets in `𝔽₃ⁿ` cannot
attain size `(3 - o(1))ⁿ`, unconditionally ruling out the `𝔽₃ⁿ` large-cap-set avenue while leaving
`ω = 2` itself OPEN. -/
theorem eg_refutes_asu_f3_capSet_hypothesis : ¬ HasLargeF3CapSets := by
  intro hlarge
  have hlt : (2756 / 1000 : ℝ) < 3 - 1 / 10 := by norm_num
  obtain ⟨N, hN⟩ := exists_pow_dominates_const_mul (C := 3) (by norm_num : (0 : ℝ) < 2756 / 1000) hlt
  obtain ⟨n, hnN, A, hA, hAgt⟩ := hlarge (1 / 10) (by norm_num) N
  have hEG := ellenberg_gijswijt_f3_exp n A hA
  have hdom := hN n hnN
  linarith

/-- **Summary Bundle (`asu_barrier_status_summary`):**
Packages the three established facts about the slice-rank / sunflower matrix-multiplication barrier
without overclaiming any resolution of `ω = 2` (which remains OPEN):
1. Unconditional Strong-USP slice-rank ceiling at `cksuCapacityBase = 3 / 2^{2/3}`;
2. Conditional ASU barrier: `MulticoloredSunflowerConjectureBelow c → ¬ HasCKSUFullCapacityUSPs`;
3. Unconditional refutation of `HasLargeF3CapSets` via Ellenberg–Gijswijt. -/
theorem asu_barrier_status_summary :
    (∀ (k : Nat) (U : Finset (Fin k → Fin 3)),
      IsStrongUSP U → (U.card : ℝ) ≤ 3 * cksuCapacityBase ^ k) ∧
    (∀ c : ℝ, MulticoloredSunflowerConjectureBelow c → ¬ HasCKSUFullCapacityUSPs) ∧
    (¬ HasLargeF3CapSets) :=
  ⟨fun _ U hU => (strongUSP_card_le_naslund_sawin U hU).2,
   fun _ h => asu_multicolored_sunflower_blocks_cksu h,
   eg_refutes_asu_f3_capSet_hypothesis⟩

end PNP.NaslundSawinSunflowerAndKRightCorners
