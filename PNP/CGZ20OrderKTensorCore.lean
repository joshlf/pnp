/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore

/-!
# Higher-Order Tensors, Algebraic-Curve Border Rank, Degeneration, & Asymptotic Bounds

This module builds the characteristic-free algebraic foundation for arbitrary-order (`k`-way)
tensors, algebraic-curve border rank, algebraic-curve degeneration (`⊴`), graph tensors,
asymptotic border rank, and Schönhage-style binomial exponent bounds, formalizing Section 2 of:

- **Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek, & Jeroen Zuiddam**, *"Border rank
  non-additivity for higher order tensors"*, *SIAM Journal on Matrix Analysis and Applications*
  42(2):503–527 (2021), `doi:10.1137/20M1357366`, `doi:10.48550/arXiv.2007.05458`.

## Main Results

1. **Order-`k` Tensors & `k = 3` Bridge (`Section 1`):**
   - `OrderKTensor K dims`, `HasTensorRankLe`, `tensorRank`, `HasCurveBorderRankKLe`, and
     `curveBorderRankK` over arbitrary commutative rings `[CommRing K]`.
   - Exact equivalence with `PNP.HK71BilinearTensorRankCore.HasBilinearDecomp` and
     `PNP.KoszulFlatteningTensorCore.HasCurveBorderRankLe` at `k = 3`.
2. **Flattenings, Curve-Lift Lemma, & W-State Example (`Section 2`):**
   - Characteristic-free flattening lower bound `flattenMode_rank_le_curveBorderRankK` over
     every field `K` (including finite fields), using `RatFunc K` minor lifting.
   - Algebraic-curve flattening characterization (`Proposition 2.1`) and last-mode spider-plus-slice
     curve lift replacing Grassmannian limits by exact polynomial curves over `[CommRing K]`.
   - Complete proof of `Example 2.2` (`W`-state tensor: `tensorRank = 3`, `curveBorderRankK = 2`).
3. **Direct Sum, Kronecker Product, Degeneration `⊴`, & Graph Tensors (`Section 3`):**
   - Direct sum (`directSum`), Kronecker product (`kronTensor`, `kronPow`), unit tensors
     (`unitTensor`), and curve degeneration (`CurveDegeneratesTo`).
   - Elementary transitivity of `CurveDegeneratesTo` over every `[CommRing K]` via polynomial
     reparameterization `X ↦ X^(e₁ + 1)`, compatibility with `⊕` and `⊠`, and the fundamental
     equivalence `HasCurveBorderRankKLe T r ↔ CurveDegeneratesTo T (unitTensor K k r)`.
   - Hypergraph tensors (`graphTensor`), their trivial upper bound (`Eq. (2)`), self-reproducing
     Kronecker-power property, spiders (`spiderTensor`), and matrix tensors (`matrixTensor`).
4. **Asymptotic Rank, Fekete Convergence, Lemma 2.5, & Repaired Proposition 2.6 (`Section 4`):**
   - `asympBorderRank`, `tensorExponent`, elementary Fekete convergence, catalytic degeneration
     (`Lemma 2.5`), and exact Schönhage cancellation
     (`u_k(s) ⊠ T ⊴ u_k(t) ⇒ asympBorderRank T ≤ t / s`).
   - Exact binomial extraction `u_k(C(N, K)) ⊠ (T₁^{⊠ K} ⊠ T₂^{⊠ (N - K)}) ⊴ (T₁ ⊕ T₂)^{⊠ N}`,
     the elementary maximum-binomial-term entropy lower bound `2^(N h(K/N)) / (N + 1) ≤ C(N, K)`,
     repaired `Proposition 2.6` (both finite-`M` and exact asymptotic versions), and an explicit
     refutation of the printed `M = 1` degeneration claim at `N = 4, K = 2, r = 2`.
-/

namespace PNP.CGZ20OrderKTensorCore

open scoped BigOperators
open Matrix Filter Topology
open PNP.HK71BilinearTensorRankCore
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.KoszulFlatteningTensorCore

/-! ## Section 1: Arbitrary-Order `k`-Tensors, Rank, Border Rank, & `k = 3` Bridge -/

/-- Multi-index type `∏ m : Fin k, Fin (dims m)` for an order-`k` tensor of shape `dims`. -/
abbrev MultiIdx {k : Nat} (dims : Fin k → Nat) : Type :=
  ∀ m : Fin k, Fin (dims m)

/-- An order-`k` tensor of shape `dims : Fin k → Nat` with entries in `K`. -/
abbrev OrderKTensor (K : Type*) {k : Nat} (dims : Fin k → Nat) : Type _ :=
  MultiIdx dims → K

/-- Rank-1 order-`k` tensor `v 0 ⊗ ⋯ ⊗ v (k - 1)`. -/
def rankOneTensor {K : Type*} [CommSemiring K] {k : Nat} {dims : Fin k → Nat}
    (v : ∀ m : Fin k, Fin (dims m) → K) : OrderKTensor K dims :=
  fun idx => ∏ m : Fin k, v m (idx m)

/-- Exact tensor rank at most `r`: `T` is a sum of `r` rank-1 `k`-tensors over `K`. -/
def HasTensorRankLe {K : Type*} [CommSemiring K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) (r : Nat) : Prop :=
  ∃ v : Fin r → (∀ m : Fin k, Fin (dims m) → K),
    ∀ idx, (∑ t : Fin r, ∏ m : Fin k, v t m (idx m)) = T idx

/-- Algebraic-curve border rank at most `r` for an order-`k` tensor over `[CommRing K]`:
`∑ t : Fin r, ∏ m, v t m (idx m) = X^e * C (T idx) + X^(e + 1) * rem idx`. -/
def HasCurveBorderRankKLe {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) (r : Nat) : Prop :=
  ∃ (e : Nat)
    (v : Fin r → (∀ m : Fin k, Fin (dims m) → Polynomial K))
    (rem : OrderKTensor (Polynomial K) dims),
    ∀ idx,
      (∑ t : Fin r, ∏ m : Fin k, v t m (idx m)) =
        Polynomial.X ^ e * Polynomial.C (T idx) + Polynomial.X ^ (e + 1) * rem idx

/-- Helper: splitting a sum over `Fin (a + b)` into `Fin a` and `Fin b`. -/
private lemma sum_fin_add {M : Type*} [AddCommMonoid M] {a b : Nat} (f : Fin (a + b) → M) :
    (∑ i : Fin (a + b), f i) =
      (∑ i : Fin a, f (Fin.castAdd b i)) + (∑ j : Fin b, f (Fin.natAdd a j)) :=
  Fin.sum_univ_add f

/-- Monotonicity of `HasTensorRankLe` in the rank bound `r` for `k ≥ 1`. -/
theorem hasTensorRankLe_mono {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r₁ r₂ : Nat}
    (h : HasTensorRankLe T r₁) (hle : r₁ ≤ r₂) : HasTensorRankLe T r₂ := by
  classical
  rcases h with ⟨v, hv⟩
  refine ⟨fun t m i => if ht : t.val < r₁ then v ⟨t.val, ht⟩ m i else 0, ?_⟩
  intro idx
  have h0 : (0 : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [sum_fin_add]
  have hleft :
      (∑ i : Fin r₁, ∏ m : Fin k,
          (if ht : (Fin.castAdd d i).val < r₁ then v ⟨(Fin.castAdd d i).val, ht⟩ m (idx m)
            else (0 : K))) =
        ∑ i : Fin r₁, ∏ m : Fin k, v i m (idx m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [i.isLt]
  have hright :
      (∑ j : Fin d, ∏ m : Fin k,
          (if ht : (Fin.natAdd r₁ j).val < r₁ then v ⟨(Fin.natAdd r₁ j).val, ht⟩ m (idx m)
            else (0 : K))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    refine Finset.prod_eq_zero h0 ?_
    have hge : ¬ (r₁ + j.val < r₁) := by omega
    simp [hge]
  rw [hleft, hright, add_zero, hv idx]

/-- Monotonicity of `HasCurveBorderRankKLe` in the rank bound `r` for `k ≥ 1`. -/
theorem hasCurveBorderRankKLe_mono {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r₁ r₂ : Nat}
    (h : HasCurveBorderRankKLe T r₁) (hle : r₁ ≤ r₂) : HasCurveBorderRankKLe T r₂ := by
  classical
  rcases h with ⟨e, v, rem, hv⟩
  refine ⟨e, fun t m i => if ht : t.val < r₁ then v ⟨t.val, ht⟩ m i else 0, rem, ?_⟩
  intro idx
  have h0 : (0 : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [sum_fin_add]
  have hleft :
      (∑ i : Fin r₁, ∏ m : Fin k,
          (if ht : (Fin.castAdd d i).val < r₁ then v ⟨(Fin.castAdd d i).val, ht⟩ m (idx m)
            else (0 : Polynomial K))) =
        ∑ i : Fin r₁, ∏ m : Fin k, v i m (idx m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [i.isLt]
  have hright :
      (∑ j : Fin d, ∏ m : Fin k,
          (if ht : (Fin.natAdd r₁ j).val < r₁ then v ⟨(Fin.natAdd r₁ j).val, ht⟩ m (idx m)
            else (0 : Polynomial K))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    refine Finset.prod_eq_zero h0 ?_
    have hge : ¬ (r₁ + j.val < r₁) := by omega
    simp [hge]
  rw [hleft, hright, add_zero, hv idx]

/-- Every tensor of exact rank `≤ r` has curve border rank `≤ r` (with `e = 0` and `rem = 0`). -/
theorem hasTensorRankLe_implies_curveBorderRankK {K : Type*} [CommRing K] {k : Nat}
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r : Nat}
    (h : HasTensorRankLe T r) : HasCurveBorderRankKLe T r := by
  rcases h with ⟨v, hv⟩
  refine ⟨0, fun t m i => Polynomial.C (v t m i), 0, ?_⟩
  intro idx
  simp only [Pi.zero_apply, mul_zero, add_zero, pow_zero, one_mul]
  rw [← hv idx, map_sum]
  refine Finset.sum_congr rfl fun t _ => by rw [map_prod]

/-- The zero tensor has exact rank `0`. -/
theorem hasTensorRankLe_zero {K : Type*} [CommSemiring K] {k : Nat} {dims : Fin k → Nat} :
    HasTensorRankLe (0 : OrderKTensor K dims) 0 :=
  ⟨fun t => Fin.elim0 t, fun _ => by simp⟩

/-- The zero tensor has curve border rank `0`. -/
theorem hasCurveBorderRankKLe_zero {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat} :
    HasCurveBorderRankKLe (0 : OrderKTensor K dims) 0 :=
  hasTensorRankLe_implies_curveBorderRankK hasTensorRankLe_zero

/-- Exact tensor rank is subadditive under tensor addition. -/
theorem hasTensorRankLe_add {K : Type*} [CommSemiring K] {k : Nat} {dims : Fin k → Nat}
    {T₁ T₂ : OrderKTensor K dims} {r₁ r₂ : Nat}
    (h₁ : HasTensorRankLe T₁ r₁) (h₂ : HasTensorRankLe T₂ r₂) :
    HasTensorRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨v₁, hv₁⟩
  rcases h₂ with ⟨v₂, hv₂⟩
  refine ⟨Fin.addCases v₁ v₂, fun idx => ?_⟩
  rw [sum_fin_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, hv₁ idx, hv₂ idx]

/-- Shifting the approximation order `e` of a curve border-rank witness upward by `d` (for `k ≥ 1`). -/
theorem hasCurveBorderRankKLe_shift_order {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r e d : Nat}
    (v : Fin r → (∀ m : Fin k, Fin (dims m) → Polynomial K))
    (rem : OrderKTensor (Polynomial K) dims)
    (hv : ∀ idx, (∑ t : Fin r, ∏ m : Fin k, v t m (idx m)) =
      Polynomial.X ^ e * Polynomial.C (T idx) + Polynomial.X ^ (e + 1) * rem idx) :
    ∃ (v' : Fin r → (∀ m : Fin k, Fin (dims m) → Polynomial K)),
      ∀ idx, (∑ t : Fin r, ∏ m : Fin k, v' t m (idx m)) =
        Polynomial.X ^ (e + d) * Polynomial.C (T idx) +
          Polynomial.X ^ (e + d + 1) * rem idx := by
  classical
  refine ⟨fun t m i => if m = 0 then Polynomial.X ^ d * v t m i else v t m i, fun idx => ?_⟩
  have hprod : ∀ t : Fin r,
      (∏ m : Fin k, (if m = 0 then Polynomial.X ^ d * v t m (idx m) else v t m (idx m))) =
        Polynomial.X ^ d * ∏ m : Fin k, v t m (idx m) := by
    intro t
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun m => if m = 0 then Polynomial.X ^ d * v t m (idx m) else v t m (idx m))
      (Finset.mem_univ (0 : Fin k))
    have hsplit2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun m => v t m (idx m)) (Finset.mem_univ (0 : Fin k))
    rw [← hsplit, ← hsplit2]
    simp only [↓reduceIte]
    have herase :
        (∏ m ∈ Finset.univ.erase (0 : Fin k),
            if m = 0 then Polynomial.X ^ d * v t m (idx m) else v t m (idx m)) =
          ∏ m ∈ Finset.univ.erase (0 : Fin k), v t m (idx m) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp [hne]
    rw [herase]
    ring
  calc
    (∑ t : Fin r, ∏ m : Fin k,
        if m = 0 then Polynomial.X ^ d * v t m (idx m) else v t m (idx m))
        = ∑ t : Fin r, Polynomial.X ^ d * ∏ m : Fin k, v t m (idx m) :=
          Finset.sum_congr rfl fun t _ => hprod t
    _ = Polynomial.X ^ d * ∑ t : Fin r, ∏ m : Fin k, v t m (idx m) := by
          rw [← Finset.mul_sum]
    _ = Polynomial.X ^ d *
          (Polynomial.X ^ e * Polynomial.C (T idx) + Polynomial.X ^ (e + 1) * rem idx) := by
          rw [hv idx]
    _ = Polynomial.X ^ (e + d) * Polynomial.C (T idx) +
          Polynomial.X ^ (e + d + 1) * rem idx := by
          rw [pow_add, pow_add, pow_succ, pow_succ]
          ring

/-- Curve border rank is subadditive under tensor addition (for `k ≥ 1`). -/
theorem hasCurveBorderRankKLe_add {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T₁ T₂ : OrderKTensor K dims} {r₁ r₂ : Nat}
    (h₁ : HasCurveBorderRankKLe T₁ r₁) (h₂ : HasCurveBorderRankKLe T₂ r₂) :
    HasCurveBorderRankKLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨e₁, v₁, rem₁, hv₁⟩
  rcases h₂ with ⟨e₂, v₂, rem₂, hv₂⟩
  set e := max e₁ e₂
  obtain ⟨v₁', hv₁'⟩ := hasCurveBorderRankKLe_shift_order (d := e - e₁) v₁ rem₁ hv₁
  obtain ⟨v₂', hv₂'⟩ := hasCurveBorderRankKLe_shift_order (d := e - e₂) v₂ rem₂ hv₂
  have he₁ : e₁ + (e - e₁) = e := Nat.add_sub_of_le (le_max_left e₁ e₂)
  have he₂ : e₂ + (e - e₂) = e := Nat.add_sub_of_le (le_max_right e₁ e₂)
  refine ⟨e, Fin.addCases v₁' v₂', rem₁ + rem₂, fun idx => ?_⟩
  rw [sum_fin_add]
  simp only [Fin.addCases_left, Fin.addCases_right, hv₁' idx, hv₂' idx, he₁, he₂,
    Pi.add_apply, map_add]
  ring

/-- Negating a tensor preserves `HasCurveBorderRankKLe` (for `k ≥ 1`). -/
theorem hasCurveBorderRankKLe_neg {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r : Nat}
    (h : HasCurveBorderRankKLe T r) : HasCurveBorderRankKLe (-T) r := by
  classical
  rcases h with ⟨e, v, rem, hv⟩
  refine ⟨e, fun t m i => if m = 0 then -v t m i else v t m i, -rem, fun idx => ?_⟩
  have hprod : ∀ t : Fin r,
      (∏ m : Fin k, (if m = 0 then -v t m (idx m) else v t m (idx m))) =
        -(∏ m : Fin k, v t m (idx m)) := by
    intro t
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun m => if m = 0 then -v t m (idx m) else v t m (idx m)) (Finset.mem_univ (0 : Fin k))
    have hsplit2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun m => v t m (idx m)) (Finset.mem_univ (0 : Fin k))
    rw [← hsplit, ← hsplit2]
    simp only [↓reduceIte]
    have herase :
        (∏ m ∈ Finset.univ.erase (0 : Fin k),
            if m = 0 then -v t m (idx m) else v t m (idx m)) =
          ∏ m ∈ Finset.univ.erase (0 : Fin k), v t m (idx m) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp [hne]
    rw [herase, neg_mul]
  calc
    (∑ t : Fin r, ∏ m : Fin k, if m = 0 then -v t m (idx m) else v t m (idx m))
        = ∑ t : Fin r, -(∏ m : Fin k, v t m (idx m)) :=
          Finset.sum_congr rfl fun t _ => hprod t
    _ = -(∑ t : Fin r, ∏ m : Fin k, v t m (idx m)) := by rw [Finset.sum_neg_distrib]
    _ = -(Polynomial.X ^ e * Polynomial.C (T idx) + Polynomial.X ^ (e + 1) * rem idx) := by
          rw [hv idx]
    _ = Polynomial.X ^ e * Polynomial.C ((-T) idx) + Polynomial.X ^ (e + 1) * (-rem) idx := by
          simp only [Pi.neg_apply, map_neg]
          ring

/-- Every finite order-`k` tensor (`k ≥ 1`) has finite exact tensor rank at most `∏ m, dims m`. -/
theorem exists_hasTensorRankLe {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : ∃ r, HasTensorRankLe T r := by
  classical
  let e : MultiIdx dims ≃ Fin (Fintype.card (MultiIdx dims)) := Fintype.equivFin (MultiIdx dims)
  refine ⟨Fintype.card (MultiIdx dims),
    fun t m i =>
      let idx₀ := e.symm t
      if m = 0 then (if i = idx₀ m then T idx₀ else 0)
      else (if i = idx₀ m then 1 else 0),
    fun idx => ?_⟩
  have hterm : ∀ t : Fin (Fintype.card (MultiIdx dims)),
      (∏ m : Fin k,
          (if m = 0 then (if idx m = e.symm t m then T (e.symm t) else 0)
           else (if idx m = e.symm t m then 1 else 0))) =
        if e.symm t = idx then T idx else 0 := by
    intro t
    by_cases heq : e.symm t = idx
    · subst heq
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
        (fun m => if m = 0 then (if e.symm t m = e.symm t m then T (e.symm t) else 0)
          else (if e.symm t m = e.symm t m then 1 else 0)) (Finset.mem_univ (0 : Fin k))
      rw [← hsplit]
      simp only [↓reduceIte]
      have h1 : (∏ m ∈ Finset.univ.erase (0 : Fin k),
          if m = 0 then T (e.symm t) else (1 : K)) = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
        simp [hne]
      simp [h1]
    · simp only [heq, ↓reduceIte]
      have hne : ∃ m : Fin k, idx m ≠ e.symm t m := by
        by_contra hall
        push Not at hall
        exact heq (funext fun m => (hall m).symm)
      rcases hne with ⟨m, hm⟩
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      split_ifs <;> simp_all
  calc
    (∑ t : Fin (Fintype.card (MultiIdx dims)), ∏ m : Fin k,
        if m = 0 then (if idx m = e.symm t m then T (e.symm t) else 0)
        else (if idx m = e.symm t m then 1 else 0))
        = ∑ t : Fin (Fintype.card (MultiIdx dims)), if e.symm t = idx then T idx else 0 :=
          Finset.sum_congr rfl fun t _ => hterm t
    _ = ∑ t : Fin (Fintype.card (MultiIdx dims)), if t = e idx then T idx else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have : (e.symm t = idx) ↔ (t = e idx) := e.symm_apply_eq
          simp [this]
    _ = T idx := by simp

/-- Every finite order-`k` tensor (`k ≥ 1`) has finite algebraic-curve border rank. -/
theorem exists_hasCurveBorderRankKLe {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : ∃ r, HasCurveBorderRankKLe T r :=
  let ⟨r, hr⟩ := exists_hasTensorRankLe T
  ⟨r, hasTensorRankLe_implies_curveBorderRankK hr⟩

/-- Exact tensor rank `tensorRank T` of an order-`k` tensor (`k ≥ 1`). -/
noncomputable def tensorRank {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : Nat := by
  classical
  exact Nat.find (exists_hasTensorRankLe T)

/-- `T` has exact rank at most `tensorRank T`. -/
theorem hasTensorRankLe_tensorRank {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : HasTensorRankLe T (tensorRank T) := by
  classical
  exact Nat.find_spec (exists_hasTensorRankLe T)

/-- Upper bound `tensorRank T ≤ r` from `HasTensorRankLe T r`. -/
theorem tensorRank_le_of_hasTensorRankLe {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r : Nat} (h : HasTensorRankLe T r) :
    tensorRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_hasTensorRankLe T) h

/-- Exact equivalence `tensorRank T ≤ r ↔ HasTensorRankLe T r`. -/
theorem tensorRank_le_iff {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) (r : Nat) :
    tensorRank T ≤ r ↔ HasTensorRankLe T r :=
  ⟨fun hle => hasTensorRankLe_mono (hasTensorRankLe_tensorRank T) hle,
   tensorRank_le_of_hasTensorRankLe⟩

/-- Exact algebraic-curve border rank `curveBorderRankK T` of an order-`k` tensor (`k ≥ 1`). -/
noncomputable def curveBorderRankK {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : Nat := by
  classical
  exact Nat.find (exists_hasCurveBorderRankKLe T)

/-- `T` has curve border rank at most `curveBorderRankK T`. -/
theorem hasCurveBorderRankKLe_curveBorderRankK {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) :
    HasCurveBorderRankKLe T (curveBorderRankK T) := by
  classical
  exact Nat.find_spec (exists_hasCurveBorderRankKLe T)

/-- Upper bound `curveBorderRankK T ≤ r` from `HasCurveBorderRankKLe T r`. -/
theorem curveBorderRankK_le_of_hasCurveBorderRankKLe {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r : Nat} (h : HasCurveBorderRankKLe T r) :
    curveBorderRankK T ≤ r := by
  classical
  exact Nat.find_min' (exists_hasCurveBorderRankKLe T) h

/-- Exact equivalence `curveBorderRankK T ≤ r ↔ HasCurveBorderRankKLe T r`. -/
theorem curveBorderRankK_le_iff {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) (r : Nat) :
    curveBorderRankK T ≤ r ↔ HasCurveBorderRankKLe T r :=
  ⟨fun hle => hasCurveBorderRankKLe_mono (hasCurveBorderRankKLe_curveBorderRankK T) hle,
   curveBorderRankK_le_of_hasCurveBorderRankKLe⟩

/-- Curve border rank is always bounded above by exact tensor rank. -/
theorem curveBorderRankK_le_tensorRank {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) :
    curveBorderRankK T ≤ tensorRank T :=
  curveBorderRankK_le_of_hasCurveBorderRankKLe
    (hasTensorRankLe_implies_curveBorderRankK (hasTensorRankLe_tensorRank T))

/-- Subadditivity of `curveBorderRankK` under tensor addition. -/
theorem curveBorderRankK_add_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T₁ T₂ : OrderKTensor K dims) :
    curveBorderRankK (T₁ + T₂) ≤ curveBorderRankK T₁ + curveBorderRankK T₂ :=
  curveBorderRankK_le_of_hasCurveBorderRankKLe
    (hasCurveBorderRankKLe_add (hasCurveBorderRankKLe_curveBorderRankK T₁)
      (hasCurveBorderRankKLe_curveBorderRankK T₂))

/-- Helper constructor for 3-mode multi-indices `MultiIdx ![a, b, c]`. -/
def mkIdx3 {a b c : Nat} (i : Fin a) (j : Fin b) (l : Fin c) : MultiIdx ![a, b, c]
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => l

/-- Helper constructor for 4-mode multi-indices `MultiIdx ![d₀, d₁, d₂, d₃]`. -/
def mkIdx4 {d₀ d₁ d₂ d₃ : Nat} (i₀ : Fin d₀) (i₁ : Fin d₁) (i₂ : Fin d₂) (i₃ : Fin d₃) :
    MultiIdx ![d₀, d₁, d₂, d₃]
  | ⟨0, _⟩ => i₀
  | ⟨1, _⟩ => i₁
  | ⟨2, _⟩ => i₂
  | ⟨3, _⟩ => i₃

/-- Embed a `HK71BilinearTensorRankCore.Tensor3` as an `OrderKTensor` of shape `![a, b, c]`. -/
def ofTensor3 {K : Type*} {a b c : Nat} (T : Tensor3 K a b c) : OrderKTensor K ![a, b, c] :=
  fun idx => T (idx 0) (idx 1) (idx 2)

/-- Convert an `OrderKTensor K ![a, b, c]` back to `HK71BilinearTensorRankCore.Tensor3`. -/
def toTensor3 {K : Type*} {a b c : Nat} (T : OrderKTensor K ![a, b, c]) : Tensor3 K a b c :=
  fun i j l => T (mkIdx3 i j l)

/-- Round-trip `toTensor3 (ofTensor3 T) = T`. -/
theorem toTensor3_ofTensor3 {K : Type*} {a b c : Nat} (T : Tensor3 K a b c) :
    toTensor3 (ofTensor3 T) = T := by
  funext i j l; rfl

/-- Round-trip `ofTensor3 (toTensor3 T) = T`. -/
theorem ofTensor3_toTensor3 {K : Type*} {a b c : Nat} (T : OrderKTensor K ![a, b, c]) :
    ofTensor3 (toTensor3 T) = T := by
  funext idx
  simp only [ofTensor3, toTensor3]
  congr 1
  funext m
  fin_cases m <;> rfl

/-- Exact `k = 3` bridge: `HasTensorRankLe (ofTensor3 T) r ↔ HasBilinearDecomp T r`. -/
theorem hasTensorRankLe_ofTensor3_iff {K : Type*} [CommSemiring K] {a b c r : Nat}
    (T : Tensor3 K a b c) :
    HasTensorRankLe (ofTensor3 T) r ↔ HasBilinearDecomp T r := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨⟨fun t => v t 0, fun t => v t 1, fun t => v t 2, fun i j l => ?_⟩⟩
    have h := hv (mkIdx3 i j l)
    simpa [Fin.prod_univ_three, mkIdx3, ofTensor3, mul_assoc] using h.symm
  · rintro ⟨D⟩
    refine ⟨fun t m => match m with
      | ⟨0, _⟩ => D.left t
      | ⟨1, _⟩ => D.mid t
      | ⟨2, _⟩ => D.right t, fun idx => ?_⟩
    have h := D.decomp (idx 0) (idx 1) (idx 2)
    simpa [Fin.prod_univ_three, ofTensor3, mul_assoc] using h.symm

/-- Exact `k = 3` bridge: `tensorRank (ofTensor3 T) = bilinearRank T`. -/
theorem tensorRank_ofTensor3_eq {K : Type*} [CommSemiring K] {a b c : Nat}
    (T : Tensor3 K a b c) : tensorRank (ofTensor3 T) = bilinearRank T := by
  apply le_antisymm
  · exact tensorRank_le_of_hasTensorRankLe
      ((hasTensorRankLe_ofTensor3_iff T).mpr (hasBilinearDecomp_bilinearRank T))
  · exact (bilinearRank_le_iff T).mpr
      ((hasTensorRankLe_ofTensor3_iff T).mp (hasTensorRankLe_tensorRank (ofTensor3 T)))

/-- Exact `k = 3` bridge: `HasCurveBorderRankKLe (ofTensor3 T) r ↔ HasCurveBorderRankLe T r`. -/
theorem hasCurveBorderRankKLe_ofTensor3_iff {K : Type*} [CommRing K] {a b c r : Nat}
    (T : Tensor3 K a b c) :
    HasCurveBorderRankKLe (ofTensor3 T) r ↔ HasCurveBorderRankLe T r := by
  constructor
  · rintro ⟨e, v, rem, hv⟩
    refine ⟨e, fun t => v t 0, fun t => v t 1, fun t => v t 2, toTensor3 rem, fun i j l => ?_⟩
    have h := hv (mkIdx3 i j l)
    simpa [Fin.prod_univ_three, mkIdx3, ofTensor3, toTensor3, mul_assoc] using h
  · rintro ⟨e, u, v, w, rem, hv⟩
    refine ⟨e, fun t m => match m with
      | ⟨0, _⟩ => u t
      | ⟨1, _⟩ => v t
      | ⟨2, _⟩ => w t, ofTensor3 rem, fun idx => ?_⟩
    have h := hv (idx 0) (idx 1) (idx 2)
    simpa [Fin.prod_univ_three, ofTensor3, mul_assoc] using h

/-- Exact `k = 3` bridge: `curveBorderRankK (ofTensor3 T) = curveBorderRank T`. -/
theorem curveBorderRankK_ofTensor3_eq {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : curveBorderRankK (ofTensor3 T) = curveBorderRank T := by
  apply le_antisymm
  · exact curveBorderRankK_le_of_hasCurveBorderRankKLe
      ((hasCurveBorderRankKLe_ofTensor3_iff T).mpr (hasCurveBorderRankLe_curveBorderRank T))
  · exact curveBorderRank_le_of_hasCurveBorderRankLe
      ((hasCurveBorderRankKLe_ofTensor3_iff T).mp
        (hasCurveBorderRankKLe_curveBorderRankK (ofTensor3 T)))

/-! ## Section 2: Flattenings, Curve-Lift Lemma, & Example 2.2 (`W`-State) -/

/-- Complementary multi-index type indexing all modes except mode `m`. -/
abbrev OtherIdx {k : Nat} (dims : Fin k → Nat) (m : Fin k) : Type :=
  ∀ j : {j : Fin k // j ≠ m}, Fin (dims j.1)

/-- Combine a coordinate `x : Fin (dims m)` in mode `m` with a complementary multi-index
`rest : OtherIdx dims m` into a full multi-index `MultiIdx dims`. -/
def insertIdx {k : Nat} {dims : Fin k → Nat} (m : Fin k) (x : Fin (dims m))
    (rest : OtherIdx dims m) : MultiIdx dims :=
  fun j => if h : j = m then h ▸ x else rest ⟨j, h⟩

/-- Mode-`m` flattening matrix `flattenMode m T : Matrix (Fin (dims m)) (OtherIdx dims m) K`. -/
def flattenMode {K : Type*} {k : Nat} {dims : Fin k → Nat} (m : Fin k)
    (T : OrderKTensor K dims) : Matrix (Fin (dims m)) (OtherIdx dims m) K :=
  fun i rest => T (insertIdx m i rest)

/-- An order-`k` tensor is concise if every mode-`m` flattening matrix has full row rank `dims m`. -/
def IsConcise {K : Type*} [Field K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) : Prop :=
  ∀ m : Fin k, (flattenMode m T).rank = dims m

/-- Flattening is additive in the tensor. -/
theorem flattenMode_add {K : Type*} [Add K] {k : Nat} {dims : Fin k → Nat} (m : Fin k)
    (T₁ T₂ : OrderKTensor K dims) :
    flattenMode m (T₁ + T₂) = flattenMode m T₁ + flattenMode m T₂ := by
  ext i rest; rfl

/-- Flattening of a finite sum of tensors equals the sum of their flattenings. -/
theorem flattenMode_sum {K : Type*} [AddCommMonoid K] {ι : Type*} {k : Nat} {dims : Fin k → Nat}
    (m : Fin k) (s : Finset ι) (f : ι → OrderKTensor K dims) :
    flattenMode m (fun idx => ∑ t ∈ s, f t idx) = ∑ t ∈ s, flattenMode m (f t) := by
  ext i rest
  simp [flattenMode, Matrix.sum_apply]

/-- Every rank-1 order-`k` tensor has mode-`m` flattening rank at most `1`. -/
theorem flattenMode_rankOne_rank_le_one {K : Type*} [Field K] {k : Nat} {dims : Fin k → Nat}
    (m : Fin k) (v : ∀ j : Fin k, Fin (dims j) → K) :
    (flattenMode m (rankOneTensor v)).rank ≤ 1 := by
  classical
  let colVec : OtherIdx dims m → K :=
    fun rest => ∏ j : {j : Fin k // j ≠ m}, v j.1 (rest j)
  have hfact : flattenMode m (rankOneTensor v) =
      Matrix.of (fun (i : Fin (dims m)) (_ : Fin 1) => v m i) *
        Matrix.of (fun (_ : Fin 1) (rest : OtherIdx dims m) => colVec rest) := by
    ext i rest
    simp only [flattenMode, rankOneTensor, Matrix.mul_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, colVec]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun j => v j (insertIdx m i rest j)) (Finset.mem_univ m)
    rw [← hsplit]
    have hm : insertIdx m i rest m = i := by simp [insertIdx]
    rw [hm]
    congr 1
    refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
    · intro x hx
      have hne : x ≠ m := (Finset.mem_erase.mp hx).1
      simp [insertIdx, hne]
  rw [hfact]
  calc
    (Matrix.of (fun (i : Fin (dims m)) (_ : Fin 1) => v m i) *
      Matrix.of (fun (_ : Fin 1) (rest : OtherIdx dims m) => colVec rest)).rank
        ≤ (Matrix.of (fun (i : Fin (dims m)) (_ : Fin 1) => v m i)).rank :=
          Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width _
    _ = 1 := by simp

/-- Exact-rank flattening lower bound: `(flattenMode m T).rank ≤ r` whenever `HasTensorRankLe T r`. -/
theorem flattenMode_rank_le_of_hasTensorRankLe {K : Type*} [Field K] {k : Nat}
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r : Nat} (m : Fin k)
    (h : HasTensorRankLe T r) : (flattenMode m T).rank ≤ r := by
  classical
  rcases h with ⟨v, hv⟩
  have hT : T = fun idx => ∑ t : Fin r, rankOneTensor (v t) idx := by
    funext idx; exact (hv idx).symm
  rw [hT, flattenMode_sum]
  have hsum_le : ∀ (s : Finset (Fin r)),
      (∑ t ∈ s, flattenMode m (rankOneTensor (v t))).rank ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.rank_zero]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        calc
          (flattenMode m (rankOneTensor (v a)) +
              ∑ t ∈ s, flattenMode m (rankOneTensor (v t))).rank
              ≤ (flattenMode m (rankOneTensor (v a))).rank +
                  (∑ t ∈ s, flattenMode m (rankOneTensor (v t))).rank :=
                rank_add_le_univ _ _
          _ ≤ 1 + s.card := Nat.add_le_add (flattenMode_rankOne_rank_le_one m (v a)) ih
          _ = s.card + 1 := Nat.add_comm 1 s.card
  simpa using hsum_le Finset.univ

/-- **Algebraic-Curve Border-Rank Flattening Lower Bound Over EVERY Field `K`:**
Without assuming `Infinite K` or `IsAlgClosed K`, `HasCurveBorderRankKLe T r` forces
`(flattenMode m T).rank ≤ r`. -/
theorem flattenMode_rank_le_of_hasCurveBorderRankKLe {K : Type*} [Field K] {k : Nat}
    {dims : Fin k → Nat} {T : OrderKTensor K dims} {r : Nat} (m : Fin k)
    (hT : HasCurveBorderRankKLe T r) : (flattenMode m T).rank ≤ r := by
  classical
  rcases hT with ⟨e, v, rem, hv⟩
  by_contra hgt
  push Not at hgt
  set M := flattenMode m T
  set rk := M.rank
  obtain ⟨rowMap, colMap, hdet_ne⟩ := exists_invertible_submatrix_of_rank_eq M
  let Tpoly : OrderKTensor (Polynomial K) dims :=
    fun idx => Polynomial.C (T idx) + Polynomial.X * rem idx
  let alg : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let Trat : OrderKTensor (RatFunc K) dims :=
    fun idx => alg (Polynomial.X ^ e * Tpoly idx)
  have hTrat_rank : HasTensorRankLe Trat r := by
    refine ⟨fun t j i => alg (v t j i), fun idx => ?_⟩
    simp only [Trat, Tpoly]
    have hmul : Polynomial.X ^ e * (Polynomial.C (T idx) + Polynomial.X * rem idx) =
        Polynomial.X ^ e * Polynomial.C (T idx) + Polynomial.X ^ (e + 1) * rem idx := by
      rw [pow_succ]; ring
    rw [hmul, ← hv idx, map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_prod]
  have hrank_rat : (flattenMode m Trat).rank < Fintype.card (Fin rk) := by
    rw [Fintype.card_fin]
    exact (flattenMode_rank_le_of_hasTensorRankLe m hTrat_rank).trans_lt hgt
  have hdet_rat_zero : ((flattenMode m Trat).submatrix rowMap colMap).det = 0 :=
    submatrix_det_eq_zero_of_rank_lt hrank_rat rowMap colMap
  have hmat_alg : flattenMode m Trat =
      (((Polynomial.X : Polynomial K) ^ e • flattenMode m Tpoly).map alg) := by
    ext i rest
    simp [flattenMode, Trat, Matrix.map_apply, Matrix.smul_apply]
  rw [hmat_alg] at hdet_rat_zero
  have hsub_map :
      ((((Polynomial.X : Polynomial K) ^ e • flattenMode m Tpoly).map alg).submatrix
        rowMap colMap).det =
        alg ((((Polynomial.X : Polynomial K) ^ e • flattenMode m Tpoly).submatrix
          rowMap colMap).det) := by
    rw [RingHom.map_det alg]; rfl
  rw [hsub_map] at hdet_rat_zero
  have hdet_poly_zero :
      (((Polynomial.X : Polynomial K) ^ e • flattenMode m Tpoly).submatrix
        rowMap colMap).det = 0 :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact hdet_rat_zero)
  have hsub_smul :
      (((Polynomial.X : Polynomial K) ^ e • flattenMode m Tpoly).submatrix rowMap colMap) =
        (Polynomial.X : Polynomial K) ^ e • ((flattenMode m Tpoly).submatrix rowMap colMap) := by
    ext i j; simp
  rw [hsub_smul, Matrix.det_smul, Fintype.card_fin] at hdet_poly_zero
  have hXne : ((Polynomial.X : Polynomial K) ^ e) ^ rk ≠ 0 :=
    pow_ne_zero rk (pow_ne_zero e Polynomial.X_ne_zero)
  have hdet_Tpoly_zero : ((flattenMode m Tpoly).submatrix rowMap colMap).det = 0 :=
    (mul_eq_zero.mp (by simpa [smul_eq_mul] using hdet_poly_zero)).resolve_left hXne
  have hev0_mat : (flattenMode m Tpoly).map (Polynomial.evalRingHom 0) = M := by
    ext i rest
    simp [flattenMode, Tpoly, M]
  have hdet0 : (M.submatrix rowMap colMap).det = 0 := by
    have h0 := congrArg (Polynomial.evalRingHom 0) hdet_Tpoly_zero
    rw [map_zero, RingHom.map_det] at h0
    convert h0 using 2
    ext i j
    have h := congrFun (congrFun hev0_mat (rowMap i)) (colMap j)
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] using h.symm
  exact hdet_ne.2.2.2.ne_zero hdet0

/-- Every mode-`m` flattening rank lower-bounds `curveBorderRankK T` over every field `K`. -/
theorem flattenMode_rank_le_curveBorderRankK {K : Type*} [Field K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (m : Fin k) (T : OrderKTensor K dims) :
    (flattenMode m T).rank ≤ curveBorderRankK T :=
  flattenMode_rank_le_of_hasCurveBorderRankKLe m (hasCurveBorderRankKLe_curveBorderRankK T)

/-- Conciseness lower bound: if `T` is concise, `dims m ≤ curveBorderRankK T` for every mode `m`. -/
theorem concise_le_curveBorderRankK {K : Type*} [Field K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} (hconc : IsConcise T) (m : Fin k) :
    dims m ≤ curveBorderRankK T := by
  rw [← hconc m]
  exact flattenMode_rank_le_curveBorderRankK m T

/-- Diagonal-submatrix witness: if `flattenMode m T` contains an `s × s` identity submatrix, then
`s ≤ (flattenMode m T).rank`. -/
theorem le_flattenMode_rank_of_diag_witness {K : Type*} [Field K] {k : Nat}
    {dims : Fin k → Nat} (m : Fin k) (T : OrderKTensor K dims) {s : Nat}
    (rowMap : Fin s → Fin (dims m)) (colMap : Fin s → OtherIdx dims m)
    (hdiag : ∀ i j : Fin s, flattenMode m T (rowMap i) (colMap j) = if i = j then 1 else 0) :
    s ≤ (flattenMode m T).rank := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : (flattenMode m T).rank < Fintype.card (Fin s) := by simpa using hlt
  have hdet0 : ((flattenMode m T).submatrix rowMap colMap).det = 0 :=
    submatrix_det_eq_zero_of_rank_lt hcard rowMap colMap
  have hsub_one : (flattenMode m T).submatrix rowMap colMap = (1 : Matrix (Fin s) (Fin s) K) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, hdiag i j]
  rw [hsub_one, Matrix.det_one] at hdet0
  exact one_ne_zero hdet0

/-- Diagonal-submatrix border-rank lower bound `s ≤ curveBorderRankK T` over every field `K`. -/
theorem le_curveBorderRankK_of_diag_witness {K : Type*} [Field K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (m : Fin k) (T : OrderKTensor K dims) {s : Nat}
    (rowMap : Fin s → Fin (dims m)) (colMap : Fin s → OtherIdx dims m)
    (hdiag : ∀ i j : Fin s, flattenMode m T (rowMap i) (colMap j) = if i = j then 1 else 0) :
    s ≤ curveBorderRankK T :=
  (le_flattenMode_rank_of_diag_witness m T rowMap colMap hdiag).trans
    (flattenMode_rank_le_curveBorderRankK m T)

/-- Every nonzero tensor over a field has `1 ≤ curveBorderRankK T`. -/
theorem one_le_curveBorderRankK_of_ne_zero {K : Type*} [Field K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} {T : OrderKTensor K dims} (hT : T ≠ 0) :
    1 ≤ curveBorderRankK T := by
  by_contra hlt
  have h0 : curveBorderRankK T = 0 := by omega
  have hcr := hasCurveBorderRankKLe_curveBorderRankK T
  rw [h0] at hcr
  rcases hcr with ⟨e, _, rem, hv⟩
  apply hT
  funext idx
  have hidx := hv idx
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hidx
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff e) hidx.symm
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_pow_mul'] at hcoeff
  have hle : e ≤ e := le_rfl
  have hgt : ¬ (e + 1 ≤ e) := by omega
  simp only [hle, hgt, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_zero, add_zero] at hcoeff
  exact hcoeff

/-- Last-mode slice of an order-`(k + 1)` tensor at coordinate `l : Fin (dims (Fin.last k))`. -/
def sliceLast {K : Type*} {k : Nat} {dims : Fin (k + 1) → Nat}
    (T : OrderKTensor K dims) (l : Fin (dims (Fin.last k))) :
    OrderKTensor K (fun m : Fin k => dims m.castSucc) :=
  fun idx => T (Fin.lastCases l idx)

/-- **Proposition 2.1 (Exact-Rank Flattening Characterization):** An order-`(k + 1)` tensor `T` has
exact tensor rank `≤ r` iff every last-mode slice `sliceLast T l` lies in the span of a common
family of `r` rank-1 order-`k` tensors. -/
theorem hasTensorRankLe_iff_lastMode_span {K : Type*} [CommSemiring K] {k : Nat}
    {dims : Fin (k + 1) → Nat} (T : OrderKTensor K dims) (r : Nat) :
    HasTensorRankLe T r ↔
      ∃ (Z : Fin r → (∀ m : Fin k, Fin (dims m.castSucc) → K))
        (c : Fin r → Fin (dims (Fin.last k)) → K),
        ∀ l idx, (∑ t : Fin r, c t l * ∏ m : Fin k, Z t m (idx m)) = sliceLast T l idx := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun t m => v t m.castSucc, fun t => v t (Fin.last k), fun l idx => ?_⟩
    have h := hv (Fin.lastCases l idx)
    rw [sliceLast, ← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    ring
  · rintro ⟨Z, c, hZc⟩
    refine ⟨fun t m => Fin.lastCases (c t) (Z t) m, fun idx => ?_⟩
    have h := hZc (idx (Fin.last k)) (fun m => idx m.castSucc)
    have hidx : Fin.lastCases (idx (Fin.last k)) (fun m => idx m.castSucc) = idx := by
      funext m
      refine Fin.lastCases ?_ ?_ m <;> simp
    rw [sliceLast, hidx] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    ring

/-- **Proposition 2.1 (Algebraic-Curve Last-Mode Flattening Lift):** If `r` rank-1 polynomial
order-`k` tensors `Z_t(X)` admit polynomial last-mode weights `c_t(l)` whose linear combinations
recover `X^e * sliceLast T l + O(X^(e + 1))` for every `l`, then `HasCurveBorderRankKLe T r`. -/
theorem hasCurveBorderRankKLe_of_lastMode_curve {K : Type*} [CommRing K] {k : Nat}
    {dims : Fin (k + 1) → Nat} (T : OrderKTensor K dims) {r e : Nat}
    (Z : Fin r → (∀ m : Fin k, Fin (dims m.castSucc) → Polynomial K))
    (c : Fin r → Fin (dims (Fin.last k)) → Polynomial K)
    (rem : Fin (dims (Fin.last k)) → OrderKTensor (Polynomial K) (fun m : Fin k => dims m.castSucc))
    (hZc : ∀ l idx,
      (∑ t : Fin r, c t l * ∏ m : Fin k, Z t m (idx m)) =
        Polynomial.X ^ e * Polynomial.C (sliceLast T l idx) +
          Polynomial.X ^ (e + 1) * rem l idx) :
    HasCurveBorderRankKLe T r := by
  refine ⟨e, fun t m => Fin.lastCases (c t) (Z t) m,
    fun idx => rem (idx (Fin.last k)) (fun m => idx m.castSucc), fun idx => ?_⟩
  have h := hZc (idx (Fin.last k)) (fun m => idx m.castSucc)
  have hidx : Fin.lastCases (idx (Fin.last k)) (fun m => idx m.castSucc) = idx := by
    funext m
    refine Fin.lastCases ?_ ?_ m <;> simp
  rw [sliceLast, hidx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

/-- **Specialized Last-Mode Curve Lift (`Spider ⊕ Single-Slice`):**
Given `dims : Fin (k + 1) → Nat` with `dims (Fin.last k) = a + 1`, `a` rank-1 polynomial
`k`-tensors `Z_t(X)`, and one cancellation rank-1 `k`-tensor `Zneg(X)` such that:
1. `(∏ m, Z t m (idx m)).eval 0 = sliceLast T ⟨t.val, _⟩ idx` for every `t : Fin a`, and
2. `(∑ t : Fin a, ∏ m, Z t m (idx m)) - (∏ m, Zneg m (idx m)) = X^e * C (sliceLast T ⟨a, _⟩ idx) +
   X^(e + 1) * remU idx`,
then `HasCurveBorderRankKLe T (a + 1)` over arbitrary `[CommRing K]`. -/
theorem hasCurveBorderRankKLe_of_spider_plus_slice_curve {K : Type*} [CommRing K] {k a e : Nat}
    {dims : Fin (k + 1) → Nat} (hlast : dims (Fin.last k) = a + 1)
    (T : OrderKTensor K dims)
    (Z : Fin a → (∀ m : Fin k, Fin (dims m.castSucc) → Polynomial K))
    (Zneg : ∀ m : Fin k, Fin (dims m.castSucc) → Polynomial K)
    (hZ0 : ∀ (t : Fin a) (idx : MultiIdx (fun m : Fin k => dims m.castSucc)),
      (∏ m : Fin k, Z t m (idx m)).eval 0 =
        sliceLast T ⟨t.val, by omega⟩ idx)
    (hsum : ∃ remU : OrderKTensor (Polynomial K) (fun m : Fin k => dims m.castSucc),
      ∀ idx : MultiIdx (fun m : Fin k => dims m.castSucc),
        (∑ t : Fin a, ∏ m : Fin k, Z t m (idx m)) - (∏ m : Fin k, Zneg m (idx m)) =
          Polynomial.X ^ e * Polynomial.C (sliceLast T ⟨a, by omega⟩ idx) +
            Polynomial.X ^ (e + 1) * remU idx) :
    HasCurveBorderRankKLe T (a + 1) := by
  classical
  rcases hsum with ⟨remU, hremU⟩
  have hpoly_divX : ∀ (p : Polynomial K),
      p = Polynomial.C (p.eval 0) + Polynomial.X * p.divX := by
    intro p
    have h := Polynomial.X_mul_divX_add p
    simpa [add_comm, Polynomial.coeff_zero_eq_eval_zero] using h.symm
  let Zall : Fin (a + 1) → (∀ m : Fin k, Fin (dims m.castSucc) → Polynomial K) :=
    fun t => if ht : t.val < a then Z ⟨t.val, ht⟩ else Zneg
  let cAll : Fin (a + 1) → Fin (dims (Fin.last k)) → Polynomial K :=
    fun t l =>
      if ht : t.val < a then
        (if l.val = t.val then Polynomial.X ^ e else 0) + (if l.val = a then 1 else 0)
      else
        if l.val = a then -1 else 0
  let remAll : Fin (dims (Fin.last k)) →
      OrderKTensor (Polynomial K) (fun m : Fin k => dims m.castSucc) :=
    fun l idx =>
      if hl : l.val < a then (∏ m : Fin k, Z ⟨l.val, hl⟩ m (idx m)).divX else remU idx
  refine hasCurveBorderRankKLe_of_lastMode_curve (e := e) T Zall cAll remAll fun l idx => ?_
  rw [sum_fin_add]
  have hleft :
      (∑ t : Fin a, cAll (Fin.castAdd 1 t) l * ∏ m : Fin k, Zall (Fin.castAdd 1 t) m (idx m)) =
        ∑ t : Fin a,
          ((if l.val = t.val then Polynomial.X ^ e else 0) + (if l.val = a then 1 else 0)) *
            ∏ m : Fin k, Z t m (idx m) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [cAll, Zall, t.isLt]
  have hright :
      (∑ t : Fin 1, cAll (Fin.natAdd a t) l * ∏ m : Fin k, Zall (Fin.natAdd a t) m (idx m)) =
        (if l.val = a then (-1 : Polynomial K) else 0) * ∏ m : Fin k, Zneg m (idx m) := by
    simp [cAll, Zall]
  rw [hleft, hright]
  by_cases hl : l.val < a
  · have hne : l.val ≠ a := by omega
    simp only [hl, ↓reduceDIte, hne, ↓reduceIte, add_zero, zero_mul, remAll]
    have hsingle :
        (∑ t : Fin a, (if l.val = t.val then Polynomial.X ^ e else 0) *
            ∏ m : Fin k, Z t m (idx m)) =
          Polynomial.X ^ e * ∏ m : Fin k, Z ⟨l.val, hl⟩ m (idx m) := by
      have : ∀ t : Fin a,
          (if l.val = t.val then Polynomial.X ^ e else 0) * ∏ m : Fin k, Z t m (idx m) =
            if t = ⟨l.val, hl⟩ then Polynomial.X ^ e * ∏ m : Fin k, Z t m (idx m) else 0 := by
        intro t
        by_cases ht : t = ⟨l.val, hl⟩
        · subst ht; simp
        · have hne' : l.val ≠ t.val := fun heq => ht (Fin.ext heq.symm)
          simp [ht, hne']
      simp_rw [this]
      simp
    rw [hsingle]
    have hsplit := hpoly_divX (∏ m : Fin k, Z ⟨l.val, hl⟩ m (idx m))
    conv_lhs => rw [hsplit]
    rw [hZ0 ⟨l.val, hl⟩ idx]
    have hl_eq : (⟨l.val, by omega⟩ : Fin (dims (Fin.last k))) = l := Fin.ext rfl
    rw [hl_eq, mul_add, ← mul_assoc, ← pow_succ]
  · have hla : l.val = a := by have := l.isLt; omega
    simp only [hla, ↓reduceIte, remAll]
    have hne_t : ∀ t : Fin a, a ≠ t.val := fun t => by omega
    have hsumZ :
        (∑ t : Fin a, ((if a = t.val then Polynomial.X ^ e else 0) + 1) *
            ∏ m : Fin k, Z t m (idx m)) =
          ∑ t : Fin a, ∏ m : Fin k, Z t m (idx m) := by
      refine Finset.sum_congr rfl fun t _ => by simp [hne_t t]
    rw [hsumZ]
    have hsub :
        (∑ t : Fin a, ∏ m : Fin k, Z t m (idx m)) + -1 * (∏ m : Fin k, Zneg m (idx m)) =
          (∑ t : Fin a, ∏ m : Fin k, Z t m (idx m)) - (∏ m : Fin k, Zneg m (idx m)) := by ring
    rw [hsub, hremU idx]
    have hla_fin : (⟨a, by omega⟩ : Fin (dims (Fin.last k))) = l := Fin.ext hla.symm
    rw [hla_fin]
    simp

/-- **Example 2.2 (`W`-State Tensor):** `W = e₀ ⊗ e₀ ⊗ e₁ + e₀ ⊗ e₁ ⊗ e₀ + e₁ ⊗ e₀ ⊗ e₀` in
`K² ⊗ K² ⊗ K²`. -/
def wStateTensor (K : Type*) [Zero K] [One K] : OrderKTensor K ![2, 2, 2] :=
  fun idx =>
    if (idx 0).val + (idx 1).val + (idx 2).val = 1 then 1 else 0

/-- **Example 2.2 (Border Rank):** Over every field `K`, `curveBorderRankK (wStateTensor K) = 2`. -/
theorem wStateTensor_curveBorderRankK_eq_two (K : Type*) [Field K] :
    curveBorderRankK (wStateTensor K) = 2 := by
  apply le_antisymm
  · apply curveBorderRankK_le_of_hasCurveBorderRankKLe
    refine ⟨1,
      fun t m i =>
        match t with
        | ⟨0, _⟩ => if i.val = 0 then 1 else Polynomial.X
        | ⟨1, _⟩ => if m = 0 then (if i.val = 0 then -1 else 0) else (if i.val = 0 then 1 else 0),
      fun idx =>
        if (idx 0).val + (idx 1).val + (idx 2).val = 2 then 1
        else if (idx 0).val + (idx 1).val + (idx 2).val = 3 then Polynomial.X else 0,
      fun idx => ?_⟩
    rw [Fin.sum_univ_two, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [wStateTensor]
    generalize idx 0 = x0; generalize idx 1 = x1; generalize idx 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> simp <;> ring
  · refine le_curveBorderRankK_of_diag_witness (m := 0) (wStateTensor K) (s := 2)
      (rowMap := id)
      (colMap := fun j p =>
        if j.val = 0 ∧ p.1.val = 1 then
          Fin.cast (by rcases p with ⟨m, _⟩; fin_cases m <;> rfl) (1 : Fin 2)
        else
          Fin.cast (by rcases p with ⟨m, _⟩; fin_cases m <;> rfl) (0 : Fin 2))
      ?_
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [flattenMode, wStateTensor, insertIdx]

/-- **Example 2.2 (Exact Tensor Rank):** Over every field `K`, `tensorRank (wStateTensor K) = 3`. -/
theorem wStateTensor_tensorRank_eq_three (K : Type*) [Field K] :
    tensorRank (wStateTensor K) = 3 := by
  apply le_antisymm
  · apply tensorRank_le_of_hasTensorRankLe
    refine ⟨fun t m i =>
      match t with
      | ⟨0, _⟩ => if m = 2 then (if i.val = 1 then 1 else 0) else (if i.val = 0 then 1 else 0)
      | ⟨1, _⟩ => if m = 1 then (if i.val = 1 then 1 else 0) else (if i.val = 0 then 1 else 0)
      | ⟨2, _⟩ => if m = 0 then (if i.val = 1 then 1 else 0) else (if i.val = 0 then 1 else 0),
      fun idx => ?_⟩
    rw [Fin.sum_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [wStateTensor]
    generalize idx 0 = x0; generalize idx 1 = x1; generalize idx 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> simp
  · by_contra hlt
    push Not at hlt
    have hr2 : HasTensorRankLe (wStateTensor K) 2 :=
      (tensorRank_le_iff (wStateTensor K) 2).mp (by omega)
    rcases hr2 with ⟨v, hv⟩
    let w : Fin 2 → Fin 3 → Fin 2 → K :=
      fun t m i => v t m (Fin.cast (by fin_cases m <;> rfl) i)
    have heval : ∀ (i j l : Fin 2),
        w 0 0 i * w 0 1 j * w 0 2 l + w 1 0 i * w 1 1 j * w 1 2 l =
          wStateTensor K (mkIdx3 i j l) := fun i j l => by
      simpa [w, Fin.sum_univ_two, Fin.prod_univ_three, mkIdx3] using hv (mkIdx3 i j l)
    have h001 : w 0 0 0 * w 0 1 0 * w 0 2 1 + w 1 0 0 * w 1 1 0 * w 1 2 1 = 1 := by
      simpa [wStateTensor, mkIdx3] using heval 0 0 1
    have h010 : w 0 0 0 * w 0 1 1 * w 0 2 0 + w 1 0 0 * w 1 1 1 * w 1 2 0 = 1 := by
      simpa [wStateTensor, mkIdx3] using heval 0 1 0
    have h100 : w 0 0 1 * w 0 1 0 * w 0 2 0 + w 1 0 1 * w 1 1 0 * w 1 2 0 = 1 := by
      simpa [wStateTensor, mkIdx3] using heval 1 0 0
    have h110 : w 0 0 1 * w 0 1 1 * w 0 2 0 + w 1 0 1 * w 1 1 1 * w 1 2 0 = 0 := by
      simpa [wStateTensor, mkIdx3] using heval 1 1 0
    have h011 : w 0 0 0 * w 0 1 1 * w 0 2 1 + w 1 0 0 * w 1 1 1 * w 1 2 1 = 0 := by
      simpa [wStateTensor, mkIdx3] using heval 0 1 1
    have h101 : w 0 0 1 * w 0 1 0 * w 0 2 1 + w 1 0 1 * w 1 1 0 * w 1 2 1 = 0 := by
      simpa [wStateTensor, mkIdx3] using heval 1 0 1
    have h111 : w 0 0 1 * w 0 1 1 * w 0 2 1 + w 1 0 1 * w 1 1 1 * w 1 2 1 = 0 := by
      simpa [wStateTensor, mkIdx3] using heval 1 1 1
    set a0 := w 0 0 0; set a1 := w 0 0 1; set b0 := w 0 1 0; set b1 := w 0 1 1
    set c0 := w 0 2 0; set c1 := w 0 2 1; set d0 := w 1 0 0; set d1 := w 1 0 1
    set e0 := w 1 1 0; set e1 := w 1 1 1; set f0 := w 1 2 0; set f1 := w 1 2 1
    have hf1_sq : f1 ^ 2 = 0 := by
      have e1' : (c0 * f1 - c1 * f0) * (a0 * b1) = f1 := by linear_combination f1 * h010 - f0 * h011
      have e2' : (c0 * f1 - c1 * f0) * (a1 * b0) = f1 := by linear_combination f1 * h100 - f0 * h101
      have e3' : (c0 * f1 - c1 * f0) * (a1 * b1) = 0 := by linear_combination f1 * h110 - f0 * h111
      linear_combination (-(f1)) * e1' - ((c0 * f1 - c1 * f0) * (a0 * b1)) * e2' +
        ((c0 * f1 - c1 * f0) * (a0 * b0)) * e3'
    have hc1_sq : c1 ^ 2 = 0 := by
      have e1' : (f0 * c1 - f1 * c0) * (d0 * e1) = c1 := by linear_combination c1 * h010 - c0 * h011
      have e2' : (f0 * c1 - f1 * c0) * (d1 * e0) = c1 := by linear_combination c1 * h100 - c0 * h101
      have e3' : (f0 * c1 - f1 * c0) * (d1 * e1) = 0 := by linear_combination c1 * h110 - c0 * h111
      linear_combination (-(c1)) * e1' - ((f0 * c1 - f1 * c0) * (d0 * e1)) * e2' +
        ((f0 * c1 - f1 * c0) * (d0 * e0)) * e3'
    have hf1 : f1 = 0 := (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hf1_sq
    have hc1 : c1 = 0 := (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hc1_sq
    rw [hc1, hf1] at h001
    norm_num at h001

/-! ## Section 3: Direct Sum, Kronecker Product, Degeneration `⊴`, & Graph Tensors -/

/-- Shape `m ↦ dims₁ m + dims₂ m` of the direct sum `T₁ ⊕ T₂`. -/
abbrev directSumDims {k : Nat} (dims₁ dims₂ : Fin k → Nat) : Fin k → Nat :=
  fun m => dims₁ m + dims₂ m

/-- Direct sum `T₁ ⊕ T₂` of two order-`k` tensors. -/
def directSum {K : Type*} [Zero K] {k : Nat} {dims₁ dims₂ : Fin k → Nat}
    (T₁ : OrderKTensor K dims₁) (T₂ : OrderKTensor K dims₂) :
    OrderKTensor K (directSumDims dims₁ dims₂) :=
  fun idx =>
    if h₁ : ∀ m : Fin k, (idx m).val < dims₁ m then
      T₁ (fun m => ⟨(idx m).val, h₁ m⟩)
    else if h₂ : ∀ m : Fin k, dims₁ m ≤ (idx m).val then
      T₂ (fun m => ⟨(idx m).val - dims₁ m, by
        have hlt := (idx m).isLt; dsimp [directSumDims] at hlt; have := h₂ m; omega⟩)
    else 0

/-- First coordinate projection `Fin (a * b) → Fin a`. -/
def fstIdx {a b : Nat} (x : Fin (a * b)) : Fin a :=
  ⟨x.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (mul_comm a b))⟩

/-- Second coordinate projection `Fin (a * b) → Fin b`. -/
def sndIdx {a b : Nat} (x : Fin (a * b)) : Fin b :=
  ⟨x.val % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hb => by
    subst hb; exact Nat.not_lt_zero x.val (by simpa using x.isLt))⟩

/-- Canonical pairing `Fin a → Fin b → Fin (a * b)`. -/
def pairIdx {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b hi⟩

/-- Round-trip `fstIdx (pairIdx i j) = i`. -/
@[simp] theorem fstIdx_pairIdx {a b : Nat} (i : Fin a) (j : Fin b) :
    fstIdx (pairIdx i j) = i := by
  ext
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
  simp only [fstIdx, pairIdx]
  rw [mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Round-trip `sndIdx (pairIdx i j) = j`. -/
@[simp] theorem sndIdx_pairIdx {a b : Nat} (i : Fin a) (j : Fin b) :
    sndIdx (pairIdx i j) = j := by
  ext
  simp only [sndIdx, pairIdx]
  rw [mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Round-trip `pairIdx (fstIdx x) (sndIdx x) = x`. -/
@[simp] theorem pairIdx_fstIdx_sndIdx {a b : Nat} (x : Fin (a * b)) :
    pairIdx (fstIdx x) (sndIdx x) = x := by
  ext
  simp only [pairIdx, fstIdx, sndIdx]
  rw [mul_comm, Nat.div_add_mod]

/-- Equivalence `Fin a × Fin b ≃ Fin (a * b)` given by `pairIdx` and `(fstIdx, sndIdx)`. -/
def pairIdxEquiv (a b : Nat) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := pairIdx p.1 p.2
  invFun x := (fstIdx x, sndIdx x)
  left_inv p := by ext <;> simp
  right_inv x := pairIdx_fstIdx_sndIdx x

/-- Encode a tuple `Fin N → Fin d` as an index in `Fin (d ^ N)`. -/
def tupleToPowIdx {d : Nat} : ∀ {N : Nat}, (Fin N → Fin d) → Fin (d ^ N)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | _ + 1, f => pairIdx (tupleToPowIdx (fun j => f j.castSucc)) (f (Fin.last _))

/-- Decode an index in `Fin (d ^ N)` to a tuple `Fin N → Fin d`. -/
def powIdxToTuple {d : Nat} : ∀ {N : Nat}, Fin (d ^ N) → (Fin N → Fin d)
  | 0, _ => fun i => Fin.elim0 i
  | _ + 1, x => Fin.lastCases (sndIdx x) (powIdxToTuple (fstIdx x))

/-- Round-trip `powIdxToTuple (tupleToPowIdx f) = f`. -/
@[simp] theorem powIdxToTuple_tupleToPowIdx {d : Nat} :
    ∀ {N : Nat} (f : Fin N → Fin d), powIdxToTuple (tupleToPowIdx f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | N + 1, f => by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [powIdxToTuple, tupleToPowIdx]
      · intro i
        simp [powIdxToTuple, tupleToPowIdx, powIdxToTuple_tupleToPowIdx (N := N)]

/-- Round-trip `tupleToPowIdx (powIdxToTuple x) = x`. -/
@[simp] theorem tupleToPowIdx_powIdxToTuple {d : Nat} :
    ∀ {N : Nat} (x : Fin (d ^ N)), tupleToPowIdx (powIdxToTuple x) = x
  | 0, x => Fin.ext (by
      have hx := x.isLt; simp only [pow_zero] at hx; simp only [tupleToPowIdx]; omega)
  | N + 1, x => by
      simp only [tupleToPowIdx, powIdxToTuple, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [tupleToPowIdx_powIdxToTuple (N := N)]
      exact pairIdx_fstIdx_sndIdx (a := d ^ N) (b := d) x

/-- Shape `m ↦ dims₁ m * dims₂ m` of the Kronecker product `T₁ ⊠ T₂`. -/
abbrev kronDims {k : Nat} (dims₁ dims₂ : Fin k → Nat) : Fin k → Nat :=
  fun m => dims₁ m * dims₂ m

/-- Kronecker product `T₁ ⊠ T₂` of two order-`k` tensors. -/
def kronTensor {K : Type*} [Mul K] {k : Nat} {dims₁ dims₂ : Fin k → Nat}
    (T₁ : OrderKTensor K dims₁) (T₂ : OrderKTensor K dims₂) :
    OrderKTensor K (kronDims dims₁ dims₂) :=
  fun idx => T₁ (fun m => fstIdx (idx m)) * T₂ (fun m => sndIdx (idx m))

/-- `N`-th Kronecker power `T^{⊠ N}` of shape `m ↦ (dims m)^N`. -/
def kronPow {K : Type*} [One K] [Mul K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) : (N : Nat) → OrderKTensor K (fun m => (dims m) ^ N)
  | 0 => fun _ => 1
  | N + 1 => kronTensor (kronPow T N) T

/-- Coordinate evaluation of `kronPow T N` as a product over `Fin N`. -/
theorem kronPow_apply {K : Type*} [CommMonoid K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) :
    ∀ (N : Nat) (idx : MultiIdx (fun m => dims m ^ N)),
      kronPow T N idx = ∏ j : Fin N, T (fun m => powIdxToTuple (idx m) j)
  | 0, _ => by simp [kronPow]
  | N + 1, idx => by
      simp only [kronPow, kronTensor, kronPow_apply T N, Fin.prod_univ_castSucc,
        powIdxToTuple, Fin.lastCases_castSucc, Fin.lastCases_last]

/-- The order-`k` rank-`r` unit tensor `u_k(r) = ∑_{i=1}^r e_i^{(1)} ⊗ ⋯ ⊗ e_i^{(k)}` (`k ≥ 1`). -/
def unitTensor (K : Type*) [Zero K] [One K] (k r : Nat) [NeZero k] :
    OrderKTensor K (fun _ : Fin k => r) :=
  fun idx => if ∀ m : Fin k, idx m = idx 0 then 1 else 0

/-- **Algebraic-Curve Degeneration `S ⊴ T`:** `S` is a polynomial-curve degeneration of `T` over
`[CommRing K]` if there exist an order `e`, polynomial mode matrices `A m`, and remainder `rem`
such that `∑ idxT, (∏ m, A m (idxS m) (idxT m)) * C (T idxT) = X^e * C (S idxS) + X^(e+1) * rem`. -/
def CurveDegeneratesTo {K : Type*} [CommRing K] {k : Nat}
    {dimsS dimsT : Fin k → Nat}
    (S : OrderKTensor K dimsS) (T : OrderKTensor K dimsT) : Prop :=
  ∃ (e : Nat)
    (A : ∀ m : Fin k, Fin (dimsS m) → Fin (dimsT m) → Polynomial K)
    (rem : OrderKTensor (Polynomial K) dimsS),
    ∀ idxS,
      (∑ idxT : MultiIdx dimsT,
          (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (T idxT)) =
        Polynomial.X ^ e * Polynomial.C (S idxS) + Polynomial.X ^ (e + 1) * rem idxS

/-- Constant mode-wise coordinate restriction induces an order-`0` degeneration `S ⊴ T`. -/
theorem curveDegeneratesTo_of_coordMap {K : Type*} [CommRing K] {k : Nat}
    {dimsS dimsT : Fin k → Nat} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT}
    (f : ∀ m : Fin k, Fin (dimsS m) → Fin (dimsT m))
    (hf : ∀ idxS, S idxS = T (fun m => f m (idxS m))) :
    CurveDegeneratesTo S T := by
  classical
  refine ⟨0, fun m i j => if j = f m i then 1 else 0, 0, fun idxS => ?_⟩
  simp only [Pi.zero_apply, mul_zero, add_zero, pow_zero, one_mul]
  have hterm : ∀ idxT : MultiIdx dimsT,
      (∏ m : Fin k, (if idxT m = f m (idxS m) then (1 : Polynomial K) else 0)) *
          Polynomial.C (T idxT) =
        if idxT = (fun m => f m (idxS m)) then Polynomial.C (T idxT) else 0 := by
    intro idxT
    by_cases heq : idxT = fun m => f m (idxS m)
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hne : ∃ m : Fin k, idxT m ≠ f m (idxS m) := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      rcases hne with ⟨m, hm⟩
      have hp0 : (∏ j : Fin k,
          (if idxT j = f j (idxS j) then (1 : Polynomial K) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
      rw [hp0, zero_mul]
  simp_rw [hterm]
  simp [hf idxS]

/-- Reflexivity of `CurveDegeneratesTo`. -/
theorem curveDegeneratesTo_refl {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) : CurveDegeneratesTo T T :=
  curveDegeneratesTo_of_coordMap (fun _ i => i) (fun _ => rfl)

/-- **Transitivity of `CurveDegeneratesTo` Over Arbitrary `[CommRing K]`:**
Substituting `X ↦ X^(e₁ + 1)` into the second degeneration yields a composite degeneration
without any field-size or characteristic restriction. -/
theorem curveDegeneratesTo_trans {K : Type*} [CommRing K] {k : Nat}
    {dimsR dimsS dimsT : Fin k → Nat}
    {R : OrderKTensor K dimsR} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT}
    (hRS : CurveDegeneratesTo R S) (hST : CurveDegeneratesTo S T) :
    CurveDegeneratesTo R T := by
  classical
  rcases hRS with ⟨e₁, A, rem₁, hA⟩
  rcases hST with ⟨e₂, B, rem₂, hB⟩
  set D := e₁ + 1
  let subst : Polynomial K →+* Polynomial K := Polynomial.compRingHom (Polynomial.X ^ D)
  have hsubst_C : ∀ c : K, subst (Polynomial.C c) = Polynomial.C c := fun c => by
    simp [subst]
  have hsubst_X : subst Polynomial.X = Polynomial.X ^ D := by
    simp [subst]
  let B' : ∀ m : Fin k, Fin (dimsS m) → Fin (dimsT m) → Polynomial K :=
    fun m s j => subst (B m s j)
  let rem₂' : OrderKTensor (Polynomial K) dimsS := fun idxS => subst (rem₂ idxS)
  have hB' : ∀ idxS,
      (∑ idxT : MultiIdx dimsT,
          (∏ m : Fin k, B' m (idxS m) (idxT m)) * Polynomial.C (T idxT)) =
        Polynomial.X ^ (D * e₂) * Polynomial.C (S idxS) +
          Polynomial.X ^ (D * (e₂ + 1)) * rem₂' idxS := by
    intro idxS
    have h := congrArg subst (hB idxS)
    simp only [map_sum, map_add, map_mul, map_prod, map_pow, hsubst_C, hsubst_X, ← pow_mul] at h
    exact h
  let Cmat : ∀ m : Fin k, Fin (dimsR m) → Fin (dimsT m) → Polynomial K :=
    fun m i j => ∑ s : Fin (dimsS m), A m i s * B' m s j
  let err : OrderKTensor (Polynomial K) dimsR :=
    fun idxR => ∑ idxS : MultiIdx dimsS, (∏ m : Fin k, A m (idxR m) (idxS m)) * rem₂' idxS
  refine ⟨D * e₂ + e₁, Cmat, fun idxR => rem₁ idxR + err idxR, fun idxR => ?_⟩
  have hprod_expand : ∀ idxT : MultiIdx dimsT,
      (∏ m : Fin k, Cmat m (idxR m) (idxT m)) =
        ∑ idxS : MultiIdx dimsS,
          (∏ m : Fin k, A m (idxR m) (idxS m)) * (∏ m : Fin k, B' m (idxS m) (idxT m)) := by
    intro idxT
    simp only [Cmat]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idxS _ => ?_
    rw [Finset.prod_mul_distrib]
  calc
    (∑ idxT : MultiIdx dimsT,
        (∏ m : Fin k, Cmat m (idxR m) (idxT m)) * Polynomial.C (T idxT))
        = ∑ idxT : MultiIdx dimsT, ∑ idxS : MultiIdx dimsS,
            ((∏ m : Fin k, A m (idxR m) (idxS m)) *
              ((∏ m : Fin k, B' m (idxS m) (idxT m)) * Polynomial.C (T idxT))) := by
          refine Finset.sum_congr rfl fun idxT _ => ?_
          rw [hprod_expand idxT, Finset.sum_mul]
          refine Finset.sum_congr rfl fun idxS _ => by ring
    _ = ∑ idxS : MultiIdx dimsS, (∏ m : Fin k, A m (idxR m) (idxS m)) *
          (∑ idxT : MultiIdx dimsT,
            (∏ m : Fin k, B' m (idxS m) (idxT m)) * Polynomial.C (T idxT)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idxS _ => by rw [← Finset.mul_sum]
    _ = ∑ idxS : MultiIdx dimsS, (∏ m : Fin k, A m (idxR m) (idxS m)) *
          (Polynomial.X ^ (D * e₂) * Polynomial.C (S idxS) +
            Polynomial.X ^ (D * (e₂ + 1)) * rem₂' idxS) := by
          refine Finset.sum_congr rfl fun idxS _ => by rw [hB' idxS]
    _ = Polynomial.X ^ (D * e₂) *
          (∑ idxS : MultiIdx dimsS,
            (∏ m : Fin k, A m (idxR m) (idxS m)) * Polynomial.C (S idxS)) +
          Polynomial.X ^ (D * (e₂ + 1)) * err idxR := by
          have h1 :
              (∑ idxS : MultiIdx dimsS,
                (∏ m : Fin k, A m (idxR m) (idxS m)) *
                  (Polynomial.X ^ (D * e₂) * Polynomial.C (S idxS))) =
                Polynomial.X ^ (D * e₂) *
                  ∑ idxS : MultiIdx dimsS,
                    (∏ m : Fin k, A m (idxR m) (idxS m)) * Polynomial.C (S idxS) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun idxS _ => (mul_left_comm _ _ _).symm
          have h2 :
              (∑ idxS : MultiIdx dimsS,
                (∏ m : Fin k, A m (idxR m) (idxS m)) *
                  (Polynomial.X ^ (D * (e₂ + 1)) * rem₂' idxS)) =
                Polynomial.X ^ (D * (e₂ + 1)) * err idxR := by
            dsimp only [err]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun idxS _ => (mul_left_comm _ _ _).symm
          rw [Finset.sum_congr rfl fun idxS _ => mul_add _ _ _, Finset.sum_add_distrib, h1, h2]
    _ = Polynomial.X ^ (D * e₂) *
          (Polynomial.X ^ e₁ * Polynomial.C (R idxR) + Polynomial.X ^ (e₁ + 1) * rem₁ idxR) +
          Polynomial.X ^ (D * (e₂ + 1)) * err idxR := by
          rw [hA idxR]
    _ = Polynomial.X ^ (D * e₂ + e₁) * Polynomial.C (R idxR) +
          Polynomial.X ^ (D * e₂ + e₁ + 1) * (rem₁ idxR + err idxR) := by
          have hexp : D * (e₂ + 1) = D * e₂ + e₁ + 1 := by dsimp [D]; ring
          have h1 : D * e₂ + (e₁ + 1) = D * e₂ + e₁ + 1 := by omega
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp, h1, add_assoc,
            ← mul_add]

/-- Compatibility of `CurveDegeneratesTo` with Kronecker product `⊠`. -/
theorem curveDegeneratesTo_kron {K : Type*} [CommRing K] {k : Nat}
    {dS₁ dT₁ dS₂ dT₂ : Fin k → Nat}
    {S₁ : OrderKTensor K dS₁} {T₁ : OrderKTensor K dT₁}
    {S₂ : OrderKTensor K dS₂} {T₂ : OrderKTensor K dT₂}
    (h₁ : CurveDegeneratesTo S₁ T₁) (h₂ : CurveDegeneratesTo S₂ T₂) :
    CurveDegeneratesTo (kronTensor S₁ S₂) (kronTensor T₁ T₂) := by
  classical
  rcases h₁ with ⟨e₁, A₁, rem₁, hA₁⟩
  rcases h₂ with ⟨e₂, A₂, rem₂, hA₂⟩
  refine ⟨e₁ + e₂,
    fun m i j => A₁ m (fstIdx i) (fstIdx j) * A₂ m (sndIdx i) (sndIdx j),
    fun idxS =>
      Polynomial.C (S₁ (fun m => fstIdx (idxS m))) * rem₂ (fun m => sndIdx (idxS m)) +
      rem₁ (fun m => fstIdx (idxS m)) * Polynomial.C (S₂ (fun m => sndIdx (idxS m))) +
      Polynomial.X * rem₁ (fun m => fstIdx (idxS m)) * rem₂ (fun m => sndIdx (idxS m)),
    fun idxS => ?_⟩
  let eqIdx : MultiIdx dT₁ × MultiIdx dT₂ ≃ MultiIdx (kronDims dT₁ dT₂) :=
    { toFun := fun p m => pairIdx (p.1 m) (p.2 m)
      invFun := fun idx => (fun m => fstIdx (idx m), fun m => sndIdx (idx m))
      left_inv := fun p => Prod.ext (funext fun m => fstIdx_pairIdx _ _)
        (funext fun m => sndIdx_pairIdx _ _)
      right_inv := fun idx => funext fun m => pairIdx_fstIdx_sndIdx (idx m) }
  rw [← Equiv.sum_comp eqIdx]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (idxT₁ : MultiIdx dT₁) (idxT₂ : MultiIdx dT₂),
      (∏ m : Fin k, A₁ m (fstIdx (idxS m)) (fstIdx (eqIdx (idxT₁, idxT₂) m)) *
          A₂ m (sndIdx (idxS m)) (sndIdx (eqIdx (idxT₁, idxT₂) m))) *
          Polynomial.C (kronTensor T₁ T₂ (eqIdx (idxT₁, idxT₂))) =
        ((∏ m : Fin k, A₁ m (fstIdx (idxS m)) (idxT₁ m)) * Polynomial.C (T₁ idxT₁)) *
          ((∏ m : Fin k, A₂ m (sndIdx (idxS m)) (idxT₂ m)) * Polynomial.C (T₂ idxT₂)) := by
    intro idxT₁ idxT₂
    change (∏ m : Fin k, A₁ m (fstIdx (idxS m)) (fstIdx (pairIdx (idxT₁ m) (idxT₂ m))) *
        A₂ m (sndIdx (idxS m)) (sndIdx (pairIdx (idxT₁ m) (idxT₂ m)))) *
        Polynomial.C (T₁ (fun m => fstIdx (pairIdx (idxT₁ m) (idxT₂ m))) *
          T₂ (fun m => sndIdx (pairIdx (idxT₁ m) (idxT₂ m)))) = _
    simp only [fstIdx_pairIdx, sndIdx_pairIdx, map_mul, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum, hA₁ (fun m => fstIdx (idxS m)), hA₂ (fun m => sndIdx (idxS m))]
  simp only [kronTensor, map_mul, pow_add, pow_succ]
  ring

/-- Compatibility of `CurveDegeneratesTo` with Kronecker powers `T^{⊠ N}`. -/
theorem curveDegeneratesTo_kronPow {K : Type*} [CommRing K] {k : Nat}
    {dimsS dimsT : Fin k → Nat} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT}
    (h : CurveDegeneratesTo S T) : ∀ N : Nat, CurveDegeneratesTo (kronPow S N) (kronPow T N)
  | 0 => curveDegeneratesTo_refl _
  | N + 1 => curveDegeneratesTo_kron (curveDegeneratesTo_kronPow h N) h

/-- Shifting the approximation order `e` of a `CurveDegeneratesTo` witness upward by `d` (`k ≥ 1`). -/
private lemma curveDegeneratesTo_shift_order {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dimsS dimsT : Fin k → Nat} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT}
    {e d : Nat}
    (A : ∀ m : Fin k, Fin (dimsS m) → Fin (dimsT m) → Polynomial K)
    (rem : OrderKTensor (Polynomial K) dimsS)
    (hA : ∀ idxS, (∑ idxT : MultiIdx dimsT,
        (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (T idxT)) =
      Polynomial.X ^ e * Polynomial.C (S idxS) + Polynomial.X ^ (e + 1) * rem idxS) :
    ∃ A' : ∀ m : Fin k, Fin (dimsS m) → Fin (dimsT m) → Polynomial K,
      ∀ idxS, (∑ idxT : MultiIdx dimsT,
          (∏ m : Fin k, A' m (idxS m) (idxT m)) * Polynomial.C (T idxT)) =
        Polynomial.X ^ (e + d) * Polynomial.C (S idxS) +
          Polynomial.X ^ (e + d + 1) * rem idxS := by
  classical
  refine ⟨fun m i j => if m = 0 then Polynomial.X ^ d * A m i j else A m i j, fun idxS => ?_⟩
  have hprod : ∀ idxT : MultiIdx dimsT,
      (∏ m : Fin k,
          if m = 0 then Polynomial.X ^ d * A m (idxS m) (idxT m) else A m (idxS m) (idxT m)) =
        Polynomial.X ^ d * ∏ m : Fin k, A m (idxS m) (idxT m) := by
    intro idxT
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun m => if m = 0 then Polynomial.X ^ d * A m (idxS m) (idxT m)
        else A m (idxS m) (idxT m)) (Finset.mem_univ (0 : Fin k))
    have hsplit2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun m => A m (idxS m) (idxT m)) (Finset.mem_univ (0 : Fin k))
    rw [← hsplit, ← hsplit2]
    simp only [↓reduceIte]
    have herase :
        (∏ m ∈ Finset.univ.erase (0 : Fin k),
            if m = 0 then Polynomial.X ^ d * A m (idxS m) (idxT m)
            else A m (idxS m) (idxT m)) =
          ∏ m ∈ Finset.univ.erase (0 : Fin k), A m (idxS m) (idxT m) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp [hne]
    rw [herase]; ring
  calc
    (∑ idxT : MultiIdx dimsT,
        (∏ m : Fin k, if m = 0 then Polynomial.X ^ d * A m (idxS m) (idxT m)
          else A m (idxS m) (idxT m)) * Polynomial.C (T idxT))
        = Polynomial.X ^ d * ∑ idxT : MultiIdx dimsT,
            (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (T idxT) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idxT _ => by rw [hprod idxT, mul_assoc]
    _ = Polynomial.X ^ d *
          (Polynomial.X ^ e * Polynomial.C (S idxS) + Polynomial.X ^ (e + 1) * rem idxS) := by
          rw [hA idxS]
    _ = Polynomial.X ^ (e + d) * Polynomial.C (S idxS) +
          Polynomial.X ^ (e + d + 1) * rem idxS := by
          rw [pow_add, pow_add, pow_succ, pow_succ]; ring

/-- Compatibility of `CurveDegeneratesTo` with direct sum `⊕` (for `k ≥ 1`). -/
theorem curveDegeneratesTo_directSum {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dS₁ dT₁ dS₂ dT₂ : Fin k → Nat}
    {S₁ : OrderKTensor K dS₁} {T₁ : OrderKTensor K dT₁}
    {S₂ : OrderKTensor K dS₂} {T₂ : OrderKTensor K dT₂}
    (h₁ : CurveDegeneratesTo S₁ T₁) (h₂ : CurveDegeneratesTo S₂ T₂) :
    CurveDegeneratesTo (directSum S₁ S₂) (directSum T₁ T₂) := by
  classical
  rcases h₁ with ⟨e₁, A₁, rem₁, hA₁⟩
  rcases h₂ with ⟨e₂, A₂, rem₂, hA₂⟩
  set e := max e₁ e₂
  obtain ⟨A₁', hA₁'⟩ := curveDegeneratesTo_shift_order (d := e - e₁) A₁ rem₁ hA₁
  obtain ⟨A₂', hA₂'⟩ := curveDegeneratesTo_shift_order (d := e - e₂) A₂ rem₂ hA₂
  have he₁ : e₁ + (e - e₁) = e := Nat.add_sub_of_le (le_max_left e₁ e₂)
  have he₂ : e₂ + (e - e₂) = e := Nat.add_sub_of_le (le_max_right e₁ e₂)
  let A : ∀ m : Fin k, Fin (directSumDims dS₁ dS₂ m) →
      Fin (directSumDims dT₁ dT₂ m) → Polynomial K :=
    fun m i j =>
      if hi : i.val < dS₁ m then
        if hj : j.val < dT₁ m then A₁' m ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < dT₁ m then 0
        else A₂' m
          ⟨i.val - dS₁ m, by have := i.isLt; dsimp [directSumDims] at this; omega⟩
          ⟨j.val - dT₁ m, by have := j.isLt; dsimp [directSumDims] at this; omega⟩
  refine ⟨e, A, directSum rem₁ rem₂, fun idxS => ?_⟩
  by_cases hs₁ : ∀ m : Fin k, (idxS m).val < dS₁ m
  · have honly₁ : ∀ idxT : MultiIdx (directSumDims dT₁ dT₂),
        ¬ (∀ m : Fin k, (idxT m).val < dT₁ m) →
          (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (directSum T₁ T₂ idxT) = 0 := by
      intro idxT hnot
      push Not at hnot
      rcases hnot with ⟨m, hm⟩
      have hlt : ¬ (idxT m).val < dT₁ m := by omega
      have hp0 : (∏ j : Fin k, A j (idxS j) (idxT j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (by simp [A, hs₁ m, hlt])
      rw [hp0, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idxT : MultiIdx (directSumDims dT₁ dT₂) => ∀ m : Fin k, (idxT m).val < dT₁ m)]
    have hzero : (∑ idxT ∈ Finset.univ.filter
        (fun idxT : MultiIdx (directSumDims dT₁ dT₂) => ¬ ∀ m, (idxT m).val < dT₁ m),
        (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (directSum T₁ T₂ idxT)) = 0 :=
      Finset.sum_eq_zero fun idxT hmem => honly₁ idxT (Finset.mem_filter.mp hmem).2
    rw [hzero, add_zero]
    have hbij :
        (∑ idxT ∈ Finset.univ.filter
            (fun idxT : MultiIdx (directSumDims dT₁ dT₂) => ∀ m, (idxT m).val < dT₁ m),
            (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (directSum T₁ T₂ idxT)) =
          ∑ idxT₁ : MultiIdx dT₁,
            (∏ m : Fin k, A₁' m ⟨(idxS m).val, hs₁ m⟩ (idxT₁ m)) * Polynomial.C (T₁ idxT₁) := by
      refine Finset.sum_bij (fun idxT hmem =>
          fun m => ⟨(idxT m).val, (Finset.mem_filter.mp hmem).2 m⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        funext m
        have hm := congrArg (Fin.val (n := dT₁ m)) (congrFun hab m)
        exact Fin.ext hm
      · intro idxT₁ _
        refine ⟨fun m => ⟨(idxT₁ m).val, by
          dsimp [directSumDims]; exact Nat.lt_add_right (dT₂ m) (idxT₁ m).isLt⟩, ?_, ?_⟩
        · simp [(idxT₁ _).isLt]
        · funext m; ext; rfl
      · intro idxT hmem
        have ht₁ := (Finset.mem_filter.mp hmem).2
        rw [directSum, dite_eq_left ht₁]
        congr 1
        refine Finset.prod_congr rfl fun m _ => by simp [A, hs₁ m, ht₁ m]
    rw [hbij, hA₁', he₁]
    rw [directSum, dite_eq_left hs₁, directSum, dite_eq_left hs₁]
  · by_cases hs₂ : ∀ m : Fin k, dS₁ m ≤ (idxS m).val
    · have hnotlt : ∀ m : Fin k, ¬ (idxS m).val < dS₁ m := fun m => by have := hs₂ m; omega
      have honly₂ : ∀ idxT : MultiIdx (directSumDims dT₁ dT₂),
          ¬ (∀ m : Fin k, dT₁ m ≤ (idxT m).val) →
            (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (directSum T₁ T₂ idxT) = 0 := by
        intro idxT hnot
        push Not at hnot
        rcases hnot with ⟨m, hm⟩
        have hp0 : (∏ j : Fin k, A j (idxS j) (idxT j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m) (by simp [A, hnotlt m, hm])
        rw [hp0, zero_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun idxT : MultiIdx (directSumDims dT₁ dT₂) => ∀ m : Fin k, dT₁ m ≤ (idxT m).val)]
      have hzero : (∑ idxT ∈ Finset.univ.filter
          (fun idxT : MultiIdx (directSumDims dT₁ dT₂) => ¬ ∀ m, dT₁ m ≤ (idxT m).val),
          (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (directSum T₁ T₂ idxT)) = 0 :=
        Finset.sum_eq_zero fun idxT hmem => honly₂ idxT (Finset.mem_filter.mp hmem).2
      rw [hzero, add_zero]
      have hbij :
          (∑ idxT ∈ Finset.univ.filter
              (fun idxT : MultiIdx (directSumDims dT₁ dT₂) => ∀ m, dT₁ m ≤ (idxT m).val),
              (∏ m : Fin k, A m (idxS m) (idxT m)) * Polynomial.C (directSum T₁ T₂ idxT)) =
            ∑ idxT₂ : MultiIdx dT₂,
              (∏ m : Fin k, A₂' m
                ⟨(idxS m).val - dS₁ m, by
                  have := (idxS m).isLt; dsimp [directSumDims] at this; have := hs₂ m; omega⟩
                (idxT₂ m)) * Polynomial.C (T₂ idxT₂) := by
        refine Finset.sum_bij (fun idxT hmem =>
            fun m => ⟨(idxT m).val - dT₁ m, by
              have hlt := (idxT m).isLt; dsimp [directSumDims] at hlt
              have := (Finset.mem_filter.mp hmem).2 m; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          funext m; apply Fin.ext
          have h1 := (Finset.mem_filter.mp ha).2 m
          have h2 := (Finset.mem_filter.mp hb).2 m
          have hsub := congrArg (Fin.val (n := dT₂ m)) (congrFun hab m)
          dsimp at hsub; omega
        · intro idxT₂ _
          refine ⟨fun m => ⟨dT₁ m + (idxT₂ m).val, by
            dsimp [directSumDims]; exact Nat.add_lt_add_left (idxT₂ m).isLt _⟩, ?_, ?_⟩
          · simp
          · funext m; ext; simp
        · intro idxT hmem
          have ht₂ := (Finset.mem_filter.mp hmem).2
          have hnot_ht₁ : ¬ ∀ m : Fin k, (idxT m).val < dT₁ m := by
            intro h; have := h 0; have := ht₂ 0; omega
          rw [directSum, dite_eq_right hnot_ht₁, dite_eq_left ht₂]
          congr 1
          refine Finset.prod_congr rfl fun m _ => by
            have hnt : ¬ (idxT m).val < dT₁ m := by have := ht₂ m; omega
            simp [A, hnotlt m, hnt]
      rw [hbij, hA₂', he₂]
      rw [directSum, dite_eq_right hs₁, dite_eq_left hs₂,
        directSum, dite_eq_right hs₁, dite_eq_left hs₂]
    · rw [directSum, dite_eq_right hs₁, dite_eq_right hs₂,
        directSum, dite_eq_right hs₁, dite_eq_right hs₂]
      simp only [map_zero, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun idxT _ => ?_
      push Not at hs₁ hs₂
      rcases hs₁ with ⟨m₁, hm₁⟩
      rcases hs₂ with ⟨m₂, hm₂⟩
      by_cases ht₁ : (idxT m₁).val < dT₁ m₁
      · have hnt : ¬ (idxS m₁).val < dS₁ m₁ := by omega
        have hp0 : (∏ m : Fin k, A m (idxS m) (idxT m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m₁) (by simp [A, hnt, ht₁])
        rw [hp0, zero_mul]
      · by_cases ht₂ : (idxT m₂).val < dT₁ m₂
        · by_cases hall₁ : ∀ m : Fin k, (idxT m).val < dT₁ m
          · exact absurd (hall₁ m₁) ht₁
          · by_cases hall₂ : ∀ m : Fin k, dT₁ m ≤ (idxT m).val
            · have := hall₂ m₂; omega
            · rw [directSum, dite_eq_right hall₁, dite_eq_right hall₂, map_zero, mul_zero]
        · have hp0 : (∏ m : Fin k, A m (idxS m) (idxT m)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m₂) (by simp [A, hm₂, ht₂])
          rw [hp0, zero_mul]

/-- **Equation (1) of CGZ20:** Over arbitrary `[CommRing K]` (`k ≥ 1`),
`HasCurveBorderRankKLe T r ↔ CurveDegeneratesTo T (unitTensor K k r)`. -/
theorem hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor {K : Type*} [CommRing K]
    {k : Nat} [NeZero k] {dims : Fin k → Nat} (T : OrderKTensor K dims) (r : Nat) :
    HasCurveBorderRankKLe T r ↔ CurveDegeneratesTo T (unitTensor K k r) := by
  classical
  have hsum_unit :
      ∀ (A : ∀ m : Fin k, Fin (dims m) → Fin r → Polynomial K) (idx : MultiIdx dims),
        (∑ idxT : MultiIdx (fun _ : Fin k => r),
            (∏ m : Fin k, A m (idx m) (idxT m)) *
              Polynomial.C (unitTensor K k r idxT)) =
          ∑ t : Fin r, ∏ m : Fin k, A m (idx m) t := by
    intro A idx
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idxT : MultiIdx (fun _ : Fin k => r) => ∀ m : Fin k, idxT m = idxT 0)]
    have hzero :
        (∑ idxT ∈ Finset.univ.filter
            (fun idxT : MultiIdx (fun _ : Fin k => r) => ¬ ∀ m, idxT m = idxT 0),
            (∏ m : Fin k, A m (idx m) (idxT m)) *
              Polynomial.C (unitTensor K k r idxT)) = 0 :=
      Finset.sum_eq_zero fun idxT hmem => by
        simp [unitTensor, (Finset.mem_filter.mp hmem).2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun idxT _ => idxT 0) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      funext m
      rw [(Finset.mem_filter.mp ha).2 m, (Finset.mem_filter.mp hb).2 m, hab]
    · intro t _
      exact ⟨fun _ => t, by simp, rfl⟩
    · intro idxT hmem
      have hconst := (Finset.mem_filter.mp hmem).2
      rw [unitTensor, ite_eq_left hconst, map_one, mul_one]
      exact Finset.prod_congr rfl fun m _ => by rw [hconst m]
  constructor
  · rintro ⟨e, v, rem, hv⟩
    refine ⟨e, fun m i t => v t m i, rem, fun idx => ?_⟩
    rw [hsum_unit (fun m i t => v t m i) idx, hv idx]
  · rintro ⟨e, A, rem, hA⟩
    refine ⟨e, fun t m i => A m i t, rem, fun idx => ?_⟩
    rw [← hsum_unit A idx, hA idx]

/-- Degeneration monotonicity of `HasCurveBorderRankKLe`. -/
theorem hasCurveBorderRankKLe_of_degeneratesTo {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dimsS dimsT : Fin k → Nat} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT} {r : Nat}
    (hST : CurveDegeneratesTo S T) (hT : HasCurveBorderRankKLe T r) :
    HasCurveBorderRankKLe S r :=
  (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor S r).mpr
    (curveDegeneratesTo_trans hST
      ((hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor T r).mp hT))

/-- Degeneration monotonicity of `curveBorderRankK`. -/
theorem curveBorderRankK_le_of_degeneratesTo {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dimsS dimsT : Fin k → Nat} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT}
    (hST : CurveDegeneratesTo S T) : curveBorderRankK S ≤ curveBorderRankK T :=
  curveBorderRankK_le_of_hasCurveBorderRankKLe
    (hasCurveBorderRankKLe_of_degeneratesTo hST (hasCurveBorderRankKLe_curveBorderRankK T))

/-- Exact curve border rank of the unit tensor `u_k(r)` is `r` over every field `K` (`2 ≤ k`). -/
theorem unitTensor_curveBorderRankK_eq {K : Type*} [Field K] {k : Nat} [NeZero k]
    (hk : 2 ≤ k) (r : Nat) : curveBorderRankK (unitTensor K k r) = r := by
  apply le_antisymm
  · exact curveBorderRankK_le_of_hasCurveBorderRankKLe
      ((hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor _ r).mpr (curveDegeneratesTo_refl _))
  · refine le_curveBorderRankK_of_diag_witness (m := 0) (unitTensor K k r) (s := r)
      (rowMap := id) (colMap := fun j _ => j) ?_
    intro i j
    by_cases h : i = j
    · subst h
      simp only [flattenMode, unitTensor, id_eq, ↓reduceIte]
      have hall : ∀ m : Fin k,
          insertIdx (dims := fun _ : Fin k => r) 0 i (fun _ => i) m =
          insertIdx (dims := fun _ : Fin k => r) 0 i (fun _ => i) 0 := by
        intro m; by_cases hm : m = 0 <;> simp [insertIdx, hm]
      rw [ite_eq_left hall]
    · simp only [flattenMode, unitTensor, id_eq, h, ↓reduceIte]
      have hnot : ¬ ∀ m : Fin k,
          insertIdx (dims := fun _ : Fin k => r) 0 i (fun _ => j) m =
          insertIdx (dims := fun _ : Fin k => r) 0 i (fun _ => j) 0 := by
        intro hall
        have h1 := hall ⟨1, by omega⟩
        have hne1 : (⟨1, by omega⟩ : Fin k) ≠ 0 := by
          intro heq; have := congrArg Fin.val heq; simp at this
        simp [insertIdx, hne1] at h1
        exact h h1.symm
      rw [ite_eq_right hnot]

/-- Unit tensor monotonicity: `r₁ ≤ r₂ → u_k(r₁) ⊴ u_k(r₂)`. -/
theorem unitTensor_mono_degen {K : Type*} [CommRing K] {k : Nat} [NeZero k] {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) : CurveDegeneratesTo (unitTensor K k r₁) (unitTensor K k r₂) := by
  refine curveDegeneratesTo_of_coordMap (fun _ i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩) ?_
  intro idx
  simp only [unitTensor]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 fun m => Fin.ext (by have := congrArg Fin.val (h1 m); exact this)).elim
  · exact (h1 fun m => Fin.ext (by have := congrArg Fin.val (h2 m); exact this)).elim
  · rfl

/-- Unit tensor Kronecker product: `u_k(r₁ * r₂) ⊴ u_k(r₁) ⊠ u_k(r₂)`. -/
theorem unitTensor_kron_degen {K : Type*} [CommRing K] {k : Nat} [NeZero k] (r₁ r₂ : Nat) :
    CurveDegeneratesTo (unitTensor K k (r₁ * r₂))
      (kronTensor (unitTensor K k r₁) (unitTensor K k r₂)) := by
  refine curveDegeneratesTo_of_coordMap (fun _ i => i) fun idx => ?_
  simp only [unitTensor, kronTensor]
  by_cases h : ∀ m : Fin k, idx m = idx 0
  · rw [ite_eq_left h, ite_eq_left (fun m => by rw [h m]),
      ite_eq_left (fun m => by rw [h m]), mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ m : Fin k, fstIdx (idx m) = fstIdx (idx 0)
    · have h2 : ¬ ∀ m : Fin k, sndIdx (idx m) = sndIdx (idx 0) := fun h2 => h fun m => by
        rw [← pairIdx_fstIdx_sndIdx (idx m), ← pairIdx_fstIdx_sndIdx (idx 0), h1 m, h2 m]
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Converse unit tensor Kronecker product: `u_k(r₁) ⊠ u_k(r₂) ⊴ u_k(r₁ * r₂)`. -/
theorem unitTensor_kron_degen_symm {K : Type*} [CommRing K] {k : Nat} [NeZero k] (r₁ r₂ : Nat) :
    CurveDegeneratesTo (kronTensor (unitTensor K k r₁) (unitTensor K k r₂))
      (unitTensor K k (r₁ * r₂)) := by
  refine curveDegeneratesTo_of_coordMap (fun _ i => i) fun idx => ?_
  simp only [unitTensor, kronTensor]
  by_cases h : ∀ m : Fin k, idx m = idx 0
  · rw [ite_eq_left h, ite_eq_left (fun m => by rw [h m]),
      ite_eq_left (fun m => by rw [h m]), mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ m : Fin k, fstIdx (idx m) = fstIdx (idx 0)
    · have h2 : ¬ ∀ m : Fin k, sndIdx (idx m) = sndIdx (idx 0) := fun h2 => h fun m => by
        rw [← pairIdx_fstIdx_sndIdx (idx m), ← pairIdx_fstIdx_sndIdx (idx 0), h1 m, h2 m]
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Unit tensor Kronecker power: `u_k(r^N) ⊴ u_k(r)^{⊠ N}` and conversely. -/
theorem unitTensor_kronPow_degen {K : Type*} [CommRing K] {k : Nat} [NeZero k] (r : Nat) :
    ∀ N : Nat, CurveDegeneratesTo (unitTensor K k (r ^ N)) (kronPow (unitTensor K k r) N)
  | 0 => curveDegeneratesTo_of_coordMap (fun _ i => i) fun idx => by
      have hall : ∀ m : Fin k, idx m = idx 0 := fun m => Fin.ext (by
        have h1 := (idx m).isLt; have h2 := (idx 0).isLt; simp at h1 h2; omega)
      simp only [unitTensor, kronPow]; rw [ite_eq_left hall]
  | N + 1 =>
      curveDegeneratesTo_trans (unitTensor_kron_degen (r ^ N) r)
        (curveDegeneratesTo_kron (unitTensor_kronPow_degen r N) (curveDegeneratesTo_refl _))

/-- Converse unit tensor Kronecker power: `u_k(r)^{⊠ N} ⊴ u_k(r^N)`. -/
theorem unitTensor_kronPow_degen_symm {K : Type*} [CommRing K] {k : Nat} [NeZero k] (r : Nat) :
    ∀ N : Nat, CurveDegeneratesTo (kronPow (unitTensor K k r) N) (unitTensor K k (r ^ N))
  | 0 => curveDegeneratesTo_of_coordMap (fun _ i => i) fun idx => by
      have hall : ∀ m : Fin k, idx m = idx 0 := fun m => Fin.ext (by
        have h1 := (idx m).isLt; have h2 := (idx 0).isLt; simp at h1 h2; omega)
      simp only [unitTensor, kronPow]; rw [ite_eq_left hall]
  | N + 1 =>
      curveDegeneratesTo_trans
        (curveDegeneratesTo_kron (unitTensor_kronPow_degen_symm r N) (curveDegeneratesTo_refl _))
        (unitTensor_kron_degen_symm (r ^ N) r)

/-- Direct-sum subadditivity of exact tensor rank (`k ≥ 1`). -/
theorem hasTensorRankLe_directSum {K : Type*} [CommSemiring K] {k : Nat} [NeZero k]
    {dims₁ dims₂ : Fin k → Nat} {T₁ : OrderKTensor K dims₁} {T₂ : OrderKTensor K dims₂}
    {r₁ r₂ : Nat} (h₁ : HasTensorRankLe T₁ r₁) (h₂ : HasTensorRankLe T₂ r₂) :
    HasTensorRankLe (directSum T₁ T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨v₁, hv₁⟩; rcases h₂ with ⟨v₂, hv₂⟩
  let u₁ : Fin r₁ → (m : Fin k) → Fin (directSumDims dims₁ dims₂ m) → K :=
    fun t m i => if hi : i.val < dims₁ m then v₁ t m ⟨i.val, hi⟩ else 0
  let u₂ : Fin r₂ → (m : Fin k) → Fin (directSumDims dims₁ dims₂ m) → K :=
    fun t m i => if hi : dims₁ m ≤ i.val then
      v₂ t m ⟨i.val - dims₁ m, by have := i.isLt; dsimp [directSumDims] at this; omega⟩ else 0
  refine ⟨Fin.addCases u₁ u₂, fun idx => ?_⟩
  rw [sum_fin_add]; simp only [Fin.addCases_left, Fin.addCases_right]
  by_cases h₁' : ∀ m : Fin k, (idx m).val < dims₁ m
  · have hleft : (∑ i : Fin r₁, ∏ m : Fin k, u₁ i m (idx m)) = T₁ (fun m => ⟨(idx m).val, h₁' m⟩) := by
      rw [← hv₁]; exact Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => by simp [u₁, h₁' m]
    have hright : (∑ j : Fin r₂, ∏ m : Fin k, u₂ j m (idx m)) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin k)) (by
        have : ¬ dims₁ 0 ≤ (idx 0).val := by have := h₁' 0; omega
        simp [u₂, this])
    rw [hleft, hright, add_zero]; simp [directSum, h₁']
  · by_cases h₂' : ∀ m : Fin k, dims₁ m ≤ (idx m).val
    · have hleft : (∑ i : Fin r₁, ∏ m : Fin k, u₁ i m (idx m)) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin k)) (by
          have : ¬ (idx 0).val < dims₁ 0 := by have := h₂' 0; omega
          simp [u₁, this])
      have hright : (∑ j : Fin r₂, ∏ m : Fin k, u₂ j m (idx m)) =
          T₂ (fun m => ⟨(idx m).val - dims₁ m, by
            have := (idx m).isLt; dsimp [directSumDims] at this; have := h₂' m; omega⟩) := by
        rw [← hv₂]; exact Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun m _ => by simp [u₂, h₂' m]
      rw [hleft, hright, zero_add]; simp [directSum, h₁', h₂']
    · push Not at h₁' h₂'
      rcases h₁' with ⟨m₁, hm₁⟩; rcases h₂' with ⟨m₂, hm₂⟩
      have hleft : (∑ i : Fin r₁, ∏ m : Fin k, u₁ i m (idx m)) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.prod_eq_zero (Finset.mem_univ m₁) (by
          have : ¬ (idx m₁).val < dims₁ m₁ := by omega
          simp [u₁, this])
      have hright : (∑ j : Fin r₂, ∏ m : Fin k, u₂ j m (idx m)) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (Finset.mem_univ m₂) (by
          have : ¬ dims₁ m₂ ≤ (idx m₂).val := by omega
          simp [u₂, this])
      rw [hleft, hright, add_zero]
      have nh1 : ¬ ∀ m : Fin k, (idx m).val < dims₁ m := fun h => by have := h m₁; omega
      have nh2 : ¬ ∀ m : Fin k, dims₁ m ≤ (idx m).val := fun h => by have := h m₂; omega
      simp [directSum, nh1, nh2]

/-- Direct-sum subadditivity of curve border rank (`k ≥ 1`). -/
theorem hasCurveBorderRankKLe_directSum {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims₁ dims₂ : Fin k → Nat} {T₁ : OrderKTensor K dims₁} {T₂ : OrderKTensor K dims₂}
    {r₁ r₂ : Nat} (h₁ : HasCurveBorderRankKLe T₁ r₁) (h₂ : HasCurveBorderRankKLe T₂ r₂) :
    HasCurveBorderRankKLe (directSum T₁ T₂) (r₁ + r₂) := by
  have hd₁ := (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor T₁ r₁).mp h₁
  have hd₂ := (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor T₂ r₂).mp h₂
  have hds := curveDegeneratesTo_directSum hd₁ hd₂
  have hunit : CurveDegeneratesTo (directSum (unitTensor K k r₁) (unitTensor K k r₂))
      (unitTensor K k (r₁ + r₂)) := by
    refine curveDegeneratesTo_of_coordMap (fun _ i => i) fun idx => ?_
    by_cases h1 : ∀ m : Fin k, (idx m).val < r₁
    · rw [directSum, dite_eq_left h1]; simp only [unitTensor]
      split_ifs with ha hb hb
      · rfl
      · exact (hb fun m => Fin.ext (by have := congrArg Fin.val (ha m); exact this)).elim
      · exact (ha fun m => Fin.ext (by have := congrArg Fin.val (hb m); exact this)).elim
      · rfl
    · by_cases h2 : ∀ m : Fin k, r₁ ≤ (idx m).val
      · rw [directSum, dite_eq_right h1, dite_eq_left h2]; simp only [unitTensor]
        split_ifs with ha hb hb
        · rfl
        · exact absurd (fun m => Fin.ext (by
            have hm := congrArg (Fin.val (n := r₂)) (ha m); dsimp at hm
            have := h2 m; have := h2 0; omega)) hb
        · exact absurd (fun m => Fin.ext (by simp [hb m])) ha
        · rfl
      · rw [directSum, dite_eq_right h1, dite_eq_right h2]; simp only [unitTensor]
        have hne : ¬ ∀ m : Fin k, idx m = idx 0 := by
          intro hall
          by_cases h0 : (idx 0).val < r₁
          · exact h1 fun m => by rw [hall m]; exact h0
          · exact h2 fun m => by rw [hall m]; omega
        rw [ite_eq_right hne]
  exact (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor _ _).mpr
    (curveDegeneratesTo_trans hds hunit)

/-- Direct-sum subadditivity of `curveBorderRankK`. -/
theorem curveBorderRankK_directSum_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims₁ dims₂ : Fin k → Nat} (T₁ : OrderKTensor K dims₁) (T₂ : OrderKTensor K dims₂) :
    curveBorderRankK (directSum T₁ T₂) ≤ curveBorderRankK T₁ + curveBorderRankK T₂ :=
  curveBorderRankK_le_of_hasCurveBorderRankKLe
    (hasCurveBorderRankKLe_directSum (hasCurveBorderRankKLe_curveBorderRankK T₁)
      (hasCurveBorderRankKLe_curveBorderRankK T₂))

/-- Kronecker submultiplicativity of exact tensor rank. -/
theorem hasTensorRankLe_kron {K : Type*} [CommSemiring K] {k : Nat}
    {dims₁ dims₂ : Fin k → Nat} {T₁ : OrderKTensor K dims₁} {T₂ : OrderKTensor K dims₂}
    {r₁ r₂ : Nat} (h₁ : HasTensorRankLe T₁ r₁) (h₂ : HasTensorRankLe T₂ r₂) :
    HasTensorRankLe (kronTensor T₁ T₂) (r₁ * r₂) := by
  rcases h₁ with ⟨v₁, hv₁⟩
  rcases h₂ with ⟨v₂, hv₂⟩
  refine ⟨fun t m i => v₁ (fstIdx t) m (fstIdx i) * v₂ (sndIdx t) m (sndIdx i), fun idx => ?_⟩
  rw [← Equiv.sum_comp (pairIdxEquiv r₁ r₂)]
  simp only [Fintype.sum_prod_type, pairIdxEquiv, Equiv.coe_fn_mk, fstIdx_pairIdx, sndIdx_pairIdx,
    Finset.prod_mul_distrib]
  rw [← Finset.sum_mul_sum, hv₁, hv₂]
  rfl

/-- Kronecker submultiplicativity of curve border rank (`k ≥ 1`). -/
theorem hasCurveBorderRankKLe_kron {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims₁ dims₂ : Fin k → Nat} {T₁ : OrderKTensor K dims₁} {T₂ : OrderKTensor K dims₂}
    {r₁ r₂ : Nat} (h₁ : HasCurveBorderRankKLe T₁ r₁) (h₂ : HasCurveBorderRankKLe T₂ r₂) :
    HasCurveBorderRankKLe (kronTensor T₁ T₂) (r₁ * r₂) := by
  have hd₁ := (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor T₁ r₁).mp h₁
  have hd₂ := (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor T₂ r₂).mp h₂
  exact (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor _ _).mpr
    (curveDegeneratesTo_trans (curveDegeneratesTo_kron hd₁ hd₂)
      (unitTensor_kron_degen_symm r₁ r₂))

/-- Kronecker submultiplicativity of `curveBorderRankK`. -/
theorem curveBorderRankK_kron_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims₁ dims₂ : Fin k → Nat} (T₁ : OrderKTensor K dims₁) (T₂ : OrderKTensor K dims₂) :
    curveBorderRankK (kronTensor T₁ T₂) ≤ curveBorderRankK T₁ * curveBorderRankK T₂ :=
  curveBorderRankK_le_of_hasCurveBorderRankKLe
    (hasCurveBorderRankKLe_kron (hasCurveBorderRankKLe_curveBorderRankK T₁)
      (hasCurveBorderRankKLe_curveBorderRankK T₂))

/-- Kronecker-power submultiplicativity of `curveBorderRankK`. -/
theorem curveBorderRankK_kronPow_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) :
    ∀ N : Nat, curveBorderRankK (kronPow T N) ≤ curveBorderRankK T ^ N
  | 0 => by
      rw [pow_zero]
      exact curveBorderRankK_le_of_hasCurveBorderRankKLe
        (hasTensorRankLe_implies_curveBorderRankK ⟨fun _ _ _ => 1, fun _ => by simp [kronPow]⟩)
  | N + 1 => by
      calc curveBorderRankK (kronPow T (N + 1))
          ≤ curveBorderRankK (kronPow T N) * curveBorderRankK T :=
            curveBorderRankK_kron_le _ _
        _ ≤ curveBorderRankK T ^ N * curveBorderRankK T :=
            Nat.mul_le_mul_right _ (curveBorderRankK_kronPow_le T N)
        _ = curveBorderRankK T ^ (N + 1) := by rw [pow_succ]

/-- Direct-sum left projection `T₁ ⊴ T₁ ⊕ T₂`. -/
theorem degeneratesTo_directSum_left {K : Type*} [CommRing K] {k : Nat}
    {dims₁ dims₂ : Fin k → Nat} (T₁ : OrderKTensor K dims₁) (T₂ : OrderKTensor K dims₂) :
    CurveDegeneratesTo T₁ (directSum T₁ T₂) := by
  refine curveDegeneratesTo_of_coordMap
    (fun m i => ⟨i.val, Nat.lt_add_right (dims₂ m) i.isLt⟩) fun idx => ?_
  have h1 : ∀ m : Fin k, (⟨(idx m).val, Nat.lt_add_right (dims₂ m) (idx m).isLt⟩ :
      Fin (directSumDims dims₁ dims₂ m)).val < dims₁ m := fun m => (idx m).isLt
  simp [directSum, h1]

/-- Direct-sum right projection `T₂ ⊴ T₁ ⊕ T₂` (`k ≥ 1`). -/
theorem degeneratesTo_directSum_right {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims₁ dims₂ : Fin k → Nat} (T₁ : OrderKTensor K dims₁) (T₂ : OrderKTensor K dims₂) :
    CurveDegeneratesTo T₂ (directSum T₁ T₂) := by
  refine curveDegeneratesTo_of_coordMap
    (fun m i => ⟨dims₁ m + i.val, Nat.add_lt_add_left i.isLt _⟩) fun idx => ?_
  have h2 : ∀ m : Fin k, dims₁ m ≤ dims₁ m + (idx m).val := fun m => Nat.le_add_right _ _
  have nh1 : ¬ ∀ m : Fin k, dims₁ m + (idx m).val < dims₁ m := fun h => by
    have := h 0; omega
  rw [directSum, dite_eq_right nh1, dite_eq_left h2]
  congr 1; funext m; ext; simp

/-- Projecting a unit factor (`1 ≤ s`): `T ⊴ u_k(s) ⊠ T`. -/
theorem self_degeneratesTo_unit_kron {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {s : Nat} (hs : 1 ≤ s) :
    CurveDegeneratesTo T (kronTensor (unitTensor K k s) T) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ i => pairIdx ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hs⟩ i) fun idx => ?_
  simp [kronTensor, fstIdx_pairIdx, sndIdx_pairIdx, unitTensor]

/-- Associativity `(A ⊠ B) ⊠ C ⊴ A ⊠ (B ⊠ C)`. -/
theorem kron_assoc_degen {K : Type*} [CommRing K] {k : Nat}
    {d₁ d₂ d₃ : Fin k → Nat}
    (A : OrderKTensor K d₁) (B : OrderKTensor K d₂) (C : OrderKTensor K d₃) :
    CurveDegeneratesTo (kronTensor (kronTensor A B) C) (kronTensor A (kronTensor B C)) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => pairIdx (fstIdx (fstIdx x)) (pairIdx (sndIdx (fstIdx x)) (sndIdx x))) fun idx => ?_
  dsimp only [kronTensor]
  simp only [fstIdx_pairIdx, sndIdx_pairIdx, mul_assoc]

/-- Reverse associativity `A ⊠ (B ⊠ C) ⊴ (A ⊠ B) ⊠ C`. -/
theorem kron_assoc_degen_symm {K : Type*} [CommRing K] {k : Nat}
    {d₁ d₂ d₃ : Fin k → Nat}
    (A : OrderKTensor K d₁) (B : OrderKTensor K d₂) (C : OrderKTensor K d₃) :
    CurveDegeneratesTo (kronTensor A (kronTensor B C)) (kronTensor (kronTensor A B) C) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => pairIdx (pairIdx (fstIdx x) (fstIdx (sndIdx x))) (sndIdx (sndIdx x))) fun idx => ?_
  dsimp only [kronTensor]
  simp only [fstIdx_pairIdx, sndIdx_pairIdx, mul_assoc]

/-- Commutativity `A ⊠ B ⊴ B ⊠ A`. -/
theorem kron_comm_degen {K : Type*} [CommRing K] {k : Nat}
    {d₁ d₂ : Fin k → Nat} (A : OrderKTensor K d₁) (B : OrderKTensor K d₂) :
    CurveDegeneratesTo (kronTensor A B) (kronTensor B A) := by
  refine curveDegeneratesTo_of_coordMap (fun _ x => pairIdx (sndIdx x) (fstIdx x)) fun idx => ?_
  simp [kronTensor, mul_comm]

/-- Left identity `kronPow T 1 ⊴ T` and `T ⊴ kronPow T 1`. -/
theorem kronPow_one_degen {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) : CurveDegeneratesTo (kronPow T 1) T := by
  refine curveDegeneratesTo_of_coordMap (fun _ x => sndIdx x) fun idx => ?_
  simp [kronPow, kronTensor]

/-- Converse `T ⊴ kronPow T 1`. -/
theorem kronPow_one_degen_symm {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) : CurveDegeneratesTo T (kronPow T 1) := by
  refine curveDegeneratesTo_of_coordMap (fun _ i => pairIdx ⟨0, Nat.zero_lt_one⟩ i) fun idx => ?_
  simp [kronPow, kronTensor]

/-- Additive Kronecker-power law `T^{⊠ (a + b)} ⊴ T^{⊠ a} ⊠ T^{⊠ b}`. -/
theorem kronPow_add_degen {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) (a b : Nat) :
    CurveDegeneratesTo (kronPow T (a + b)) (kronTensor (kronPow T a) (kronPow T b)) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => pairIdx
      (tupleToPowIdx (fun i : Fin a => powIdxToTuple x (Fin.castAdd b i)))
      (tupleToPowIdx (fun j : Fin b => powIdxToTuple x (Fin.natAdd a j))))
    fun idx => ?_
  simp only [kronTensor, kronPow_apply, fstIdx_pairIdx, sndIdx_pairIdx,
    powIdxToTuple_tupleToPowIdx, Fin.prod_univ_add]

/-- Converse additive Kronecker-power law `T^{⊠ a} ⊠ T^{⊠ b} ⊴ T^{⊠ (a + b)}`. -/
theorem kronPow_add_degen_symm {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) (a b : Nat) :
    CurveDegeneratesTo (kronTensor (kronPow T a) (kronPow T b)) (kronPow T (a + b)) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => tupleToPowIdx (Fin.addCases (powIdxToTuple (fstIdx x)) (powIdxToTuple (sndIdx x))))
    fun idx => ?_
  simp only [kronTensor, kronPow_apply, powIdxToTuple_tupleToPowIdx, Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right]

/-- Multiplicative Kronecker-power law `T^{⊠ (a * b)} ⊴ (T^{⊠ a})^{⊠ b}`. -/
theorem kronPow_mul_degen {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) (a b : Nat) :
    CurveDegeneratesTo (kronPow T (a * b)) (kronPow (kronPow T a) b) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => tupleToPowIdx (fun j : Fin b =>
      tupleToPowIdx (fun i : Fin a => powIdxToTuple x (pairIdx i j))))
    fun idx => ?_
  simp only [kronPow_apply, powIdxToTuple_tupleToPowIdx]
  rw [← Equiv.prod_comp (pairIdxEquiv a b)]
  simp only [Fintype.prod_prod_type, pairIdxEquiv, Equiv.coe_fn_mk]
  rw [Finset.prod_comm]

/-- Converse multiplicative Kronecker-power law `(T^{⊠ a})^{⊠ b} ⊴ T^{⊠ (a * b)}`. -/
theorem kronPow_mul_degen_symm {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (T : OrderKTensor K dims) (a b : Nat) :
    CurveDegeneratesTo (kronPow (kronPow T a) b) (kronPow T (a * b)) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => tupleToPowIdx (fun t : Fin (a * b) =>
      powIdxToTuple (powIdxToTuple x (sndIdx t)) (fstIdx t)))
    fun idx => ?_
  simp only [kronPow_apply, powIdxToTuple_tupleToPowIdx]
  rw [← Equiv.prod_comp (pairIdxEquiv a b)]
  simp only [Fintype.prod_prod_type, pairIdxEquiv, Equiv.coe_fn_mk, fstIdx_pairIdx, sndIdx_pairIdx]
  rw [Finset.prod_comm]

/-- Distributivity `(T₁ ⊠ T₂)^{⊠ N} ⊴ T₁^{⊠ N} ⊠ T₂^{⊠ N}`. -/
theorem kronPow_kron_degen {K : Type*} [CommRing K] {k : Nat}
    {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂) (N : Nat) :
    CurveDegeneratesTo (kronPow (kronTensor T₁ T₂) N)
      (kronTensor (kronPow T₁ N) (kronPow T₂ N)) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => pairIdx
      (tupleToPowIdx (fun j : Fin N => fstIdx (powIdxToTuple x j)))
      (tupleToPowIdx (fun j : Fin N => sndIdx (powIdxToTuple x j))))
    fun idx => ?_
  dsimp only [kronTensor]
  rw [kronPow_apply, kronPow_apply, kronPow_apply]
  simp only [kronTensor, fstIdx_pairIdx, sndIdx_pairIdx, powIdxToTuple_tupleToPowIdx,
    Finset.prod_mul_distrib]

/-- Converse distributivity `T₁^{⊠ N} ⊠ T₂^{⊠ N} ⊴ (T₁ ⊠ T₂)^{⊠ N}`. -/
theorem kronPow_kron_degen_symm {K : Type*} [CommRing K] {k : Nat}
    {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂) (N : Nat) :
    CurveDegeneratesTo (kronTensor (kronPow T₁ N) (kronPow T₂ N))
      (kronPow (kronTensor T₁ T₂) N) := by
  refine curveDegeneratesTo_of_coordMap
    (fun _ x => tupleToPowIdx (fun j : Fin N =>
      pairIdx (powIdxToTuple (fstIdx x) j) (powIdxToTuple (sndIdx x) j)))
    fun idx => ?_
  dsimp only [kronTensor]
  rw [kronPow_apply, kronPow_apply, kronPow_apply]
  simp only [kronTensor, powIdxToTuple_tupleToPowIdx, fstIdx_pairIdx, sndIdx_pairIdx,
    Finset.prod_mul_distrib]

/-! ### Section 2.3: Graph Tensors, Spiders, Matrices, & Matrix Multiplication -/

/-- Shape of the single-hyperedge unit tensor `u_{(I)}(n)`. -/
def edgeUnitDims {k : Nat} (I : Finset (Fin k)) (n : Nat) : Fin k → Nat :=
  fun m => if m ∈ I then n else 1

/-- Single-hyperedge `k`-tensor `u_{(I)}(n)` supported on modes `m ∈ I` with weight `n`. -/
def edgeUnitTensor (K : Type*) [Zero K] [One K] {k : Nat} (I : Finset (Fin k)) (n : Nat) :
    OrderKTensor K (edgeUnitDims I n) :=
  fun idx => if ∃ j : Fin n, ∀ m, m ∈ I → (idx m).val = j.val then 1 else 0

/-- Exact rank of `edgeUnitTensor K I n` is at most `n` whenever `I.Nonempty`. -/
theorem edgeUnitTensor_hasTensorRankLe {K : Type*} [CommSemiring K] {k : Nat}
    (I : Finset (Fin k)) (n : Nat) (hI : I.Nonempty) :
    HasTensorRankLe (edgeUnitTensor K I n) n := by
  classical
  refine ⟨fun t m i => if m ∈ I then (if i.val = t.val then 1 else 0) else 1, fun idx => ?_⟩
  have hterm : ∀ t : Fin n,
      (∏ m : Fin k, if m ∈ I then (if (idx m).val = t.val then (1 : K) else 0) else 1) =
        if ∀ m, m ∈ I → (idx m).val = t.val then 1 else 0 := by
    intro t
    by_cases h : ∀ m, m ∈ I → (idx m).val = t.val
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun m _ => ?_
      by_cases hm : m ∈ I
      · simp [hm, h m hm]
      · simp [hm]
    · rw [ite_eq_right h]
      push Not at h
      rcases h with ⟨m, hmI, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hmI, hne])
  simp_rw [hterm]
  simp only [edgeUnitTensor]
  by_cases hex : ∃ j : Fin n, ∀ m, m ∈ I → (idx m).val = j.val
  · rcases hex with ⟨j₀, hj₀⟩
    have huniq : ∀ t : Fin n, (∀ m, m ∈ I → (idx m).val = t.val) ↔ t = j₀ := by
      intro t
      constructor
      · intro ht
        rcases hI with ⟨m₀, hm₀⟩
        exact Fin.ext ((ht m₀ hm₀).symm.trans (hj₀ m₀ hm₀))
      · rintro rfl; exact hj₀
    rw [ite_eq_left ⟨j₀, hj₀⟩]
    simp [huniq]
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right (fun ht => hex ⟨t, ht⟩)]

/-- Shape of a weighted hypergraph tensor `T(G, n)` specified by a list of `(edge, weight)` pairs. -/
def graphDims {k : Nat} : List (Finset (Fin k) × Nat) → (Fin k → Nat)
  | [] => fun _ => 1
  | (I, n) :: es => kronDims (edgeUnitDims I n) (graphDims es)

/-- **Section 2.3 (Graph Tensor):** `T(G, n) = ⊠_{(I, n_I) ∈ E(G)} u_{(I)}(n_I)`. -/
def graphTensor (K : Type*) [CommSemiring K] {k : Nat} :
    (edges : List (Finset (Fin k) × Nat)) → OrderKTensor K (graphDims edges)
  | [] => fun _ => 1
  | (I, n) :: es => kronTensor (edgeUnitTensor K I n) (graphTensor K es)

/-- **Equation (2) (Trivial Upper Bound for Graph Tensors):**
`HasTensorRankLe (graphTensor K edges) (∏_{(I, n) ∈ edges} n)` whenever every edge is nonempty. -/
theorem graphTensor_hasTensorRankLe {K : Type*} [CommSemiring K] {k : Nat} :
    ∀ (edges : List (Finset (Fin k) × Nat)),
      (∀ p ∈ edges, p.1.Nonempty) →
      HasTensorRankLe (graphTensor K edges) ((edges.map Prod.snd).prod)
  | [], _ => ⟨fun _ _ _ => 1, fun _ => by simp [graphTensor]⟩
  | (I, n) :: es, hne => by
      simp only [graphTensor, List.map_cons, List.prod_cons]
      exact hasTensorRankLe_kron
        (edgeUnitTensor_hasTensorRankLe I n (hne (I, n) (by simp)))
        (graphTensor_hasTensorRankLe es (fun p hp => hne p (by simp [hp])))

/-- Self-reproducing property for a single hyperedge: `u_{(I)}(n)^{⊠ N} ⊴ u_{(I)}(n^N)`. -/
theorem edgeUnitTensor_kronPow_degen {K : Type*} [CommRing K] {k : Nat}
    (I : Finset (Fin k)) (n N : Nat) :
    CurveDegeneratesTo (kronPow (edgeUnitTensor K I n) N) (edgeUnitTensor K I (n ^ N)) := by
  classical
  have hdim_eq : ∀ m : Fin k, (edgeUnitDims I n m) ^ N = edgeUnitDims I (n ^ N) m := by
    intro m; by_cases hm : m ∈ I <;> simp [edgeUnitDims, hm]
  refine curveDegeneratesTo_of_coordMap (fun m x => Fin.cast (hdim_eq m) x) fun idx => ?_
  rw [kronPow_apply]
  have hcast_val : ∀ m : Fin k, (Fin.cast (hdim_eq m) (idx m)).val = (idx m).val := fun _ => rfl
  by_cases hex : ∃ j : Fin (n ^ N), ∀ m, m ∈ I → (idx m).val = j.val
  · rcases hex with ⟨j, hj⟩
    rw [edgeUnitTensor, ite_eq_left ⟨j, fun m hm => by rw [hcast_val]; exact hj m hm⟩]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [edgeUnitTensor, ite_eq_left (by exact ⟨powIdxToTuple j t, fun m hm => by
      have hdm : edgeUnitDims I n m = n := by simp [edgeUnitDims, hm]
      have hpow_eq : ∀ {a b : Nat} (hab : a = b) (x : Fin (a ^ N)) (y : Fin (b ^ N)),
          x.val = y.val → (powIdxToTuple x t).val = (powIdxToTuple y t).val := by
        intro a b hab x y hxy; subst hab; cases Fin.ext hxy; rfl
      exact hpow_eq hdm (idx m) j (hj m hm)⟩)]
  · rw [edgeUnitTensor,
      ite_eq_right (fun ⟨j, hj⟩ => hex ⟨j, fun m hm => by simpa [hcast_val] using hj m hm⟩)]
    by_contra hne0
    have hall : ∀ t : Fin N, ∃ c : Fin n, ∀ m, m ∈ I → (powIdxToTuple (idx m) t).val = c.val := by
      intro t; by_contra hnt
      exact hne0 (Finset.prod_eq_zero (Finset.mem_univ t)
        (by rw [edgeUnitTensor, ite_eq_right hnt]))
    choose c hc using hall
    apply hex
    refine ⟨tupleToPowIdx c, fun m hm => ?_⟩
    have hdm : edgeUnitDims I n m = n := by simp [edgeUnitDims, hm]
    have hback : ∀ {a b : Nat} (hab : a = b) (x : Fin (a ^ N)) (f : Fin N → Fin b),
        (∀ t, (powIdxToTuple x t).val = (f t).val) → x.val = (tupleToPowIdx f).val := by
      intro a b hab x f hf; subst hab
      have hft : powIdxToTuple x = f := funext fun t => Fin.ext (hf t)
      rw [← hft, tupleToPowIdx_powIdxToTuple]
    exact hback hdm (idx m) c (fun t => hc t m hm)

/-- Self-reproducing property for general graph tensors: `T(G, n)^{⊠ N} ⊴ T(G, n^{⊙ N})`. -/
theorem graphTensor_kronPow_degen {K : Type*} [CommRing K] {k : Nat} :
    ∀ (edges : List (Finset (Fin k) × Nat)) (N : Nat),
      CurveDegeneratesTo (kronPow (graphTensor K edges) N)
        (graphTensor K (edges.map (fun p => (p.1, p.2 ^ N))))
  | [], N => curveDegeneratesTo_of_coordMap (fun _ _ => ⟨0, Nat.zero_lt_one⟩) fun _ => by
      rw [kronPow_apply]; simp only [graphTensor, Finset.prod_const_one]; rfl
  | (I, n) :: es, N => by
      change CurveDegeneratesTo (kronPow (kronTensor (edgeUnitTensor K I n) (graphTensor K es)) N)
        (kronTensor (edgeUnitTensor K I (n ^ N))
          (graphTensor K (es.map (fun p => (p.1, p.2 ^ N)))))
      exact curveDegeneratesTo_trans (kronPow_kron_degen _ _ N)
        (curveDegeneratesTo_kron (edgeUnitTensor_kronPow_degen I n N)
          (graphTensor_kronPow_degen es N))

/-- Shape of a `d`-legged spider tensor of order `d + 1` with leg weights `legs : Fin d → Nat`
and center at mode `Fin.last d` of dimension `∏ i, legs i`. -/
def spiderDims {d : Nat} (legs : Fin d → Nat) : Fin (d + 1) → Nat :=
  Fin.lastCases (∏ i : Fin d, legs i) legs

/-- Canonical bijection `MultiIdx legs ≃ Fin (∏ i : Fin d, legs i)` for spider center encoding. -/
noncomputable def spiderCenterEquiv {d : Nat} (legs : Fin d → Nat) :
    MultiIdx legs ≃ Fin (∏ i : Fin d, legs i) :=
  (Fintype.equivFin (MultiIdx legs)).trans
    (finCongr (by simp [Fintype.card_pi, Fintype.card_fin]))

/-- **`d`-Legged Spider Tensor:** `∑_{I : MultiIdx legs} (⨂_{m < d} e_{I m}) ⊗ e_{center(I)}`
in `V₁ ⊗ ⋯ ⊗ V_d ⊗ V_{d+1}`. -/
noncomputable def spiderTensor (K : Type*) [Zero K] [One K] {d : Nat} (legs : Fin d → Nat) :
    OrderKTensor K (spiderDims legs) :=
  fun idx =>
    if spiderCenterEquiv legs
        (fun m : Fin d => Fin.cast (Fin.lastCases_castSucc m) (idx m.castSucc)) =
        Fin.cast Fin.lastCases_last (idx (Fin.last d)) then 1 else 0

/-- Exact border rank of a `d`-legged spider tensor is `∏ i, legs i` over every field `K`. -/
theorem spiderTensor_curveBorderRankK_eq {K : Type*} [Field K] {d : Nat} (legs : Fin d → Nat) :
    curveBorderRankK (spiderTensor K legs) = ∏ i : Fin d, legs i := by
  classical
  apply le_antisymm
  · apply curveBorderRankK_le_of_hasCurveBorderRankKLe
    apply hasTensorRankLe_implies_curveBorderRankK
    refine ⟨fun t m i =>
        if hm : m.val < d then
          if i.val = ((spiderCenterEquiv legs).symm t ⟨m.val, hm⟩).val then 1 else 0
        else if i.val = t.val then 1 else 0,
      fun idx => ?_⟩
    set legIdx : MultiIdx legs :=
      fun m : Fin d => Fin.cast (Fin.lastCases_castSucc m) (idx m.castSucc)
    set ctrIdx : Fin (∏ i : Fin d, legs i) := Fin.cast Fin.lastCases_last (idx (Fin.last d))
    have hterm : ∀ t : Fin (∏ i : Fin d, legs i),
        (∏ m : Fin (d + 1),
          if hm : m.val < d then
            if (idx m).val = ((spiderCenterEquiv legs).symm t ⟨m.val, hm⟩).val then (1 : K) else 0
          else if (idx m).val = t.val then 1 else 0) =
          if t = spiderCenterEquiv legs legIdx ∧ ctrIdx = t then 1 else 0 := by
      intro t
      rw [Fin.prod_univ_castSucc]
      have hlast_not : ¬ (Fin.last d).val < d := by simp
      simp only [hlast_not, ↓reduceDIte]
      have hctr_val : (idx (Fin.last d)).val = ctrIdx.val := rfl
      rw [hctr_val]
      by_cases h1 : t = spiderCenterEquiv legs legIdx
      · subst h1
        have hp1 : (∏ j : Fin d,
            if hm : j.castSucc.val < d then
              if (idx j.castSucc).val =
                ((spiderCenterEquiv legs).symm (spiderCenterEquiv legs legIdx) ⟨j.castSucc.val, hm⟩).val
              then (1 : K) else 0
            else if (idx j.castSucc).val = (spiderCenterEquiv legs legIdx).val then 1 else 0) = 1 :=
          Finset.prod_eq_one fun j _ => by simp [j.isLt, Equiv.symm_apply_apply, legIdx]; rfl
        rw [hp1, one_mul]
        by_cases h2 : ctrIdx = spiderCenterEquiv legs legIdx
        · rw [h2]; simp
        · have hne : ctrIdx.val ≠ (spiderCenterEquiv legs legIdx).val := fun h => h2 (Fin.ext h)
          simp [h2, hne]
      · have hne : ∃ j : Fin d, (legIdx j).val ≠ ((spiderCenterEquiv legs).symm t j).val := by
          by_contra hall; push Not at hall
          have hfun : legIdx = (spiderCenterEquiv legs).symm t := funext fun j => Fin.ext (hall j)
          exact h1 ((spiderCenterEquiv legs).eq_symm_apply.mp hfun).symm
        rcases hne with ⟨j, hj⟩
        have hp0 : (∏ i : Fin d,
            if hm : i.castSucc.val < d then
              if (idx i.castSucc).val = ((spiderCenterEquiv legs).symm t ⟨i.castSucc.val, hm⟩).val
              then (1 : K) else 0
            else if (idx i.castSucc).val = t.val then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [j.isLt, legIdx] at hj ⊢; exact hj)
        rw [hp0, zero_mul, ite_eq_right (by tauto)]
    simp_rw [hterm]
    simp only [spiderTensor]
    by_cases heq : spiderCenterEquiv legs legIdx = ctrIdx
    · rw [ite_eq_left heq]
      have hsimp : ∀ t : Fin (∏ i : Fin d, legs i),
          (if t = spiderCenterEquiv legs legIdx ∧ ctrIdx = t then (1 : K) else 0) =
            if t = ctrIdx then 1 else 0 := fun t => by
        rw [heq]; by_cases ht : t = ctrIdx <;> simp [ht]
      simp_rw [hsimp]; simp
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right (by rintro ⟨rfl, h2⟩; exact heq h2.symm)]
  · have hcast : ∀ p : {j : Fin (d + 1) // j ≠ Fin.last d},
        legs ⟨p.1.val, by have := p.1.isLt; have : p.1.val ≠ d := fun h => p.2 (Fin.ext h); omega⟩ =
          spiderDims legs p.1 := fun p => by
      have hlt : p.1.val < d := by
        have := p.1.isLt; have : p.1.val ≠ d := fun h => p.2 (Fin.ext h); omega
      have heq : p.1 = (⟨p.1.val, hlt⟩ : Fin d).castSucc := Fin.ext rfl
      dsimp only [spiderDims]
      conv_rhs => rw [heq]; rw [Fin.lastCases_castSucc]
    let rowMap : Fin (∏ i : Fin d, legs i) → Fin (spiderDims legs (Fin.last d)) :=
      fun i => Fin.cast (by simp [spiderDims]) i
    let colMap : Fin (∏ i : Fin d, legs i) →
        (p : {j : Fin (d + 1) // j ≠ Fin.last d}) → Fin (spiderDims legs p.1) :=
      fun j p => Fin.cast (hcast p)
        ((spiderCenterEquiv legs).symm j ⟨p.1.val, by
          have := p.1.isLt; have : p.1.val ≠ d := fun h => p.2 (Fin.ext h); omega⟩)
    refine le_curveBorderRankK_of_diag_witness (m := Fin.last d) (spiderTensor K legs)
      (s := ∏ i : Fin d, legs i) (rowMap := rowMap) (colMap := colMap) ?_
    intro i j
    simp only [flattenMode, spiderTensor]
    have hlast_eq : Fin.cast Fin.lastCases_last
        (insertIdx (Fin.last d) (rowMap i) (colMap j) (Fin.last d)) = i := by
      ext; simp [insertIdx, rowMap]; rfl
    have hlegs_eq : (fun m : Fin d =>
        Fin.cast (Fin.lastCases_castSucc m)
          (insertIdx (Fin.last d) (rowMap i) (colMap j) m.castSucc)) =
        (spiderCenterEquiv legs).symm j := by
      funext m; ext
      simp [insertIdx, Fin.castSucc_ne_last m, colMap]; rfl
    rw [hlast_eq, hlegs_eq, Equiv.apply_symm_apply]
    by_cases h : i = j <;> simp [h, eq_comm]

/-- Shape of a rank-`N` matrix tensor on modes `0, 1` inside an order-`k` tensor space (`2 ≤ k`). -/
def matrixMode01Dims (k N : Nat) : Fin k → Nat :=
  fun m => if m.val < 2 then N else 1

/-- Rank-`N` matrix tensor on modes `0, 1` embedded in order-`k` space (`2 ≤ k`). -/
def matrixMode01Tensor (K : Type*) [Zero K] [One K] (k N : Nat) (hk : 2 ≤ k) :
    OrderKTensor K (matrixMode01Dims k N) :=
  fun idx => if (idx ⟨0, by omega⟩).val = (idx ⟨1, by omega⟩).val then 1 else 0

/-- Exact curve border rank of `matrixMode01Tensor K k N hk` is `N` over every field `K`. -/
theorem matrixMode01Tensor_curveBorderRankK_eq {K : Type*} [Field K] {k : Nat} [NeZero k]
    (hk : 2 ≤ k) (N : Nat) :
    curveBorderRankK (matrixMode01Tensor K k N hk) = N := by
  let m0 : Fin k := ⟨0, by omega⟩
  let m1 : Fin k := ⟨1, by omega⟩
  have hm10 : m1 ≠ m0 := by intro h; have := congrArg Fin.val h; simp [m0, m1] at this
  apply le_antisymm
  · apply curveBorderRankK_le_of_hasCurveBorderRankKLe
    apply hasTensorRankLe_implies_curveBorderRankK
    refine ⟨fun t m i => if m.val < 2 then (if i.val = t.val then 1 else 0) else 1, fun idx => ?_⟩
    have hterm : ∀ t : Fin N,
        (∏ m : Fin k, if m.val < 2 then (if (idx m).val = t.val then (1 : K) else 0) else 1) =
          if (idx m0).val = t.val ∧ (idx m1).val = t.val then 1 else 0 := by
      intro t
      have hm0_mem : m0 ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      have hm1_mem : m1 ∈ Finset.univ.erase m0 := Finset.mem_erase.mpr ⟨hm10, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hm0_mem, ← Finset.mul_prod_erase _ _ hm1_mem]
      have hrest : (∏ m ∈ (Finset.univ.erase m0).erase m1,
          if m.val < 2 then (if (idx m).val = t.val then (1 : K) else 0) else 1) = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hne1 : m ≠ m1 := (Finset.mem_erase.mp hm).1
        have hne0 : m ≠ m0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hge2 : ¬ m.val < 2 := by
          have hv0 : m.val ≠ 0 := fun h => hne0 (Fin.ext h)
          have hv1 : m.val ≠ 1 := fun h => hne1 (Fin.ext h)
          omega
        simp [hge2]
      rw [hrest, mul_one]
      have h0lt : m0.val < 2 := by simp [m0]
      have h1lt : m1.val < 2 := by simp [m1]
      rw [ite_eq_left h0lt, ite_eq_left h1lt]
      by_cases c0 : (idx m0).val = t.val <;> by_cases c1 : (idx m1).val = t.val <;>
        simp [c0, c1]
    simp_rw [hterm]
    simp only [matrixMode01Tensor]
    by_cases h : (idx m0).val = (idx m1).val
    · rw [ite_eq_left h]
      have hlt : (idx m1).val < N := by
        have := (idx m1).isLt; simpa [matrixMode01Dims, m1] using this
      have hsimp : ∀ t : Fin N,
          (if (idx m0).val = t.val ∧ (idx m1).val = t.val then (1 : K) else 0) =
            if t = ⟨(idx m1).val, hlt⟩ then 1 else 0 := by
        intro t; rw [h]
        by_cases ht : t = ⟨(idx m1).val, hlt⟩
        · subst ht; simp
        · have hne : (idx m1).val ≠ t.val := fun heq => ht (Fin.ext heq.symm)
          simp [ht, hne]
      simp_rw [hsimp]; simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right (by rintro ⟨h0, h1⟩; exact h (h0.trans h1.symm))]
  · let rowMap : Fin N → Fin (matrixMode01Dims k N m0) :=
      fun i => Fin.cast (by simp [matrixMode01Dims, m0]) i
    let colMap : Fin N → (p : {j : Fin k // j ≠ m0}) → Fin (matrixMode01Dims k N p.1) :=
      fun j p =>
        if hp : p.1.val < 2 then Fin.cast (by simp [matrixMode01Dims, hp]) j
        else ⟨0, by simp [matrixMode01Dims, hp]⟩
    refine le_curveBorderRankK_of_diag_witness (m := m0) (matrixMode01Tensor K k N hk) (s := N)
      (rowMap := rowMap) (colMap := colMap) ?_
    intro i j
    simp only [flattenMode, matrixMode01Tensor]
    have h0 : (insertIdx m0 (rowMap i) (colMap j) m0).val = i.val := by simp [insertIdx, rowMap]
    have h1 : (insertIdx m0 (rowMap i) (colMap j) m1).val = j.val := by
      simp [insertIdx, hm10, colMap, m1]
    change (if (insertIdx m0 (rowMap i) (colMap j) m0).val =
        (insertIdx m0 (rowMap i) (colMap j) m1).val then (1 : K) else 0) = _
    rw [h0, h1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]

/-- **Example 2.3 (`MaMu(m₁, m₂, m₃)`):** The 3-tensor matrix multiplication tensor as an
`OrderKTensor` directly bridged to `HK71BilinearTensorRankCore.matMulTensor`. -/
def matMulOrder3Tensor (K : Type*) [Zero K] [One K] (m₁ m₂ m₃ : Nat) :
    OrderKTensor K ![m₁ * m₂, m₂ * m₃, m₁ * m₃] :=
  ofTensor3 (matMulTensor K m₁ m₂ m₃)

/-- Exact border rank of `matMulOrder3Tensor` equals `curveBorderRank (matMulTensor ...)`. -/
theorem matMulOrder3Tensor_curveBorderRankK_eq {K : Type*} [CommRing K] (m₁ m₂ m₃ : Nat) :
    curveBorderRankK (matMulOrder3Tensor K m₁ m₂ m₃) =
      curveBorderRank (matMulTensor K m₁ m₂ m₃) :=
  curveBorderRankK_ofTensor3_eq (matMulTensor K m₁ m₂ m₃)

/-! ## Section 4: Asymptotic Rank, Fekete Convergence, Lemma 2.5, & Repaired Proposition 2.6 -/

/-- Exact natural-number ceiling division `⌈a / b⌉ = (a + b - 1) / b` for `1 ≤ b`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Key divisibility property `a ≤ b * ceilDiv a b` for `1 ≤ b`. -/
theorem le_mul_ceilDiv {a b : Nat} (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hb0 : 0 < b := by omega
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb0
  omega

/-- Real upper bound `(ceilDiv a b : ℝ) ≤ (a : ℝ) / b + 1` for `1 ≤ b`. -/
theorem ceilDiv_le_div_add_one {a b : Nat} (hb : 1 ≤ b) :
    (ceilDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [le_iff_eq_or_lt]
  have hnat : b * ceilDiv a b ≤ a + b := by
    unfold ceilDiv
    have h1 := Nat.mul_div_le (a + b - 1) b
    omega
  have hreal : (b : ℝ) * (ceilDiv a b : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hnat
  have hdiv : (ceilDiv a b : ℝ) ≤ ((a : ℝ) + (b : ℝ)) / (b : ℝ) :=
    (le_div_iff₀ hb_pos).mpr (by linarith)
  rw [add_div, div_self (ne_of_gt hb_pos)] at hdiv
  exact le_iff_eq_or_lt.mp hdiv

/-- **Asymptotic Border Rank `R~(T) = inf_{M ≥ 1} curveBorderRankK(T^{⊠ M})^{1/M}`** (`0`-MT). -/
noncomputable def asympBorderRank {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : ℝ :=
  ⨅ M : PNat, ((curveBorderRankK (kronPow T M.val) : ℝ) ^ ((1 : ℝ) / (M.val : ℝ)))

/-- **Tensor Exponent `ω(T) = log₂(R~(T))`.** -/
noncomputable def tensorExponent {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : ℝ :=
  Real.logb 2 (asympBorderRank T)

/-- Nonnegativity of `asympBorderRank T`. -/
theorem asympBorderRank_nonneg {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) : 0 ≤ asympBorderRank T := by
  apply Real.iInf_nonneg
  intro M
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Upper bound `asympBorderRank T ≤ (curveBorderRankK (T^{⊠ M}))^(1 / M)` for every `1 ≤ M`. -/
theorem asympBorderRank_le_root {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {M : Nat} (hM : 1 ≤ M) :
    asympBorderRank T ≤ (curveBorderRankK (kronPow T M) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) := by
  have hbdd : BddBelow (Set.range (fun n : PNat =>
      (curveBorderRankK (kronPow T n.val) : ℝ) ^ ((1 : ℝ) / (n.val : ℝ)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ciInf_le hbdd ⟨M, by omega⟩

/-- Upper bound `asympBorderRank T ≤ curveBorderRankK T`. -/
theorem asympBorderRank_le_curveBorderRankK {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) :
    asympBorderRank T ≤ (curveBorderRankK T : ℝ) := by
  have h1 := asympBorderRank_le_root T (M := 1) (le_rfl)
  have hle : curveBorderRankK (kronPow T 1) ≤ curveBorderRankK T :=
    curveBorderRankK_le_of_degeneratesTo (kronPow_one_degen T)
  calc asympBorderRank T
      ≤ (curveBorderRankK (kronPow T 1) : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) := by simpa using h1
    _ = (curveBorderRankK (kronPow T 1) : ℝ) := by simp
    _ ≤ (curveBorderRankK T : ℝ) := by exact_mod_cast hle

/-- Monotonicity of `asympBorderRank` under degeneration `S ⊴ T`. -/
theorem asympBorderRank_le_of_degeneratesTo {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dimsS dimsT : Fin k → Nat} {S : OrderKTensor K dimsS} {T : OrderKTensor K dimsT}
    (hST : CurveDegeneratesTo S T) : asympBorderRank S ≤ asympBorderRank T := by
  have hbdd : BddBelow (Set.range (fun n : PNat =>
      (curveBorderRankK (kronPow S n.val) : ℝ) ^ ((1 : ℝ) / (n.val : ℝ)))) := by
    refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_ciInf
  intro M
  refine (ciInf_le hbdd M).trans ?_
  have hle : curveBorderRankK (kronPow S M.val) ≤ curveBorderRankK (kronPow T M.val) :=
    curveBorderRankK_le_of_degeneratesTo (curveDegeneratesTo_kronPow hST M.val)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by positivity)

/-- Power law `(asympBorderRank T)^m ≤ asympBorderRank (T^{⊠ m})` for `1 ≤ m`. -/
theorem asympBorderRank_pow_le_kronPow {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {m : Nat} (hm : 1 ≤ m) :
    (asympBorderRank T) ^ m ≤ asympBorderRank (kronPow T m) := by
  apply le_ciInf
  intro L
  have hmL : 1 ≤ m * L.val := Nat.mul_le_mul hm L.pos
  have hroot := asympBorderRank_le_root T hmL
  have hdegen : curveBorderRankK (kronPow T (m * L.val)) ≤
      curveBorderRankK (kronPow (kronPow T m) L.val) :=
    curveBorderRankK_le_of_degeneratesTo (kronPow_mul_degen T m L.val)
  have hpow : (asympBorderRank T) ^ m ≤
      ((curveBorderRankK (kronPow T (m * L.val)) : ℝ) ^ ((1 : ℝ) / ((m * L.val : Nat) : ℝ))) ^ m :=
    pow_le_pow_left₀ (asympBorderRank_nonneg T) hroot m
  refine hpow.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hexp : (1 : ℝ) / ((m * L.val : Nat) : ℝ) * (m : ℝ) = (1 : ℝ) / (L.val : ℝ) := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hL0 : (L.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt L.pos)
    push_cast
    field_simp [hm0, hL0]
  rw [hexp]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdegen) (by positivity)

/-- Submultiplicativity `asympBorderRank (T₁ ⊠ T₂) ≤ asympBorderRank T₁ * asympBorderRank T₂`. -/
theorem asympBorderRank_kron_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂) :
    asympBorderRank (kronTensor T₁ T₂) ≤ asympBorderRank T₁ * asympBorderRank T₂ := by
  have hstep : ∀ (M₁ M₂ : PNat),
      asympBorderRank (kronTensor T₁ T₂) ≤
        (curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ ((1 : ℝ) / (M₁.val : ℝ)) *
          (curveBorderRankK (kronPow T₂ M₂.val) : ℝ) ^ ((1 : ℝ) / (M₂.val : ℝ)) := by
    intro M₁ M₂
    have hpos : 1 ≤ M₁.val * M₂.val := Nat.mul_le_mul M₁.pos M₂.pos
    have hroot := asympBorderRank_le_root (kronTensor T₁ T₂) hpos
    have hdegen : CurveDegeneratesTo (kronPow (kronTensor T₁ T₂) (M₁.val * M₂.val))
        (kronTensor (kronPow (kronPow T₁ M₁.val) M₂.val)
          (kronPow (kronPow T₂ M₂.val) M₁.val)) := by
      refine curveDegeneratesTo_trans (kronPow_kron_degen T₁ T₂ (M₁.val * M₂.val)) ?_
      refine curveDegeneratesTo_kron (kronPow_mul_degen T₁ M₁.val M₂.val) ?_
      rw [mul_comm M₁.val M₂.val]
      exact kronPow_mul_degen T₂ M₂.val M₁.val
    have hle : curveBorderRankK (kronPow (kronTensor T₁ T₂) (M₁.val * M₂.val)) ≤
        curveBorderRankK (kronPow T₁ M₁.val) ^ M₂.val *
          curveBorderRankK (kronPow T₂ M₂.val) ^ M₁.val := by
      calc curveBorderRankK (kronPow (kronTensor T₁ T₂) (M₁.val * M₂.val))
          ≤ curveBorderRankK (kronTensor (kronPow (kronPow T₁ M₁.val) M₂.val)
              (kronPow (kronPow T₂ M₂.val) M₁.val)) :=
            curveBorderRankK_le_of_degeneratesTo hdegen
        _ ≤ curveBorderRankK (kronPow (kronPow T₁ M₁.val) M₂.val) *
              curveBorderRankK (kronPow (kronPow T₂ M₂.val) M₁.val) :=
            curveBorderRankK_kron_le _ _
        _ ≤ curveBorderRankK (kronPow T₁ M₁.val) ^ M₂.val *
              curveBorderRankK (kronPow T₂ M₂.val) ^ M₁.val :=
            Nat.mul_le_mul (curveBorderRankK_kronPow_le _ _) (curveBorderRankK_kronPow_le _ _)
    refine hroot.trans ?_
    have hleR : (curveBorderRankK (kronPow (kronTensor T₁ T₂) (M₁.val * M₂.val)) : ℝ) ≤
        (curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ M₂.val *
          (curveBorderRankK (kronPow T₂ M₂.val) : ℝ) ^ M₁.val := by exact_mod_cast hle
    calc (curveBorderRankK (kronPow (kronTensor T₁ T₂) (M₁.val * M₂.val)) : ℝ) ^
            ((1 : ℝ) / ((M₁.val * M₂.val : Nat) : ℝ))
        ≤ ((curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ M₂.val *
            (curveBorderRankK (kronPow T₂ M₂.val) : ℝ) ^ M₁.val) ^
            ((1 : ℝ) / ((M₁.val * M₂.val : Nat) : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hleR (by positivity)
      _ = ((curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ M₂.val) ^
            ((1 : ℝ) / ((M₁.val * M₂.val : Nat) : ℝ)) *
          ((curveBorderRankK (kronPow T₂ M₂.val) : ℝ) ^ M₁.val) ^
            ((1 : ℝ) / ((M₁.val * M₂.val : Nat) : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ ((1 : ℝ) / (M₁.val : ℝ)) *
          (curveBorderRankK (kronPow T₂ M₂.val) : ℝ) ^ ((1 : ℝ) / (M₂.val : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
          have h1 : (M₂.val : ℝ) * ((1 : ℝ) / ((M₁.val * M₂.val : Nat) : ℝ)) =
              (1 : ℝ) / (M₁.val : ℝ) := by
            have hM1 : (M₁.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt M₁.pos)
            have hM2 : (M₂.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt M₂.pos)
            push_cast; field_simp [hM1, hM2]
          have h2 : (M₁.val : ℝ) * ((1 : ℝ) / ((M₁.val * M₂.val : Nat) : ℝ)) =
              (1 : ℝ) / (M₂.val : ℝ) := by
            have hM1 : (M₁.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt M₁.pos)
            have hM2 : (M₂.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt M₂.pos)
            push_cast; field_simp [hM1, hM2]
          rw [h1, h2]
  -- Take infimum over M₂ then M₁ using positivity.
  have hstep1 : ∀ M₁ : PNat,
      asympBorderRank (kronTensor T₁ T₂) ≤
        (curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ ((1 : ℝ) / (M₁.val : ℝ)) *
          asympBorderRank T₂ := by
    intro M₁
    set c₁ := (curveBorderRankK (kronPow T₁ M₁.val) : ℝ) ^ ((1 : ℝ) / (M₁.val : ℝ))
    have hc₁ : 0 ≤ c₁ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hc0 : c₁ = 0
    · have h0 := hstep M₁ 1
      change asympBorderRank (kronTensor T₁ T₂) ≤ c₁ * _ at h0
      rw [hc0, zero_mul] at h0 ⊢
      exact h0
    · have hcpos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc0)
      rw [← div_le_iff₀' hcpos]
      apply le_ciInf
      intro M₂
      exact (div_le_iff₀' hcpos).mpr (hstep M₁ M₂)
  set c₂ := asympBorderRank T₂
  have hc₂ : 0 ≤ c₂ := asympBorderRank_nonneg T₂
  by_cases hc0 : c₂ = 0
  · have h0 := hstep1 1
    rw [hc0, mul_zero] at h0 ⊢
    exact h0
  · have hcpos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc0)
    rw [← div_le_iff₀ hcpos]
    apply le_ciInf
    intro M₁
    exact (div_le_iff₀ hcpos).mpr (hstep1 M₁)

/-- Exact power law `asympBorderRank (T^{⊠ m}) = (asympBorderRank T)^m` for `1 ≤ m`. -/
theorem asympBorderRank_kronPow_eq {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {m : Nat} (hm : 1 ≤ m) :
    asympBorderRank (kronPow T m) = (asympBorderRank T) ^ m := by
  apply le_antisymm
  · induction m with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero =>
            simpa using asympBorderRank_le_of_degeneratesTo (kronPow_one_degen T)
        | succ n' =>
            have h1 : asympBorderRank (kronPow T (n' + 2)) ≤
                asympBorderRank (kronPow T (n' + 1)) * asympBorderRank T :=
              asympBorderRank_kron_le _ _
            have h2 := ih (by omega)
            calc asympBorderRank (kronPow T (n' + 2))
                ≤ asympBorderRank (kronPow T (n' + 1)) * asympBorderRank T := h1
              _ ≤ (asympBorderRank T) ^ (n' + 1) * asympBorderRank T :=
                  mul_le_mul_of_nonneg_right h2 (asympBorderRank_nonneg T)
              _ = (asympBorderRank T) ^ (n' + 2) := by ring
  · exact asympBorderRank_pow_le_kronPow T hm

/-- Helper: for any `c ≥ 1`, `c ^ (1 / n) → 1` as `n → ∞` (`0`-`MeasureTheory`). -/
theorem tendsto_rpow_one_div_nat {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun n : Nat => c ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - 1) / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hge1 : 1 ≤ c ^ ((1 : ℝ) / (n : ℝ)) := Real.one_le_rpow hc (by positivity)
  have hlt : c ^ ((1 : ℝ) / (n : ℝ)) < 1 + ε := by
    have hbern : c < (1 + ε) ^ n := by
      have h1 : 1 + (n : ℝ) * ε ≤ (1 + ε) ^ n := one_add_mul_le_pow (by linarith) n
      have h2 : (c - 1) / ε < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast (le_max_left N 1).trans hn)
      have h3 : c - 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h2
      linarith
    calc c ^ ((1 : ℝ) / (n : ℝ))
        < ((1 + ε) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_lt_rpow (by linarith) hbern (by positivity)
      _ = (1 + ε) ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ = 1 + ε := by rw [mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- Helper: for any `N : Nat`, `((n * N + 1 : Nat) : ℝ) ^ (1 / n) → 1` as `n → ∞` (`0`-MT). -/
theorem tendsto_linear_rpow_one_div_nat (N : Nat) :
    Tendsto (fun n : Nat => ((n * N + 1 : Nat) : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * ((N : ℝ) + 1) / δ ^ 2)
  refine ⟨max 2 (M₀ + 1), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M₀ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hge1 : (1 : ℝ) ≤ ((n * N + 1 : Nat) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n * N + 1)) (by positivity)
  have hstrict : ((n * N + 1 : Nat) : ℝ) < (1 + δ) ^ n := by
    have hsum : (Nat.choose n 2 : ℝ) * δ ^ 2 ≤ (1 + δ) ^ n := by
      have hpow := add_pow δ 1 n
      rw [add_comm δ 1] at hpow; rw [hpow]
      have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun m => δ ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
        (fun m _ => by positivity) hmem
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle
    have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat : 2 * Nat.choose n 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hR : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : Nat) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR; linarith
    have hM_le : (M₀ : ℝ) ≤ (n : ℝ) - 1 := by
      have hR : (M₀ : ℝ) ≤ ((n - 1 : Nat) : ℝ) := by exact_mod_cast (show M₀ ≤ n - 1 by omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
    have hstep1 : 2 * ((N : ℝ) + 1) < ((n : ℝ) - 1) * δ ^ 2 :=
      (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hM₀ hM_le)
    have hstep2 : ((n * N + 1 : Nat) : ℝ) ≤ (n : ℝ) * ((N : ℝ) + 1) := by
      push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
    calc ((n * N + 1 : Nat) : ℝ)
        ≤ (n : ℝ) * ((N : ℝ) + 1) := hstep2
      _ = (n : ℝ) * (2 * ((N : ℝ) + 1)) / 2 := by ring
      _ < (n : ℝ) * (((n : ℝ) - 1) * δ ^ 2) / 2 := by
          have := mul_lt_mul_of_pos_left hstep1 hn_pos; linarith
      _ = (Nat.choose n 2 : ℝ) * δ ^ 2 := by rw [hch2]; ring
      _ ≤ (1 + δ) ^ n := hsum
  have hroot_lt : ((n * N + 1 : Nat) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) < 1 + δ := by
    calc ((n * N + 1 : Nat) : ℝ) ^ ((1 : ℝ) / (n : ℝ))
        < ((1 + δ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_lt_rpow (Nat.cast_nonneg _) hstrict (by positivity)
      _ = (1 + δ) ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ = 1 + δ := by rw [mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have hδ_le : δ ≤ ε := min_le_left _ _
  linarith

/-- **Elementary Fekete Convergence (`0`-`MeasureTheory`):** Over every field `K`,
`curveBorderRankK (T^{⊠ M}) ^ (1 / M) → asympBorderRank T` as `M → ∞`. -/
theorem tendsto_asympBorderRank {K : Type*} [Field K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) :
    Tendsto (fun M : Nat => (curveBorderRankK (kronPow T M) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
      atTop (nhds (asympBorderRank T)) := by
  by_cases hT0 : T = 0
  · subst hT0
    have hpow0 : ∀ M : Nat, 1 ≤ M → kronPow (0 : OrderKTensor K dims) M = 0 := by
      intro M hM; funext idx; rw [kronPow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
    have hr0 : ∀ M : Nat, 1 ≤ M → curveBorderRankK (kronPow (0 : OrderKTensor K dims) M) = 0 := by
      intro M hM
      rw [hpow0 M hM]
      exact Nat.eq_zero_of_le_zero (curveBorderRankK_le_of_hasCurveBorderRankKLe hasCurveBorderRankKLe_zero)
    have ha0 : asympBorderRank (0 : OrderKTensor K dims) = 0 := by
      apply le_antisymm _ (asympBorderRank_nonneg _)
      have h1 := asympBorderRank_le_root (0 : OrderKTensor K dims) (M := 1) le_rfl
      rw [hr0 1 le_rfl] at h1; simpa using h1
    rw [ha0, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun M hM => ?_⟩
    rw [hr0 M hM]
    have hne : ((M : ℝ)⁻¹) ≠ 0 := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    rw [Real.dist_eq, sub_zero, Nat.cast_zero, one_div, Real.zero_rpow hne, abs_zero]
    exact hε
  · -- Nonzero tensor: every Kronecker power is nonzero, hence border rank ≥ 1.
    have hpow_ne : ∀ M : Nat, 1 ≤ M → kronPow T M ≠ 0 := by
      intro M hM hzero
      apply hT0
      funext idx
      have hex : ∃ idx₀, T idx₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hT0 (funext hall)
      rcases hex with ⟨idx₀, hidx₀⟩
      have h0 := congrFun hzero (fun m => tupleToPowIdx (fun _ : Fin M => idx₀ m))
      rw [kronPow_apply] at h0
      simp only [powIdxToTuple_tupleToPowIdx, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Pi.zero_apply] at h0
      exact absurd ((pow_eq_zero_iff (by omega : M ≠ 0)).mp h0) hidx₀
    have hge1 : ∀ M : Nat, 1 ≤ M → 1 ≤ curveBorderRankK (kronPow T M) :=
      fun M hM => one_le_curveBorderRankK_of_ne_zero (hpow_ne M hM)
    have hL_ge1 : 1 ≤ asympBorderRank T := by
      apply le_ciInf
      intro M
      exact Real.one_le_rpow (by exact_mod_cast hge1 M.val M.pos) (by positivity)
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L := asympBorderRank T
    have hL_pos : 0 < L := by linarith
    have hex_m : ∃ m : PNat,
        (curveBorderRankK (kronPow T m.val) : ℝ) ^ ((1 : ℝ) / (m.val : ℝ)) < L + ε / 2 := by
      by_contra hall
      push Not at hall
      have hge : L + ε / 2 ≤ L := le_ciInf hall
      linarith
    rcases hex_m with ⟨m, hm⟩
    set r_m := (curveBorderRankK (kronPow T m.val) : ℝ) ^ ((1 : ℝ) / (m.val : ℝ))
    have hrm_ge1 : 1 ≤ r_m :=
      Real.one_le_rpow (by exact_mod_cast hge1 m.val m.pos) (by positivity)
    set C : ℝ := max 1 ((curveBorderRankK T : ℝ) ^ m.val)
    have hC_ge1 : 1 ≤ C := le_max_left _ _
    have hC_tendsto : Tendsto (fun n : Nat => C ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) :=
      tendsto_rpow_one_div_nat hC_ge1
    have hprod_tendsto : Tendsto (fun n : Nat => r_m * C ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds r_m) := by
      simpa using hC_tendsto.const_mul r_m
    rw [Metric.tendsto_atTop] at hprod_tendsto
    obtain ⟨N₀, hN₀⟩ := hprod_tendsto (L + ε - r_m) (by linarith)
    refine ⟨max 1 N₀, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
    have hlow : L ≤ (curveBorderRankK (kronPow T n) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
      asympBorderRank_le_root T hn1
    set q := n / m.val
    set r := n % m.val
    have hdiv_eq : m.val * q + r = n := Nat.div_add_mod n m.val
    have hr_lt : r < m.val := Nat.mod_lt n m.pos
    have hsub : curveBorderRankK (kronPow T n) ≤
        curveBorderRankK (kronPow T m.val) ^ q * curveBorderRankK T ^ r := by
      have hdegen : CurveDegeneratesTo (kronPow T n)
          (kronTensor (kronPow (kronPow T m.val) q) (kronPow T r)) := by
        rw [← hdiv_eq]
        exact curveDegeneratesTo_trans (kronPow_add_degen T (m.val * q) r)
          (curveDegeneratesTo_kron (kronPow_mul_degen T m.val q) (curveDegeneratesTo_refl _))
      calc curveBorderRankK (kronPow T n)
          ≤ curveBorderRankK (kronTensor (kronPow (kronPow T m.val) q) (kronPow T r)) :=
            curveBorderRankK_le_of_degeneratesTo hdegen
        _ ≤ curveBorderRankK (kronPow (kronPow T m.val) q) * curveBorderRankK (kronPow T r) :=
            curveBorderRankK_kron_le _ _
        _ ≤ curveBorderRankK (kronPow T m.val) ^ q * curveBorderRankK T ^ r :=
            Nat.mul_le_mul (curveBorderRankK_kronPow_le _ _) (curveBorderRankK_kronPow_le _ _)
    have hT_ge1 : (1 : ℝ) ≤ (curveBorderRankK T : ℝ) := by
      exact_mod_cast one_le_curveBorderRankK_of_ne_zero hT0
    have hrC : (curveBorderRankK T : ℝ) ^ r ≤ C :=
      (pow_le_pow_right₀ hT_ge1 (le_of_lt hr_lt)).trans (le_max_right _ _)
    have hsubR : (curveBorderRankK (kronPow T n) : ℝ) ≤
        (curveBorderRankK (kronPow T m.val) : ℝ) ^ q * C := by
      have h1 : (curveBorderRankK (kronPow T n) : ℝ) ≤
          (curveBorderRankK (kronPow T m.val) : ℝ) ^ q * (curveBorderRankK T : ℝ) ^ r := by
        exact_mod_cast hsub
      exact h1.trans (mul_le_mul_of_nonneg_left hrC (by positivity))
    have hroot_le : (curveBorderRankK (kronPow T n) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤
        r_m * C ^ ((1 : ℝ) / (n : ℝ)) := by
      calc (curveBorderRankK (kronPow T n) : ℝ) ^ ((1 : ℝ) / (n : ℝ))
          ≤ ((curveBorderRankK (kronPow T m.val) : ℝ) ^ q * C) ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsubR (by positivity)
        _ = ((curveBorderRankK (kronPow T m.val) : ℝ) ^ q) ^ ((1 : ℝ) / (n : ℝ)) *
              C ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.mul_rpow (by positivity) (by linarith)
        _ ≤ r_m * C ^ ((1 : ℝ) / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
            have hmq_le : (q : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (m.val : ℝ) := by
              have hmq : (m.val : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
                have : m.val * q ≤ n := by omega
                exact_mod_cast this
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hm_pos : (0 : ℝ) < (m.val : ℝ) := by exact_mod_cast m.pos
              rw [div_le_div_iff₀ hn_pos hm_pos]
              linarith
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
            exact Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast hge1 m.val m.pos) hmq_le
    have hdist := hN₀ n hnN₀
    rw [Real.dist_eq] at hdist
    have hup : r_m * C ^ ((1 : ℝ) / (n : ℝ)) < L + ε := by
      have := (abs_lt.mp hdist).2
      linarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- **Lemma 2.5 (Part 1, Catalytic Degeneration):** If `S ⊠ T ⊴ S ⊠ U`, then for every `N : Nat`,
`S ⊠ T^{⊠ N} ⊴ S ⊠ U^{⊠ N}` over arbitrary `[CommRing K]`. -/
theorem cgz20_lemma25_catal {K : Type*} [CommRing K] {k : Nat}
    {dS dT dU : Fin k → Nat}
    (S : OrderKTensor K dS) (T : OrderKTensor K dT) (U : OrderKTensor K dU)
    (h : CurveDegeneratesTo (kronTensor S T) (kronTensor S U)) :
    ∀ N : Nat, CurveDegeneratesTo (kronTensor S (kronPow T N)) (kronTensor S (kronPow U N))
  | 0 => curveDegeneratesTo_refl _
  | N + 1 => by
      have ih := cgz20_lemma25_catal S T U h N
      -- S ⊠ (T^{⊠ N} ⊠ T) ⊴ (S ⊠ T^{⊠ N}) ⊠ T ⊴ (S ⊠ U^{⊠ N}) ⊠ T
      --   ⊴ (S ⊠ T) ⊠ U^{⊠ N} ⊴ (S ⊠ U) ⊠ U^{⊠ N} ⊴ S ⊠ (U^{⊠ N} ⊠ U)
      have s1 : CurveDegeneratesTo (kronTensor S (kronPow T (N + 1)))
          (kronTensor (kronTensor S (kronPow T N)) T) :=
        kron_assoc_degen_symm S (kronPow T N) T
      have s2 : CurveDegeneratesTo (kronTensor (kronTensor S (kronPow T N)) T)
          (kronTensor (kronTensor S (kronPow U N)) T) :=
        curveDegeneratesTo_kron ih (curveDegeneratesTo_refl T)
      have s3 : CurveDegeneratesTo (kronTensor (kronTensor S (kronPow U N)) T)
          (kronTensor (kronTensor S T) (kronPow U N)) :=
        curveDegeneratesTo_trans (kron_assoc_degen S (kronPow U N) T)
          (curveDegeneratesTo_trans
            (curveDegeneratesTo_kron (curveDegeneratesTo_refl S) (kron_comm_degen (kronPow U N) T))
            (kron_assoc_degen_symm S T (kronPow U N)))
      have s4 : CurveDegeneratesTo (kronTensor (kronTensor S T) (kronPow U N))
          (kronTensor (kronTensor S U) (kronPow U N)) :=
        curveDegeneratesTo_kron h (curveDegeneratesTo_refl (kronPow U N))
      have s5 : CurveDegeneratesTo (kronTensor (kronTensor S U) (kronPow U N))
          (kronTensor S (kronPow U (N + 1))) :=
        curveDegeneratesTo_trans (kron_assoc_degen S U (kronPow U N))
          (curveDegeneratesTo_kron (curveDegeneratesTo_refl S) (kron_comm_degen U (kronPow U N)))
      exact curveDegeneratesTo_trans s1
        (curveDegeneratesTo_trans s2
          (curveDegeneratesTo_trans s3 (curveDegeneratesTo_trans s4 s5)))

/-- **Lemma 2.5 (Part 2, Unit-Catalyst Degeneration):** If `u_k(s) ⊠ T ⊴ u_k(r)` (`1 ≤ s`), then
for every `N : Nat`, `u_k(s) ⊠ T^{⊠ N} ⊴ u_k(s) ⊠ u_k(⌈r / s⌉^N)` and hence
`HasCurveBorderRankKLe (T^{⊠ N}) (s * ⌈r / s⌉^N)` over arbitrary `[CommRing K]`. -/
theorem cgz20_lemma25_unit {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {s r : Nat} (hs : 1 ≤ s)
    (h : CurveDegeneratesTo (kronTensor (unitTensor K k s) T) (unitTensor K k r)) (N : Nat) :
    CurveDegeneratesTo (kronTensor (unitTensor K k s) (kronPow T N))
      (kronTensor (unitTensor K k s) (unitTensor K k (ceilDiv r s ^ N))) := by
  have hstep : CurveDegeneratesTo (kronTensor (unitTensor K k s) T)
      (kronTensor (unitTensor K k s) (unitTensor K k (ceilDiv r s))) :=
    curveDegeneratesTo_trans h
      (curveDegeneratesTo_trans (unitTensor_mono_degen (le_mul_ceilDiv hs))
        (unitTensor_kron_degen s (ceilDiv r s)))
  have hcat := cgz20_lemma25_catal (unitTensor K k s) T (unitTensor K k (ceilDiv r s)) hstep N
  exact curveDegeneratesTo_trans hcat
    (curveDegeneratesTo_kron (curveDegeneratesTo_refl _)
      (unitTensor_kronPow_degen_symm (ceilDiv r s) N))

/-- Finite-`M` border-rank corollary of Lemma 2.5 over arbitrary `[CommRing K]`. -/
theorem cgz20_lemma25_unit_borderRank {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {s r : Nat} (hs : 1 ≤ s)
    (h : CurveDegeneratesTo (kronTensor (unitTensor K k s) T) (unitTensor K k r)) (M : Nat) :
    HasCurveBorderRankKLe (kronPow T M) (s * ceilDiv r s ^ M) := by
  have h1 := self_degeneratesTo_unit_kron (kronPow T M) hs
  have h2 := cgz20_lemma25_unit T hs h M
  have h3 := unitTensor_kron_degen_symm (K := K) (k := k) s (ceilDiv r s ^ M)
  exact (hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor _ _).mpr
    (curveDegeneratesTo_trans h1 (curveDegeneratesTo_trans h2 h3))

/-- **Exact Schönhage Cancellation (`0`-BB Over Every Field `K`):**
If `u_k(s) ⊠ T ⊴ u_k(t)` (`1 ≤ s`, `2 ≤ k`), then `asympBorderRank T ≤ (t : ℝ) / s`.
Proved by raising to an inner power `L` before applying Lemma 2.5 across an outer power `M`,
eliminating ceiling loss with zero external Schönhage `τ`-theorem black box. -/
theorem asympBorderRank_le_div_of_unit_kron_degen {K : Type*} [Field K] {k : Nat} [NeZero k]
    (hk : 2 ≤ k) {dims : Fin k → Nat} (T : OrderKTensor K dims) {s t : Nat} (hs : 1 ≤ s)
    (h : CurveDegeneratesTo (kronTensor (unitTensor K k s) T) (unitTensor K k t)) :
    asympBorderRank T ≤ (t : ℝ) / (s : ℝ) := by
  by_cases hT0 : T = 0
  · subst hT0
    have ha0 : asympBorderRank (0 : OrderKTensor K dims) = 0 := by
      apply le_antisymm _ (asympBorderRank_nonneg _)
      have h1 := asympBorderRank_le_root (0 : OrderKTensor K dims) (M := 1) le_rfl
      have hpow0 : kronPow (0 : OrderKTensor K dims) 1 = 0 := by
        funext idx; simp [kronPow, kronTensor]
      rw [hpow0] at h1
      have h0 : curveBorderRankK (0 : OrderKTensor K (fun m => dims m ^ 1)) = 0 :=
        Nat.eq_zero_of_le_zero
          (curveBorderRankK_le_of_hasCurveBorderRankKLe hasCurveBorderRankKLe_zero)
      rw [h0] at h1; simpa using h1
    rw [ha0]; positivity
  · -- Since T ≠ 0, T has a nonzero entry, so u_k(s) ⊴ u_k(s) ⊠ T ⊴ u_k(t), hence s ≤ t!
    have hex : ∃ idx₀ : MultiIdx dims, T idx₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hT0 (funext hall)
    rcases hex with ⟨idx₀, hidx₀⟩
    have hu_le : CurveDegeneratesTo (unitTensor K k s) (kronTensor (unitTensor K k s) T) := by
      classical
      refine ⟨0,
        fun m i j =>
          if m = 0 then (if j = pairIdx i (idx₀ m) then Polynomial.C (T idx₀)⁻¹ else 0)
          else (if j = pairIdx i (idx₀ m) then 1 else 0),
        0, fun idxS => ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, pow_zero, one_mul]
      let target : MultiIdx (kronDims (fun _ : Fin k => s) dims) :=
        fun m => pairIdx (idxS m) (idx₀ m)
      have hterm : ∀ idxT : MultiIdx (kronDims (fun _ : Fin k => s) dims),
          (∏ m : Fin k,
            if m = 0 then (if idxT m = pairIdx (idxS m) (idx₀ m) then Polynomial.C (T idx₀)⁻¹ else 0)
            else (if idxT m = pairIdx (idxS m) (idx₀ m) then 1 else 0)) *
            Polynomial.C (kronTensor (unitTensor K k s) T idxT) =
          if idxT = target then
            Polynomial.C ((T idx₀)⁻¹ * kronTensor (unitTensor K k s) T target)
          else 0 := by
        intro idxT
        by_cases heq : idxT = target
        · subst heq
          simp only [↓reduceIte, target]
          have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
            (fun m => if m = 0 then Polynomial.C (T idx₀)⁻¹ else (1 : Polynomial K))
            (Finset.mem_univ (0 : Fin k))
          rw [← hsplit]
          simp only [↓reduceIte]
          have h1 : (∏ m ∈ Finset.univ.erase (0 : Fin k),
              if m = 0 then Polynomial.C (T idx₀)⁻¹ else (1 : Polynomial K)) = 1 :=
            Finset.prod_eq_one fun m hm => by simp [(Finset.mem_erase.mp hm).1]
          rw [h1, mul_one, map_mul]
        · simp only [heq, ↓reduceIte]
          have hne : ∃ m : Fin k, idxT m ≠ target m := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          rcases hne with ⟨m, hm⟩
          have hp0 : (∏ j : Fin k,
              if j = 0 then (if idxT j = pairIdx (idxS j) (idx₀ j) then Polynomial.C (T idx₀)⁻¹ else 0)
              else (if idxT j = pairIdx (idxS j) (idx₀ j) then 1 else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m) (by split_ifs <;> simp_all [target])
          rw [hp0, zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, target, kronTensor,
        fstIdx_pairIdx, sndIdx_pairIdx]
      congr 1
      rw [mul_comm (unitTensor K k s idxS) (T idx₀), ← mul_assoc, inv_mul_cancel₀ hidx₀, one_mul]
    have hst : s ≤ t := by
      have hle := curveBorderRankK_le_of_degeneratesTo (curveDegeneratesTo_trans hu_le h)
      rwa [unitTensor_curveBorderRankK_eq hk s, unitTensor_curveBorderRankK_eq hk t] at hle
    -- For every L ≥ 1, raise u_k(s) ⊠ T ⊴ u_k(t) to L-th power and apply Lemma 2.5 across M → ∞.
    have hL_bound : ∀ L : Nat, 1 ≤ L →
        asympBorderRank T ≤ (2 : ℝ) ^ ((1 : ℝ) / (L : ℝ)) * ((t : ℝ) / (s : ℝ)) := by
      intro L hL
      have hpow_degen : CurveDegeneratesTo
          (kronTensor (unitTensor K k (s ^ L)) (kronPow T L)) (unitTensor K k (t ^ L)) :=
        curveDegeneratesTo_trans
          (curveDegeneratesTo_kron (unitTensor_kronPow_degen s L) (curveDegeneratesTo_refl _))
          (curveDegeneratesTo_trans (kronPow_kron_degen_symm (unitTensor K k s) T L)
            (curveDegeneratesTo_trans (curveDegeneratesTo_kronPow h L)
              (unitTensor_kronPow_degen_symm t L)))
      have hsL : 1 ≤ s ^ L := Nat.one_le_pow L s (by omega)
      have hM_bound : ∀ M : Nat, 1 ≤ M →
          asympBorderRank (kronPow T L) ≤
            ((s ^ L : Nat) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) * (ceilDiv (t ^ L) (s ^ L) : ℝ) := by
        intro M hM
        have hbr := cgz20_lemma25_unit_borderRank (kronPow T L) hsL hpow_degen M
        have hle : curveBorderRankK (kronPow (kronPow T L) M) ≤
            s ^ L * ceilDiv (t ^ L) (s ^ L) ^ M :=
          curveBorderRankK_le_of_hasCurveBorderRankKLe hbr
        have hroot := asympBorderRank_le_root (kronPow T L) hM
        refine hroot.trans ?_
        have hleR : (curveBorderRankK (kronPow (kronPow T L) M) : ℝ) ≤
            ((s ^ L : Nat) : ℝ) * (ceilDiv (t ^ L) (s ^ L) : ℝ) ^ M := by exact_mod_cast hle
        calc (curveBorderRankK (kronPow (kronPow T L) M) : ℝ) ^ ((1 : ℝ) / (M : ℝ))
            ≤ (((s ^ L : Nat) : ℝ) * (ceilDiv (t ^ L) (s ^ L) : ℝ) ^ M) ^ ((1 : ℝ) / (M : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hleR (by positivity)
          _ = ((s ^ L : Nat) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) *
                ((ceilDiv (t ^ L) (s ^ L) : ℝ) ^ M) ^ ((1 : ℝ) / (M : ℝ)) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = ((s ^ L : Nat) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) * (ceilDiv (t ^ L) (s ^ L) : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
                mul_one_div_cancel (by exact_mod_cast (by omega : M ≠ 0)), Real.rpow_one]
      have hceil_bound : asympBorderRank (kronPow T L) ≤ (ceilDiv (t ^ L) (s ^ L) : ℝ) := by
        have htend : Tendsto (fun M : Nat =>
            ((s ^ L : Nat) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) * (ceilDiv (t ^ L) (s ^ L) : ℝ))
            atTop (nhds (1 * (ceilDiv (t ^ L) (s ^ L) : ℝ))) :=
          (tendsto_rpow_one_div_nat (by exact_mod_cast hsL)).mul_const _
        rw [one_mul] at htend
        exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun M hM => hM_bound M hM⟩)
      have hceil_le : (ceilDiv (t ^ L) (s ^ L) : ℝ) ≤ 2 * ((t : ℝ) / (s : ℝ)) ^ L := by
        have h1 := ceilDiv_le_div_add_one (a := t ^ L) (b := s ^ L) hsL
        have hratio : (1 : ℝ) ≤ ((t : ℝ) / (s : ℝ)) ^ L := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          have hge : (1 : ℝ) ≤ (t : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr (by exact_mod_cast hst)
          exact one_le_pow₀ hge
        have hdiv : ((t ^ L : Nat) : ℝ) / ((s ^ L : Nat) : ℝ) = ((t : ℝ) / (s : ℝ)) ^ L := by
          push_cast; rw [div_pow]
        linarith
      have hpow_le : (asympBorderRank T) ^ L ≤ 2 * ((t : ℝ) / (s : ℝ)) ^ L :=
        (asympBorderRank_pow_le_kronPow T hL).trans (hceil_bound.trans hceil_le)
      have hroot : ((asympBorderRank T) ^ L) ^ ((1 : ℝ) / (L : ℝ)) ≤
          (2 * ((t : ℝ) / (s : ℝ)) ^ L) ^ ((1 : ℝ) / (L : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (asympBorderRank_nonneg T) L) hpow_le (by positivity)
      have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (asympBorderRank_nonneg T),
        mul_one_div_cancel hLne, Real.rpow_one] at hroot
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hLne, Real.rpow_one] at hroot
      exact hroot
    have htend : Tendsto (fun L : Nat =>
        (2 : ℝ) ^ ((1 : ℝ) / (L : ℝ)) * ((t : ℝ) / (s : ℝ)))
        atTop (nhds (1 * ((t : ℝ) / (s : ℝ)))) :=
      (tendsto_rpow_one_div_nat (by norm_num)).mul_const _
    rw [one_mul] at htend
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun L hL => hL_bound L hL⟩)

/-- **Binomial Extraction Lemma Over Arbitrary `[CommRing K]`:**
For every `0 ≤ K ≤ N` and `k ≥ 1`,
`u_k(C(N, K)) ⊠ (T₁^{⊠ K} ⊠ T₂^{⊠ (N - K)}) ⊴ (T₁ ⊕ T₂)^{⊠ N}`. -/
theorem binomial_summand_degeneratesTo_directSum_kronPow {K : Type*} [CommRing K]
    {k : Nat} [NeZero k] {d₁ d₂ : Fin k → Nat}
    (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂) {N M : Nat} (_hM : M ≤ N) :
    CurveDegeneratesTo
      (kronTensor (unitTensor K k (Nat.choose N M))
        (kronTensor (kronPow T₁ M) (kronPow T₂ (N - M))))
      (kronPow (directSum T₁ T₂) N) := by
  classical
  have hcard_ext : Fintype.card (ExtIdx N M) = Nat.choose N M := by
    dsimp only [ExtIdx]
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin N) => S.card = M) =
        Finset.powersetCard M (Finset.univ : Finset (Fin N)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let subsetEquiv : ExtIdx N M ≃ Fin (Nat.choose N M) :=
    (Fintype.equivFin (ExtIdx N M)).trans (finCongr hcard_ext)
  let mergeAt : ∀ (m : Fin k),
      Fin (kronDims (fun _ : Fin k => Nat.choose N M)
        (kronDims (fun m' => d₁ m' ^ M) (fun m' => d₂ m' ^ (N - M))) m) →
      Fin N → Fin (directSumDims d₁ d₂ m) :=
    fun m x j =>
      let S : ExtIdx N M := subsetEquiv.symm (fstIdx x)
      let i₁ : Fin M → Fin (d₁ m) := powIdxToTuple (fstIdx (sndIdx x))
      let i₂ : Fin (N - M) → Fin (d₂ m) := powIdxToTuple (sndIdx (sndIdx x))
      let e₁ : Fin M ≃o S.1 := S.1.orderIsoOfFin S.2
      let hcardC : S.1ᶜ.card = N - M := by
        rw [Finset.card_compl, Fintype.card_fin, S.2]
      let e₂ : Fin (N - M) ≃o ↥(S.1ᶜ) := S.1ᶜ.orderIsoOfFin hcardC
      if hj : j ∈ S.1 then
        ⟨(i₁ (e₁.symm ⟨j, hj⟩)).val, Nat.lt_add_right (d₂ m) (i₁ _).isLt⟩
      else
        ⟨d₁ m + (i₂ (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩)).val,
          Nat.add_lt_add_left (i₂ _).isLt _⟩
  refine curveDegeneratesTo_of_coordMap (fun m x => tupleToPowIdx (mergeAt m x)) fun idx => ?_
  rw [kronPow_apply]
  simp only [powIdxToTuple_tupleToPowIdx]
  by_cases hsame : ∀ m : Fin k, fstIdx (idx m) = fstIdx (idx 0)
  · set S₀ : ExtIdx N M := subsetEquiv.symm (fstIdx (idx 0))
    have hS_eq : ∀ m : Fin k, subsetEquiv.symm (fstIdx (idx m)) = S₀ :=
      fun m => by rw [hsame m]
    have hunit1 : unitTensor K k (Nat.choose N M) (fun m => fstIdx (idx m)) = 1 := by
      simp [unitTensor, hsame]
    simp only [kronTensor, hunit1, one_mul, kronPow_apply]
    rw [← Finset.prod_mul_prod_compl S₀.1]
    have hcardC : S₀.1ᶜ.card = N - M := by rw [Finset.card_compl, Fintype.card_fin, S₀.2]
    let e₁ : Fin M ≃o S₀.1 := S₀.1.orderIsoOfFin S₀.2
    let e₂ : Fin (N - M) ≃o ↥(S₀.1ᶜ) := S₀.1ᶜ.orderIsoOfFin hcardC
    have hleft :
        (∏ j ∈ S₀.1, directSum T₁ T₂ (fun m => mergeAt m (idx m) j)) =
          ∏ t : Fin M, T₁ (fun m => powIdxToTuple (fstIdx (sndIdx (idx m))) t) := by
      symm
      refine Finset.prod_bij (fun t _ => (e₁ t).1) ?_ ?_ ?_ ?_
      · intro t _; exact (e₁ t).2
      · intro a _ b _ hab; exact e₁.injective (Subtype.ext hab)
      · intro j hj; exact ⟨e₁.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj⟩)⟩
      · intro t _
        have hlt : ∀ m : Fin k, (mergeAt m (idx m) (e₁ t).1).val < d₁ m := by
          intro m
          have hmem : (e₁ t).1 ∈ (subsetEquiv.symm (fstIdx (idx m))).1 := by
            rw [hS_eq m]; exact (e₁ t).2
          simp only [mergeAt, hmem, ↓reduceDIte]
          exact (powIdxToTuple (fstIdx (sndIdx (idx m))) _).isLt
        rw [directSum, dite_eq_left hlt]
        congr 1
        funext m
        have hm_eq : fstIdx (idx m) = fstIdx (idx 0) := hsame m
        have hmem : (e₁ t).1 ∈ (subsetEquiv.symm (fstIdx (idx m))).1 := by
          rw [hS_eq m]; exact (e₁ t).2
        ext
        simp only [mergeAt, hmem, ↓reduceDIte]
        -- Align orderIsoOfFin across the equal subsets S_m = S₀
        have heq_sub :
            ((subsetEquiv.symm (fstIdx (idx m))).1.orderIsoOfFin
              (subsetEquiv.symm (fstIdx (idx m))).2).symm ⟨(e₁ t).1, hmem⟩ = t := by
          have haux : ∀ (S₁ S₂ : ExtIdx N M) (h : S₁ = S₂) (x : Fin N)
              (hx₁ : x ∈ S₁.1) (hx₂ : x ∈ S₂.1),
              (S₁.1.orderIsoOfFin S₁.2).symm ⟨x, hx₁⟩ =
                (S₂.1.orderIsoOfFin S₂.2).symm ⟨x, hx₂⟩ := by
            rintro S₁ _ rfl _ _ _; rfl
          rw [haux _ S₀ (hS_eq m) (e₁ t).1 hmem (e₁ t).2]
          exact e₁.symm_apply_apply t
        rw [heq_sub]
    have hright :
        (∏ j ∈ S₀.1ᶜ, directSum T₁ T₂ (fun m => mergeAt m (idx m) j)) =
          ∏ t : Fin (N - M), T₂ (fun m => powIdxToTuple (sndIdx (sndIdx (idx m))) t) := by
      symm
      refine Finset.prod_bij (fun t _ => (e₂ t).1) ?_ ?_ ?_ ?_
      · intro t _; exact (e₂ t).2
      · intro a _ b _ hab; exact e₂.injective (Subtype.ext hab)
      · intro j hj; exact ⟨e₂.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (e₂.apply_symm_apply ⟨j, hj⟩)⟩
      · intro t _
        have hnotmem : ∀ m : Fin k, (e₂ t).1 ∉ (subsetEquiv.symm (fstIdx (idx m))).1 := by
          intro m; rw [hS_eq m]; exact Finset.mem_compl.mp (e₂ t).2
        have hge : ∀ m : Fin k, d₁ m ≤ (mergeAt m (idx m) (e₂ t).1).val := by
          intro m; simp only [mergeAt, hnotmem m, ↓reduceDIte]; exact Nat.le_add_right _ _
        have nhlt : ¬ ∀ m : Fin k, (mergeAt m (idx m) (e₂ t).1).val < d₁ m := fun h => by
          have := h 0; have := hge 0; omega
        rw [directSum, dite_eq_right nhlt, dite_eq_left hge]
        congr 1
        funext m
        ext
        simp only [mergeAt, hnotmem m, ↓reduceDIte, Nat.add_sub_cancel_left]
        have heq_sub :
            ((subsetEquiv.symm (fstIdx (idx m))).1ᶜ.orderIsoOfFin
              (by rw [Finset.card_compl, Fintype.card_fin,
                (subsetEquiv.symm (fstIdx (idx m))).2])).symm
              ⟨(e₂ t).1, Finset.mem_compl.mpr (hnotmem m)⟩ = t := by
          have haux : ∀ (S₁ S₂ : ExtIdx N M) (h : S₁ = S₂) (x : Fin N)
              (hx₁ : x ∈ S₁.1ᶜ) (hx₂ : x ∈ S₂.1ᶜ),
              (S₁.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, S₁.2])).symm
                ⟨x, hx₁⟩ =
              (S₂.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, S₂.2])).symm
                ⟨x, hx₂⟩ := by
            rintro S₁ _ rfl _ _ _; rfl
          rw [haux _ S₀ (hS_eq m) (e₂ t).1 (Finset.mem_compl.mpr (hnotmem m)) (e₂ t).2]
          exact e₂.symm_apply_apply t
        rw [heq_sub]
    rw [hleft, hright]
  · have hunit0 : unitTensor K k (Nat.choose N M) (fun m => fstIdx (idx m)) = 0 := by
      simp [unitTensor, hsame]
    simp only [kronTensor, hunit0, zero_mul]
    push Not at hsame
    rcases hsame with ⟨m₁, hm₁⟩
    have hSne : (subsetEquiv.symm (fstIdx (idx m₁))).1 ≠ (subsetEquiv.symm (fstIdx (idx 0))).1 := by
      intro heq
      exact hm₁ (subsetEquiv.symm.injective (Subtype.ext heq))
    have hex_j : ∃ j : Fin N,
        (j ∈ (subsetEquiv.symm (fstIdx (idx m₁))).1 ∧
          j ∉ (subsetEquiv.symm (fstIdx (idx 0))).1) ∨
        (j ∉ (subsetEquiv.symm (fstIdx (idx m₁))).1 ∧
          j ∈ (subsetEquiv.symm (fstIdx (idx 0))).1) := by
      by_contra hall
      push Not at hall
      apply hSne
      ext j
      have hj := hall j
      tauto
    rcases hex_j with ⟨j, ⟨hin, hout⟩ | ⟨hout, hin⟩⟩
    · symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have h1 : (mergeAt m₁ (idx m₁) j).val < d₁ m₁ := by
        simp only [mergeAt, hin, ↓reduceDIte]; exact (powIdxToTuple _ _).isLt
      have h2 : d₁ 0 ≤ (mergeAt 0 (idx 0) j).val := by
        simp only [mergeAt, hout, ↓reduceDIte]; exact Nat.le_add_right _ _
      have nh1 : ¬ ∀ m : Fin k, (mergeAt m (idx m) j).val < d₁ m := fun h => by
        have := h 0; omega
      have nh2 : ¬ ∀ m : Fin k, d₁ m ≤ (mergeAt m (idx m) j).val := fun h => by
        have := h m₁; omega
      simp [directSum, nh1, nh2]
    · symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have h1 : (mergeAt 0 (idx 0) j).val < d₁ 0 := by
        simp only [mergeAt, hin, ↓reduceDIte]; exact (powIdxToTuple _ _).isLt
      have h2 : d₁ m₁ ≤ (mergeAt m₁ (idx m₁) j).val := by
        simp only [mergeAt, hout, ↓reduceDIte]; exact Nat.le_add_right _ _
      have nh1 : ¬ ∀ m : Fin k, (mergeAt m (idx m) j).val < d₁ m := fun h => by
        have := h m₁; omega
      have nh2 : ¬ ∀ m : Fin k, d₁ m ≤ (mergeAt m (idx m) j).val := fun h => by
        have := h 0; omega
      simp [directSum, nh1, nh2]

/-- Binary entropy function `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)` (in base 2). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- Exact rational power identity for `2^(N * binaryEntropy (K / N))` (`0 < K < N`). -/
theorem two_pow_mul_binaryEntropy_eq {N K : Nat} (hK : 0 < K) (hKN : K < N) :
    (2 : ℝ) ^ ((N : ℝ) * binaryEntropy ((K : ℝ) / (N : ℝ))) =
      (((K : ℝ) / (N : ℝ)) ^ K * ((1 : ℝ) - (K : ℝ) / (N : ℝ)) ^ (N - K))⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hNK_pos : (0 : ℝ) < ((N - K : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - K)
  set p := (K : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := div_pos hK_pos hN_pos
  have h1mp : (1 : ℝ) - p = ((N - K : Nat) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hKN), sub_div, div_self (ne_of_gt hN_pos)]
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; exact div_pos hNK_pos hN_pos
  have hexp : (N : ℝ) * binaryEntropy p =
      (-(K : ℝ)) * Real.logb 2 p + (-((N - K : Nat) : ℝ)) * Real.logb 2 (1 - p) := by
    unfold binaryEntropy
    have hNp : (N : ℝ) * p = (K : ℝ) := mul_div_cancel₀ _ (ne_of_gt hN_pos)
    have hN1mp : (N : ℝ) * (1 - p) = ((N - K : Nat) : ℝ) := by
      rw [h1mp, mul_div_cancel₀ _ (ne_of_gt hN_pos)]
    rw [← hNp, ← hN1mp]; ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [mul_comm (-(K : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hp_pos]
  rw [mul_comm (-((N - K : Nat) : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) h1mp_pos]
  rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_neg (le_of_lt h1mp_pos),
    Real.rpow_natCast, Real.rpow_natCast, mul_inv]

/-- **Elementary `0`-`MeasureTheory` Maximum-Binomial-Term Entropy Lower Bound:**
For every `0 < K < N`, `(2 : ℝ)^(N * binaryEntropy (K / N)) / (N + 1) ≤ C(N, K)`. -/
theorem two_pow_mul_binaryEntropy_div_le_choose {N K : Nat} (hK : 0 < K) (hKN : K < N) :
    (2 : ℝ) ^ ((N : ℝ) * binaryEntropy ((K : ℝ) / (N : ℝ))) / ((N : ℝ) + 1) ≤
      (Nat.choose N K : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hNK_pos : (0 : ℝ) < ((N - K : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - K)
  set p := (K : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := div_pos hK_pos hN_pos
  have h1mp : (1 : ℝ) - p = ((N - K : Nat) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hKN), sub_div, div_self (ne_of_gt hN_pos)]
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; exact div_pos hNK_pos hN_pos
  let term : Nat → ℝ := fun j => (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hsum_one : ∑ j ∈ Finset.range (N + 1), term j = 1 := by
    have hpow := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hpow
    rw [hpow]
    refine Finset.sum_congr rfl fun j _ => by simp only [term]; ring
  have hstep_id : ∀ j : Nat, j < N →
      ((j + 1 : Nat) : ℝ) * term j =
        (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) * (((j + 1 : Nat) : ℝ) * (1 - p)) ∧
      ((j + 1 : Nat) : ℝ) * term (j + 1) =
        (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) * (((N - j : Nat) : ℝ) * p) := by
    intro j hjN
    have hchoose : ((j + 1 : Nat) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
        ((N - j : Nat) : ℝ) * (Nat.choose N j : ℝ) := by
      exact_mod_cast (show (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j by
        rw [mul_comm, Nat.choose_succ_right_eq, mul_comm])
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    refine ⟨by simp only [term]; rw [hsub, pow_succ (1 - p)]; ring, ?_⟩
    simp only [term]
    rw [pow_succ p]
    calc ((j + 1 : Nat) : ℝ) * ((Nat.choose N (j + 1) : ℝ) * (p ^ j * p) *
            (1 - p) ^ (N - (j + 1)))
        = (((j + 1 : Nat) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * p ^ j * p *
            (1 - p) ^ (N - (j + 1)) := by ring
      _ = (((N - j : Nat) : ℝ) * (Nat.choose N j : ℝ)) * p ^ j * p *
            (1 - p) ^ (N - (j + 1)) := by rw [hchoose]
      _ = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) *
            (((N - j : Nat) : ℝ) * p) := by ring
  have hstep_inc : ∀ j : Nat, j < K → term j ≤ term (j + 1) := by
    intro j hj
    have hjN : j < N := lt_trans hj hKN
    have hratio : ((j + 1 : Nat) : ℝ) * (1 - p) ≤ ((N - j : Nat) : ℝ) * p := by
      rw [h1mp]
      have hnat : (j + 1) * (N - K) ≤ (N - j) * K := by zify [le_of_lt hKN, le_of_lt hjN]; nlinarith
      have hR : ((j + 1 : Nat) : ℝ) * ((N - K : Nat) : ℝ) ≤ ((N - j : Nat) : ℝ) * (K : ℝ) := by
        exact_mod_cast hnat
      simpa [p, mul_div_assoc] using div_le_div_of_nonneg_right hR (le_of_lt hN_pos)
    obtain ⟨h1, h2⟩ := hstep_id j hjN
    exact le_of_mul_le_mul_left
      (by rw [h1, h2]; exact mul_le_mul_of_nonneg_left hratio (by positivity))
      (by exact_mod_cast (Nat.succ_pos j))
  have hstep_dec : ∀ j : Nat, K ≤ j → j < N → term (j + 1) ≤ term j := by
    intro j hjK hjN
    have hratio : ((N - j : Nat) : ℝ) * p ≤ ((j + 1 : Nat) : ℝ) * (1 - p) := by
      rw [h1mp]
      have hnat : (N - j) * K ≤ (j + 1) * (N - K) := by zify [le_of_lt hKN, le_of_lt hjN]; nlinarith
      have hR : ((N - j : Nat) : ℝ) * (K : ℝ) ≤ ((j + 1 : Nat) : ℝ) * ((N - K : Nat) : ℝ) := by
        exact_mod_cast hnat
      simpa [p, mul_div_assoc] using div_le_div_of_nonneg_right hR (le_of_lt hN_pos)
    obtain ⟨h1, h2⟩ := hstep_id j hjN
    exact le_of_mul_le_mul_left
      (by rw [h1, h2]; exact mul_le_mul_of_nonneg_left hratio (by positivity))
      (by exact_mod_cast (Nat.succ_pos j))
  have hmax : ∀ j ∈ Finset.range (N + 1), term j ≤ term K := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hle : j ≤ K
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have haux : ∀ d' : Nat, j + d' ≤ K → term j ≤ term (j + d') := by
        intro d' hd'
        induction d' with
        | zero => simp
        | succ d' ih =>
            exact (ih (by omega)).trans (hstep_inc (j + d') (by omega))
      rw [hd]; exact haux d (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show K ≤ j by omega)
      have haux : ∀ d' : Nat, K + d' ≤ N → term (K + d') ≤ term K := by
        intro d' hd'
        induction d' with
        | zero => simp
        | succ d' ih =>
            exact (hstep_dec (K + d') (by omega) (by omega)).trans (ih (by omega))
      rw [hd]; exact haux d (by omega)
  have h1_le : (1 : ℝ) ≤ ((N : ℝ) + 1) * term K := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), term j := hsum_one.symm
      _ ≤ ∑ _j ∈ Finset.range (N + 1), term K := Finset.sum_le_sum hmax
      _ = ((N : ℝ) + 1) * term K := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [two_pow_mul_binaryEntropy_eq hK hKN]
  have hden_pos : 0 < p ^ K * (1 - p) ^ (N - K) := by positivity
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  calc (1 : ℝ) ≤ ((N : ℝ) + 1) * term K := h1_le
    _ = p ^ K * (1 - p) ^ (N - K) * ((Nat.choose N K : ℝ) * ((N : ℝ) + 1)) := by
        simp only [term]; ring

/-- **Repaired Proposition 2.6 (Part 1, Exact Finite-`M` Bound Over Arbitrary `[CommRing K]`):**
If `HasCurveBorderRankKLe (T₁ ⊕ T₂) r` and `K ≤ N`, then for EVERY `M : Nat`,
`HasCurveBorderRankKLe ((T₁^{⊠ K} ⊠ T₂^{⊠ (N - K)})^{⊠ M}) (C(N, K) * ⌈r^N / C(N, K)⌉^M)`. -/
theorem cgz20_prop26_finite_M {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂)
    {r N K' : Nat} (hK' : K' ≤ N)
    (hr : HasCurveBorderRankKLe (directSum T₁ T₂) r) (M : Nat) :
    HasCurveBorderRankKLe
      (kronPow (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K'))) M)
      (Nat.choose N K' * ceilDiv (r ^ N) (Nat.choose N K') ^ M) := by
  have hbinom := binomial_summand_degeneratesTo_directSum_kronPow T₁ T₂ hK'
  have hpow : CurveDegeneratesTo (kronPow (directSum T₁ T₂) N) (unitTensor K k (r ^ N)) :=
    curveDegeneratesTo_trans
      (curveDegeneratesTo_kronPow
        ((hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor _ _).mp hr) N)
      (unitTensor_kronPow_degen_symm r N)
  have hunit := curveDegeneratesTo_trans hbinom hpow
  have hch_pos : 1 ≤ Nat.choose N K' := Nat.choose_pos hK'
  exact cgz20_lemma25_unit_borderRank _ hch_pos hunit M

/-- **Repaired Proposition 2.6 (Part 2, Exact Binomial-Quotient Asymptotic Bound Over Every
Field `K`):** If `HasCurveBorderRankKLe (T₁ ⊕ T₂) r` (`2 ≤ k`, `K' ≤ N`), then
`asympBorderRank (T₁^{⊠ K'} ⊠ T₂^{⊠ (N - K')}) ≤ r^N / C(N, K')`. -/
theorem cgz20_prop26_choose_asymp {K : Type*} [Field K] {k : Nat} [NeZero k]
    (hk : 2 ≤ k) {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂)
    {r N K' : Nat} (hK' : K' ≤ N)
    (hr : HasCurveBorderRankKLe (directSum T₁ T₂) r) :
    asympBorderRank (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K'))) ≤
      ((r ^ N : Nat) : ℝ) / (Nat.choose N K' : ℝ) := by
  have hbinom := binomial_summand_degeneratesTo_directSum_kronPow T₁ T₂ hK'
  have hpow : CurveDegeneratesTo (kronPow (directSum T₁ T₂) N) (unitTensor K k (r ^ N)) :=
    curveDegeneratesTo_trans
      (curveDegeneratesTo_kronPow
        ((hasCurveBorderRankKLe_iff_degeneratesTo_unitTensor _ _).mp hr) N)
      (unitTensor_kronPow_degen_symm r N)
  exact asympBorderRank_le_div_of_unit_kron_degen hk _ (Nat.choose_pos hK')
    (curveDegeneratesTo_trans hbinom hpow)

/-- **Repaired Proposition 2.6 (Part 3, Zero-`o(1)` Asymptotic Entropy Bound Over Every Field `K`):**
If `HasCurveBorderRankKLe (T₁ ⊕ T₂) r` (`2 ≤ k`, `0 < K' < N`), then
`asympBorderRank (T₁^{⊠ K'} ⊠ T₂^{⊠ (N - K')}) ≤ ((r : ℝ) / 2^(binaryEntropy (K' / N)))^N`. -/
theorem cgz20_prop26_exact_asymp {K : Type*} [Field K] {k : Nat} [NeZero k]
    (hk : 2 ≤ k) {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂)
    {r N K' : Nat} (hK' : 0 < K') (hK'N : K' < N)
    (hr : HasCurveBorderRankKLe (directSum T₁ T₂) r) :
    asympBorderRank (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K'))) ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N := by
  set X := kronTensor (kronPow T₁ K') (kronPow T₂ (N - K'))
  set p := (K' : ℝ) / (N : ℝ)
  set B := ((r : ℝ) / (2 : ℝ) ^ binaryEntropy p) ^ N
  have hB_nonneg : 0 ≤ B := by positivity
  have hm_bound : ∀ m : Nat, 1 ≤ m →
      asympBorderRank X ≤ ((m * N + 1 : Nat) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * B := by
    intro m hm
    have hmK_pos : 0 < m * K' := Nat.mul_pos (by omega) hK'
    have hmKN : m * K' < m * N := Nat.mul_lt_mul_of_pos_left hK'N (by omega)
    have hsub_eq : m * N - m * K' = m * (N - K') := (Nat.mul_sub_left_distrib m N K').symm
    have hratio : ((m * K' : Nat) : ℝ) / ((m * N : Nat) : ℝ) = p := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast; rw [mul_div_mul_left _ _ hm0]
    have hdegen : CurveDegeneratesTo (kronPow X m)
        (kronTensor (kronPow T₁ (m * K')) (kronPow T₂ (m * N - m * K'))) := by
      rw [hsub_eq]
      refine curveDegeneratesTo_trans (kronPow_kron_degen (kronPow T₁ K') (kronPow T₂ (N - K')) m) ?_
      refine curveDegeneratesTo_kron ?_ ?_
      · rw [mul_comm m K']; exact kronPow_mul_degen_symm T₁ K' m
      · rw [mul_comm m (N - K')]; exact kronPow_mul_degen_symm T₂ (N - K') m
    have hchoose_bound :=
      (asympBorderRank_le_of_degeneratesTo hdegen).trans
        (cgz20_prop26_choose_asymp hk T₁ T₂ (le_of_lt hmKN) hr)
    have hent := two_pow_mul_binaryEntropy_div_le_choose hmK_pos hmKN
    rw [hratio] at hent
    have hch_pos : (0 : ℝ) < (Nat.choose (m * N) (m * K') : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_of_lt hmKN)
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (((m * N : Nat) : ℝ) * binaryEntropy p) := by positivity
    have hdiv_le : ((r ^ (m * N) : Nat) : ℝ) / (Nat.choose (m * N) (m * K') : ℝ) ≤
        ((m * N + 1 : Nat) : ℝ) * B ^ m := by
      have hB_pow : B ^ m = ((r ^ (m * N) : Nat) : ℝ) /
          (2 : ℝ) ^ (((m * N : Nat) : ℝ) * binaryEntropy p) := by
        simp only [B, div_pow, ← pow_mul, mul_comm N m]
        congr 1
        · norm_cast
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; ring_nf
      rw [hB_pow, ← mul_div_assoc]
      rw [div_le_div_iff₀ hch_pos hpow2_pos]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((m * N : Nat) : ℝ) + 1)).mp hent
      have hcast : ((m * N : Nat) : ℝ) + 1 = ((m * N + 1 : Nat) : ℝ) := by push_cast; ring
      rw [hcast] at h2
      calc ((r ^ (m * N) : Nat) : ℝ) * (2 : ℝ) ^ (((m * N : Nat) : ℝ) * binaryEntropy p)
          ≤ ((r ^ (m * N) : Nat) : ℝ) *
              ((Nat.choose (m * N) (m * K') : ℝ) * ((m * N + 1 : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = ((m * N + 1 : Nat) : ℝ) * ((r ^ (m * N) : Nat) : ℝ) *
              (Nat.choose (m * N) (m * K') : ℝ) := by ring
    have hpow_le : (asympBorderRank X) ^ m ≤ ((m * N + 1 : Nat) : ℝ) * B ^ m :=
      (asympBorderRank_pow_le_kronPow X hm).trans (hchoose_bound.trans hdiv_le)
    have hroot : ((asympBorderRank X) ^ m) ^ ((1 : ℝ) / (m : ℝ)) ≤
        (((m * N + 1 : Nat) : ℝ) * B ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg (asympBorderRank_nonneg X) m) hpow_le (by positivity)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (asympBorderRank_nonneg X),
      mul_one_div_cancel hm_ne, Real.rpow_one] at hroot
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hB_nonneg,
      mul_one_div_cancel hm_ne, Real.rpow_one] at hroot
    exact hroot
  have htend : Tendsto (fun m : Nat => ((m * N + 1 : Nat) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * B)
      atTop (nhds (1 * B)) :=
    (tendsto_linear_rpow_one_div_nat N).mul_const B
  rw [one_mul] at htend
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun m hm => hm_bound m hm⟩)

/-- **Repaired Proposition 2.6 (Part 4, Exponent Form `Eq. (3)`):**
For `1 ≤ r`, `2 ≤ k`, `0 < K' < N`, if `HasCurveBorderRankKLe (T₁ ⊕ T₂) r` and
`0 < asympBorderRank (T₁^{⊠ K'} ⊠ T₂^{⊠ (N - K')})`, then
`tensorExponent (T₁^{⊠ K'} ⊠ T₂^{⊠ (N - K')}) ≤ N * (Real.logb 2 r - binaryEntropy (K' / N))`. -/
theorem cgz20_prop26_exponent {K : Type*} [Field K] {k : Nat} [NeZero k]
    (hk : 2 ≤ k) {d₁ d₂ : Fin k → Nat} (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂)
    {r N K' : Nat} (hr_pos : 1 ≤ r) (hK' : 0 < K') (hK'N : K' < N)
    (hr : HasCurveBorderRankKLe (directSum T₁ T₂) r)
    (hpos : 0 < asympBorderRank (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K')))) :
    tensorExponent (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K'))) ≤
      (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ))) := by
  have hle := cgz20_prop26_exact_asymp hk T₁ T₂ hK' hK'N hr
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ)) := by positivity
  calc tensorExponent (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K')))
      ≤ Real.logb 2 (((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = (N : ℝ) * Real.logb 2 ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) :=
        Real.logb_pow 2 _ N
    _ = (N : ℝ) * (Real.logb 2 (r : ℝ) -
          Real.logb 2 ((2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ)))) := by
        rw [Real.logb_div (ne_of_gt hrR) (ne_of_gt h2pos)]
    _ = (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ))) := by
        rw [Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Erratum Witness (`Proposition 2.6`, `M = 1` Line Refutation):**
At `T₁ = T₂ = u_k(1)`, `r = 2`, `N = 4`, `K' = 2` (`p = 1/2`), we have `C(4, 2) = 6` and
`⌈2^4 / 6⌉ = 3 < 6`, so the printed `M = 1` degeneration
`u_k(C(N, K')) ⊠ (T₁^{⊠ K'} ⊠ T₂^{⊠ (N - K')}) ⊴ u_k(⌈r^N / C(N, K')⌉)` is FALSE over every
field `K` (`2 ≤ k`). -/
theorem cgz20_e5_printed_M1_refutation (K : Type*) [Field K] {k : Nat} [NeZero k] (hk : 2 ≤ k) :
    Nat.choose 4 2 = 6 ∧
    ceilDiv (2 ^ 4) (Nat.choose 4 2) = 3 ∧
    ¬ CurveDegeneratesTo
        (kronTensor (unitTensor K k (Nat.choose 4 2))
          (kronTensor (kronPow (unitTensor K k 1) 2) (kronPow (unitTensor K k 1) 2)))
        (unitTensor K k (ceilDiv (2 ^ 4) (Nat.choose 4 2))) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hdeg
  have hch : 6 = Nat.choose 4 2 := by decide
  have h1 : CurveDegeneratesTo (unitTensor K k 6)
      (kronTensor (unitTensor K k (Nat.choose 4 2))
        (kronTensor (kronPow (unitTensor K k 1) 2) (kronPow (unitTensor K k 1) 2))) := by
    refine curveDegeneratesTo_of_coordMap
      (fun _ i => pairIdx (Fin.cast hch i) (⟨0, by simp⟩ : Fin (1 ^ 2 * 1 ^ 2)))
      fun idx => ?_
    simp only [kronTensor, fstIdx_pairIdx, sndIdx_pairIdx, kronPow_apply, unitTensor]
    have hiff : (∀ m : Fin k, idx m = idx 0) ↔
        (∀ m : Fin k, Fin.cast hch (idx m) = Fin.cast hch (idx 0)) :=
      ⟨fun h m => by rw [h m], fun h m => Fin.ext (congrArg Fin.val (h m))⟩
    simp [hiff]
  have h63 := curveBorderRankK_le_of_degeneratesTo (curveDegeneratesTo_trans h1 hdeg)
  have hc3 : ceilDiv (2 ^ 4) (Nat.choose 4 2) = 3 := by decide
  rw [hc3, unitTensor_curveBorderRankK_eq hk 6, unitTensor_curveBorderRankK_eq hk 3] at h63
  omega

end PNP.CGZ20OrderKTensorCore
