/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import PNP.HK71BilinearTensorRankCore
import PNP.LandsbergOttavianiMatMulBorderLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Alexeev–Forbes–Tsimerman (2011) Explicit `3n - Θ(lg n)` Order-3 Tensor Rank Over Every Field

This module formalizes the main tensor-rank lower bounds, group-tensor upper bounds, and
monotone-vs-unrestricted tensor-rank separations of:

- **Boris Alexeev, Michael A. Forbes, & Jacob Tsimerman**, *"Tensor Rank: Some Lower and Upper
  Bounds"*, *Proceedings of the 26th Annual IEEE Conference on Computational Complexity (CCC 2011)*,
  pp. 283–292 (2011), `doi:10.1109/ccc.2011.28`.

## Main Formalized Results

1. **Order-`d` Tensor Framework, Bilinear-Rank Equivalence, & Iterative Layer Reduction
   (`Section 1`):**
   - Defines general order-`d` tensors `TensorD F d ι`, rank-`r` decompositions `HasTensorDDecomp`,
     exact rank `orderDTensorRank`, subadditivity, mode reindexing, mode projection, and Kronecker
     submultiplicativity `orderDTensorRank_kron_le`.
   - Proves exact equivalence `orderDTensorRank_toTensorD_eq_bilinearRank` bridging `orderDTensorRank`
     at order `3` directly to `PNP.HK71BilinearTensorRankCore.bilinearRank`.
   - Formalizes the iterative substitution method (**Iterative Layer Reduction**, AFT '11
     Corollary B.2 / Section 5) directly on top of
     `PNP.HK71BilinearTensorRankCore.alder_strassen_slice_drop`, along all three tensor axes, plus
     support-cardinality upper bounds `bilinearRank_le_supportCard`.

2. **Explicit `{0, 1}` Order-3 Tensors `T_n` and `T'_n` Over Every Field `F` (`Section 2`):**
   - Formalizes the block identity-augmentation lemma (AFT '11 Lemma 5.2, both even `2n` and odd
     `2n + 1` forms) and binary Hamming weight `hammingWeight`.
   - **AFT '11 Theorem 5.6 (`aft11_theorem_5_6`):** For the explicit `{0, 1}` tensor
     `aftTensorT F n : Tensor3 F n n (Nat.log 2 n + 1)` and **every** field `F`,
     `bilinearRank (aftTensorT F n) = 2 * n - 2 * hammingWeight n + 1` for all `1 ≤ n`
     (fixing the recursive slice-boundary indexing `l < Nat.log 2 (2 * m)` in the recursive
     definition so all `Nat.log 2 n + 1` slices are well-defined).
   - **AFT '11 Corollary 5.7 (`aft11_corollary_5_7`):** For the explicit cubic `{0, 1}` tensor
     `aftTensorTPrime F n : Tensor3 F n n n` (`2 ≤ n`) and **every** field `F`,
     `bilinearRank (aftTensorTPrime F n) = 3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2`,
     sandwiched explicitly by `3 * n - 3 * Nat.log 2 (n - 1) - 4 ≤ rk ≤ 3 * n - Nat.log 2 (n - 1) - 4`
     (`3n - Θ(lg n)`).
   - **Exact `2n` Crossover (`aft11_cubic_crossover_ge_nine`, `aft11_cubic_le_two_n_for_le_eight`):**
     Over every field `F`, `bilinearRank (aftTensorTPrime F 8) = 14 ≤ 16 = 2 * 8` (and `≤ 2 * n`
     for all `2 ≤ n ≤ 8`), while `bilinearRank (aftTensorTPrime F 9) = 20 > 18 = 2 * 9` and
     `2 * n < bilinearRank (aftTensorTPrime F n)` for **every** `n ≥ 9`.

3. **Permutation Tensors, Group Tensors, Representation Theory, & Interpolation (`Section 3`):**
   - Formalizes permutation tensors `IsPermutationTensorD`, group tensors `groupTensorD F G d`
     (`T_G^d(g_1, ..., g_d) = [g_1 ⋯ g_d = 1]`), and cyclic group tensors `cyclicGroupTensorD F n d`.
   - **AFT '11 Theorem 6.5 (`aft11_theorem_6_5_rep_rank`):** For any finite group `G`, `2 ≤ d`, and
     complete matrix-representation system `sys : CompleteRepSystem F G` over `F`,
     `|G| ≤ rk_F(T_G^d) ≤ ∑ i, (dim ρ_i)^d` and `(∑ i, (dim ρ_i)^d)^2 ≤ |G|^d` (exact integer form
     of `|G|^{d/2}`), yielding exact equality `rk_F(T_G^d) = |G|` for abelian systems, instantiated
     concretely for cyclic groups `ZMod n` (with a primitive `n`-th root of unity) and for the
     non-abelian symmetric group `S_3 = Equiv.Perm (Fin 3)` over every field with `(6 : F) ≠ 0`.
   - **AFT '11 Proposition 6.7 & Corollary 6.8 (`aft11_prop_6_7_interpolation`,
     `aft11_cor_6_8_cyclic_interpolation`):** Vandermonde-based Ben-Or interpolation proving
     `rk_F(T_{Z_n}^d) ≤ d * (n - 1) + 1` whenever `F` contains `d * (n - 1) + 1` distinct elements.
   - **AFT '11 Lemma 6.10 (`aft11_lemma_6_10_field_extension`):** Finite field-extension transfer
     `rk_F(T) ≤ (Module.finrank F K)^(d - 1) * rk_K(T_K)`.
   - **AFT '11 Corollaries 6.9 & 6.11 (`aft11_cor_6_9_abelian_large_field`,
     `aft11_cor_6_11_abelian_any_field`):** Using the structure theorem for finite abelian groups
     and finite field extensions `GaloisField`, proves over **every** field `F` that
     `rk_F(T_G^d) ≤ |G| * d^(Nat.log 2 |G|) * (max 1 (Nat.clog 2 (d * (|G| - 1) + 1)))^(d - 1)`,
     recording the exact interpolation field-size requirement `d * (|G| - 1) + 1` (sharpening the
     `|F| ≥ |G|` / `⌈lg |G|⌉` statement in AFT '11 Corollary 6.9 / 6.11 where degree-`d(n_i - 1)`
     interpolation requires `d * (n_i - 1) + 1` points).

4. **Monotone vs. Unrestricted Tensor-Rank Separation (`Section 4`):**
   - **AFT '11 Theorem 7.3 (`aft11_theorem_7_3_monotone_separation`):** Over **every** ordered
     field `F` (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`) and all `1 ≤ d`, `1 ≤ n`:
     `orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * (n - 1) + 1 ≤ d * n`, while
     `monotoneTensorDRank (cyclicGroupTensorD F n d) = n ^ (d - 1)` (proved for arbitrary
     permutation tensors via single-entry coverage). Specializes at `d = 3` to `≤ 3n - 2` vs. `n²`
     and at `n = 2` to `≤ d + 1` vs. `2^(d - 1)`.

5. **Repository Bridges & Single Isolated Peano Capstone (`Section 5`):**
   - Bridges directly to `PNP.HK71BilinearTensorRankCore`, `PNP.LandsbergOttavianiMatMulBorderLB`,
     and all four Peano-free complexity-barrier modules (`PNP.AlgebrizationBarrier`,
     `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, `PNP.GrandBarrierSynthesis`),
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone `aft11_explicit_order3_tensor_rank_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.AFTExplicitOrderThreeTensorRank

open scoped BigOperators Matrix
open PNP.HK71BilinearTensorRankCore

/-! ## Section 1: Order-`d` Tensor Framework, Bilinear-Rank Bridge, & Layer Reduction -/

/-- General order-`d` tensor over `F` with mode index types `ι : Fin d → Type*`. -/
abbrev TensorD (F : Type*) (d : Nat) (ι : Fin d → Type*) : Type _ :=
  (∀ j : Fin d, ι j) → F

/-- Rank-`r` tensor decomposition of an order-`d` tensor `T : TensorD F d ι`:
`T x = ∑ t : Fin r, coeff t * ∏ j : Fin d, factors t j (x j)`. -/
structure TensorDDecomp (F : Type*) [CommSemiring F] {d : Nat} {ι : Fin d → Type*}
    (T : TensorD F d ι) (r : Nat) where
  -- Scalar weight `coeff t : F` on the `t`-th simple tensor.
  coeff : Fin r → F
  -- Mode vectors `factors t j : ι j → F` for each term `t` and axis `j`.
  factors : Fin r → ∀ j : Fin d, ι j → F
  -- Pointwise decomposition identity `T x = ∑ t, coeff t * ∏ j, factors t j (x j)`.
  decomp : ∀ x : ∀ j : Fin d, ι j,
    T x = ∑ t : Fin r, coeff t * ∏ j : Fin d, factors t j (x j)

/-- Predicate asserting that `T : TensorD F d ι` admits a rank-`r` decomposition. -/
def HasTensorDDecomp {F : Type*} [CommSemiring F] {d : Nat} {ι : Fin d → Type*}
    (T : TensorD F d ι) (r : Nat) : Prop :=
  Nonempty (TensorDDecomp F T r)

/-- Monotonicity of `HasTensorDDecomp` in the rank bound `r` by zero-padding. -/
theorem HasTensorDDecomp.mono {F : Type*} [CommSemiring F] {d r₁ r₂ : Nat}
    {ι : Fin d → Type*} {T : TensorD F d ι}
    (h : HasTensorDDecomp T r₁) (hle : r₁ ≤ r₂) :
    HasTensorDDecomp T r₂ := by
  obtain ⟨D⟩ := h
  refine ⟨⟨fun t => if ht : t.1 < r₁ then D.coeff ⟨t.1, ht⟩ else 0,
    fun t j a => if ht : t.1 < r₁ then D.factors ⟨t.1, ht⟩ j a else 0,
    fun x => ?_⟩⟩
  rw [D.decomp x]
  symm
  let f : Fin r₂ → F := fun t =>
    (if ht : t.1 < r₁ then D.coeff ⟨t.1, ht⟩ else 0) *
      ∏ j : Fin d, (if ht : t.1 < r₁ then D.factors ⟨t.1, ht⟩ j (x j) else 0)
  change ∑ t : Fin r₂, f t = _
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun t : Fin r₂ => t.1 < r₁)]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin r₂ => ¬ t.1 < r₁), f t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hnt : ¬ t.1 < r₁ := (Finset.mem_filter.mp ht).2
    simp [f, hnt]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun t : Fin r₁ => (⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩ : Fin r₂))
    ?_ ?_ ?_ ?_
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
  · intro t₁ _ t₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro t ht
    have hlt : t.1 < r₁ := (Finset.mem_filter.mp ht).2
    exact ⟨⟨t.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro t _; simp [f, t.2]

/-- Every order-`d` tensor on finite index types has a finite decomposition of rank at most
`Fintype.card (∀ j, ι j)` using indicator basis vectors. -/
theorem hasTensorDDecomp_card {F : Type*} [CommSemiring F] {d : Nat} {ι : Fin d → Type*}
    [∀ j, Fintype (ι j)] (T : TensorD F d ι) :
    HasTensorDDecomp T (Fintype.card (∀ j, ι j)) := by
  classical
  let e : (∀ j, ι j) ≃ Fin (Fintype.card (∀ j, ι j)) := Fintype.equivFin _
  refine ⟨⟨fun t => T (e.symm t),
    fun t j a => if a = e.symm t j then 1 else 0,
    fun x => ?_⟩⟩
  rw [Equiv.sum_comp e.symm (fun y : ∀ j, ι j =>
    T y * ∏ j : Fin d, if x j = y j then (1 : F) else 0)]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    have hdiff : ∃ j : Fin d, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hne (funext fun j => (hall j).symm)
    obtain ⟨j₀, hj₀⟩ := hdiff
    have hprod : (∏ j : Fin d, if x j = y j then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Every finite order-`d` tensor admits some finite decomposition. -/
theorem exists_hasTensorDDecomp {F : Type*} [CommSemiring F] {d : Nat} {ι : Fin d → Type*}
    [∀ j, Fintype (ι j)] (T : TensorD F d ι) :
    ∃ r : Nat, HasTensorDDecomp T r :=
  ⟨Fintype.card (∀ j, ι j), hasTensorDDecomp_card T⟩

/-- Exact order-`d` tensor rank `rk_F(T)`: least `r` such that `HasTensorDDecomp T r`. -/
noncomputable def orderDTensorRank {F : Type*} [CommSemiring F] {d : Nat} {ι : Fin d → Type*}
    [∀ j, Fintype (ι j)] (T : TensorD F d ι) : Nat := by
  classical
  exact Nat.find (exists_hasTensorDDecomp T)

/-- `T` admits a decomposition of rank `orderDTensorRank T`. -/
theorem hasTensorDDecomp_orderDTensorRank {F : Type*} [CommSemiring F] {d : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] (T : TensorD F d ι) :
    HasTensorDDecomp T (orderDTensorRank T) := by
  classical
  exact Nat.find_spec (exists_hasTensorDDecomp T)

/-- Exact characterization `orderDTensorRank T ≤ r ↔ HasTensorDDecomp T r`. -/
theorem orderDTensorRank_le_iff {F : Type*} [CommSemiring F] {d r : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] (T : TensorD F d ι) :
    orderDTensorRank T ≤ r ↔ HasTensorDDecomp T r := by
  classical
  constructor
  · intro hle; exact (hasTensorDDecomp_orderDTensorRank T).mono hle
  · intro h; exact Nat.find_min' (exists_hasTensorDDecomp T) h

/-- Exact characterization `r ≤ orderDTensorRank T ↔ ∀ r', HasTensorDDecomp T r' → r ≤ r'`. -/
theorem le_orderDTensorRank_iff {F : Type*} [CommSemiring F] {d r : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] (T : TensorD F d ι) :
    r ≤ orderDTensorRank T ↔ ∀ r', HasTensorDDecomp T r' → r ≤ r' := by
  constructor
  · intro h r' hr'; exact le_trans h ((orderDTensorRank_le_iff T).mpr hr')
  · intro h; exact h (orderDTensorRank T) (hasTensorDDecomp_orderDTensorRank T)

/-- Subadditivity of `HasTensorDDecomp`. -/
theorem HasTensorDDecomp.add {F : Type*} [CommSemiring F] {d r₁ r₂ : Nat}
    {ι : Fin d → Type*} {T₁ T₂ : TensorD F d ι}
    (h₁ : HasTensorDDecomp T₁ r₁) (h₂ : HasTensorDDecomp T₂ r₂) :
    HasTensorDDecomp (fun x => T₁ x + T₂ x) (r₁ + r₂) := by
  obtain ⟨D₁⟩ := h₁
  obtain ⟨D₂⟩ := h₂
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  refine ⟨⟨fun t => Sum.elim D₁.coeff D₂.coeff (e.symm t),
    fun t => Sum.elim D₁.factors D₂.factors (e.symm t),
    fun x => ?_⟩⟩
  rw [Equiv.sum_comp e.symm (fun s : Fin r₁ ⊕ Fin r₂ =>
    Sum.elim D₁.coeff D₂.coeff s * ∏ j : Fin d, Sum.elim D₁.factors D₂.factors s j (x j))]
  rw [Fintype.sum_sum_type]
  simp [D₁.decomp, D₂.decomp]

/-- Subadditivity of `orderDTensorRank`: `rk(T₁ + T₂) ≤ rk(T₁) + rk(T₂)`. -/
theorem orderDTensorRank_add_le {F : Type*} [CommSemiring F] {d : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] (T₁ T₂ : TensorD F d ι) :
    orderDTensorRank (fun x => T₁ x + T₂ x) ≤ orderDTensorRank T₁ + orderDTensorRank T₂ := by
  rw [orderDTensorRank_le_iff]
  exact (hasTensorDDecomp_orderDTensorRank T₁).add (hasTensorDDecomp_orderDTensorRank T₂)

/-- Scalar multiplication never increases `HasTensorDDecomp`. -/
theorem HasTensorDDecomp.smul {F : Type*} [CommSemiring F] {d r : Nat}
    {ι : Fin d → Type*} {T : TensorD F d ι} (c : F) (h : HasTensorDDecomp T r) :
    HasTensorDDecomp (fun x => c * T x) r := by
  obtain ⟨D⟩ := h
  refine ⟨⟨fun t => c * D.coeff t, D.factors, fun x => ?_⟩⟩
  rw [D.decomp x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Scalar multiplication never increases `orderDTensorRank`. -/
theorem orderDTensorRank_smul_le {F : Type*} [CommSemiring F] {d : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] (c : F) (T : TensorD F d ι) :
    orderDTensorRank (fun x => c * T x) ≤ orderDTensorRank T := by
  rw [orderDTensorRank_le_iff]
  exact (hasTensorDDecomp_orderDTensorRank T).smul c

/-- Zero order-`d` tensor has rank `0`. -/
theorem orderDTensorRank_zero {F : Type*} [CommSemiring F] {d : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] :
    orderDTensorRank (fun (_ : ∀ j : Fin d, ι j) => (0 : F)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [orderDTensorRank_le_iff]
  exact ⟨⟨fun t => t.elim0, fun t => t.elim0, fun _ => by simp⟩⟩

/-- Finite-sum subadditivity of `orderDTensorRank`:
`rk(∑ k ∈ s, T k) ≤ ∑ k ∈ s, rk(T k)`. -/
theorem orderDTensorRank_sum_le {F α : Type*} [CommSemiring F] {d : Nat}
    {ι : Fin d → Type*} [∀ j, Fintype (ι j)] (s : Finset α) (T : α → TensorD F d ι) :
    orderDTensorRank (fun x => ∑ k ∈ s, T k x) ≤ ∑ k ∈ s, orderDTensorRank (T k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Nat.le_of_eq orderDTensorRank_zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := orderDTensorRank_add_le (T a) (fun x => ∑ k ∈ s, T k x)
      exact h1.trans (Nat.add_le_add_left ih _)

/-- Mode reindexing of an order-`d` tensor along bijections `e : ∀ j, ι' j ≃ ι j`. -/
def reindexTensorD {F : Type*} {d : Nat} {ι ι' : Fin d → Type*}
    (e : ∀ j : Fin d, ι' j ≃ ι j) (T : TensorD F d ι) : TensorD F d ι' :=
  fun x => T (fun j => e j (x j))

/-- Mode reindexing preserves `HasTensorDDecomp`. -/
theorem hasTensorDDecomp_reindexTensorD {F : Type*} [CommSemiring F] {d r : Nat}
    {ι ι' : Fin d → Type*} (e : ∀ j : Fin d, ι' j ≃ ι j) (T : TensorD F d ι) :
    HasTensorDDecomp (reindexTensorD e T) r ↔ HasTensorDDecomp T r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨D.coeff, fun t j a => D.factors t j ((e j).symm a), fun x => ?_⟩⟩
    have h := D.decomp (fun j => (e j).symm (x j))
    simpa [reindexTensorD] using h
  · rintro ⟨D⟩
    refine ⟨⟨D.coeff, fun t j a => D.factors t j (e j a), fun x => D.decomp (fun j => e j (x j))⟩⟩

/-- Mode reindexing preserves exact `orderDTensorRank`. -/
theorem orderDTensorRank_reindexTensorD {F : Type*} [CommSemiring F] {d : Nat}
    {ι ι' : Fin d → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (ι' j)]
    (e : ∀ j : Fin d, ι' j ≃ ι j) (T : TensorD F d ι) :
    orderDTensorRank (reindexTensorD e T) = orderDTensorRank T := by
  apply le_antisymm
  · rw [orderDTensorRank_le_iff, hasTensorDDecomp_reindexTensorD]
    exact hasTensorDDecomp_orderDTensorRank T
  · rw [orderDTensorRank_le_iff, ← hasTensorDDecomp_reindexTensorD e]
    exact hasTensorDDecomp_orderDTensorRank (reindexTensorD e T)

/-- Kronecker product `T₁ ⊗ T₂` of two order-`d` tensors (`TensorD F d (fun j => ι j × κ j)`). -/
def kronTensorD {F : Type*} [Mul F] {d : Nat} {ι κ : Fin d → Type*}
    (T₁ : TensorD F d ι) (T₂ : TensorD F d κ) :
    TensorD F d (fun j => ι j × κ j) :=
  fun x => T₁ (fun j => (x j).1) * T₂ (fun j => (x j).2)

/-- Kronecker product multiplies rank bounds (`AFT '11 Lemma F.2`). -/
theorem HasTensorDDecomp.kron {F : Type*} [CommSemiring F] {d r₁ r₂ : Nat}
    {ι κ : Fin d → Type*} {T₁ : TensorD F d ι} {T₂ : TensorD F d κ}
    (h₁ : HasTensorDDecomp T₁ r₁) (h₂ : HasTensorDDecomp T₂ r₂) :
    HasTensorDDecomp (kronTensorD T₁ T₂) (r₁ * r₂) := by
  obtain ⟨D₁⟩ := h₁
  obtain ⟨D₂⟩ := h₂
  refine ⟨⟨fun t => D₁.coeff (finProdFinEquiv.symm t).1 * D₂.coeff (finProdFinEquiv.symm t).2,
    fun t j p =>
      D₁.factors (finProdFinEquiv.symm t).1 j p.1 * D₂.factors (finProdFinEquiv.symm t).2 j p.2,
    fun x => ?_⟩⟩
  simp only [kronTensorD]
  rw [D₁.decomp, D₂.decomp, sum_fin_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
  ring

/-- **Kronecker Submultiplicativity (`orderDTensorRank_kron_le`, AFT '11 Lemma F.2):**
`rk_F(T₁ ⊗ T₂) ≤ rk_F(T₁) * rk_F(T₂)` over any commutative semiring `F`. -/
theorem orderDTensorRank_kron_le {F : Type*} [CommSemiring F] {d : Nat}
    {ι κ : Fin d → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    (T₁ : TensorD F d ι) (T₂ : TensorD F d κ) :
    orderDTensorRank (kronTensorD T₁ T₂) ≤ orderDTensorRank T₁ * orderDTensorRank T₂ := by
  rw [orderDTensorRank_le_iff]
  exact (hasTensorDDecomp_orderDTensorRank T₁).kron (hasTensorDDecomp_orderDTensorRank T₂)

/-- Embed a `Tensor3 F a b c` from `PNP.HK71BilinearTensorRankCore` into `TensorD F 3`
with shape `![a, b, c]`. -/
def toTensorD {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) :
    TensorD F 3 (fun j : Fin 3 => Fin (![a, b, c] j)) :=
  fun x => T (x 0) (x 1) (x 2)

/-- Exact equivalence between `HasTensorDDecomp (toTensorD T) r` and
`HK71BilinearTensorRankCore.HasBilinearDecomp T r`. -/
theorem hasTensorDDecomp_toTensorD_iff {F : Type*} [CommSemiring F] {a b c r : Nat}
    (T : Tensor3 F a b c) :
    HasTensorDDecomp (toTensorD T) r ↔ HasBilinearDecomp T r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨fun t i => D.coeff t * D.factors t 0 i,
      fun t j => D.factors t 1 j,
      fun t k => D.factors t 2 k,
      fun i j k => ?_⟩⟩
    let x : ∀ m : Fin 3, Fin (![a, b, c] m)
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => j
      | ⟨2, _⟩ => k
    have hx := D.decomp x
    simp only [toTensorD, Fin.prod_univ_three] at hx
    change T (x 0) (x 1) (x 2) = _
    rw [hx]
    refine Finset.sum_congr rfl fun t _ => by ring
  · rintro ⟨D⟩
    refine ⟨⟨fun _ => 1,
      fun t m => match m with
        | ⟨0, _⟩ => D.left t
        | ⟨1, _⟩ => D.mid t
        | ⟨2, _⟩ => D.right t,
      fun x => ?_⟩⟩
    simp only [toTensorD, Fin.prod_univ_three, one_mul]
    exact D.decomp (x 0) (x 1) (x 2)

/-- **Exact Order-3 Rank Bridge (`orderDTensorRank_toTensorD_eq_bilinearRank`):**
`orderDTensorRank (toTensorD T) = bilinearRank T` over every commutative semiring `F`. -/
theorem orderDTensorRank_toTensorD_eq_bilinearRank {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) :
    orderDTensorRank (toTensorD T) = bilinearRank T := by
  apply le_antisymm
  · rw [orderDTensorRank_le_iff, hasTensorDDecomp_toTensorD_iff]
    exact hasBilinearDecomp_bilinearRank T
  · rw [bilinearRank_le_iff, ← hasTensorDDecomp_toTensorD_iff]
    exact hasTensorDDecomp_orderDTensorRank (toTensorD T)

/-- Support-cardinality upper bound for `Tensor3`: the bilinear rank of `T` is at most the number
of nonzero entries of `T`. -/
theorem bilinearRank_le_supportCard {F : Type*} [CommSemiring F] [DecidableEq F] {a b c : Nat}
    (T : Tensor3 F a b c) :
    bilinearRank T ≤
      (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => T p.1 p.2.1 p.2.2 ≠ 0)).card := by
  let S := Finset.univ.filter (fun p : Fin a × Fin b × Fin c => T p.1 p.2.1 p.2.2 ≠ 0)
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  rw [bilinearRank_le_iff]
  refine ⟨⟨fun t => stdBasisVec (e.symm t).1.1,
    fun t => stdBasisVec (e.symm t).1.2.1,
    fun t k => T (e.symm t).1.1 (e.symm t).1.2.1 (e.symm t).1.2.2 *
      stdBasisVec (e.symm t).1.2.2 k,
    fun i j k => ?_⟩⟩
  rw [Equiv.sum_comp e.symm (fun p : S =>
    stdBasisVec p.1.1 i * stdBasisVec p.1.2.1 j *
      (T p.1.1 p.1.2.1 p.1.2.2 * stdBasisVec p.1.2.2 k))]
  rw [Finset.sum_coe_sort S (fun p : Fin a × Fin b × Fin c =>
    stdBasisVec p.1 i * stdBasisVec p.2.1 j * (T p.1 p.2.1 p.2.2 * stdBasisVec p.2.2 k))]
  by_cases hnz : T i j k = 0
  · rw [hnz]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_nz : T p.1 p.2.1 p.2.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    by_cases h1 : i = p.1
    · by_cases h2 : j = p.2.1
      · by_cases h3 : k = p.2.2
        · exfalso; exact hp_nz (by rw [← h1, ← h2, ← h3]; exact hnz)
        · simp [stdBasisVec, h3]
      · simp [stdBasisVec, h2]
    · simp [stdBasisVec, h1]
  · have hmem : (i, j, k) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    rw [Finset.sum_eq_single (i, j, k)]
    · simp [stdBasisVec]
    · intro p _ hne
      rcases p with ⟨i', j', k'⟩
      by_cases h1 : i = i'
      · by_cases h2 : j = j'
        · have h3 : k ≠ k' := fun h3 => hne (by subst h1; subst h2; subst h3; rfl)
          simp [stdBasisVec, h3]
        · simp [stdBasisVec, h2]
      · simp [stdBasisVec, h1]
    · intro h; exact absurd hmem h

/-- **Iterative Layer Reduction (`iterative_leftSlice_reduction`, AFT '11 Corollary B.2):**
Given `m + k` matrix slices `S : Fin (m + k) → Matrix (Fin b) (Fin c) F` over any field `F`
whose first `m` slices are linearly independent, if `HasMatrixFamilyRank S r` then `m ≤ r` and
there exist scalars `C : Fin m → Fin k → F` such that the residual `k` slices
`j ↦ S (m + j) + ∑ i, C i j • S i` have `HasMatrixFamilyRank · (r - m)`. Built directly on
`PNP.HK71BilinearTensorRankCore.alder_strassen_slice_drop`. -/
theorem iterative_leftSlice_reduction {F : Type*} [Field F] {b c : Nat} :
    ∀ (m k r : Nat) (S : Fin (m + k) → Matrix (Fin b) (Fin c) F),
      LinearIndependent F (fun i : Fin m => S (Fin.castAdd k i)) →
      HasMatrixFamilyRank S r →
      m ≤ r ∧ ∃ C : Fin m → Fin k → F,
        HasMatrixFamilyRank
          (fun j : Fin k => S (Fin.natAdd m j) + ∑ i : Fin m, C i j • S (Fin.castAdd k i))
          (r - m) := by
  intro m
  induction m with
  | zero =>
      intro k r S _ hrank
      refine ⟨Nat.zero_le r, fun i => i.elim0, ?_⟩
      simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hEq : (fun j : Fin k => S (Fin.natAdd 0 j)) =
          fun j : Fin k => S (finCongr (Nat.zero_add k).symm j) := by
        funext j; congr 1; apply Fin.ext; simp
      rw [hEq]
      exact (hasBilinearDecomp_reindexTensor3
        (finCongr (Nat.zero_add k).symm) (Equiv.refl _) (Equiv.refl _)
        (fun l i j => S l i j)).mpr hrank
  | succ m ih =>
      intro k r S hli hrank
      let eStep : Fin ((m + k) + 1) ≃ Fin ((m + 1) + k) :=
        finCongr (by omega)
      let e0 : Fin ((m + 1) + k) := ⟨0, by omega⟩
      let Sstep : Fin ((m + k) + 1) → Matrix (Fin b) (Fin c) F :=
        fun idx => S ⟨idx.1, by have := idx.2; omega⟩
      have hrank_step : HasMatrixFamilyRank Sstep r := by
        exact (hasBilinearDecomp_reindexTensor3 eStep (Equiv.refl _) (Equiv.refl _)
          (fun l i j => S l i j)).mpr hrank
      have hS0 : Sstep 0 ≠ 0 := by
        have hne := hli.ne_zero (0 : Fin (m + 1))
        have h0 : Fin.castAdd k (0 : Fin (m + 1)) = (0 : Fin ((m + 1) + k)) := Fin.ext rfl
        have hstep0 : Sstep 0 = S 0 := rfl
        rw [hstep0, ← h0]
        exact hne
      obtain ⟨hr1, d, hd⟩ := alder_strassen_slice_drop Sstep hS0 hrank_step
      let S₁ : Fin (m + k) → Matrix (Fin b) (Fin c) F :=
        fun idx => Sstep idx.succ - d idx • Sstep 0
      have hli₁ : LinearIndependent F (fun i : Fin m => S₁ (Fin.castAdd k i)) := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro g hg
        let g' : Fin (m + 1) → F :=
          Fin.cases (- ∑ i : Fin m, g i * d (Fin.castAdd k i)) g
        have hg' : ∑ i : Fin (m + 1), g' i • S (Fin.castAdd k i) = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [g', Fin.cases_zero, Fin.cases_succ]
          have h0eq : S (Fin.castAdd k (0 : Fin (m + 1))) = Sstep 0 := rfl
          have hseq : ∀ i : Fin m,
              S (Fin.castAdd k i.succ) = Sstep (Fin.castAdd k i).succ := fun _ => rfl
          rw [h0eq]
          simp_rw [hseq]
          have hexp :
              (∑ i : Fin m, g i • S₁ (Fin.castAdd k i)) =
              (∑ i : Fin m, g i • Sstep (Fin.castAdd k i).succ) -
                (∑ i : Fin m, g i * d (Fin.castAdd k i)) • Sstep 0 := by
            simp only [S₁, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
          rw [hexp] at hg
          rw [neg_smul, ← sub_eq_neg_add]
          exact hg
        intro i
        have hgi := hli g' hg' i.succ
        simpa [g'] using hgi
      obtain ⟨hm_le, C₁, hC₁⟩ := ih k (r - 1) S₁ hli₁ hd
      let Cnew : Fin (m + 1) → Fin k → F := fun i j =>
        Fin.cases (motive := fun _ => F)
          (- d (Fin.natAdd m j) - ∑ s : Fin m, C₁ s j * d (Fin.castAdd k s))
          (fun s => C₁ s j) i
      refine ⟨by omega, Cnew, ?_⟩
      have hsub_eq : r - 1 - m = r - (m + 1) := by omega
      rw [← hsub_eq]
      have hfam_eq :
          (fun j : Fin k => S (Fin.natAdd (m + 1) j) +
            ∑ i : Fin (m + 1), Cnew i j • S (Fin.castAdd k i)) =
          (fun j : Fin k => S₁ (Fin.natAdd m j) + ∑ s : Fin m, C₁ s j • S₁ (Fin.castAdd k s)) := by
        funext j
        rw [Fin.sum_univ_succ]
        simp only [Cnew, Fin.cases_zero, Fin.cases_succ, S₁]
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul]
        have hnat : S (Fin.natAdd (m + 1) j) p q = Sstep (Fin.natAdd m j).succ p q := by
          dsimp only [Sstep, Fin.natAdd, Fin.succ]
          congr 1; apply Fin.ext; dsimp only; omega
        have h0 : S (Fin.castAdd k (0 : Fin (m + 1))) p q = Sstep 0 p q := rfl
        have hsucc : ∀ s : Fin m,
            S (Fin.castAdd k s.succ) p q = Sstep (Fin.castAdd k s).succ p q := fun _ => rfl
        rw [hnat, h0]
        simp_rw [hsucc]
        have hsum1 :
            (∑ s : Fin m, C₁ s j * (Sstep (Fin.castAdd k s).succ p q -
              d (Fin.castAdd k s) * Sstep 0 p q)) =
            (∑ s : Fin m, C₁ s j * Sstep (Fin.castAdd k s).succ p q) -
              (∑ s : Fin m, C₁ s j * d (Fin.castAdd k s)) * Sstep 0 p q := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hsum1]
        ring
      rw [hfam_eq]
      exact hC₁

/-- Corollary of `iterative_leftSlice_reduction` phrased directly in terms of `bilinearRank`:
eliminating `m` linearly independent left slices drops `bilinearRank` by at least `m`. -/
theorem bilinearRank_iterative_leftSlice_reduction {F : Type*} [Field F] {m k b c : Nat}
    (T : Tensor3 F (m + k) b c)
    (hli : LinearIndependent F (fun i : Fin m => leftSlice T (Fin.castAdd k i))) :
    ∃ C : Fin m → Fin k → F,
      bilinearRank
        (fun (j : Fin k) (p : Fin b) (q : Fin c) =>
          T (Fin.natAdd m j) p q + ∑ i : Fin m, C i j * T (Fin.castAdd k i) p q) + m ≤
        bilinearRank T := by
  obtain ⟨hm_le, C, hC⟩ :=
    iterative_leftSlice_reduction m k (bilinearRank T) (leftSlice T) hli
      (hasBilinearDecomp_bilinearRank T)
  refine ⟨C, ?_⟩
  have hle : bilinearRank
      (fun (j : Fin k) (p : Fin b) (q : Fin c) =>
        T (Fin.natAdd m j) p q + ∑ i : Fin m, C i j * T (Fin.castAdd k i) p q) ≤
      bilinearRank T - m := by
    rw [bilinearRank_le_iff]
    have hEq :
        (fun (j : Fin k) (p : Fin b) (q : Fin c) =>
          T (Fin.natAdd m j) p q + ∑ i : Fin m, C i j * T (Fin.castAdd k i) p q) =
        (fun l p q =>
          (leftSlice T (Fin.natAdd m l) +
            ∑ i : Fin m, C i l • leftSlice T (Fin.castAdd k i)) p q) := by
      funext l p q
      simp [leftSlice, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hEq]
    exact hC
  omega

/-! ## Section 2: Explicit `{0, 1}` Order-3 Tensors `T_n` and `T'_n` (AFT '11 §5) -/

/-- Structural-recursion auxiliary computing the binary Hamming weight of `n` with fuel `fuel`. -/
def hammingWeightAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + hammingWeightAux fuel (n / 2)

/-- Binary Hamming weight `H(n)`: the number of `1` bits in the binary expansion of `n`
(`AFT '11 Definition 5.5`). -/
def hammingWeight (n : Nat) : Nat := hammingWeightAux n n

/-- Fuel independence of `hammingWeightAux` whenever `n ≤ fuel₁` and `n ≤ fuel₂`. -/
private theorem hammingWeightAux_eq_of_le :
    ∀ (fuel₁ fuel₂ n : Nat), n ≤ fuel₁ → n ≤ fuel₂ →
      hammingWeightAux fuel₁ n = hammingWeightAux fuel₂ n
  | 0, fuel₂, n, h1, _ => by
      have hn0 : n = 0 := by omega
      subst hn0
      cases fuel₂ <;> rfl
  | fuel₁ + 1, 0, n, _, h2 => by
      have hn0 : n = 0 := by omega
      subst hn0; rfl
  | fuel₁ + 1, fuel₂ + 1, n, h1, h2 => by
      unfold hammingWeightAux
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        congr 1
        exact hammingWeightAux_eq_of_le fuel₁ fuel₂ (n / 2) (by omega) (by omega)

/-- `hammingWeight 0 = 0`. -/
@[simp] theorem hammingWeight_zero : hammingWeight 0 = 0 := rfl

/-- `hammingWeight 1 = 1`. -/
@[simp] theorem hammingWeight_one : hammingWeight 1 = 1 := rfl

/-- Doubling preserves Hamming weight: `H(2n) = H(n)`. -/
theorem hammingWeight_two_mul (n : Nat) : hammingWeight (2 * n) = hammingWeight n := by
  cases n with
  | zero => rfl
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      unfold hammingWeight
      rw [h, hammingWeightAux]
      have hne : (2 * k + 1) + 1 ≠ 0 := by omega
      have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
      have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
      simp only [hne, ↓reduceIte, hmod, hdiv, Nat.zero_add]
      exact hammingWeightAux_eq_of_le (2 * k + 1) (k + 1) (k + 1) (by omega) (le_refl _)

/-- Odd successor increments Hamming weight: `H(2n + 1) = H(n) + 1`. -/
theorem hammingWeight_two_mul_add_one (n : Nat) :
    hammingWeight (2 * n + 1) = hammingWeight n + 1 := by
  unfold hammingWeight
  rw [hammingWeightAux]
  have hne : 2 * n + 1 ≠ 0 := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [hne, ↓reduceIte, hmod, hdiv]
  rw [hammingWeightAux_eq_of_le (2 * n) n n (by omega) (le_refl _), Nat.add_comm]

/-- Every positive integer has `1 ≤ hammingWeight n`. -/
theorem one_le_hammingWeight {n : Nat} (hn : 1 ≤ n) : 1 ≤ hammingWeight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases eq_or_lt_of_le hn with rfl | hgt
      · simp
      · have hdiv_pos : 1 ≤ n / 2 := by omega
        have hlt : n / 2 < n := by omega
        have hrec := ih (n / 2) hlt hdiv_pos
        by_cases heven : n % 2 = 0
        · have heq : n = 2 * (n / 2) := by omega
          rw [heq, hammingWeight_two_mul]; exact hrec
        · have heq : n = 2 * (n / 2) + 1 := by omega
          rw [heq, hammingWeight_two_mul_add_one]; omega

/-- Upper bound `hammingWeight n ≤ Nat.log 2 n + 1` for all `1 ≤ n`. -/
theorem hammingWeight_le_log_add_one {n : Nat} (hn : 1 ≤ n) :
    hammingWeight n ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases eq_or_lt_of_le hn with rfl | hgt
      · simp
      · have hdiv_pos : 1 ≤ n / 2 := by omega
        have hlt : n / 2 < n := by omega
        have hrec := ih (n / 2) hlt hdiv_pos
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega)
        rw [hlog]
        by_cases heven : n % 2 = 0
        · have heq : n = 2 * (n / 2) := by omega
          have hH : hammingWeight n = hammingWeight (n / 2) := by
            conv_lhs => rw [heq]
            exact hammingWeight_two_mul (n / 2)
          omega
        · have heq : n = 2 * (n / 2) + 1 := by omega
          have hH : hammingWeight n = hammingWeight (n / 2) + 1 := by
            conv_lhs => rw [heq]
            exact hammingWeight_two_mul_add_one (n / 2)
          omega

/-- Upper bound `hammingWeight n ≤ n` for all `n : Nat`. -/
theorem hammingWeight_le_self (n : Nat) : hammingWeight n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp
      | succ k =>
          have hlt : (k + 1) / 2 < k + 1 := by omega
          have hrec := ih ((k + 1) / 2) hlt
          by_cases heven : (k + 1) % 2 = 0
          · have heq : k + 1 = 2 * ((k + 1) / 2) := by omega
            have hH : hammingWeight (k + 1) = hammingWeight ((k + 1) / 2) := by
              conv_lhs => rw [heq]
              exact hammingWeight_two_mul ((k + 1) / 2)
            omega
          · have heq : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
            have hH : hammingWeight (k + 1) = hammingWeight ((k + 1) / 2) + 1 := by
              conv_lhs => rw [heq]
              exact hammingWeight_two_mul_add_one ((k + 1) / 2)
            omega

/-- Even block identity-augmentation of a `n × n × k` tensor (`AFT '11 Lemma 5.2`, Eq. 5.3):
slices `0..k-1` place `A` in the bottom-left `n × n` block of a `2n × 2n` matrix, and slice `k`
is the `2n × 2n` identity matrix `I_{2n}`. -/
def blockAugmentEven {F : Type*} [Zero F] [One F] {n k : Nat}
    (A : Tensor3 F n n k) : Tensor3 F (2 * n) (2 * n) (k + 1) :=
  fun i j l =>
    if hl : l.1 < k then
      if hi : n ≤ i.1 then
        if hj : j.1 < n then
          A ⟨i.1 - n, by omega⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩
        else 0
      else 0
    else
      if i.1 = j.1 then 1 else 0

/-- Odd block identity-augmentation of a `n × n × k` tensor (`AFT '11 Lemma 5.2`, Eq. 5.4):
pads `blockAugmentEven A` with a zero top row and a zero rightmost column to size
`(2n + 1) × (2n + 1) × (k + 1)`. -/
def blockAugmentOdd {F : Type*} [Zero F] [One F] {n k : Nat}
    (A : Tensor3 F n n k) : Tensor3 F (2 * n + 1) (2 * n + 1) (k + 1) :=
  fun i j l =>
    if hl : l.1 < k then
      if hi : n + 1 ≤ i.1 then
        if hj : j.1 < n then
          A ⟨i.1 - (n + 1), by omega⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩
        else 0
      else 0
    else
      if i.1 = j.1 + 1 then 1 else 0

/-- **AFT '11 Lemma 5.2 (Even Case, `aft_block_add_ident_even`):**
Over every field `F`, `bilinearRank A + 2 * n ≤ bilinearRank (blockAugmentEven A)`. -/
theorem aft_block_add_ident_even {F : Type*} [Field F] {n k : Nat}
    (A : Tensor3 F n n k) :
    bilinearRank A + 2 * n ≤ bilinearRank (blockAugmentEven A) := by
  let T := blockAugmentEven A
  -- Reorder columns so columns `n..2n-1` come first, then swap mode 1 and mode 2.
  let eColSwap : Fin (n + n) ≃ Fin (2 * n) :=
    { toFun := fun j =>
        if hj : j.1 < n then ⟨j.1 + n, by omega⟩ else ⟨j.1 - n, by have := j.2; omega⟩
      invFun := fun j =>
        if hj : j.1 < n then ⟨j.1 + n, by omega⟩ else ⟨j.1 - n, by have := j.2; omega⟩
      left_inv := fun j => by
        apply Fin.ext
        by_cases hj : j.1 < n
        · have hnot : ¬ (j.1 + n < n) := by omega
          simp [hj, hnot]
        · have hlt : j.1 - n < n := by have := j.2; omega
          simp only [hj, ↓reduceDIte, hlt]
          omega
      right_inv := fun j => by
        apply Fin.ext
        by_cases hj : j.1 < n
        · have hnot : ¬ (j.1 + n < n) := by omega
          simp [hj, hnot]
        · have hlt : j.1 - n < n := by have := j.2; omega
          simp only [hj, ↓reduceDIte, hlt]
          omega }
  let Tcol : Tensor3 F (n + n) (2 * n) (k + 1) :=
    reindexTensor3 eColSwap (Equiv.refl _) (Equiv.refl _) (swapLeftMid T)
  have hrank_Tcol : bilinearRank Tcol = bilinearRank T := by
    rw [bilinearRank_reindexTensor3, bilinearRank_swapLeftMid]
  -- The first `n` left slices of `Tcol` (original columns `n..2n-1`) have disjoint singleton `1`s.
  have hli_col : LinearIndependent F (fun t : Fin n => leftSlice Tcol (Fin.castAdd n t)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t₀
    have hval := congrFun (congrFun hg ⟨t₀.1 + n, by omega⟩) (Fin.last k)
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, leftSlice,
      Tcol, reindexTensor3, swapLeftMid, T, blockAugmentEven, eColSwap, Equiv.coe_fn_mk,
      Equiv.refl_apply, Fin.castAdd, Fin.last, lt_irrefl, ↓reduceDIte] at hval
    rw [Finset.sum_eq_single t₀] at hval
    · simpa [t₀.2] using hval
    · intro t _ hne
      have hne' : t₀.1 ≠ t.1 := fun h => hne (Fin.ext h.symm)
      simp [t.2, hne']
    · intro h; exact absurd (Finset.mem_univ t₀) h
  obtain ⟨Ccol, hstep1⟩ := bilinearRank_iterative_leftSlice_reduction Tcol hli_col
  rw [hrank_Tcol] at hstep1
  -- Swap back so rows (`Fin (2*n)`) are mode 1, surviving columns (`Fin n`) are mode 2.
  let eRow : Fin (n + n) ≃ Fin (2 * n) := finCongr (by omega)
  let T₁ : Tensor3 F (n + n) n (k + 1) :=
    reindexTensor3 eRow (Equiv.refl _) (Equiv.refl _)
      (swapLeftMid (fun (j : Fin n) (i : Fin (2 * n)) (l : Fin (k + 1)) =>
        Tcol (Fin.natAdd n j) i l + ∑ t : Fin n, Ccol t j * Tcol (Fin.castAdd n t) i l))
  have hrank_T₁ : bilinearRank T₁ + n ≤ bilinearRank T := by
    rw [bilinearRank_reindexTensor3, bilinearRank_swapLeftMid]
    exact hstep1
  -- The first `n` left slices of `T₁` (rows `0..n-1`) are `0` for `l < k` and `I_n` for `l = k`.
  have hT₁_top : ∀ (i : Fin n) (j : Fin n) (l : Fin (k + 1)),
      T₁ (Fin.castAdd n i) j l = if l.1 < k then 0 else if i.1 = j.1 then 1 else 0 := by
    intro i j l
    have hj_notlt : ¬ (n + j.1 < n) := by omega
    have hj_sub : n + j.1 - n = j.1 := by omega
    simp only [T₁, reindexTensor3, swapLeftMid, Tcol, T, blockAugmentEven, eRow, eColSwap,
      Equiv.coe_fn_mk, Equiv.refl_apply, finCongr_apply, Fin.castAdd, Fin.natAdd,
      Fin.val_cast, Fin.val_castLE]
    by_cases hl : l.1 < k
    · simp only [hl, ↓reduceDIte]
      have hi_notge : ¬ (n ≤ i.1) := by omega
      simp [hi_notge]
    · simp only [hl, ↓reduceDIte, hj_notlt, hj_sub]
      have hterm0 : ∑ t : Fin n, Ccol t j *
          (if i.1 = (if hj : t.1 < n then (⟨t.1 + n, by omega⟩ : Fin (2 * n))
            else ⟨t.1 - n, by omega⟩).1 then (1 : F) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : i.1 ≠ t.1 + n := by omega
        simp [t.2, hne]
      rw [hterm0, add_zero]
      simp
  have hli_row : LinearIndependent F (fun i : Fin n => leftSlice T₁ (Fin.castAdd n i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i₀
    have hval := congrFun (congrFun hg i₀) (Fin.last k)
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, leftSlice]
      at hval
    simp_rw [hT₁_top] at hval
    rw [Finset.sum_eq_single i₀] at hval
    · simpa [Fin.last] using hval
    · intro i _ hne
      have hne' : i.1 ≠ i₀.1 := fun h => hne (Fin.ext h)
      simp [Fin.last, hne']
    · intro h; exact absurd (Finset.mem_univ i₀) h
  obtain ⟨Crow, hstep2⟩ := bilinearRank_iterative_leftSlice_reduction T₁ hli_row
  let T₂ : Tensor3 F n n (k + 1) :=
    fun (i : Fin n) (j : Fin n) (l : Fin (k + 1)) =>
      T₁ (Fin.natAdd n i) j l + ∑ s : Fin n, Crow s i * T₁ (Fin.castAdd n s) j l
  -- Project `T₂` onto the first `k` slices `0..k-1` to recover `A` identically.
  let P₃ : Matrix (Fin k) (Fin (k + 1)) F := fun l l' => if l'.1 = l.1 then 1 else 0
  have hproj : mapModes (1 : Matrix (Fin n) (Fin n) F) (1 : Matrix (Fin n) (Fin n) F) P₃ T₂ = A := by
    funext i j l
    simp only [mapModes, Matrix.one_apply, P₃]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single (Fin.castSucc l)]
        · simp only [↓reduceIte, one_mul, Fin.val_castSucc]
          simp only [T₂]
          have htop0 : ∑ s : Fin n, Crow s i * T₁ (Fin.castAdd n s) j (Fin.castSucc l) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            rw [hT₁_top s j (Fin.castSucc l)]
            simp [l.2]
          rw [htop0, add_zero]
          have hj_notlt : ¬ (n + j.1 < n) := by omega
          have hj_sub : n + j.1 - n = j.1 := by omega
          simp only [T₁, reindexTensor3, swapLeftMid, Tcol, T, blockAugmentEven, eRow, eColSwap,
            Equiv.coe_fn_mk, Equiv.refl_apply, finCongr_apply, Fin.natAdd, Fin.castAdd,
            Fin.val_castSucc, Fin.val_cast, Fin.val_castLE, l.2, ↓reduceDIte, hj_notlt, hj_sub, j.2]
          have hsum0 : ∑ t : Fin n, Ccol t j *
              (if hi : n ≤ n + i.1 then
                if hj : (if h : t.1 < n then (⟨t.1 + n, by omega⟩ : Fin (2 * n))
                  else ⟨t.1 - n, by omega⟩).1 < n then
                  A ⟨n + i.1 - n, by omega⟩
                    ⟨(if h : t.1 < n then (⟨t.1 + n, by omega⟩ : Fin (2 * n))
                      else ⟨t.1 - n, by omega⟩).1, hj⟩ ⟨l.1, l.2⟩
                else 0 else 0) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnotlt : ¬ (t.1 + n < n) := by omega
            simp [t.2, hnotlt]
          rw [hsum0, add_zero]
          have hge : n ≤ n + i.1 := by omega
          simp only [hge, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · intro l' _ hne
          have hne' : l'.1 ≠ l.1 := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ (Fin.castSucc l)) h
      · intro j' _ hne
        refine Finset.sum_eq_zero fun l' _ => ?_; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hA_le : bilinearRank A ≤ bilinearRank T₂ := by
    rw [← hproj]
    exact bilinearRank_mapModes_le 1 1 P₃ T₂
  have hstep2' : bilinearRank T₂ + n ≤ bilinearRank T₁ := hstep2
  have hT_eq : bilinearRank T = bilinearRank (blockAugmentEven A) := rfl
  omega

/-- Dropping row `0` and column `2n` of `blockAugmentOdd A` recovers `blockAugmentEven A`
identically. -/
theorem mapModes_blockAugmentOdd_eq_even {F : Type*} [CommSemiring F] {n k : Nat}
    (A : Tensor3 F n n k) :
    let P₁ : Matrix (Fin (2 * n)) (Fin (2 * n + 1)) F :=
      fun i i' => if i'.1 = i.1 + 1 then 1 else 0
    let P₂ : Matrix (Fin (2 * n)) (Fin (2 * n + 1)) F :=
      fun j j' => if j'.1 = j.1 then 1 else 0
    mapModes P₁ P₂ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (blockAugmentOdd A) =
      blockAugmentEven A := by
  intro P₁ P₂
  funext i j l
  simp only [mapModes, P₁, P₂, Matrix.one_apply]
  let i₀ : Fin (2 * n + 1) := ⟨i.1 + 1, by omega⟩
  let j₀ : Fin (2 * n + 1) := ⟨j.1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single l]
      · simp only [i₀, j₀, ↓reduceIte, one_mul, blockAugmentOdd, blockAugmentEven]
        by_cases hl : l.1 < k
        · simp only [hl, ↓reduceDIte]
          by_cases hi : n ≤ i.1
          · have hi' : n + 1 ≤ i.1 + 1 := by omega
            simp only [hi, hi', ↓reduceDIte]
            by_cases hj : j.1 < n
            · simp only [hj, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
            · simp [hj]
          · have hi' : ¬ (n + 1 ≤ i.1 + 1) := by omega
            simp [hi, hi']
        · simp only [hl, ↓reduceDIte]
          simp
      · intro l' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    · intro j' _ hne
      refine Finset.sum_eq_zero fun l' _ => ?_
      have hne' : j'.1 ≠ j.1 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_
    have hne' : i'.1 ≠ i.1 + 1 := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- **AFT '11 Lemma 5.2 (Odd Case, `aft_block_add_ident_odd`):**
Over every field `F`, `bilinearRank A + 2 * n ≤ bilinearRank (blockAugmentOdd A)`. -/
theorem aft_block_add_ident_odd {F : Type*} [Field F] {n k : Nat}
    (A : Tensor3 F n n k) :
    bilinearRank A + 2 * n ≤ bilinearRank (blockAugmentOdd A) := by
  have hproj := mapModes_blockAugmentOdd_eq_even A
  have hle : bilinearRank (blockAugmentEven A) ≤ bilinearRank (blockAugmentOdd A) := by
    rw [← hproj]
    exact bilinearRank_mapModes_le _ _ _ _
  exact (aft_block_add_ident_even A).trans hle

/-- Structural-recursion Boolean oracle for the entries of the explicit `{0, 1}` tensor
`T_n : [n] × [n] × [⌊lg n⌋ + 1]` from AFT '11 Theorem 5.6 (evaluated in `O(lg n)` recursive steps
with fuel `fuel`). -/
def aftTensorTEntryAux : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n, i, j, l =>
      if n = 0 then false
      else if n = 1 then decide (i = 0 ∧ j = 0 ∧ l = 0)
      else
        let m := n / 2
        if n % 2 = 0 then
          if l < Nat.log 2 n then
            if m ≤ i ∧ j < m then aftTensorTEntryAux fuel m (i - m) j l else false
          else
            decide (i = j ∧ i < n)
        else
          if l < Nat.log 2 n then
            if m + 1 ≤ i ∧ j < m then aftTensorTEntryAux fuel m (i - (m + 1)) j l else false
          else
            decide (i = j + 1 ∧ i < n)

/-- Fuel independence of `aftTensorTEntryAux` whenever `n ≤ fuel₁` and `n ≤ fuel₂`. -/
private theorem aftTensorTEntryAux_eq_of_le :
    ∀ (fuel₁ fuel₂ n i j l : Nat), n ≤ fuel₁ → n ≤ fuel₂ →
      aftTensorTEntryAux fuel₁ n i j l = aftTensorTEntryAux fuel₂ n i j l
  | 0, fuel₂, n, i, j, l, h1, _ => by
      have hn0 : n = 0 := by omega
      subst hn0; cases fuel₂ <;> rfl
  | fuel₁ + 1, 0, n, i, j, l, _, h2 => by
      have hn0 : n = 0 := by omega
      subst hn0; rfl
  | fuel₁ + 1, fuel₂ + 1, n, i, j, l, h1, h2 => by
      unfold aftTensorTEntryAux
      dsimp only
      split_ifs
      · rfl
      · rfl
      · exact aftTensorTEntryAux_eq_of_le fuel₁ fuel₂ (n / 2) (i - n / 2) j l
          (by omega) (by omega)
      · rfl
      · rfl
      · exact aftTensorTEntryAux_eq_of_le fuel₁ fuel₂ (n / 2) (i - (n / 2 + 1)) j l
          (by omega) (by omega)
      · rfl
      · rfl

/-- Explicit computable `{0, 1}` Boolean entry oracle `T_n(i, j, l) ∈ {false, true}` for
AFT '11 Theorem 5.6. -/
def aftTensorTEntry (n i j l : Nat) : Bool :=
  aftTensorTEntryAux n n i j l

/-- Explicit `{0, 1}` order-3 tensor `T_n : Tensor3 F n n (Nat.log 2 n + 1)` constructed recursively
in AFT '11 Theorem 5.6. -/
def aftTensorT (F : Type*) [Zero F] [One F] (n : Nat) : Tensor3 F n n (Nat.log 2 n + 1) :=
  fun i j l => if aftTensorTEntry n i.1 j.1 l.1 then 1 else 0

/-- Every coordinate of `aftTensorT F n` belongs to `{0, 1}`. -/
theorem aftTensorT_zero_one (F : Type*) [Zero F] [One F]
    (n : Nat) (i : Fin n) (j : Fin n) (l : Fin (Nat.log 2 n + 1)) :
    aftTensorT F n i j l = 0 ∨ aftTensorT F n i j l = 1 := by
  unfold aftTensorT
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Exact support-cardinality count for `blockAugmentEven A`: adding the `I_{2n}` slice adds
exactly `2 * n` nonzero entries. -/
theorem supportCard_blockAugmentEven {F : Type*} [Field F] [DecidableEq F] {n k : Nat}
    (A : Tensor3 F n n k) :
    (Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) × Fin (k + 1) =>
      blockAugmentEven A p.1 p.2.1 p.2.2 ≠ 0)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n × Fin k => A p.1 p.2.1 p.2.2 ≠ 0)).card +
        2 * n := by
  let S := Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) × Fin (k + 1) =>
    blockAugmentEven A p.1 p.2.1 p.2.2 ≠ 0)
  let Slt := S.filter (fun p => p.2.2.1 < k)
  let Seq := S.filter (fun p => ¬ p.2.2.1 < k)
  have hsplit : S.card = Slt.card + Seq.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2.2.1 < k)]
  rw [hsplit]
  have h1 : Slt.card =
      (Finset.univ.filter (fun p : Fin n × Fin n × Fin k => A p.1 p.2.1 p.2.2 ≠ 0)).card := by
    refine Finset.card_bij
      (fun (p : Fin (2 * n) × Fin (2 * n) × Fin (k + 1)) (hp : p ∈ Slt) =>
        have hlt : p.2.2.1 < k := (Finset.mem_filter.mp hp).2
        have hnz : blockAugmentEven A p.1 p.2.1 p.2.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hi : n ≤ p.1.1 := by
          by_contra h; simp [blockAugmentEven, hlt, h] at hnz
        have hj : p.2.1.1 < n := by
          by_contra h; simp [blockAugmentEven, hlt, hi, h] at hnz
        ((⟨p.1.1 - n, by have := p.1.2; omega⟩ : Fin n),
         (⟨p.2.1.1, hj⟩ : Fin n),
         (⟨p.2.2.1, hlt⟩ : Fin k)))
      ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.2.1 < k := (Finset.mem_filter.mp hp).2
      have hnz : blockAugmentEven A p.1 p.2.1 p.2.2 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hi : n ≤ p.1.1 := by by_contra h; simp [blockAugmentEven, hlt, h] at hnz
      have hj : p.2.1.1 < n := by by_contra h; simp [blockAugmentEven, hlt, hi, h] at hnz
      simp only [blockAugmentEven, hlt, hi, hj, ↓reduceDIte] at hnz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.2.2.1 < k := (Finset.mem_filter.mp hp₁).2
      have hnz₁ : blockAugmentEven A p₁.1 p₁.2.1 p₁.2.2 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have hi₁ : n ≤ p₁.1.1 := by by_contra h; simp [blockAugmentEven, hlt₁, h] at hnz₁
      have hlt₂ : p₂.2.2.1 < k := (Finset.mem_filter.mp hp₂).2
      have hnz₂ : blockAugmentEven A p₂.1 p₂.2.1 p₂.2.2 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      have hi₂ : n ≤ p₂.1.1 := by by_contra h; simp [blockAugmentEven, hlt₂, h] at hnz₂
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext heq.2.1) (Fin.ext heq.2.2))
    · intro q hq
      have hnz : A q.1 q.2.1 q.2.2 ≠ 0 := (Finset.mem_filter.mp hq).2
      let p : Fin (2 * n) × Fin (2 * n) × Fin (k + 1) :=
        (⟨q.1.1 + n, by have := q.1.2; omega⟩,
         ⟨q.2.1.1, by have := q.2.1.2; omega⟩,
         ⟨q.2.2.1, by have := q.2.2.2; omega⟩)
      have hp : p ∈ Slt := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, q.2.2.2⟩
        simp only [p, blockAugmentEven, q.2.2.2, q.2.1.2, ↓reduceDIte, show n ≤ q.1.1 + n by omega]
        convert hnz using 2
        apply Fin.ext; dsimp only; omega
      refine ⟨p, hp, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp only [p]; omega))
        (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  have h2 : Seq.card = 2 * n := by
    have hcard : Seq.card = (Finset.univ : Finset (Fin (2 * n))).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have hnl₁ : ¬ p₁.2.2.1 < k := (Finset.mem_filter.mp hp₁).2
        have hnz₁ : blockAugmentEven A p₁.1 p₁.2.1 p₁.2.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hij₁ : p₁.1.1 = p₁.2.1.1 := by
          by_contra h; simp [blockAugmentEven, hnl₁, h] at hnz₁
        have hnl₂ : ¬ p₂.2.2.1 < k := (Finset.mem_filter.mp hp₂).2
        have hnz₂ : blockAugmentEven A p₂.1 p₂.2.1 p₂.2.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hij₂ : p₂.1.1 = p₂.2.1.1 := by
          by_contra h; simp [blockAugmentEven, hnl₂, h] at hnz₂
        have hl₁ : p₁.2.2.1 = k := by have := p₁.2.2.2; omega
        have hl₂ : p₂.2.2.1 = k := by have := p₂.2.2.2; omega
        exact Prod.ext heq (Prod.ext (Fin.ext (by rw [← hij₁, ← hij₂, heq]))
          (Fin.ext (by omega)))
      · intro i _
        let p : Fin (2 * n) × Fin (2 * n) × Fin (k + 1) := (i, i, Fin.last k)
        have hp : p ∈ Seq := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [p, Fin.last]⟩
          simp [p, blockAugmentEven, Fin.last]
        exact ⟨p, hp, rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]

/-- Exact support-cardinality count for `blockAugmentOdd A`: adding the shifted `I_{2n}` slice
adds exactly `2 * n` nonzero entries. -/
theorem supportCard_blockAugmentOdd {F : Type*} [Field F] [DecidableEq F] {n k : Nat}
    (A : Tensor3 F n n k) :
    (Finset.univ.filter (fun p : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (k + 1) =>
      blockAugmentOdd A p.1 p.2.1 p.2.2 ≠ 0)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n × Fin k => A p.1 p.2.1 p.2.2 ≠ 0)).card +
        2 * n := by
  rw [← supportCard_blockAugmentEven A]
  refine Finset.card_bij
    (fun (p : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (k + 1))
      (hp : p ∈ Finset.univ.filter (fun p => blockAugmentOdd A p.1 p.2.1 p.2.2 ≠ 0)) =>
      have hnz : blockAugmentOdd A p.1 p.2.1 p.2.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hi1 : 1 ≤ p.1.1 := by
        by_contra h
        have hp1 := p.1.2
        unfold blockAugmentOdd at hnz; split_ifs at hnz <;> (try exact hnz rfl) <;> omega
      have hj2 : p.2.1.1 < 2 * n := by
        by_contra h
        have hp1 := p.1.2; have hp2 := p.2.1.2
        unfold blockAugmentOdd at hnz; split_ifs at hnz <;> (try exact hnz rfl) <;> omega
      ((⟨p.1.1 - 1, by have := p.1.2; omega⟩ : Fin (2 * n)),
       (⟨p.2.1.1, hj2⟩ : Fin (2 * n)), p.2.2))
    ?_ ?_ ?_
  · intro p hp
    have hnz : blockAugmentOdd A p.1 p.2.1 p.2.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    have hi1 : 1 ≤ p.1.1 := by
      by_contra h; unfold blockAugmentOdd at hnz; split_ifs at hnz <;> (try exact hnz rfl) <;> omega
    have hj2 : p.2.1.1 < 2 * n := by
      by_contra h; have hp1 := p.1.2
      unfold blockAugmentOdd at hnz; split_ifs at hnz <;> (try exact hnz rfl) <;> omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : blockAugmentEven A ⟨p.1.1 - 1, by have := p.1.2; omega⟩ ⟨p.2.1.1, hj2⟩ p.2.2 =
        blockAugmentOdd A p.1 p.2.1 p.2.2 := by
      simp only [blockAugmentEven, blockAugmentOdd]
      by_cases hl : p.2.2.1 < k
      · simp only [hl, ↓reduceDIte]
        by_cases hi : n ≤ p.1.1 - 1
        · have hi' : n + 1 ≤ p.1.1 := by omega
          simp only [hi, hi', ↓reduceDIte]
          by_cases hj : p.2.1.1 < n
          · simp only [hj, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          · simp [hj]
        · have hi' : ¬ (n + 1 ≤ p.1.1) := by omega
          simp [hi, hi']
      · simp only [hl, ↓reduceDIte]
        have hiff : p.1.1 - 1 = p.2.1.1 ↔ p.1.1 = p.2.1.1 + 1 := by omega
        simp [hiff]
    rw [hEq]; exact hnz
  · intro p₁ hp₁ p₂ hp₂ heq
    have hnz₁ : blockAugmentOdd A p₁.1 p₁.2.1 p₁.2.2 ≠ 0 := (Finset.mem_filter.mp hp₁).2
    have hi₁ : 1 ≤ p₁.1.1 := by
      by_contra h; unfold blockAugmentOdd at hnz₁
      split_ifs at hnz₁ <;> (try exact hnz₁ rfl) <;> omega
    have hnz₂ : blockAugmentOdd A p₂.1 p₂.2.1 p₂.2.2 ≠ 0 := (Finset.mem_filter.mp hp₂).2
    have hi₂ : 1 ≤ p₂.1.1 := by
      by_contra h; unfold blockAugmentOdd at hnz₂
      split_ifs at hnz₂ <;> (try exact hnz₂ rfl) <;> omega
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext heq.2.1) (Fin.ext heq.2.2))
  · intro q hq
    have hnz : blockAugmentEven A q.1 q.2.1 q.2.2 ≠ 0 := (Finset.mem_filter.mp hq).2
    let p : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (k + 1) :=
      (⟨q.1.1 + 1, by have := q.1.2; omega⟩, ⟨q.2.1.1, by have := q.2.1.2; omega⟩, q.2.2)
    have hp : p ∈ Finset.univ.filter
        (fun p : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (k + 1) =>
          blockAugmentOdd A p.1 p.2.1 p.2.2 ≠ 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hEq : blockAugmentOdd A p.1 p.2.1 p.2.2 = blockAugmentEven A q.1 q.2.1 q.2.2 := by
        simp only [p, blockAugmentOdd, blockAugmentEven]
        by_cases hl : q.2.2.1 < k
        · simp only [hl, ↓reduceDIte]
          by_cases hi : n ≤ q.1.1
          · have hi' : n + 1 ≤ q.1.1 + 1 := by omega
            simp only [hi, hi', ↓reduceDIte]
            by_cases hj : q.2.1.1 < n
            · simp only [hj, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
            · simp [hj]
          · have hi' : ¬ (n + 1 ≤ q.1.1 + 1) := by omega
            simp [hi, hi']
        · simp only [hl, ↓reduceDIte]
          simp
      rw [hEq]; exact hnz
    refine ⟨p, hp, ?_⟩
    exact Prod.ext (Fin.ext (by dsimp only [p]; omega))
      (Prod.ext (Fin.ext rfl) rfl)

/-- Pure `Nat` even recursion equation for `aftTensorTEntry (2 * m)`. -/
private theorem aftTensorTEntry_two_mul {m : Nat} (hm : 1 ≤ m) (i j l : Nat) :
    aftTensorTEntry (2 * m) i j l =
      if l < Nat.log 2 (2 * m) then
        if m ≤ i ∧ j < m then aftTensorTEntry m (i - m) j l else false
      else decide (i = j ∧ i < 2 * m) := by
  have h2m : (2 * m - 1) + 1 = 2 * m := by omega
  have hstep : aftTensorTEntry (2 * m) i j l = aftTensorTEntryAux ((2 * m - 1) + 1) (2 * m) i j l := by
    unfold aftTensorTEntry; rw [h2m]
  rw [hstep, aftTensorTEntryAux]
  have hne0 : 2 * m ≠ 0 := by omega
  have hne1 : 2 * m ≠ 1 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  have hmod : (2 * m) % 2 = 0 := by omega
  dsimp only
  simp only [hne0, hne1, ↓reduceIte, hmod, hdiv]
  by_cases hl : l < Nat.log 2 (2 * m)
  · simp only [hl, ↓reduceIte]
    rw [aftTensorTEntryAux_eq_of_le (2 * m - 1) m m (i - m) j l (by omega) (le_refl _)]
    rfl
  · simp [hl]

/-- Pure `Nat` odd recursion equation for `aftTensorTEntry (2 * m + 1)`. -/
private theorem aftTensorTEntry_two_mul_add_one {m : Nat} (hm : 1 ≤ m) (i j l : Nat) :
    aftTensorTEntry (2 * m + 1) i j l =
      if l < Nat.log 2 (2 * m + 1) then
        if m + 1 ≤ i ∧ j < m then aftTensorTEntry m (i - (m + 1)) j l else false
      else decide (i = j + 1 ∧ i < 2 * m + 1) := by
  unfold aftTensorTEntry
  rw [aftTensorTEntryAux]
  have hne0 : 2 * m + 1 ≠ 0 := by omega
  have hne1 : 2 * m + 1 ≠ 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  dsimp only
  simp only [hne0, hne1, ↓reduceIte, hmod, hdiv]
  by_cases hl : l < Nat.log 2 (2 * m + 1)
  · simp only [hl, ↓reduceIte]
    rw [aftTensorTEntryAux_eq_of_le (2 * m) m m (i - (m + 1)) j l (by omega) (le_refl _)]
  · simp [hl]

/-- Reindexing identification of `aftTensorT F (2 * m)` with `blockAugmentEven (aftTensorT F m)`
for `1 ≤ m`. -/
private theorem aftTensorT_even_eq_reindex {F : Type*} [Zero F] [One F] {m : Nat} (hm : 1 ≤ m) :
    let hlog : Nat.log 2 (2 * m) + 1 = (Nat.log 2 m + 1) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega)]
      simp [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
    aftTensorT F (2 * m) =
      reindexTensor3 (Equiv.refl _) (Equiv.refl _) (finCongr hlog)
        (blockAugmentEven (aftTensorT F m)) := by
  intro hlog
  have hlog' : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by omega
  funext i j l
  simp only [aftTensorT, reindexTensor3, Equiv.refl_apply, finCongr_apply, blockAugmentEven,
    Fin.val_cast]
  rw [aftTensorTEntry_two_mul hm i.1 j.1 l.1]
  by_cases hl : l.1 < Nat.log 2 m + 1
  · have hl2 : l.1 < Nat.log 2 (2 * m) := by omega
    simp only [hl, hl2, ↓reduceIte, ↓reduceDIte]
    by_cases hi : m ≤ i.1
    · by_cases hj : j.1 < m
      · simp [hi, hj]
      · simp [hi, hj]
    · simp [hi]
  · have hl2 : ¬ l.1 < Nat.log 2 (2 * m) := by omega
    simp only [hl, hl2, ↓reduceIte, ↓reduceDIte, i.2, and_true, decide_eq_true_eq]
    rfl

/-- Reindexing identification of `aftTensorT F (2 * m + 1)` with `blockAugmentOdd (aftTensorT F m)`
for `1 ≤ m`. -/
private theorem aftTensorT_odd_eq_reindex {F : Type*} [Zero F] [One F] {m : Nat} (hm : 1 ≤ m) :
    let hlog : Nat.log 2 (2 * m + 1) + 1 = (Nat.log 2 m + 1) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega)]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
    aftTensorT F (2 * m + 1) =
      reindexTensor3 (Equiv.refl _) (Equiv.refl _) (finCongr hlog)
        (blockAugmentOdd (aftTensorT F m)) := by
  intro hlog
  have hlog' : Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by omega
  funext i j l
  simp only [aftTensorT, reindexTensor3, Equiv.refl_apply, finCongr_apply, blockAugmentOdd,
    Fin.val_cast]
  rw [aftTensorTEntry_two_mul_add_one hm i.1 j.1 l.1]
  by_cases hl : l.1 < Nat.log 2 m + 1
  · have hl2 : l.1 < Nat.log 2 (2 * m + 1) := by omega
    simp only [hl, hl2, ↓reduceIte, ↓reduceDIte]
    by_cases hi : m + 1 ≤ i.1
    · by_cases hj : j.1 < m
      · simp [hi, hj]
      · simp [hi, hj]
    · simp [hi]
  · have hl2 : ¬ l.1 < Nat.log 2 (2 * m + 1) := by omega
    simp only [hl, hl2, ↓reduceIte, ↓reduceDIte, i.2, and_true, decide_eq_true_eq]
    rfl

/-- Exact support cardinality of `aftTensorT F n`: equals `2 * n - 2 * hammingWeight n + 1` for
all `1 ≤ n` over every field `F`. -/
theorem supportCard_aftTensorT {F : Type*} [Field F] [DecidableEq F] {n : Nat} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun p : Fin n × Fin n × Fin (Nat.log 2 n + 1) =>
      aftTensorT F n p.1 p.2.1 p.2.2 ≠ 0)).card =
      2 * n - 2 * hammingWeight n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases eq_or_lt_of_le hn with rfl | hgt
      · have hcard : (Finset.univ.filter (fun p : Fin 1 × Fin 1 × Fin (Nat.log 2 1 + 1) =>
            aftTensorT F 1 p.1 p.2.1 p.2.2 ≠ 0)).card = 1 := by
          have hlog1 : Nat.log 2 1 + 1 = 1 := by simp
          have hfilt : Finset.univ.filter (fun p : Fin 1 × Fin 1 × Fin (Nat.log 2 1 + 1) =>
              aftTensorT F 1 p.1 p.2.1 p.2.2 ≠ 0) = Finset.univ := by
            ext ⟨i, j, l⟩
            have hi : i.1 = 0 := by omega
            have hj : j.1 = 0 := by omega
            have hl : l.1 = 0 := by
              have hlt : l.1 < Nat.log 2 1 + 1 := l.2
              have h0 : Nat.log 2 1 = 0 := by simp
              omega
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, iff_true, aftTensorT]
            have hent : aftTensorTEntry 1 i.1 j.1 l.1 = true := by
              rw [hi, hj, hl]; decide
            rw [hent]
            simp
          rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, hlog1]
        rw [hcard]; simp
      · rcases Nat.even_or_odd n with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
        · have hn_eq : n = 2 * m := by omega
          subst hn_eq
          have hm : 1 ≤ m := by omega
          have hih := ih m (by omega) hm
          have hHle := hammingWeight_le_self m
          have hre := aftTensorT_even_eq_reindex (F := F) hm
          let hlog : Nat.log 2 (2 * m) + 1 = (Nat.log 2 m + 1) + 1 := by
            rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega)]
            simp [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
          have hbij :
              (Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) × Fin (Nat.log 2 (2 * m) + 1) =>
                aftTensorT F (2 * m) p.1 p.2.1 p.2.2 ≠ 0)).card =
              (Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) × Fin ((Nat.log 2 m + 1) + 1) =>
                blockAugmentEven (aftTensorT F m) p.1 p.2.1 p.2.2 ≠ 0)).card := by
            refine Finset.card_bij (fun p _ => (p.1, p.2.1, finCongr hlog p.2.2)) ?_ ?_ ?_
            · intro p hp
              have hnz := (Finset.mem_filter.mp hp).2
              rw [hre] at hnz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            · intro p₁ _ p₂ _ heq
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.1 (Prod.ext heq.2.1 ((finCongr hlog).injective heq.2.2))
            · intro q hq
              refine ⟨(q.1, q.2.1, (finCongr hlog).symm q.2.2), ?_, by simp⟩
              have hnz := (Finset.mem_filter.mp hq).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hre]; simpa [reindexTensor3] using hnz
          rw [hbij, supportCard_blockAugmentEven, hih, hammingWeight_two_mul]
          omega
        · subst hm_eq
          have hm : 1 ≤ m := by omega
          have hih := ih m (by omega) hm
          have hHle := hammingWeight_le_self m
          have hre := aftTensorT_odd_eq_reindex (F := F) hm
          let hlog : Nat.log 2 (2 * m + 1) + 1 = (Nat.log 2 m + 1) + 1 := by
            rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega)]
            have hdiv : (2 * m + 1) / 2 = m := by omega
            rw [hdiv]
          have hbij :
              (Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ×
                  Fin (Nat.log 2 (2 * m + 1) + 1) =>
                aftTensorT F (2 * m + 1) p.1 p.2.1 p.2.2 ≠ 0)).card =
              (Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ×
                  Fin ((Nat.log 2 m + 1) + 1) =>
                blockAugmentOdd (aftTensorT F m) p.1 p.2.1 p.2.2 ≠ 0)).card := by
            refine Finset.card_bij (fun p _ => (p.1, p.2.1, finCongr hlog p.2.2)) ?_ ?_ ?_
            · intro p hp
              have hnz := (Finset.mem_filter.mp hp).2
              rw [hre] at hnz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            · intro p₁ _ p₂ _ heq
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.1 (Prod.ext heq.2.1 ((finCongr hlog).injective heq.2.2))
            · intro q hq
              refine ⟨(q.1, q.2.1, (finCongr hlog).symm q.2.2), ?_, by simp⟩
              have hnz := (Finset.mem_filter.mp hq).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hre]; simpa [reindexTensor3] using hnz
          rw [hbij, supportCard_blockAugmentOdd, hih, hammingWeight_two_mul_add_one]
          omega

/-- **AFT '11 Theorem 5.6 (`aft11_theorem_5_6`):**
For **every** field `F` (arbitrary characteristic) and **every** `1 ≤ n`, the explicit `{0, 1}`
order-3 tensor `aftTensorT F n : Tensor3 F n n (Nat.log 2 n + 1)` has exact bilinear rank
`bilinearRank (aftTensorT F n) = 2 * n - 2 * hammingWeight n + 1`. -/
theorem aft11_theorem_5_6 (F : Type*) [Field F] {n : Nat} (hn : 1 ≤ n) :
    bilinearRank (aftTensorT F n) = 2 * n - 2 * hammingWeight n + 1 := by
  classical
  apply le_antisymm
  · exact (bilinearRank_le_supportCard (aftTensorT F n)).trans_eq (supportCard_aftTensorT hn)
  · induction n using Nat.strong_induction_on with
    | h n ih =>
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simp only [hammingWeight_one]
          rw [le_bilinearRank_iff]
          intro r hr
          cases r with
          | zero =>
              obtain ⟨D⟩ := hr
              have h0 := D.decomp 0 0 0
              simp [aftTensorT, aftTensorTEntry, aftTensorTEntryAux] at h0
          | succ r' => omega
        · rcases Nat.even_or_odd n with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
          · have hn_eq : n = 2 * m := by omega
            subst hn_eq
            have hm : 1 ≤ m := by omega
            have hih := ih m (by omega) hm
            have hHle := hammingWeight_le_self m
            have hre := aftTensorT_even_eq_reindex (F := F) hm
            have hlb := aft_block_add_ident_even (aftTensorT F m)
            rw [hre, bilinearRank_reindexTensor3, hammingWeight_two_mul]
            omega
          · subst hm_eq
            have hm : 1 ≤ m := by omega
            have hih := ih m (by omega) hm
            have hHle := hammingWeight_le_self m
            have hre := aftTensorT_odd_eq_reindex (F := F) hm
            have hlb := aft_block_add_ident_odd (aftTensorT F m)
            rw [hre, bilinearRank_reindexTensor3, hammingWeight_two_mul_add_one]
            omega

/-- Helper inequality: for every `1 ≤ m`, `Nat.log 2 m + 1 ≤ m`. -/
theorem log2_add_one_le_self {m : Nat} (hm : 1 ≤ m) : Nat.log 2 m + 1 ≤ m := by
  have hlt : Nat.log 2 m < m := by
    have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hlt2 : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_two_pow_self
    omega
  omega

/-- Explicit cubic `{0, 1}` order-3 tensor `T'_n : Tensor3 F n n n` (`AFT '11 Corollary 5.7`):
for `2 ≤ n`, the first `L = Nat.log 2 (n - 1) + 1` slices embed `aftTensorT F (n - 1)` in the
top-left `(n - 1) × (n - 1)` block, and each remaining slice `L + t` (`0 ≤ t < n - L`) places a
single `1` in row `t`, column `n - 1`. -/
def aftTensorTPrime (F : Type*) [Zero F] [One F] (n : Nat) : Tensor3 F n n n :=
  fun i j l =>
    if 2 ≤ n then
      let L := Nat.log 2 (n - 1) + 1
      if hl : l.1 < L then
        if hi : i.1 < n - 1 then
          if hj : j.1 < n - 1 then
            aftTensorT F (n - 1) ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩
          else 0
        else 0
      else
        if i.1 = l.1 - L ∧ j.1 = n - 1 then 1 else 0
    else 0

/-- Every coordinate of `aftTensorTPrime F n` belongs to `{0, 1}`. -/
theorem aftTensorTPrime_zero_one (F : Type*) [Zero F] [One F] (n : Nat)
    (i j l : Fin n) :
    aftTensorTPrime F n i j l = 0 ∨ aftTensorTPrime F n i j l = 1 := by
  unfold aftTensorTPrime
  dsimp only
  split_ifs
  · exact aftTensorT_zero_one F (n - 1) _ _ _
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Exact support cardinality of `aftTensorTPrime F n` for `2 ≤ n` over every field `F`:
`3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2`. -/
theorem supportCard_aftTensorTPrime {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (hn : 2 ≤ n) :
    (Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
      aftTensorTPrime F n p.1 p.2.1 p.2.2 ≠ 0)).card =
      3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2 := by
  let L := Nat.log 2 (n - 1) + 1
  have hL_le : L ≤ n - 1 := log2_add_one_le_self (by omega)
  let S := Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
    aftTensorTPrime F n p.1 p.2.1 p.2.2 ≠ 0)
  let Slt := S.filter (fun p => p.2.2.1 < L)
  let Sge := S.filter (fun p => ¬ p.2.2.1 < L)
  have hsplit : S.card = Slt.card + Sge.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2.2.1 < L)]
  rw [hsplit]
  have h1 : Slt.card = 2 * (n - 1) - 2 * hammingWeight (n - 1) + 1 := by
    rw [← supportCard_aftTensorT (F := F) (n := n - 1) (by omega)]
    refine Finset.card_bij
      (fun (p : Fin n × Fin n × Fin n) (hp : p ∈ Slt) =>
        have hlt : p.2.2.1 < L := (Finset.mem_filter.mp hp).2
        have hnz : aftTensorTPrime F n p.1 p.2.1 p.2.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hi : p.1.1 < n - 1 := by
          by_contra h
          have hlt' : p.2.2.1 < Nat.log 2 (n - 1) + 1 := hlt
          simp [aftTensorTPrime, hn, hlt', h] at hnz
        have hj : p.2.1.1 < n - 1 := by
          by_contra h
          have hlt' : p.2.2.1 < Nat.log 2 (n - 1) + 1 := hlt
          simp [aftTensorTPrime, hn, hlt', hi, h] at hnz
        ((⟨p.1.1, hi⟩ : Fin (n - 1)), (⟨p.2.1.1, hj⟩ : Fin (n - 1)), (⟨p.2.2.1, hlt⟩ : Fin L)))
      ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.2.1 < Nat.log 2 (n - 1) + 1 := (Finset.mem_filter.mp hp).2
      have hnz : aftTensorTPrime F n p.1 p.2.1 p.2.2 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hi : p.1.1 < n - 1 := by by_contra h; simp [aftTensorTPrime, hn, hlt, h] at hnz
      have hj : p.2.1.1 < n - 1 := by by_contra h; simp [aftTensorTPrime, hn, hlt, hi, h] at hnz
      simp only [aftTensorTPrime, hn, ↓reduceIte, hlt, hi, hj, ↓reduceDIte] at hnz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      exact Prod.ext (Fin.ext heq.1) (Prod.ext (Fin.ext heq.2.1) (Fin.ext heq.2.2))
    · intro q hq
      have hnz : aftTensorT F (n - 1) q.1 q.2.1 q.2.2 ≠ 0 := (Finset.mem_filter.mp hq).2
      let p : Fin n × Fin n × Fin n :=
        (⟨q.1.1, by have := q.1.2; omega⟩,
         ⟨q.2.1.1, by have := q.2.1.2; omega⟩,
         ⟨q.2.2.1, by have := q.2.2.2; omega⟩)
      have hp : p ∈ Slt := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, q.2.2.2⟩
        simp only [p, aftTensorTPrime, hn, ↓reduceIte, q.2.2.2, q.1.2, q.2.1.2, ↓reduceDIte]
        exact hnz
      exact ⟨p, hp, Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))⟩
  have h2 : Sge.card = n - L := by
    have hcard : Sge.card = (Finset.univ : Finset (Fin (n - L))).card := by
      refine Finset.card_bij
        (fun (p : Fin n × Fin n × Fin n) (hp : p ∈ Sge) =>
          have hge : ¬ p.2.2.1 < L := (Finset.mem_filter.mp hp).2
          (⟨p.2.2.1 - L, by have := p.2.2.2; omega⟩ : Fin (n - L)))
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have hge₁ : ¬ p₁.2.2.1 < Nat.log 2 (n - 1) + 1 := (Finset.mem_filter.mp hp₁).2
        have hnz₁ : aftTensorTPrime F n p₁.1 p₁.2.1 p₁.2.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hc₁ : p₁.1.1 = p₁.2.2.1 - L ∧ p₁.2.1.1 = n - 1 := by
          by_contra h; simp [aftTensorTPrime, hn, hge₁] at hnz₁; exact h hnz₁
        have hge₂ : ¬ p₂.2.2.1 < Nat.log 2 (n - 1) + 1 := (Finset.mem_filter.mp hp₂).2
        have hnz₂ : aftTensorTPrime F n p₂.1 p₂.2.1 p₂.2.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hc₂ : p₂.1.1 = p₂.2.2.1 - L ∧ p₂.2.1.1 = n - 1 := by
          by_contra h; simp [aftTensorTPrime, hn, hge₂] at hnz₂; exact h hnz₂
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      · intro t _
        let p : Fin n × Fin n × Fin n :=
          (⟨t.1, by have := t.2; omega⟩,
           ⟨n - 1, by omega⟩,
           ⟨L + t.1, by have := t.2; omega⟩)
        have hp : p ∈ Sge := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp only [p]; omega⟩
          have hnotlt : ¬ (L + t.1 < Nat.log 2 (n - 1) + 1) := by dsimp only [L]; omega
          have hsub : L + t.1 - (Nat.log 2 (n - 1) + 1) = t.1 := by dsimp only [L]; omega
          simp [p, aftTensorTPrime, hn, hnotlt, hsub]
        exact ⟨p, hp, Fin.ext (by dsimp only [p]; omega)⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hHle := hammingWeight_le_self (n - 1)
  rw [h1, h2]
  dsimp only [L]
  omega

/-- **AFT '11 Corollary 5.7 (`aft11_corollary_5_7`):**
For **every** field `F` (arbitrary characteristic) and **every** `2 ≤ n`, the explicit cubic
`{0, 1}` order-3 tensor `aftTensorTPrime F n : Tensor3 F n n n` satisfies:
1. Exact formula: `bilinearRank (aftTensorTPrime F n) = 3 * n - 2 * H(n - 1) - ⌊lg(n - 1)⌋ - 2`;
2. Exact two-sided `3n - Θ(lg n)` sandwich:
   `3 * n - 3 * Nat.log 2 (n - 1) - 4 ≤ bilinearRank (aftTensorTPrime F n)` and
   `bilinearRank (aftTensorTPrime F n) ≤ 3 * n - Nat.log 2 (n - 1) - 4`. -/
theorem aft11_corollary_5_7 (F : Type*) [Field F] {n : Nat} (hn : 2 ≤ n) :
    bilinearRank (aftTensorTPrime F n) =
      3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2 ∧
    3 * n - 3 * Nat.log 2 (n - 1) - 4 ≤ bilinearRank (aftTensorTPrime F n) ∧
    bilinearRank (aftTensorTPrime F n) ≤ 3 * n - Nat.log 2 (n - 1) - 4 := by
  classical
  let L := Nat.log 2 (n - 1) + 1
  have hL_le : L ≤ n - 1 := log2_add_one_le_self (by omega)
  have hexact : bilinearRank (aftTensorTPrime F n) =
      3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2 := by
    apply le_antisymm
    · exact (bilinearRank_le_supportCard (aftTensorTPrime F n)).trans_eq
        (supportCard_aftTensorTPrime hn)
    · -- Cycle mode 3 (slices) to mode 1 and move the last `n - L` slices to the front.
      let Tcyc : Tensor3 F n n n := cycleLeft (cycleLeft (aftTensorTPrime F n))
      let eSlice : Fin ((n - L) + L) ≃ Fin n :=
        { toFun := fun l =>
            if hl : l.1 < n - L then ⟨L + l.1, by omega⟩
            else ⟨l.1 - (n - L), by have := l.2; omega⟩
          invFun := fun l =>
            if hl : l.1 < L then ⟨(n - L) + l.1, by omega⟩
            else ⟨l.1 - L, by have := l.2; omega⟩
          left_inv := fun l => by
            apply Fin.ext
            by_cases hl : l.1 < n - L
            · have hnot : ¬ (L + l.1 < L) := by omega
              simp [hl, hnot]
            · have hlt : l.1 - (n - L) < L := by have := l.2; omega
              simp only [hl, ↓reduceDIte, hlt]
              omega
          right_inv := fun l => by
            apply Fin.ext
            by_cases hl : l.1 < L
            · have hnot : ¬ ((n - L) + l.1 < n - L) := by omega
              simp [hl, hnot]
            · have hlt : l.1 - L < n - L := by have := l.2; omega
              simp only [hl, ↓reduceDIte, hlt]
              omega }
      let Tre : Tensor3 F ((n - L) + L) n n :=
        reindexTensor3 eSlice (Equiv.refl _) (Equiv.refl _) Tcyc
      have hrank_Tre : bilinearRank Tre = bilinearRank (aftTensorTPrime F n) := by
        rw [bilinearRank_reindexTensor3, bilinearRank_cycleLeft, bilinearRank_cycleLeft]
      -- The first `n - L` left slices of `Tre` are distinct singleton basis matrices `E_{t, n-1}`.
      have hli : LinearIndependent F (fun t : Fin (n - L) => leftSlice Tre (Fin.castAdd L t)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg t₀
        have hval := congrFun (congrFun hg ⟨t₀.1, by have := t₀.2; omega⟩) ⟨n - 1, by omega⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, leftSlice,
          Tre, reindexTensor3, Tcyc, cycleLeft, eSlice, Equiv.coe_fn_mk, Equiv.refl_apply,
          Fin.castAdd, aftTensorTPrime, hn, ↓reduceIte] at hval
        rw [Finset.sum_eq_single t₀] at hval
        · have hnotlt : ¬ (L + t₀.1 < Nat.log 2 (n - 1) + 1) := by dsimp only [L]; omega
          have hsub : L + t₀.1 - (Nat.log 2 (n - 1) + 1) = t₀.1 := by dsimp only [L]; omega
          simpa [t₀.2, hnotlt, hsub] using hval
        · intro t _ hne
          have hnotlt : ¬ (L + t.1 < Nat.log 2 (n - 1) + 1) := by dsimp only [L]; omega
          have hne' : t₀.1 ≠ L + t.1 - (Nat.log 2 (n - 1) + 1) := by
            intro h; apply hne; apply Fin.ext; dsimp only [L] at h; omega
          simp [t.2, hnotlt, hne']
        · intro h; exact absurd (Finset.mem_univ t₀) h
      obtain ⟨C, hstep⟩ := bilinearRank_iterative_leftSlice_reduction Tre hli
      rw [hrank_Tre] at hstep
      -- Cycle the residual `L × n × n` tensor back to `n × n × L` and project onto `(n-1) × (n-1)`.
      let Tres : Tensor3 F n n L :=
        cycleLeft (fun (l : Fin L) (i : Fin n) (j : Fin n) =>
          Tre (Fin.natAdd (n - L) l) i j + ∑ t : Fin (n - L), C t l * Tre (Fin.castAdd L t) i j)
      have hrank_Tres : bilinearRank Tres + (n - L) ≤ bilinearRank (aftTensorTPrime F n) := by
        rw [bilinearRank_cycleLeft]; exact hstep
      let P : Matrix (Fin (n - 1)) (Fin n) F := fun i i' => if i'.1 = i.1 then 1 else 0
      have hproj : mapModes P P (1 : Matrix (Fin L) (Fin L) F) Tres = aftTensorT F (n - 1) := by
        funext i j l
        simp only [mapModes, P, Matrix.one_apply]
        let i₀ : Fin n := ⟨i.1, by have := i.2; omega⟩
        let j₀ : Fin n := ⟨j.1, by have := j.2; omega⟩
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [Finset.sum_eq_single l]
            · simp only [i₀, j₀, ↓reduceIte, one_mul]
              change Tre (Fin.natAdd (n - L) l) i₀ j₀ +
                  ∑ t : Fin (n - L), C t l * Tre (Fin.castAdd L t) i₀ j₀ =
                aftTensorT F (n - 1) i j l
              have hmain : Tre (Fin.natAdd (n - L) l) i₀ j₀ = aftTensorT F (n - 1) i j l := by
                have hnotlt : ¬ (n - L + l.1 < n - L) := by omega
                have hsub : n - L + l.1 - (n - L) = l.1 := by omega
                have hl_lt : l.1 < Nat.log 2 (n - 1) + 1 := l.2
                simp only [Tre, reindexTensor3, Tcyc, cycleLeft, eSlice, Equiv.coe_fn_mk,
                  Equiv.refl_apply, Fin.natAdd, hnotlt, ↓reduceDIte, hsub, i₀, j₀,
                  aftTensorTPrime, hn, ↓reduceIte, hl_lt, i.2, j.2]
                rfl
              have hkill : ∀ t : Fin (n - L), Tre (Fin.castAdd L t) i₀ j₀ = 0 := by
                intro t
                have hnl : ¬ (L + t.1 < Nat.log 2 (n - 1) + 1) := by dsimp only [L]; omega
                have hjne : j.1 ≠ n - 1 := by omega
                simp only [Tre, reindexTensor3, Tcyc, cycleLeft, eSlice, Equiv.coe_fn_mk,
                  Equiv.refl_apply, Fin.castAdd, Fin.val_castLE, t.2, ↓reduceDIte, i₀, j₀,
                  aftTensorTPrime, hn, ↓reduceIte, hnl, hjne, and_false]
              rw [hmain]
              simp [hkill]
            · intro l' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ l) h
          · intro j' _ hne
            refine Finset.sum_eq_zero fun l' _ => ?_
            have hne' : j'.1 ≠ j.1 := fun h => hne (Fin.ext h)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i' _ hne
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_
          have hne' : i'.1 ≠ i.1 := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hTn1_le : bilinearRank (aftTensorT F (n - 1)) ≤ bilinearRank Tres := by
        rw [← hproj]; exact bilinearRank_mapModes_le P P 1 Tres
      rw [aft11_theorem_5_6 F (by omega : 1 ≤ n - 1)] at hTn1_le
      have hHle := hammingWeight_le_self (n - 1)
      dsimp only [L] at hrank_Tres hL_le
      omega
  have hH_lo : 1 ≤ hammingWeight (n - 1) := one_le_hammingWeight (by omega)
  have hH_hi : hammingWeight (n - 1) ≤ Nat.log 2 (n - 1) + 1 :=
    hammingWeight_le_log_add_one (by omega)
  refine ⟨hexact, ?_, ?_⟩ <;> omega

/-- Arithmetic helper: `3 * k + 4 ≤ 2 ^ k` for every `4 ≤ k`. -/
theorem three_mul_add_four_le_two_pow {k : Nat} (hk : 4 ≤ k) :
    3 * k + 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ]
      omega

/-- Exact `Nat.log 2` evaluation helper from power-of-two bounds. -/
private theorem natLog2_eq_of_bounds {m k : Nat} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) :
    Nat.log 2 m = k :=
  (Nat.log_eq_iff (Or.inr ⟨by decide, by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega⟩)).mpr
    ⟨h1, h2⟩

/-- **Exact `2n` Crossover Below Threshold (`aft11_cubic_le_two_n_for_le_eight`):**
Over every field `F`, for every `2 ≤ n ≤ 8` (and explicitly at `n = 8`, where
`bilinearRank (aftTensorTPrime F 8) = 14 ≤ 16 = 2 * 8`), `bilinearRank (aftTensorTPrime F n) ≤ 2 * n`. -/
theorem aft11_cubic_le_two_n_for_le_eight (F : Type*) [Field F] :
    bilinearRank (aftTensorTPrime F 8) = 14 ∧
    ∀ n : Nat, 2 ≤ n → n ≤ 8 → bilinearRank (aftTensorTPrime F n) ≤ 2 * n := by
  have hlog7 : Nat.log 2 7 = 2 := natLog2_eq_of_bounds (by decide) (by decide)
  have h8 : bilinearRank (aftTensorTPrime F 8) = 14 := by
    rw [(aft11_corollary_5_7 F (by omega : 2 ≤ 8)).1]
    change 3 * 8 - 2 * hammingWeight 7 - Nat.log 2 7 - 2 = 14
    rw [hlog7]
    decide
  refine ⟨h8, fun n hn hle => ?_⟩
  rw [(aft11_corollary_5_7 F hn).1]
  interval_cases n
  · have hl : Nat.log 2 1 = 0 := natLog2_eq_of_bounds (by decide) (by decide)
    change 3 * 2 - 2 * hammingWeight 1 - Nat.log 2 1 - 2 ≤ 2 * 2; rw [hl]; decide
  · have hl : Nat.log 2 2 = 1 := natLog2_eq_of_bounds (by decide) (by decide)
    change 3 * 3 - 2 * hammingWeight 2 - Nat.log 2 2 - 2 ≤ 2 * 3; rw [hl]; decide
  · have hl : Nat.log 2 3 = 1 := natLog2_eq_of_bounds (by decide) (by decide)
    change 3 * 4 - 2 * hammingWeight 3 - Nat.log 2 3 - 2 ≤ 2 * 4; rw [hl]; decide
  · have hl : Nat.log 2 4 = 2 := natLog2_eq_of_bounds (by decide) (by decide)
    change 3 * 5 - 2 * hammingWeight 4 - Nat.log 2 4 - 2 ≤ 2 * 5; rw [hl]; decide
  · have hl : Nat.log 2 5 = 2 := natLog2_eq_of_bounds (by decide) (by decide)
    change 3 * 6 - 2 * hammingWeight 5 - Nat.log 2 5 - 2 ≤ 2 * 6; rw [hl]; decide
  · have hl : Nat.log 2 6 = 2 := natLog2_eq_of_bounds (by decide) (by decide)
    change 3 * 7 - 2 * hammingWeight 6 - Nat.log 2 6 - 2 ≤ 2 * 7; rw [hl]; decide
  · change 3 * 8 - 2 * hammingWeight 7 - Nat.log 2 7 - 2 ≤ 2 * 8; rw [hlog7]; decide

/-- **Exact `2n` Crossover Above Threshold (`aft11_cubic_crossover_ge_nine`):**
Over **every** field `F` (arbitrary characteristic), `bilinearRank (aftTensorTPrime F 9) = 20 > 18`
and `2 * n < bilinearRank (aftTensorTPrime F n)` for **every** `n ≥ 9`. -/
theorem aft11_cubic_crossover_ge_nine (F : Type*) [Field F] :
    bilinearRank (aftTensorTPrime F 9) = 20 ∧
    ∀ n : Nat, 9 ≤ n → 2 * n < bilinearRank (aftTensorTPrime F n) := by
  have hlog8 : Nat.log 2 8 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
  have h9 : bilinearRank (aftTensorTPrime F 9) = 20 := by
    rw [(aft11_corollary_5_7 F (by omega : 2 ≤ 9)).1]
    change 3 * 9 - 2 * hammingWeight 8 - Nat.log 2 8 - 2 = 20
    rw [hlog8]
    decide
  refine ⟨h9, fun n hn => ?_⟩
  by_cases hsmall : n ≤ 16
  · rw [(aft11_corollary_5_7 F (by omega : 2 ≤ n)).1]
    interval_cases n
    · change 2 * 9 < 3 * 9 - 2 * hammingWeight 8 - Nat.log 2 8 - 2; rw [hlog8]; decide
    · have hl : Nat.log 2 9 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 10 < 3 * 10 - 2 * hammingWeight 9 - Nat.log 2 9 - 2; rw [hl]; decide
    · have hl : Nat.log 2 10 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 11 < 3 * 11 - 2 * hammingWeight 10 - Nat.log 2 10 - 2; rw [hl]; decide
    · have hl : Nat.log 2 11 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 12 < 3 * 12 - 2 * hammingWeight 11 - Nat.log 2 11 - 2; rw [hl]; decide
    · have hl : Nat.log 2 12 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 13 < 3 * 13 - 2 * hammingWeight 12 - Nat.log 2 12 - 2; rw [hl]; decide
    · have hl : Nat.log 2 13 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 14 < 3 * 14 - 2 * hammingWeight 13 - Nat.log 2 13 - 2; rw [hl]; decide
    · have hl : Nat.log 2 14 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 15 < 3 * 15 - 2 * hammingWeight 14 - Nat.log 2 14 - 2; rw [hl]; decide
    · have hl : Nat.log 2 15 = 3 := natLog2_eq_of_bounds (by decide) (by decide)
      change 2 * 16 < 3 * 16 - 2 * hammingWeight 15 - Nat.log 2 15 - 2; rw [hl]; decide
  · have hge17 : 17 ≤ n := by omega
    have hlo := (aft11_corollary_5_7 F (by omega : 2 ≤ n)).2.1
    have hlog4 : 4 ≤ Nat.log 2 (n - 1) := by
      rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)]
      omega
    have hpow_le : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    have h3k : 3 * Nat.log 2 (n - 1) + 4 ≤ 2 ^ Nat.log 2 (n - 1) :=
      three_mul_add_four_le_two_pow hlog4
    omega

/-! ## Section 3: Permutation Tensors, Group Tensors, Representation Theory, & Interpolation (§6) -/

/-- An order-`d` tensor `T : TensorD F d ι` is a **permutation tensor** (`AFT '11 Definition 6.1`)
if every entry lies in `{0, 1}` and every generalized row (fixing all coordinates except one axis
`j₀ : Fin d`) contains a unique `1`. -/
def IsPermutationTensorD {F : Type*} [Zero F] [One F] {d : Nat} {ι : Fin d → Type*}
    (T : TensorD F d ι) : Prop :=
  (∀ x, T x = 0 ∨ T x = 1) ∧
  ∀ (x : ∀ j : Fin d, ι j) (j₀ : Fin d), ∃! a : ι j₀, T (Function.update x j₀ a) = 1

/-- Ordered product `g 0 * g 1 * ⋯ * g (d - 1)` of a `d`-tuple in an arbitrary monoid `G`. -/
def listProd {G : Type*} [Monoid G] : ∀ {d : Nat}, (Fin d → G) → G
  | 0, _ => 1
  | _ + 1, g => g 0 * listProd (fun j => g j.succ)

/-- Monoid homomorphisms commute with `listProd`. -/
theorem listProd_map {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) :
    ∀ {d : Nat} (g : Fin d → G), f (listProd g) = listProd (fun j => f (g j))
  | 0, _ => map_one f
  | _ + 1, g => by
      simp only [listProd, map_mul]
      rw [listProd_map f (fun j => g j.succ)]

/-- `listProd` of the all-ones tuple is `1`. -/
theorem listProd_const_one {G : Type*} [Monoid G] :
    ∀ (d : Nat), listProd (fun (_ : Fin d) => (1 : G)) = 1
  | 0 => rfl
  | d + 1 => by simp [listProd, listProd_const_one d]

/-- Updating a single coordinate `j₀` inside `listProd` factors as `L * a * R`. -/
theorem listProd_update {G : Type*} [Monoid G] :
    ∀ {d : Nat} (g : Fin d → G) (j₀ : Fin d),
      ∃ L R : G, ∀ a : G, listProd (Function.update g j₀ a) = L * a * R
  | 0, _, j₀ => j₀.elim0
  | d + 1, g, j₀ => by
      refine Fin.cases ?_ ?_ j₀
      · refine ⟨1, listProd (fun j => g j.succ), fun a => ?_⟩
        simp only [listProd, Function.update_self, one_mul]
        have hf : (fun j : Fin d => Function.update g 0 a j.succ) = (fun j : Fin d => g j.succ) :=
          funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) a g
        rw [hf]
      · intro j'
        obtain ⟨L', R', hLR⟩ := listProd_update (fun j : Fin d => g j.succ) j'
        refine ⟨g 0 * L', R', fun a => ?_⟩
        simp only [listProd, Function.update_of_ne (Fin.succ_ne_zero j').symm]
        have hupd : (fun j : Fin d => Function.update g j'.succ a j.succ) =
            Function.update (fun j : Fin d => g j.succ) j' a := by
          funext j
          by_cases hj : j = j'
          · subst hj; simp
          · have hne : j.succ ≠ j'.succ := fun h => hj (Fin.succ_injective _ h)
            simp [hj, hne]
        rw [hupd, hLR a, ← mul_assoc, ← mul_assoc]

/-- Setting coordinates `0, 1` to `a, b` and all remaining coordinates to `1` yields `listProd = a * b`. -/
theorem listProd_two_rest_one {G : Type*} [Monoid G] {d : Nat} (hd : 2 ≤ d) (a b : G) :
    listProd (fun j : Fin d => if j.1 = 0 then a else if j.1 = 1 then b else 1) = a * b := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [listProd, listProd]
  have h0 : ((0 : Fin (d' + 2)).1 = 0) := rfl
  have h11 : ((0 : Fin (d' + 1)).succ.1 = 1) := rfl
  have h1ne : (1 : Nat) ≠ 0 := Nat.one_ne_zero
  have htail : (fun j : Fin d' =>
      if j.succ.succ.1 = 0 then a else if j.succ.succ.1 = 1 then b else (1 : G)) =
      fun _ => (1 : G) := by
    funext j; simp
  simp only [h0, h11, h1ne, ↓reduceIte]
  rw [htail, listProd_const_one, mul_one]

/-- `listProd` on a dependent product commutes with coordinate evaluation. -/
theorem listProd_pi {κ : Type*} {G : κ → Type*} [∀ k, Monoid (G k)] :
    ∀ {d : Nat} (g : Fin d → ∀ k, G k) (k : κ),
      listProd g k = listProd (fun j => g j k)
  | 0, _, _ => rfl
  | _ + 1, g, k => by
      simp only [listProd, Pi.mul_apply]
      rw [listProd_pi (fun j => g j.succ) k]

/-- `listProd` on a binary product `G₁ × G₂` splits componentwise. -/
theorem listProd_prod {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] :
    ∀ {d : Nat} (g : Fin d → G₁ × G₂),
      listProd g = (listProd (fun j => (g j).1), listProd (fun j => (g j).2))
  | 0, _ => rfl
  | _ + 1, g => by
      simp only [listProd]
      rw [listProd_prod (fun j => g j.succ)]
      rfl

/-- Order-`d` **group tensor** `T_G^d : G^d → F` (`AFT '11 Definition 6.3`):
`groupTensorD F G d (g_1, ..., g_d) = 1` iff `g_1 ⋯ g_d = 1_G`, else `0`. -/
def groupTensorD (F : Type*) [Zero F] [One F] (G : Type*) [Group G] [DecidableEq G] (d : Nat) :
    TensorD F d (fun _ => G) :=
  fun g => if listProd g = 1 then 1 else 0

/-- Every group tensor `groupTensorD F G d` is a permutation tensor over any field `F`. -/
theorem groupTensorD_isPermutation (F : Type*) [Field F] (G : Type*) [Group G] [DecidableEq G]
    (d : Nat) :
    IsPermutationTensorD (groupTensorD F G d) := by
  constructor
  · intro g; unfold groupTensorD; split_ifs <;> simp
  · intro g j₀
    obtain ⟨L, R, hLR⟩ := listProd_update g j₀
    refine ⟨L⁻¹ * R⁻¹, ?_, ?_⟩
    · simp only [groupTensorD, hLR]
      have h1 : L * (L⁻¹ * R⁻¹) * R = 1 := by group
      rw [h1]; simp
    · intro a ha
      simp only [groupTensorD, hLR] at ha
      have h1 : L * a * R = 1 := by
        by_contra hne
        simp [hne] at ha
      have h2 : a = L⁻¹ * R⁻¹ := by
        calc
          a = L⁻¹ * (L * a * R) * R⁻¹ := by group
          _ = L⁻¹ * 1 * R⁻¹ := by rw [h1]
          _ = L⁻¹ * R⁻¹ := by group
      exact h2

/-- Explicit order-`d` cyclic group tensor `T_{ℤ_n}^d : (Fin d → Fin n) → F`:
`1` iff `(∑ j, (x j).1) % n = 0`, else `0`. -/
def cyclicGroupTensorD (F : Type*) [Zero F] [One F] (n d : Nat) :
    TensorD F d (fun _ => Fin n) :=
  fun x => if (∑ j : Fin d, (x j).1) % n = 0 then 1 else 0

/-- Explicit order-3 cyclic group tensor `T_{ℤ_n}^3 : Tensor3 F n n n`. -/
def cyclicGroupTensor3 (F : Type*) [Zero F] [One F] (n : Nat) : Tensor3 F n n n :=
  fun i j k => if (i.1 + j.1 + k.1) % n = 0 then 1 else 0

/-- `listProd` in `Multiplicative (ZMod n)` equals `Multiplicative.ofAdd` of the sum in `ZMod n`. -/
private theorem listProd_mult_zmod {n : Nat} :
    ∀ {d : Nat} (g : Fin d → Multiplicative (ZMod n)),
      listProd g = Multiplicative.ofAdd (∑ j : Fin d, Multiplicative.toAdd (g j))
  | 0, _ => rfl
  | _ + 1, g => by
      rw [listProd, listProd_mult_zmod (fun j => g j.succ), Fin.sum_univ_succ]
      rfl

/-- Explicit equivalence `Fin n ≃ ZMod n` for `[NeZero n]`. -/
private def finEquivZMod (n : Nat) [NeZero n] : Fin n ≃ ZMod n where
  toFun := fun i => (i.1 : ZMod n)
  invFun := fun z => ⟨z.val, z.val_lt⟩
  left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv := fun z => ZMod.natCast_zmod_val z

/-- Exact reindexing identification between `cyclicGroupTensorD F n d` and
`groupTensorD F (Multiplicative (ZMod n)) d` for `n ≥ 1`. -/
theorem cyclicGroupTensorD_eq_reindex_zmod (F : Type*) [Zero F] [One F] {n : Nat} [NeZero n]
    (d : Nat) :
    cyclicGroupTensorD F n d =
      reindexTensorD (fun _ : Fin d => (finEquivZMod n).trans Multiplicative.ofAdd)
        (groupTensorD F (Multiplicative (ZMod n)) d) := by
  funext x
  simp only [cyclicGroupTensorD, reindexTensorD, groupTensorD, listProd_mult_zmod,
    Equiv.trans_apply]
  have hsum : (∑ j : Fin d,
      Multiplicative.toAdd (Multiplicative.ofAdd (finEquivZMod n (x j)))) =
      ((∑ j : Fin d, (x j).1 : Nat) : ZMod n) := by
    rw [Nat.cast_sum]
    rfl
  have hiff :
      Multiplicative.ofAdd (∑ j : Fin d,
        Multiplicative.toAdd (Multiplicative.ofAdd (finEquivZMod n (x j)))) = 1 ↔
      (∑ j : Fin d, (x j).1) % n = 0 := by
    rw [hsum]
    change ((∑ j : Fin d, (x j).1 : Nat) : ZMod n) = 0 ↔ _
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  exact if_congr hiff.symm rfl rfl

/-- `cyclicGroupTensorD F n d` is a permutation tensor for every `1 ≤ n` and every field `F`. -/
theorem cyclicGroupTensorD_isPermutation (F : Type*) [Field F] {n : Nat} (hn : 1 ≤ n) (d : Nat) :
    IsPermutationTensorD (cyclicGroupTensorD F n d) := by
  have : NeZero n := ⟨by omega⟩
  rw [cyclicGroupTensorD_eq_reindex_zmod F d]
  let e : Fin n ≃ Multiplicative (ZMod n) :=
    (finEquivZMod n).trans Multiplicative.ofAdd
  have hp := groupTensorD_isPermutation F (Multiplicative (ZMod n)) d
  constructor
  · intro x; exact hp.1 _
  · intro x j₀
    obtain ⟨b, hb, huniq⟩ := hp.2 (fun j => e (x j)) j₀
    refine ⟨e.symm b, ?_, ?_⟩
    · have hupd : (fun j => e (Function.update x j₀ (e.symm b) j)) =
          Function.update (fun j => e (x j)) j₀ b := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      change groupTensorD F (Multiplicative (ZMod n)) d
        (fun j => e (Function.update x j₀ (e.symm b) j)) = 1
      rw [hupd]
      exact hb
    · intro a ha
      have hupd : (fun j => e (Function.update x j₀ a j)) =
          Function.update (fun j => e (x j)) j₀ (e a) := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      change groupTensorD F (Multiplicative (ZMod n)) d
        (fun j => e (Function.update x j₀ a j)) = 1 at ha
      rw [hupd] at ha
      have hea : e a = b := huniq (e a) ha
      rw [← hea, Equiv.symm_apply_apply]

/-- Order-3 rank identification:
`orderDTensorRank (cyclicGroupTensorD F n 3) = bilinearRank (cyclicGroupTensor3 F n)`. -/
theorem orderDTensorRank_cyclicGroupTensor3 (F : Type*) [CommSemiring F] (n : Nat) :
    orderDTensorRank (cyclicGroupTensorD F n 3) = bilinearRank (cyclicGroupTensor3 F n) := by
  rw [← orderDTensorRank_toTensorD_eq_bilinearRank]
  let e : ∀ j : Fin 3, Fin n ≃ Fin (![n, n, n] j)
    | ⟨0, _⟩ => Equiv.refl _
    | ⟨1, _⟩ => Equiv.refl _
    | ⟨2, _⟩ => Equiv.refl _
  have hEq : cyclicGroupTensorD F n 3 = reindexTensorD e (toTensorD (cyclicGroupTensor3 F n)) := by
    funext x
    simp only [cyclicGroupTensorD, reindexTensorD, toTensorD, cyclicGroupTensor3,
      Fin.sum_univ_three, e]
    rfl
  rw [hEq, orderDTensorRank_reindexTensorD]

/-- **Unconditional Group-Tensor Rank Lower Bound (`groupTensorD_rank_ge_card`, AFT '11 §6):**
For every field `F`, finite group `G`, and `2 ≤ d`,
`Fintype.card G ≤ orderDTensorRank (groupTensorD F G d)`. -/
theorem groupTensorD_rank_ge_card (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] {d : Nat} (hd : 2 ≤ d) :
    Fintype.card G ≤ orderDTensorRank (groupTensorD F G d) := by
  rw [le_orderDTensorRank_iff]
  intro r hr
  obtain ⟨D⟩ := hr
  let M : Matrix G G F := fun a b =>
    groupTensorD F G d (fun j : Fin d => if j.1 = 0 then a else if j.1 = 1 then b else 1)
  have hM_perm : ∀ a b : G, M a b = if a * b = 1 then 1 else 0 := fun a b => by
    simp only [M, groupTensorD, listProd_two_rest_one hd]
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext a
    have hrow := congrFun hx a⁻¹
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    simp_rw [hM_perm] at hrow
    rw [Finset.sum_eq_single a] at hrow
    · simpa [inv_mul_cancel] using hrow
    · intro b _ hne
      have hne1 : a⁻¹ * b ≠ 1 := fun h => hne (by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * 1 := by rw [h]
          _ = a := mul_one a)
      simp [hne1]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hM_rank : M.rank = Fintype.card G := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hM_inj, Module.finrank_pi]
  let j0 : Fin d := ⟨0, by omega⟩
  let j1 : Fin d := ⟨1, by omega⟩
  let tailSet : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => 2 ≤ j.1)
  let U : Matrix G (Fin r) F := fun a t =>
    (D.coeff t * ∏ j ∈ tailSet, D.factors t j 1) * D.factors t j0 a
  let V : Matrix (Fin r) G F := fun t b => D.factors t j1 b
  have hM_eq : M = U * V := by
    ext a b
    simp only [M, U, V]
    rw [D.decomp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsplit :
        (∏ j : Fin d, D.factors t j (if j.1 = 0 then a else if j.1 = 1 then b else 1)) =
        D.factors t j0 a * (D.factors t j1 b * ∏ j ∈ tailSet, D.factors t j 1) := by
      have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
      have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
      rw [← Finset.mul_prod_erase _ _ hj1_mem]
      have hset : (Finset.univ.erase j0).erase j1 = tailSet := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, tailSet, Finset.mem_filter,
          true_and]
        constructor
        · rintro ⟨h1, h0⟩
          have h0' : j.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have h1' : j.1 ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        · intro h2
          exact ⟨fun h => by have := congrArg Fin.val h; simp [j1] at this; omega,
                 fun h => by have := congrArg Fin.val h; simp [j0] at this; omega⟩
      rw [hset]
      have h0v : (if j0.1 = 0 then a else if j0.1 = 1 then b else (1 : G)) = a := by simp [j0]
      have h1v : (if j1.1 = 0 then a else if j1.1 = 1 then b else (1 : G)) = b := by simp [j1]
      rw [h0v, h1v]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hne0 : j.1 ≠ 0 := by omega
      have hne1 : j.1 ≠ 1 := by omega
      simp [hne0, hne1]
    rw [hsplit]
    ring
  rw [← hM_rank, hM_eq]
  have hU_le : U.rank ≤ r := by
    rw [Matrix.rank]
    exact (LinearMap.finrank_range_le U.mulVecLin).trans (by simp)
  exact (Matrix.rank_mul_le_left U V).trans hU_le

/-- Path-sum expansion of an ordered product of `d + 1` square matrices `listProd A r c`. -/
private theorem listProd_matrix_entry {F : Type*} [CommSemiring F] {m : Nat} :
    ∀ (d : Nat) (A : Fin (d + 1) → Matrix (Fin m) (Fin m) F) (r c : Fin m),
      listProd A r c =
        ∑ k : Fin d → Fin m,
          ∏ j : Fin (d + 1),
            A j (if hj : j.1 = 0 then r else k ⟨j.1 - 1, by have := j.2; omega⟩)
                (if hj : j.1 < d then k ⟨j.1, hj⟩ else c)
  | 0, A, r, c => by
      simp [listProd]
  | d + 1, A, r, c => by
      change (A 0 * listProd (fun j : Fin (d + 1) => A j.succ)) r c = _
      rw [Matrix.mul_apply]
      simp_rw [listProd_matrix_entry d (fun j : Fin (d + 1) => A j.succ)]
      have hcons :
          (∑ k : Fin (d + 1) → Fin m,
            ∏ j : Fin (d + 2),
              A j (if hj : j.1 = 0 then r else k ⟨j.1 - 1, by have := j.2; omega⟩)
                  (if hj : j.1 < d + 1 then k ⟨j.1, hj⟩ else c)) =
          ∑ p : Fin m × (Fin d → Fin m),
            A 0 r p.1 *
              ∏ j : Fin (d + 1),
                A j.succ (if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by have := j.2; omega⟩)
                         (if hj : j.1 < d then p.2 ⟨j.1, hj⟩ else c) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fin.prod_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.val_zero, ↓reduceDIte, Nat.zero_lt_succ]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        congr 1
        · by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceDIte]
            exact @Fin.cons_zero d (fun _ => Fin m) p.1 p.2
          · simp only [hj0, ↓reduceDIte]
            have hseq : (⟨j.1, by have := j.2; omega⟩ : Fin (d + 1)) =
                Fin.succ ⟨j.1 - 1, by have := j.2; omega⟩ := Fin.ext (by simp; omega)
            rw [hseq, Fin.cons_succ]
        · by_cases hlt : j.1 < d
          · have hlt' : j.1 + 1 < d + 1 := by omega
            simp only [hlt, hlt', ↓reduceDIte]
            have hseq : (⟨j.1 + 1, hlt'⟩ : Fin (d + 1)) = Fin.succ ⟨j.1, hlt⟩ := rfl
            rw [hseq, Fin.cons_succ]
          · have hlt' : ¬ (j.1 + 1 < d + 1) := by omega
            simp [hlt, hlt']
      rw [hcons, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]

/-- A **complete system of matrix representations** of a finite group `G` over a field `F`
(`AFT '11 Theorem 6.4`), recording `numIrreps` representations `rep i` of dimensions `dim i`,
coprime characteristic `(Fintype.card G : F) ≠ 0`, column orthogonality at `1_G`, and the
Wedderburn dimension-square sum `∑ (dim i)^2 = |G|`. -/
structure CompleteRepSystem (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] where
  -- Number of irreducible representations `c`.
  numIrreps : Nat
  -- Dimensions `dim i = dim ρ_i` for `i : Fin c`.
  dim : Fin numIrreps → Nat
  -- Matrix group homomorphisms `ρ_i : G →* Matrix (Fin (dim i)) (Fin (dim i)) F`.
  rep : ∀ i : Fin numIrreps, G →* Matrix (Fin (dim i)) (Fin (dim i)) F
  -- Characteristic of `F` does not divide `|G|`.
  card_ne_zero : (Fintype.card G : F) ≠ 0
  -- Column orthogonality at the identity element `1_G`.
  orthog_id : ∀ g : G,
    ∑ i : Fin numIrreps, (dim i : F) * (rep i g).trace =
      if g = 1 then (Fintype.card G : F) else 0
  -- Dimension-square identity `∑ (dim ρ_i)^2 = |G|`.
  sum_dim_sq : ∑ i : Fin numIrreps, (dim i) ^ 2 = Fintype.card G

/-- Character tensor `T_ρ^d(g_1, ..., g_d) := tr(ρ(g_1 ⋯ g_d))` associated to a matrix
representation `ρ : G →* Matrix (Fin m) (Fin m) F`. -/
def charTensorD (F : Type*) [CommSemiring F] (G : Type*) [Monoid G] (d m : Nat)
    (ρ : G →* Matrix (Fin m) (Fin m) F) : TensorD F d (fun _ => G) :=
  fun g => (ρ (listProd g)).trace

/-- **Character-Tensor Rank Upper Bound (`charTensorD_rank_le_dim_pow`, AFT '11 Theorem 6.5):**
For every matrix representation `ρ : G →* Matrix (Fin m) (Fin m) F` and `1 ≤ d`,
`orderDTensorRank (charTensorD F G d m ρ) ≤ m ^ d`. -/
theorem charTensorD_rank_le_dim_pow {F : Type*} [CommSemiring F] {G : Type*} [Monoid G]
    [Fintype G] {d m : Nat} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin m) (Fin m) F) :
    orderDTensorRank (charTensorD F G d m ρ) ≤ m ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [orderDTensorRank_le_iff]
  let idxType := Fin m × (Fin d' → Fin m)
  have hcard : Fintype.card idxType = m ^ (d' + 1) := by
    simp [idxType, Fintype.card_prod, Fintype.card_fin, pow_succ']
  let e : idxType ≃ Fin (m ^ (d' + 1)) := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨fun _ => 1,
    fun t j a =>
      let p := e.symm t
      ρ a (if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by have := j.2; omega⟩)
          (if hj : j.1 < d' then p.2 ⟨j.1, hj⟩ else p.1),
    fun g => ?_⟩⟩
  simp only [charTensorD, one_mul, listProd_map]
  rw [Equiv.sum_comp e.symm (fun p : idxType =>
    ∏ j : Fin (d' + 1),
      ρ (g j) (if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by have := j.2; omega⟩)
              (if hj : j.1 < d' then p.2 ⟨j.1, hj⟩ else p.1))]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact listProd_matrix_entry d' (fun j => ρ (g j)) r r

/-- Power-sum inequality in exact `Nat` arithmetic (`AFT '11 Theorem 6.5`):
for any finite family `a : ι → Nat` and `2 ≤ d`, `(∑ i ∈ s, (a i)^d)^2 ≤ (∑ i ∈ s, (a i)^2)^d`. -/
theorem sum_pow_sq_le_sum_sq_pow {ι : Type*} (s : Finset ι) (a : ι → Nat) {d : Nat}
    (hd : 2 ≤ d) :
    (∑ i ∈ s, (a i) ^ d) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) ^ d := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image s a hs
    set M := a i₀
    set N := ∑ i ∈ s, (a i) ^ 2
    have hM2_le : M ^ 2 ≤ N :=
      Finset.single_le_sum (f := fun i => (a i) ^ 2) (fun _ _ => Nat.zero_le _) hi₀_mem
    have hsum_le : ∑ i ∈ s, (a i) ^ d ≤ N * M ^ (d - 2) := by
      calc
        ∑ i ∈ s, (a i) ^ d
            = ∑ i ∈ s, (a i) ^ 2 * (a i) ^ (d - 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← pow_add, show 2 + (d - 2) = d by omega]
        _ ≤ ∑ i ∈ s, (a i) ^ 2 * M ^ (d - 2) := by
              refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
              exact Nat.pow_le_pow_left (hi₀_max i hi) (d - 2)
        _ = N * M ^ (d - 2) := by rw [← Finset.sum_mul]
    calc
      (∑ i ∈ s, (a i) ^ d) ^ 2
          ≤ (N * M ^ (d - 2)) ^ 2 := Nat.pow_le_pow_left hsum_le 2
      _ = N ^ 2 * (M ^ 2) ^ (d - 2) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (d - 2) 2]
      _ ≤ N ^ 2 * N ^ (d - 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM2_le (d - 2))
      _ = N ^ d := by rw [← pow_add, show 2 + (d - 2) = d by omega]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- **AFT '11 Theorem 6.5 (`aft11_theorem_6_5_rep_rank`):**
Given any finite group `G`, order `2 ≤ d`, and complete representation system
`sys : CompleteRepSystem F G` over a field `F`, the group tensor satisfies:
1. `Fintype.card G ≤ orderDTensorRank (groupTensorD F G d)`,
2. `orderDTensorRank (groupTensorD F G d) ≤ ∑ i, (sys.dim i) ^ d`,
3. `(∑ i, (sys.dim i) ^ d) ^ 2 ≤ (Fintype.card G) ^ d` (exact integer form of `≤ |G|^{d/2}`). -/
theorem aft11_theorem_6_5_rep_rank {F : Type*} [Field F] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {d : Nat} (hd : 2 ≤ d) (sys : CompleteRepSystem F G) :
    Fintype.card G ≤ orderDTensorRank (groupTensorD F G d) ∧
    orderDTensorRank (groupTensorD F G d) ≤ ∑ i : Fin sys.numIrreps, (sys.dim i) ^ d ∧
    (∑ i : Fin sys.numIrreps, (sys.dim i) ^ d) ^ 2 ≤ (Fintype.card G) ^ d := by
  have hlb := groupTensorD_rank_ge_card F G hd
  have hpow : (∑ i : Fin sys.numIrreps, (sys.dim i) ^ d) ^ 2 ≤ (Fintype.card G) ^ d := by
    rw [← sys.sum_dim_sq]
    exact sum_pow_sq_le_sum_sq_pow Finset.univ sys.dim hd
  have hdecomp : groupTensorD F G d = fun g =>
      ∑ i : Fin sys.numIrreps,
        ((sys.dim i : F) * (Fintype.card G : F)⁻¹) *
          charTensorD F G d (sys.dim i) (sys.rep i) g := by
    funext g
    simp only [groupTensorD, charTensorD]
    have horth := sys.orthog_id (listProd g)
    have hsum :
        (∑ i : Fin sys.numIrreps,
          (sys.dim i : F) * (Fintype.card G : F)⁻¹ * (sys.rep i (listProd g)).trace) =
        (Fintype.card G : F)⁻¹ *
          ∑ i : Fin sys.numIrreps, (sys.dim i : F) * (sys.rep i (listProd g)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, horth]
    split_ifs
    · exact (inv_mul_cancel₀ sys.card_ne_zero).symm
    · simp
  have hub : orderDTensorRank (groupTensorD F G d) ≤ ∑ i : Fin sys.numIrreps, (sys.dim i) ^ d := by
    rw [hdecomp]
    calc
      orderDTensorRank (fun g => ∑ i : Fin sys.numIrreps,
          ((sys.dim i : F) * (Fintype.card G : F)⁻¹) *
            charTensorD F G d (sys.dim i) (sys.rep i) g)
          ≤ ∑ i : Fin sys.numIrreps,
              orderDTensorRank (fun g => ((sys.dim i : F) * (Fintype.card G : F)⁻¹) *
                charTensorD F G d (sys.dim i) (sys.rep i) g) :=
            orderDTensorRank_sum_le Finset.univ _
      _ ≤ ∑ i : Fin sys.numIrreps,
              orderDTensorRank (charTensorD F G d (sys.dim i) (sys.rep i)) :=
            Finset.sum_le_sum fun i _ => orderDTensorRank_smul_le _ _
      _ ≤ ∑ i : Fin sys.numIrreps, (sys.dim i) ^ d :=
            Finset.sum_le_sum fun i _ => charTensorD_rank_le_dim_pow (by omega) (sys.rep i)
  exact ⟨hlb, hub, hpow⟩

/-- **Abelian Exactness Corollary of AFT '11 Theorem 6.5 (`aft11_theorem_6_5_abelian_exact`):**
When every irreducible representation in `sys` has dimension `1` (the abelian case),
`orderDTensorRank (groupTensorD F G d) = Fintype.card G`. -/
theorem aft11_theorem_6_5_abelian_exact {F : Type*} [Field F] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {d : Nat} (hd : 2 ≤ d) (sys : CompleteRepSystem F G)
    (h1 : ∀ i : Fin sys.numIrreps, sys.dim i = 1) :
    orderDTensorRank (groupTensorD F G d) = Fintype.card G := by
  obtain ⟨hlb, hub, _⟩ := aft11_theorem_6_5_rep_rank hd sys
  have hsum_eq : ∑ i : Fin sys.numIrreps, (sys.dim i) ^ d = Fintype.card G := by
    rw [← sys.sum_dim_sq]
    refine Finset.sum_congr rfl fun i _ => by rw [h1 i]; simp
  rw [hsum_eq] at hub
  exact le_antisymm hub hlb

/-- Explicit complete 1-dimensional representation system for the cyclic group
`Multiplicative (ZMod n)` over any field `F` with `(n : F) ≠ 0` and a primitive `n`-th root of
unity `ω`. -/
def cyclicCompleteRepSystem {F : Type*} [Field F] {n : Nat} [NeZero n]
    (hcard : (n : F) ≠ 0) (ω : F) (hω : IsPrimitiveRoot ω n) :
    CompleteRepSystem F (Multiplicative (ZMod n)) where
  numIrreps := n
  dim := fun _ => 1
  rep := fun i =>
    { toFun := fun g => Matrix.of fun _ _ => ω ^ (i.1 * (Multiplicative.toAdd g).val)
      map_one' := by
        ext r c
        have hr : r = 0 := Subsingleton.elim _ _
        have hc : c = 0 := Subsingleton.elim _ _
        subst hr; subst hc
        simp
      map_mul' := fun g h => by
        ext r c
        have hr : r = 0 := Subsingleton.elim _ _
        have hc : c = 0 := Subsingleton.elim _ _
        subst hr; subst hc
        simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.of_apply, toAdd_mul, ZMod.val_add]
        have hpow_mod : ∀ a : Nat, ω ^ (i.1 * (a % n)) = ω ^ (i.1 * a) := by
          intro a
          have hdiv : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
          have h1 : ω ^ (i.1 * (n * (a / n))) = 1 := by
            rw [show i.1 * (n * (a / n)) = n * (i.1 * (a / n)) by ring, pow_mul, hω.pow_eq_one,
              one_pow]
          calc
            ω ^ (i.1 * (a % n))
                = 1 * ω ^ (i.1 * (a % n)) := (one_mul _).symm
            _ = ω ^ (i.1 * (n * (a / n))) * ω ^ (i.1 * (a % n)) := by rw [h1]
            _ = ω ^ (i.1 * (n * (a / n) + a % n)) := by rw [Nat.mul_add, pow_add]
            _ = ω ^ (i.1 * a) := by rw [← hdiv]
        rw [hpow_mod, Nat.mul_add, pow_add] }
  card_ne_zero := by
    have hcardG : Fintype.card (Multiplicative (ZMod n)) = n := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcardG]; exact hcard
  orthog_id := fun g => by
    simp only [Nat.cast_one, one_mul, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, Matrix.diag,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    have hcardG : (Fintype.card (Multiplicative (ZMod n)) : F) = (n : F) := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcardG]
    by_cases hg : g = 1
    · subst hg
      simp
    · simp only [hg, ↓reduceIte]
      set a : Nat := (Multiplicative.toAdd g).val
      have ha_pos : 0 < a := by
        have hne0 : Multiplicative.toAdd g ≠ 0 := fun h0 => hg (Multiplicative.toAdd.injective (by
          simpa using h0))
        exact Nat.pos_of_ne_zero fun h => hne0 ((ZMod.val_eq_zero _).mp h)
      have ha_lt : a < n := ZMod.val_lt _
      have hωa_ne : ω ^ a ≠ 1 := hω.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt ha_pos) ha_lt
      have hsum : (∑ i : Fin n, ω ^ (i.1 * a)) = ∑ i ∈ Finset.range n, (ω ^ a) ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ (k * a))]
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.mul_comm, pow_mul]
      rw [hsum]
      have hgeom := geom_sum_mul (ω ^ a) n
      rw [← pow_mul, Nat.mul_comm a n, pow_mul, hω.pow_eq_one, one_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωa_ne)
  sum_dim_sq := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    simp

/-- **Exact Cyclic Group-Tensor Rank Under Roots of Unity
(`cyclicGroupTensorD_rank_eq_of_primitiveRoot`, AFT '11 Theorem 6.5):**
For every `n ≥ 1`, `d ≥ 2`, and field `F` with `(n : F) ≠ 0` containing a primitive `n`-th root of
unity `ω`, `orderDTensorRank (cyclicGroupTensorD F n d) = n`. -/
theorem cyclicGroupTensorD_rank_eq_of_primitiveRoot {F : Type*} [Field F] {n d : Nat}
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hcard : (n : F) ≠ 0) (ω : F) (hω : IsPrimitiveRoot ω n) :
    orderDTensorRank (cyclicGroupTensorD F n d) = n := by
  have : NeZero n := ⟨by omega⟩
  rw [cyclicGroupTensorD_eq_reindex_zmod F d, orderDTensorRank_reindexTensorD]
  have h := aft11_theorem_6_5_abelian_exact hd (cyclicCompleteRepSystem hcard ω hω) (fun _ => rfl)
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card] at h
  exact h

/-- Integer 2-dimensional standard representation of the non-abelian symmetric group
`S_3 = Equiv.Perm (Fin 3)` via `L * P(g) * R` on `{(x, y, z) : x + y + z = 0}`. -/
def s3StdRepInt (g : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  let L : Matrix (Fin 2) (Fin 3) ℤ := ![![1, 0, 0], ![1, 1, 0]]
  let P : Matrix (Fin 3) (Fin 2) ℤ := ![![1, 0], ![-1, 1], ![0, -1]]
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if g j = i then 1 else 0
  L * M * P

/-- `s3StdRepInt 1 = 1` (verified by `decide`). -/
private theorem s3StdRepInt_one : s3StdRepInt 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `s3StdRepInt (g * h) = s3StdRepInt g * s3StdRepInt h` for all `g, h ∈ S_3` (by `decide`). -/
private theorem s3StdRepInt_mul (g h : Equiv.Perm (Fin 3)) :
    s3StdRepInt (g * h) = s3StdRepInt g * s3StdRepInt h := by
  revert g h; decide

/-- Integer column orthogonality identity for `S_3`:
`1 + sign(g) + 2 * tr(s3StdRepInt g) = 6 * [g = 1]` (verified by `decide`). -/
private theorem s3_orthog_int (g : Equiv.Perm (Fin 3)) :
    (1 : ℤ) + (Equiv.Perm.sign g : ℤ) + 2 * (s3StdRepInt g).trace = if g = 1 then 6 else 0 := by
  revert g; decide

/-- Trivial 1D matrix representation of `S_3` over `F`. -/
private def s3TrivRep (F : Type*) [Field F] : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) F where
  toFun := fun _ => 1
  map_one' := rfl
  map_mul' := fun _ _ => (mul_one 1).symm

/-- Sign 1D matrix representation of `S_3` over `F`. -/
private def s3SignRep (F : Type*) [Field F] : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) F where
  toFun := fun g => Matrix.of fun _ _ => ((Equiv.Perm.sign g : ℤ) : F)
  map_one' := by
    ext r c; fin_cases r; fin_cases c; simp
  map_mul' := fun g h => by
    ext r c; fin_cases r; fin_cases c
    simp [Matrix.mul_apply, map_mul]

/-- Standard 2D matrix representation of `S_3` over `F`. -/
private def s3StdRep (F : Type*) [Field F] : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) F where
  toFun := fun g => Matrix.of fun r c => ((s3StdRepInt g r c : ℤ) : F)
  map_one' := by
    ext r c
    have h := congrFun (congrFun s3StdRepInt_one r) c
    simp only [Matrix.of_apply, h, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' := fun g h => by
    ext r c
    have hm := congrFun (congrFun (s3StdRepInt_mul g h) r) c
    simp only [Matrix.of_apply, hm, Matrix.mul_apply]
    push_cast
    rfl

/-- Explicit complete representation system for the non-abelian symmetric group
`S_3 = Equiv.Perm (Fin 3)` (dimensions `1, 1, 2`) over **every** field `F` with `(6 : F) ≠ 0`. -/
def s3CompleteRepSystem (F : Type*) [Field F] (h6 : (6 : F) ≠ 0) :
    CompleteRepSystem F (Equiv.Perm (Fin 3)) where
  numIrreps := 3
  dim := ![1, 1, 2]
  rep := fun i =>
    match i with
    | ⟨0, _⟩ => s3TrivRep F
    | ⟨1, _⟩ => s3SignRep F
    | ⟨2, _⟩ => s3StdRep F
  card_ne_zero := by
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [hcard]; exact h6
  orthog_id := fun g => by
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [hcard, Fin.sum_univ_three]
    have hZ := congrArg (Int.cast (R := F)) (s3_orthog_int g)
    have htr0 : (s3TrivRep F g).trace = 1 := by simp [s3TrivRep, Matrix.trace]
    have htr1 : (s3SignRep F g).trace = ((Equiv.Perm.sign g : ℤ) : F) := by
      simp [s3SignRep, Matrix.trace]
    have htr2 : (s3StdRep F g).trace = ((s3StdRepInt g).trace : F) := by
      simp [s3StdRep, Matrix.trace, Fin.sum_univ_two]
    have h0 : ((![1, 1, 2] : Fin 3 → Nat) 0 : F) = 1 := by simp
    have h1 : ((![1, 1, 2] : Fin 3 → Nat) 1 : F) = 1 := by simp
    have h2 : ((![1, 1, 2] : Fin 3 → Nat) 2 : F) = 2 := by
      change ((2 : Nat) : F) = 2; norm_num
    rw [h0, h1, h2]
    change (1 : F) * (s3TrivRep F g).trace + (1 : F) * (s3SignRep F g).trace +
        (2 : F) * (s3StdRep F g).trace = if g = 1 then ((6 : Nat) : F) else 0
    rw [htr0, htr1, htr2, one_mul, one_mul]
    simpa only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
      apply_ite (Int.cast (R := F)), Int.cast_zero, Nat.cast_ofNat] using hZ
  sum_dim_sq := by decide

/-- **Concrete Non-Abelian Instantiation of AFT '11 Theorem 6.5 (`s3_groupTensorD_rank_bounds`):**
Over every field `F` with `(6 : F) ≠ 0` and every `2 ≤ d`, the non-abelian `S_3` group tensor
satisfies `6 ≤ rk_F(T_{S_3}^d) ≤ 2 + 2^d` and `(2 + 2^d)^2 ≤ 6^d` (at `d = 3`: `6 ≤ rk ≤ 10`). -/
theorem s3_groupTensorD_rank_bounds (F : Type*) [Field F] (h6 : (6 : F) ≠ 0) {d : Nat}
    (hd : 2 ≤ d) :
    6 ≤ orderDTensorRank (groupTensorD F (Equiv.Perm (Fin 3)) d) ∧
    orderDTensorRank (groupTensorD F (Equiv.Perm (Fin 3)) d) ≤ 2 + 2 ^ d ∧
    (2 + 2 ^ d) ^ 2 ≤ 6 ^ d := by
  have h := aft11_theorem_6_5_rep_rank hd (s3CompleteRepSystem F h6)
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hsum : (∑ i : Fin (s3CompleteRepSystem F h6).numIrreps,
      ((s3CompleteRepSystem F h6).dim i) ^ d) = 2 + 2 ^ d := by
    change ∑ i : Fin 3, (![1, 1, 2] : Fin 3 → Nat) i ^ d = 2 + 2 ^ d
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    change 1 + 1 + 2 ^ d = 2 + 2 ^ d
    omega
  rw [hcard, hsum] at h
  exact h

/-- **AFT '11 Proposition 6.7 (`aft11_prop_6_7_interpolation`):**
Over any field `F` admitting `d * (n - 1) + 1` distinct evaluation points
`α : Fin (d * (n - 1) + 1) → F`, every sum-convolution tensor
`T(x) = c (∑ j : Fin d, (x j).1)` (`1 ≤ d`, `1 ≤ n`) has
`orderDTensorRank T ≤ d * (n - 1) + 1` (proved via Vandermonde matrix inversion). -/
theorem aft11_prop_6_7_interpolation {F : Type*} [Field F] {d n : Nat} (_hd : 1 ≤ d) (hn : 1 ≤ n)
    (c : Nat → F) (α : Fin (d * (n - 1) + 1) → F) (hα : Function.Injective α) :
    orderDTensorRank (fun x : Fin d → Fin n => c (∑ j : Fin d, (x j).1)) ≤
      d * (n - 1) + 1 := by
  let D := d * (n - 1)
  let V : Matrix (Fin (D + 1)) (Fin (D + 1)) F := Matrix.vandermonde α
  have hV_det : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV_det
  let A : Matrix (Fin (D + 1)) (Fin (D + 1)) F := V⁻¹
  have hAV : A * V = 1 := Matrix.nonsing_inv_mul V hV_unit
  rw [orderDTensorRank_le_iff]
  refine ⟨⟨fun l => ∑ m : Fin (D + 1), c m.1 * A m l,
    fun l _ a => (α l) ^ a.1,
    fun x => ?_⟩⟩
  have hsum_le : ∑ j : Fin d, (x j).1 ≤ D := by
    calc
      ∑ j : Fin d, (x j).1 ≤ ∑ _j : Fin d, (n - 1) :=
        Finset.sum_le_sum fun j _ => by have := (x j).2; omega
      _ = d * (n - 1) := by simp
  let s : Fin (D + 1) := ⟨∑ j : Fin d, (x j).1, by omega⟩
  have hprod : ∀ l : Fin (D + 1), (∏ j : Fin d, (α l) ^ (x j).1) = V l s := by
    intro l
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [hprod]
  calc
    c (∑ j : Fin d, (x j).1)
        = ∑ m : Fin (D + 1), c m.1 * (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) F) m s := by
          rw [Finset.sum_eq_single s]
          · simp [s]
          · intro m _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ s) h
    _ = ∑ m : Fin (D + 1), c m.1 * (A * V) m s := by rw [hAV]
    _ = ∑ m : Fin (D + 1), ∑ l : Fin (D + 1), c m.1 * A m l * V l s := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : Fin (D + 1), ∑ m : Fin (D + 1), c m.1 * A m l * V l s := Finset.sum_comm
    _ = ∑ l : Fin (D + 1), (∑ m : Fin (D + 1), c m.1 * A m l) * V l s := by
          refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm

/-- **AFT '11 Corollary 6.8 (`aft11_cor_6_8_cyclic_interpolation`):**
Over any field `F` admitting an injection `α : Fin (d * (n - 1) + 1) → F` (for instance, every
infinite field or every finite field of size `≥ d * (n - 1) + 1`),
`orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * (n - 1) + 1`. -/
theorem aft11_cor_6_8_cyclic_interpolation {F : Type*} [Field F] {d n : Nat}
    (hd : 1 ≤ d) (hn : 1 ≤ n)
    (α : Fin (d * (n - 1) + 1) → F) (hα : Function.Injective α) :
    orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * (n - 1) + 1 :=
  aft11_prop_6_7_interpolation hd hn (fun m => if m % n = 0 then 1 else 0) α hα

/-- Lift an order-`d` tensor `T` over `F` along a ring homomorphism `f : F →+* K`. -/
def liftTensorD {F K : Type*} {d : Nat} {ι : Fin d → Type*}
    (f : F → K) (T : TensorD F d ι) : TensorD K d ι :=
  fun x => f (T x)

/-- Bilinear contraction `∑ r, ∑ c, w r * (listProd A) r c * u c` of a product of `d' + 1` matrices
splits into `m ^ d'` rank-1 product terms. -/
private theorem vec_mul_listProd_mul_vec {F : Type*} [CommSemiring F] {m : Nat}
    (d' : Nat) (A : Fin (d' + 1) → Matrix (Fin m) (Fin m) F) (w u : Fin m → F) :
    ∑ r : Fin m, ∑ c : Fin m, w r * (listProd A r c) * u c =
      ∑ k : Fin d' → Fin m,
        ∏ j : Fin (d' + 1),
          if hd0 : d' = 0 then
            ∑ r : Fin m, ∑ c : Fin m, w r * A j r c * u c
          else if hj0 : j.1 = 0 then
            ∑ r : Fin m, w r * A j r (k ⟨0, by omega⟩)
          else if hjl : j.1 < d' then
            A j (k ⟨j.1 - 1, by omega⟩) (k ⟨j.1, hjl⟩)
          else
            ∑ c : Fin m, A j (k ⟨d' - 1, by omega⟩) c * u c := by
  cases d' with
  | zero =>
      simp [listProd]
  | succ d'' =>
      simp_rw [listProd_matrix_entry (d'' + 1) A]
      have hcomm :
          (∑ r : Fin m, ∑ c : Fin m,
            w r * (∑ k : Fin (d'' + 1) → Fin m,
              ∏ j : Fin (d'' + 2),
                A j (if hj : j.1 = 0 then r else k ⟨j.1 - 1, by have := j.2; omega⟩)
                    (if hj : j.1 < d'' + 1 then k ⟨j.1, hj⟩ else c)) * u c) =
          ∑ k : Fin (d'' + 1) → Fin m,
            ∑ r : Fin m, ∑ c : Fin m,
              w r * (∏ j : Fin (d'' + 2),
                A j (if hj : j.1 = 0 then r else k ⟨j.1 - 1, by have := j.2; omega⟩)
                    (if hj : j.1 < d'' + 1 then k ⟨j.1, hj⟩ else c)) * u c := by
        calc
          _ = ∑ r : Fin m, ∑ k : Fin (d'' + 1) → Fin m, ∑ c : Fin m,
                w r * (∏ j : Fin (d'' + 2),
                  A j (if hj : j.1 = 0 then r else k ⟨j.1 - 1, by have := j.2; omega⟩)
                      (if hj : j.1 < d'' + 1 then k ⟨j.1, hj⟩ else c)) * u c := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [← Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = _ := Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne0 : d'' + 1 ≠ 0 := Nat.succ_ne_zero d''
      -- Factor out `j = 0` and `j = Fin.last (d'' + 1)` on both sides.
      have hL : ∀ r c : Fin m,
          (∏ j : Fin (d'' + 2),
            A j (if hj : j.1 = 0 then r else k ⟨j.1 - 1, by have := j.2; omega⟩)
                (if hj : j.1 < d'' + 1 then k ⟨j.1, hj⟩ else c)) =
          A 0 r (k ⟨0, Nat.succ_pos d''⟩) *
            (∏ j : Fin d'', A j.castSucc.succ (k j.castSucc) (k j.succ)) *
            A (Fin.last (d'' + 1)) (k ⟨d'', by omega⟩) c := by
        intro r c
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, ← mul_assoc]
        simp only [Fin.val_zero, ↓reduceDIte, Nat.zero_lt_succ, Fin.succ_last, Fin.val_last,
          Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, lt_irrefl, Nat.succ_sub_one]
        congr 1; congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : j.1 + 1 < d'' + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        rfl
      have hR :
          (∏ j : Fin (d'' + 2),
            if hd0 : d'' + 1 = 0 then ∑ r : Fin m, ∑ c : Fin m, w r * A j r c * u c
            else if hj0 : j.1 = 0 then ∑ r : Fin m, w r * A j r (k ⟨0, by omega⟩)
            else if hjl : j.1 < d'' + 1 then A j (k ⟨j.1 - 1, by omega⟩) (k ⟨j.1, hjl⟩)
            else ∑ c : Fin m, A j (k ⟨d'' + 1 - 1, by omega⟩) c * u c) =
          (∑ r : Fin m, w r * A 0 r (k ⟨0, Nat.succ_pos d''⟩)) *
            (∏ j : Fin d'', A j.castSucc.succ (k j.castSucc) (k j.succ)) *
            (∑ c : Fin m, A (Fin.last (d'' + 1)) (k ⟨d'', by omega⟩) c * u c) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, ← mul_assoc]
        simp only [hne0, ↓reduceDIte, Fin.val_zero, Fin.succ_last, Fin.val_last, Fin.val_succ,
          Fin.val_castSucc, Nat.succ_ne_zero, lt_irrefl, Nat.succ_sub_one]
        congr 1; congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : j.1 + 1 < d'' + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        rfl
      simp_rw [hL]
      rw [hR]
      set midProd : F := ∏ j : Fin d'', A j.castSucc.succ (k j.castSucc) (k j.succ)
      calc
        ∑ r : Fin m, ∑ c : Fin m,
            w r * (A 0 r (k ⟨0, Nat.succ_pos d''⟩) * midProd *
              A (Fin.last (d'' + 1)) (k ⟨d'', by omega⟩) c) * u c
            = ∑ r : Fin m, (w r * A 0 r (k ⟨0, Nat.succ_pos d''⟩) * midProd) *
                ∑ c : Fin m, A (Fin.last (d'' + 1)) (k ⟨d'', by omega⟩) c * u c := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = (∑ r : Fin m, w r * A 0 r (k ⟨0, Nat.succ_pos d''⟩)) * midProd *
              (∑ c : Fin m, A (Fin.last (d'' + 1)) (k ⟨d'', by omega⟩) c * u c) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Existence of an `F`-linear retraction `φ : K →ₗ[F] F` satisfying `φ 1 = 1` for any field
extension `Algebra F K`. -/
private theorem exists_linear_retraction_one (F K : Type*) [Field F] [Field K] [Algebra F K] :
    ∃ φ : K →ₗ[F] F, φ 1 = 1 := by
  let S : Submodule F K := Submodule.span F {(1 : K)}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  let eS : F ≃ₗ[F] S := LinearEquiv.toSpanNonzeroSingleton F K (1 : K) one_ne_zero
  let projS : K →ₗ[F] S := Submodule.projectionOnto S W hW
  refine ⟨eS.symm.toLinearMap.comp projS, ?_⟩
  have h1mem : (1 : K) ∈ S := Submodule.subset_span (Set.mem_singleton 1)
  have hproj1 : projS 1 = ⟨1, h1mem⟩ := Submodule.projectionOnto_apply_left hW ⟨1, h1mem⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj1]
  have he1 : eS 1 = ⟨1, h1mem⟩ := by
    apply Subtype.ext
    change (1 : F) • (1 : K) = 1
    exact one_smul F 1
  rw [← he1, LinearEquiv.symm_apply_apply]

/-- **AFT '11 Lemma 6.10 (`aft11_lemma_6_10_field_extension`):**
For any finite field extension `Algebra F K` (`[FiniteDimensional F K]`), `1 ≤ d`, and order-`d`
tensor `T : TensorD F d ι`,
`orderDTensorRank T ≤ (Module.finrank F K) ^ (d - 1) * orderDTensorRank (liftTensorD (algebraMap F K) T)`. -/
theorem aft11_lemma_6_10_field_extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {d : Nat} (hd : 1 ≤ d) {ι : Fin d → Type*} [∀ j, Fintype (ι j)]
    (T : TensorD F d ι) :
    orderDTensorRank T ≤
      (Module.finrank F K) ^ (d - 1) * orderDTensorRank (liftTensorD (algebraMap F K) T) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set m := Module.finrank F K
  let b : Module.Basis (Fin m) F K := Module.finBasis F K
  obtain ⟨φ, hφ1⟩ := exists_linear_retraction_one F K
  have hφ_alg : ∀ r : F, φ (algebraMap F K r) = r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  let mulMat : K →* Matrix (Fin m) (Fin m) F :=
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul F K)).toMonoidHom
  let w : Fin m → F := fun r => φ (b r)
  let u : Fin m → F := fun c => b.repr 1 c
  have hφ_eval : ∀ z : K, φ z = ∑ r : Fin m, ∑ c : Fin m, w r * mulMat z r c * u c := by
    intro z
    have hmul : z = z * 1 := (mul_one z).symm
    have h1 : (1 : K) = ∑ c : Fin m, u c • b c := (b.sum_repr 1).symm
    have hz : z = ∑ r : Fin m, (∑ c : Fin m, mulMat z r c * u c) • b r := by
      conv_lhs => rw [hmul, h1, Finset.mul_sum]
      have hstep : ∀ c : Fin m, z * (u c • b c) = ∑ r : Fin m, (mulMat z r c * u c) • b r := by
        intro c
        rw [mul_smul_comm]
        have hcol : z * b c = ∑ r : Fin m, mulMat z r c • b r := by
          have hdef : ∀ r : Fin m, mulMat z r c = b.repr (z * b c) r := fun r => by
            change LinearMap.toMatrix b b (Algebra.lmul F K z) r c = _
            rw [LinearMap.toMatrix_apply]
            rfl
          simp_rw [hdef]
          exact (b.sum_repr (z * b c)).symm
        rw [hcol, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_comm]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_smul]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by dsimp only [w]; ring
  -- Now transfer a minimal `K`-decomposition of `liftTensorD` to an `F`-decomposition.
  obtain ⟨D⟩ := hasTensorDDecomp_orderDTensorRank (liftTensorD (algebraMap F K) T)
  set rK := orderDTensorRank (liftTensorD (algebraMap F K) T)
  have hT_sum : T = fun x =>
      ∑ t : Fin rK,
        φ (listProd (fun j : Fin (d' + 1) =>
          (if j.1 = 0 then D.coeff t else 1) * D.factors t j (x j))) := by
    funext x
    rw [← hφ_alg (T x), show algebraMap F K (T x) = liftTensorD (algebraMap F K) T x from rfl,
      D.decomp x, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hprod_eq : ∀ {n : Nat} (f : Fin n → K), listProd f = ∏ j : Fin n, f j := by
      intro n f
      induction n with
      | zero => simp [listProd]
      | succ n ih => rw [listProd, Fin.prod_univ_succ, ih]
    rw [hprod_eq, Finset.prod_mul_distrib, Fin.prod_univ_succ]
    simp
  rw [hT_sum]
  calc
    orderDTensorRank (fun x => ∑ t : Fin rK,
        φ (listProd (fun j : Fin (d' + 1) =>
          (if j.1 = 0 then D.coeff t else 1) * D.factors t j (x j))))
        ≤ ∑ t : Fin rK, orderDTensorRank (fun x =>
            φ (listProd (fun j : Fin (d' + 1) =>
              (if j.1 = 0 then D.coeff t else 1) * D.factors t j (x j)))) :=
          orderDTensorRank_sum_le Finset.univ _
    _ ≤ ∑ _t : Fin rK, m ^ d' := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [orderDTensorRank_le_iff]
          let e : (Fin d' → Fin m) ≃ Fin (m ^ d') :=
            Fintype.equivFinOfCardEq (by simp)
          refine ⟨⟨fun _ => 1,
            fun s j a =>
              let k := e.symm s
              let Mj := mulMat ((if j.1 = 0 then D.coeff t else 1) * D.factors t j a)
              if hd0 : d' = 0 then ∑ r : Fin m, ∑ c : Fin m, w r * Mj r c * u c
              else if hj0 : j.1 = 0 then ∑ r : Fin m, w r * Mj r (k ⟨0, by omega⟩)
              else if hjl : j.1 < d' then Mj (k ⟨j.1 - 1, by omega⟩) (k ⟨j.1, hjl⟩)
              else ∑ c : Fin m, Mj (k ⟨d' - 1, by omega⟩) c * u c,
            fun x => ?_⟩⟩
          simp only [one_mul]
          rw [hφ_eval, listProd_map, vec_mul_listProd_mul_vec]
          exact (Equiv.sum_comp e.symm _).symm
    _ = m ^ d' * rK := by simp [Nat.mul_comm]

/-- Product-of-cyclic rank upper bound over a large field (`AFT '11 Corollary F.3`):
if `F` has `max_i (d * (n i - 1) + 1)` distinct points, then the group tensor of
`∀ i : Fin k, Multiplicative (ZMod (n i))` has rank at most `∏ i, (d * (n i - 1) + 1)`. -/
private theorem groupTensorD_pi_zmod_rank_le {F : Type*} [Field F] {d : Nat} (hd : 1 ≤ d) :
    ∀ (k : Nat) (n : Fin k → Nat) [∀ i, NeZero (n i)],
      (∀ i : Fin k, ∃ α : Fin (d * (n i - 1) + 1) → F, Function.Injective α) →
      orderDTensorRank
        (groupTensorD F (∀ i : Fin k, Multiplicative (ZMod (n i))) d) ≤
        ∏ i : Fin k, (d * (n i - 1) + 1)
  | 0, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [orderDTensorRank_le_iff]
      refine ⟨⟨fun _ => 1, fun _ _ _ => 1, fun g => ?_⟩⟩
      have h1 : listProd g = 1 := Subsingleton.elim _ _
      simp [groupTensorD, h1]
  | k + 1, n, hn, hα => by
      let G0 := Multiplicative (ZMod (n 0))
      let Grest := ∀ i : Fin k, Multiplicative (ZMod (n i.succ))
      let eProd : (∀ i : Fin (k + 1), Multiplicative (ZMod (n i))) ≃ G0 × Grest :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      have hEq :
          groupTensorD F (∀ i : Fin (k + 1), Multiplicative (ZMod (n i))) d =
          reindexTensorD (fun _ : Fin d => eProd)
            (kronTensorD (groupTensorD F G0 d) (groupTensorD F Grest d)) := by
        funext g
        simp only [groupTensorD, reindexTensorD, kronTensorD, eProd, Equiv.coe_fn_mk]
        have hiff : listProd g = 1 ↔
            listProd (fun j => g j 0) = 1 ∧
              listProd (fun (j : Fin d) (i : Fin k) => g j i.succ) = 1 := by
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · have h0 := congrFun h 0
              rwa [listProd_pi] at h0
            · funext i
              have hi := congrFun h i.succ
              rw [listProd_pi] at hi ⊢
              exact hi
          · rintro ⟨h0, hrest⟩
            funext i
            rw [listProd_pi]
            refine Fin.cases ?_ ?_ i
            · exact h0
            · intro i'
              have hi := congrFun hrest i'
              rwa [listProd_pi] at hi
        by_cases h : listProd g = 1
        · obtain ⟨h0, hr⟩ := hiff.mp h
          simp [h, h0, hr]
        · simp only [h, ↓reduceIte]
          by_cases h0 : listProd (fun j => g j 0) = 1
          · have hr : listProd (fun (j : Fin d) (i : Fin k) => g j i.succ) ≠ 1 :=
              fun hr => h (hiff.mpr ⟨h0, hr⟩)
            simp [h0, hr]
          · simp [h0]
      rw [hEq, orderDTensorRank_reindexTensorD, Fin.prod_univ_succ]
      have hkron := orderDTensorRank_kron_le (groupTensorD F G0 d) (groupTensorD F Grest d)
      have h0_le : orderDTensorRank (groupTensorD F G0 d) ≤ d * (n 0 - 1) + 1 := by
        obtain ⟨α0, hα0⟩ := hα 0
        have hre := cyclicGroupTensorD_eq_reindex_zmod F (n := n 0) d
        have hcyc := aft11_cor_6_8_cyclic_interpolation hd (NeZero.pos (n 0)) α0 hα0
        rwa [hre, orderDTensorRank_reindexTensorD] at hcyc
      have hrest_le :=
        @groupTensorD_pi_zmod_rank_le F _ d hd k (fun i => n i.succ) (fun i => hn i.succ)
          (fun i => hα i.succ)
      exact hkron.trans (Nat.mul_le_mul h0_le hrest_le)

/-- **AFT '11 Corollary 6.9 (`aft11_cor_6_9_abelian_large_field`, exact interpolation threshold):**
For every finite abelian group `G`, order `1 ≤ d`, and field `F` containing at least
`d * (|G| - 1) + 1` distinct elements (including every infinite field),
`orderDTensorRank (groupTensorD F G d) ≤ Fintype.card G * d ^ (Nat.log 2 (Fintype.card G))`. -/
theorem aft11_cor_6_9_abelian_large_field {F : Type*} [Field F] {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {d : Nat} (hd : 1 ≤ d)
    (α : Fin (d * (Fintype.card G - 1) + 1) → F) (hα : Function.Injective α) :
    orderDTensorRank (groupTensorD F G d) ≤
      Fintype.card G * d ^ (Nat.log 2 (Fintype.card G)) := by
  classical
  obtain ⟨ι, hι, n, hn_gt1, ⟨eG⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let _ : Fintype ι := hι
  let k := Fintype.card ι
  let eι : ι ≃ Fin k := Fintype.equivFin ι
  let n' : Fin k → Nat := fun i => n (eι.symm i)
  have hn'_gt1 : ∀ i : Fin k, 1 < n' i := fun i => hn_gt1 (eι.symm i)
  have _ : ∀ i : Fin k, NeZero (n' i) := fun i => ⟨by have := hn'_gt1 i; omega⟩
  have _ : ∀ i : ι, NeZero (n i) := fun i => ⟨by have := hn_gt1 i; omega⟩
  have hheq : ∀ {α : Type} {P : α → Type} (f : ∀ a, P a) {a b : α}, a = b → f a ≍ f b := by
    rintro _ _ _ _ _ rfl; exact HEq.rfl
  let ePi : (∀ i : ι, Multiplicative (ZMod (n i))) ≃*
      (∀ i : Fin k, Multiplicative (ZMod (n' i))) :=
    { toFun := fun f i => f (eι.symm i)
      invFun := fun f i =>
        cast (congrArg (fun j => Multiplicative (ZMod (n j))) (eι.symm_apply_apply i)) (f (eι i))
      left_inv := fun f => funext fun i =>
        eq_of_heq ((cast_heq _ _).trans (hheq f (eι.symm_apply_apply i)))
      right_inv := fun f => funext fun i =>
        eq_of_heq ((cast_heq _ _).trans (hheq f (eι.apply_symm_apply i)))
      map_mul' := fun _ _ => rfl }
  let eFull : G ≃* (∀ i : Fin k, Multiplicative (ZMod (n' i))) := eG.trans ePi
  have hcardG : Fintype.card G = ∏ i : Fin k, n' i := by
    rw [Fintype.card_congr eFull.toEquiv, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hre : groupTensorD F G d =
      reindexTensorD (fun _ : Fin d => eFull.toEquiv)
        (groupTensorD F (∀ i : Fin k, Multiplicative (ZMod (n' i))) d) := by
    funext g
    simp only [groupTensorD, reindexTensorD]
    have hiff : listProd g = 1 ↔ listProd (fun j => eFull (g j)) = 1 := by
      have hmap : eFull (listProd g) = listProd (fun j => eFull (g j)) :=
        listProd_map eFull.toMonoidHom g
      rw [← hmap]
      exact (map_eq_one_iff eFull.toMonoidHom eFull.injective).symm
    exact if_congr hiff rfl rfl
  rw [hre, orderDTensorRank_reindexTensorD]
  have hn'_le_card : ∀ i : Fin k, n' i ≤ Fintype.card G := by
    intro i
    rw [hcardG]
    have hpos : ∀ j : Fin k, 1 ≤ n' j := fun j => by have := hn'_gt1 j; omega
    have h1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, n' j :=
      Finset.one_le_prod fun j _ => hpos j
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact Nat.le_mul_of_pos_right _ h1
  have hα_each : ∀ i : Fin k, ∃ αi : Fin (d * (n' i - 1) + 1) → F, Function.Injective αi := by
    intro i
    have hle : d * (n' i - 1) + 1 ≤ d * (Fintype.card G - 1) + 1 := by
      have := hn'_le_card i
      exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.sub_le_sub_right this 1)) 1
    refine ⟨fun t => α ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩,
      fun _ _ ht => Fin.ext (Fin.mk.inj (hα ht))⟩
  have hpi := groupTensorD_pi_zmod_rank_le hd k n' hα_each
  have hprod_le : ∏ i : Fin k, (d * (n' i - 1) + 1) ≤ (∏ i : Fin k, n' i) * d ^ k := by
    calc
      ∏ i : Fin k, (d * (n' i - 1) + 1)
          ≤ ∏ i : Fin k, (n' i * d) := by
            refine Finset.prod_le_prod fun i _ => ?_
            have hni : 1 ≤ n' i := by have := hn'_gt1 i; omega
            have hsub : d * (n' i - 1) + d = n' i * d := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
              exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left d hni)
            omega
      _ = (∏ i : Fin k, n' i) * d ^ k := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hk_le : k ≤ Nat.log 2 (Fintype.card G) := by
    have h2k : 2 ^ k ≤ Fintype.card G := by
      rw [hcardG]
      calc
        2 ^ k = ∏ _i : Fin k, 2 := by simp
        _ ≤ ∏ i : Fin k, n' i := Finset.prod_le_prod fun i _ => hn'_gt1 i
    have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h2k
  calc
    orderDTensorRank (groupTensorD F (∀ i : Fin k, Multiplicative (ZMod (n' i))) d)
        ≤ ∏ i : Fin k, (d * (n' i - 1) + 1) := hpi
    _ ≤ Fintype.card G * d ^ k := by rw [hcardG]; exact hprod_le
    _ ≤ Fintype.card G * d ^ (Nat.log 2 (Fintype.card G)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hk_le)

/-- Helper: every finite field `F` admits a finite field extension `K / F` of any positive degree
`m ≥ 1` with `Fintype.card K = (Fintype.card F) ^ m` and `Module.finrank F K = m`. -/
private theorem exists_finite_field_extension_of_degree (F : Type*) [Field F] [Fintype F]
    {m : Nat} (hm : 1 ≤ m) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (_ : FiniteDimensional F K),
      Module.finrank F K = m ∧ Fintype.card K = (Fintype.card F) ^ m := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists F
  have _ : CharP F p := hchar
  obtain ⟨r, hp, hcardF⟩ := FiniteField.card F p
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinF : Module.finrank (ZMod p) F = r := by
    have h1 := FiniteField.pow_finrank_eq_card p F
    rw [hcardF] at h1
    exact Nat.pow_right_injective hp.one_lt h1
  let K : Type := GaloisField p (r * m)
  have hrm : (r : Nat) * m ≠ 0 := Nat.mul_ne_zero r.ne_zero (by omega)
  have hfinK : Module.finrank (ZMod p) K = r * m := GaloisField.finrank p hrm
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    rw [hfinF, hfinK]; exact dvd_mul_right _ _
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := K) hdvd
  algebraize [f.toRingHom]
  have _ : Fintype K := Fintype.ofFinite K
  have hfinFK : Module.finrank F K = m := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F K
    rw [hfinF, hfinK] at hmul
    exact Nat.eq_of_mul_eq_mul_left r.pos hmul
  have hcardK : Fintype.card K = (Fintype.card F) ^ m := by
    rw [Module.card_eq_pow_finrank (K := F), hfinFK]
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hfinFK, hcardK⟩

/-- **AFT '11 Corollary 6.11 (`aft11_cor_6_11_abelian_any_field`, over EVERY field `F`):**
For **every** field `F` (finite or infinite, arbitrary characteristic), every finite abelian group
`G`, and every `1 ≤ d`:
`orderDTensorRank (groupTensorD F G d) ≤ |G| * d^(Nat.log 2 |G|) * (max 1 (Nat.clog 2 (d * (|G| - 1) + 1)))^(d - 1)`. -/
theorem aft11_cor_6_11_abelian_any_field (F : Type*) [Field F] {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {d : Nat} (hd : 1 ≤ d) :
    orderDTensorRank (groupTensorD F G d) ≤
      Fintype.card G * d ^ (Nat.log 2 (Fintype.card G)) *
        (max 1 (Nat.clog 2 (d * (Fintype.card G - 1) + 1))) ^ (d - 1) := by
  set M := d * (Fintype.card G - 1) + 1
  set deg := max 1 (Nat.clog 2 M)
  have hdeg_pos : 1 ≤ deg := le_max_left 1 _
  rcases fintypeOrInfinite F with hfin | hinf
  · obtain ⟨K, hFieldK, hFinK, hAlgK, hFDK, hfinFK, hcardK⟩ :=
      exists_finite_field_extension_of_degree F hdeg_pos
    let _ := hFieldK
    let _ := hFinK
    let _ := hAlgK
    let _ := hFDK
    have hlift : liftTensorD (algebraMap F K) (groupTensorD F G d) = groupTensorD K G d := by
      funext g
      simp only [liftTensorD, groupTensorD]
      split_ifs <;> simp
    have htrans := aft11_lemma_6_10_field_extension (F := F) (K := K) hd (groupTensorD F G d)
    rw [hlift, hfinFK] at htrans
    have hM_le_K : M ≤ Fintype.card K := by
      rw [hcardK]
      have h2_le_F : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hM_le_2deg : M ≤ 2 ^ deg :=
        (Nat.le_pow_clog (by decide : 1 < 2) M).trans
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 1 _))
      exact hM_le_2deg.trans (Nat.pow_le_pow_left h2_le_F deg)
    let eK : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
    let αK : Fin M → K := fun t => eK ⟨t.1, Nat.lt_of_lt_of_le t.2 hM_le_K⟩
    have hαK : Function.Injective αK := fun _ _ h => Fin.ext (Fin.mk.inj (eK.injective h))
    have hK_ub := aft11_cor_6_9_abelian_large_field (F := K) (G := G) hd αK hαK
    calc
      orderDTensorRank (groupTensorD F G d)
          ≤ deg ^ (d - 1) * orderDTensorRank (groupTensorD K G d) := htrans
      _ ≤ deg ^ (d - 1) * (Fintype.card G * d ^ (Nat.log 2 (Fintype.card G))) :=
            Nat.mul_le_mul_left _ hK_ub
      _ = Fintype.card G * d ^ (Nat.log 2 (Fintype.card G)) * deg ^ (d - 1) := Nat.mul_comm _ _
  · let emb : ℕ ↪ F := Infinite.natEmbedding F
    let α : Fin M → F := fun t => emb t.1
    have hα : Function.Injective α := fun t₁ t₂ h => Fin.ext (emb.injective h)
    have hub := aft11_cor_6_9_abelian_large_field (F := F) (G := G) hd α hα
    exact hub.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hdeg_pos))

/-- **AFT '11 Corollary 6.11 (Cyclic Specialization over EVERY Field `F`,
`aft11_cor_6_11_cyclic_any_field`):**
For every field `F`, `1 ≤ d`, and `1 ≤ n`,
`orderDTensorRank (cyclicGroupTensorD F n d) ≤ (d * (n - 1) + 1) * (max 1 (Nat.clog 2 (d * (n - 1) + 1))) ^ (d - 1)`. -/
theorem aft11_cor_6_11_cyclic_any_field (F : Type*) [Field F] {d n : Nat}
    (hd : 1 ≤ d) (hn : 1 ≤ n) :
    orderDTensorRank (cyclicGroupTensorD F n d) ≤
      (d * (n - 1) + 1) * (max 1 (Nat.clog 2 (d * (n - 1) + 1))) ^ (d - 1) := by
  set M := d * (n - 1) + 1
  set deg := max 1 (Nat.clog 2 M)
  have hdeg_pos : 1 ≤ deg := le_max_left 1 _
  rcases fintypeOrInfinite F with hfin | hinf
  · obtain ⟨K, hFieldK, hFinK, hAlgK, hFDK, hfinFK, hcardK⟩ :=
      exists_finite_field_extension_of_degree F hdeg_pos
    let _ := hFieldK
    let _ := hFinK
    let _ := hAlgK
    let _ := hFDK
    have hlift : liftTensorD (algebraMap F K) (cyclicGroupTensorD F n d) =
        cyclicGroupTensorD K n d := by
      funext x; simp only [liftTensorD, cyclicGroupTensorD]; split_ifs <;> simp
    have htrans := aft11_lemma_6_10_field_extension (F := F) (K := K) hd
      (cyclicGroupTensorD F n d)
    rw [hlift, hfinFK] at htrans
    have hM_le_K : M ≤ Fintype.card K := by
      rw [hcardK]
      have h2_le_F : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hM_le_2deg : M ≤ 2 ^ deg :=
        (Nat.le_pow_clog (by decide : 1 < 2) M).trans
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 1 _))
      exact hM_le_2deg.trans (Nat.pow_le_pow_left h2_le_F deg)
    let eK : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
    let αK : Fin M → K := fun t => eK ⟨t.1, Nat.lt_of_lt_of_le t.2 hM_le_K⟩
    have hαK : Function.Injective αK := fun _ _ h => Fin.ext (Fin.mk.inj (eK.injective h))
    have hK_ub := aft11_cor_6_8_cyclic_interpolation (F := K) hd hn αK hαK
    calc
      orderDTensorRank (cyclicGroupTensorD F n d)
          ≤ deg ^ (d - 1) * orderDTensorRank (cyclicGroupTensorD K n d) := htrans
      _ ≤ deg ^ (d - 1) * M := Nat.mul_le_mul_left _ hK_ub
      _ = M * deg ^ (d - 1) := Nat.mul_comm _ _
  · let emb : ℕ ↪ F := Infinite.natEmbedding F
    let α : Fin M → F := fun t => emb t.1
    have hα : Function.Injective α := fun t₁ t₂ h => Fin.ext (emb.injective h)
    have hub := aft11_cor_6_8_cyclic_interpolation (F := F) hd hn α hα
    exact hub.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hdeg_pos))

/-! ## Section 4: Monotone Tensor Rank Separation (AFT '11 §7, Theorem 7.3) -/

/-- A rank-`r` **monotone tensor decomposition** (`AFT '11 Definition 7.2`) over an ordered ring
or field `F`: all scalar weights and mode factor entries are nonnegative (`≥ 0`). -/
structure MonotoneTensorDDecomp (F : Type*) [CommSemiring F] [PartialOrder F] {d : Nat}
    {ι : Fin d → Type*} (T : TensorD F d ι) (r : Nat) extends TensorDDecomp F T r where
  -- Nonnegativity of scalar weights `coeff t ≥ 0`.
  coeff_nonneg : ∀ t : Fin r, 0 ≤ coeff t
  -- Nonnegativity of all mode factor coordinates `factors t j a ≥ 0`.
  factors_nonneg : ∀ (t : Fin r) (j : Fin d) (a : ι j), 0 ≤ factors t j a

/-- Predicate asserting that `T : TensorD F d ι` admits a rank-`r` monotone decomposition. -/
def HasMonotoneTensorDDecomp {F : Type*} [CommSemiring F] [PartialOrder F] {d : Nat}
    {ι : Fin d → Type*} (T : TensorD F d ι) (r : Nat) : Prop :=
  Nonempty (MonotoneTensorDDecomp F T r)

/-- Monotonicity of `HasMonotoneTensorDDecomp` in the rank bound `r` by zero-padding. -/
theorem HasMonotoneTensorDDecomp.mono {F : Type*} [CommSemiring F] [PartialOrder F]
    {d r₁ r₂ : Nat} {ι : Fin d → Type*} {T : TensorD F d ι}
    (h : HasMonotoneTensorDDecomp T r₁) (hle : r₁ ≤ r₂) :
    HasMonotoneTensorDDecomp T r₂ := by
  obtain ⟨D⟩ := h
  refine ⟨⟨⟨fun t => if ht : t.1 < r₁ then D.coeff ⟨t.1, ht⟩ else 0,
    fun t j a => if ht : t.1 < r₁ then D.factors ⟨t.1, ht⟩ j a else 0,
    fun x => ?_⟩,
    fun t => by dsimp only; split_ifs; exact D.coeff_nonneg _; exact le_refl 0,
    fun t j a => by dsimp only; split_ifs; exact D.factors_nonneg _ _ _; exact le_refl 0⟩⟩
  rw [D.decomp x]
  symm
  let f : Fin r₂ → F := fun t =>
    (if ht : t.1 < r₁ then D.coeff ⟨t.1, ht⟩ else 0) *
      ∏ j : Fin d, (if ht : t.1 < r₁ then D.factors ⟨t.1, ht⟩ j (x j) else 0)
  change ∑ t : Fin r₂, f t = _
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun t : Fin r₂ => t.1 < r₁)]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin r₂ => ¬ t.1 < r₁), f t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hnt : ¬ t.1 < r₁ := (Finset.mem_filter.mp ht).2
    simp [f, hnt]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun t : Fin r₁ => (⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩ : Fin r₂))
    ?_ ?_ ?_ ?_
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
  · intro t₁ _ t₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro t ht
    have hlt : t.1 < r₁ := (Finset.mem_filter.mp ht).2
    exact ⟨⟨t.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro t _; simp [f, t.2]

/-- Every nonnegative order-`d` tensor on finite index types has a finite monotone decomposition
of rank at most `Fintype.card (∀ j, ι j)`. -/
theorem exists_hasMonotoneTensorDDecomp {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : Nat} {ι : Fin d → Type*} [∀ j, Fintype (ι j)]
    (T : TensorD F d ι) (hT : ∀ x, 0 ≤ T x) :
    ∃ r : Nat, HasMonotoneTensorDDecomp T r := by
  classical
  let e : (∀ j, ι j) ≃ Fin (Fintype.card (∀ j, ι j)) := Fintype.equivFin _
  refine ⟨Fintype.card (∀ j, ι j), ⟨⟨⟨fun t => T (e.symm t),
    fun t j a => if a = e.symm t j then 1 else 0,
    fun x => ?_⟩,
    fun t => hT (e.symm t),
    fun t j a => by dsimp only; split_ifs; exact zero_le_one; exact le_refl 0⟩⟩⟩
  rw [Equiv.sum_comp e.symm (fun y : ∀ j, ι j =>
    T y * ∏ j : Fin d, if x j = y j then (1 : F) else 0)]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    have hdiff : ∃ j : Fin d, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hne (funext fun j => (hall j).symm)
    obtain ⟨j₀, hj₀⟩ := hdiff
    have hprod : (∏ j : Fin d, if x j = y j then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Exact **monotone tensor rank** `m-rank_F(T)` (`AFT '11 Definition 7.2`) for any nonnegative
order-`d` tensor over an ordered field `F`. -/
noncomputable def monotoneTensorDRank {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : Nat} {ι : Fin d → Type*} [∀ j, Fintype (ι j)]
    (T : TensorD F d ι) (hT : ∀ x, 0 ≤ T x) : Nat := by
  classical
  exact Nat.find (exists_hasMonotoneTensorDDecomp T hT)

/-- `monotoneTensorDRank T hT ≤ r ↔ HasMonotoneTensorDDecomp T r`. -/
theorem monotoneTensorDRank_le_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d r : Nat} {ι : Fin d → Type*} [∀ j, Fintype (ι j)]
    (T : TensorD F d ι) (hT : ∀ x, 0 ≤ T x) :
    monotoneTensorDRank T hT ≤ r ↔ HasMonotoneTensorDDecomp T r := by
  classical
  constructor
  · intro hle; exact (Nat.find_spec (exists_hasMonotoneTensorDDecomp T hT)).mono hle
  · intro h; exact Nat.find_min' (exists_hasMonotoneTensorDDecomp T hT) h

/-- `r ≤ monotoneTensorDRank T hT ↔ ∀ r', HasMonotoneTensorDDecomp T r' → r ≤ r'`. -/
theorem le_monotoneTensorDRank_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d r : Nat} {ι : Fin d → Type*} [∀ j, Fintype (ι j)]
    (T : TensorD F d ι) (hT : ∀ x, 0 ≤ T x) :
    r ≤ monotoneTensorDRank T hT ↔ ∀ r', HasMonotoneTensorDDecomp T r' → r ≤ r' := by
  classical
  constructor
  · intro h r' hr'; exact le_trans h ((monotoneTensorDRank_le_iff T hT).mpr hr')
  · intro h; exact h (monotoneTensorDRank T hT) (Nat.find_spec (exists_hasMonotoneTensorDDecomp T hT))

/-- Unrestricted rank never exceeds monotone rank: `orderDTensorRank T ≤ monotoneTensorDRank T hT`. -/
theorem orderDTensorRank_le_monotoneTensorDRank {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : Nat} {ι : Fin d → Type*} [∀ j, Fintype (ι j)]
    (T : TensorD F d ι) (hT : ∀ x, 0 ≤ T x) :
    orderDTensorRank T ≤ monotoneTensorDRank T hT := by
  classical
  obtain ⟨D⟩ := Nat.find_spec (exists_hasMonotoneTensorDDecomp T hT)
  rw [orderDTensorRank_le_iff]
  exact ⟨D.toTensorDDecomp⟩

/-- Every permutation tensor over an ordered field is pointwise nonnegative. -/
theorem nonneg_of_isPermutationTensorD {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : Nat} {ι : Fin d → Type*} {T : TensorD F d ι}
    (hperm : IsPermutationTensorD T) : ∀ x, 0 ≤ T x := fun x => by
  rcases hperm.1 x with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

/-- **Exact Monotone Rank of Every Permutation Tensor (`monotoneTensorDRank_eq_of_isPermutation`,
AFT '11 §7 / Appendix G):**
Over every ordered field `F`, every order-`d` permutation tensor `T : (Fin d → Fin n) → F`
(`1 ≤ d`, `1 ≤ n`) has exact monotone tensor rank `monotoneTensorDRank T hT = n ^ (d - 1)`. -/
theorem monotoneTensorDRank_eq_of_isPermutation {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d n : Nat} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (T : TensorD F d (fun _ => Fin n)) (hperm : IsPermutationTensorD T) :
    monotoneTensorDRank T (nonneg_of_isPermutationTensorD hperm) = n ^ (d - 1) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Support `S = {x | T x = 1}` has exact cardinality `n ^ d'`.
  let S : Finset (Fin (d' + 1) → Fin n) := Finset.univ.filter (fun x => T x = 1)
  have hS_card : S.card = n ^ d' := by
    have hbij : S.card = (Finset.univ : Finset (Fin d' → Fin n)).card := by
      refine Finset.card_bij (fun x _ => fun j : Fin d' => x j.succ) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : T x₁ = 1 := (Finset.mem_filter.mp hx₁).2
        have h2 : T x₂ = 1 := (Finset.mem_filter.mp hx₂).2
        have hupd : Function.update x₁ 0 (x₂ 0) = x₂ := by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp
          · intro j'
            rw [Function.update_of_ne (Fin.succ_ne_zero j')]
            exact congrFun heq j'
        obtain ⟨a, _, huniq⟩ := hperm.2 x₁ 0
        have ha1 : x₁ 0 = a := huniq (x₁ 0) (by simpa [Function.update_eq_self] using h1)
        have ha2 : x₂ 0 = a := huniq (x₂ 0) (by dsimp only; rwa [hupd])
        funext j
        refine Fin.cases ?_ ?_ j
        · exact ha1.trans ha2.symm
        · intro j'; exact congrFun heq j'
      · intro y _
        let y0 : Fin (d' + 1) → Fin n := Fin.cons ⟨0, hn⟩ y
        obtain ⟨a, ha, _⟩ := hperm.2 y0 0
        refine ⟨Function.update y0 0 a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
        funext j
        rw [Function.update_of_ne (Fin.succ_ne_zero j)]
        rfl
    simp [hbij]
  apply le_antisymm
  · -- Upper bound: sum of `|S| = n ^ d'` nonnegative basis rank-1 tensors.
    rw [monotoneTensorDRank_le_iff]
    let e : S ≃ Fin (n ^ d') := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])
    refine ⟨⟨⟨fun _ => 1,
      fun t j a => if a = (e.symm t).1 j then 1 else 0,
      fun x => ?_⟩,
      fun _ => zero_le_one,
      fun _ _ _ => by dsimp only; split_ifs; exact zero_le_one; exact le_refl 0⟩⟩
    simp only [one_mul]
    rw [Equiv.sum_comp e.symm (fun y : S => ∏ j : Fin (d' + 1), if x j = y.1 j then (1 : F) else 0)]
    rw [Finset.sum_coe_sort S (fun y : Fin (d' + 1) → Fin n =>
      ∏ j : Fin (d' + 1), if x j = y j then (1 : F) else 0)]
    rcases hperm.1 x with h0 | h1
    · rw [h0]
      symm
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy1 : T y = 1 := (Finset.mem_filter.mp hy).2
      have hne : x ≠ y := fun h => by rw [h, hy1] at h0; exact one_ne_zero h0
      have hdiff : ∃ j : Fin (d' + 1), x j ≠ y j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hdiff
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [h1, Finset.sum_eq_single x]
      · simp
      · intro y _ hne
        have hdiff : ∃ j : Fin (d' + 1), x j ≠ y j := by
          by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
        obtain ⟨j₀, hj₀⟩ := hdiff
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      · intro h; exact absurd hxS h
  · -- Lower bound: every simple tensor in a monotone decomposition covers at most one `x ∈ S`.
    rw [le_monotoneTensorDRank_iff]
    intro r hr
    obtain ⟨D⟩ := hr
    have hterm_nonneg : ∀ (t : Fin r) (x : Fin (d' + 1) → Fin n),
        0 ≤ D.coeff t * ∏ j : Fin (d' + 1), D.factors t j (x j) := fun t x =>
      mul_nonneg (D.coeff_nonneg t) (Finset.prod_nonneg fun j _ => D.factors_nonneg t j (x j))
    have hcover : ∀ x : S, ∃ t : Fin r,
        0 < D.coeff t * ∏ j : Fin (d' + 1), D.factors t j (x.1 j) := by
      intro x
      have hx1 : T x.1 = 1 := (Finset.mem_filter.mp x.2).2
      by_contra hall
      push Not at hall
      have hsum_le : ∑ t : Fin r, D.coeff t * ∏ j : Fin (d' + 1), D.factors t j (x.1 j) ≤ 0 :=
        Finset.sum_nonpos fun t _ => hall t
      rw [← D.decomp x.1, hx1] at hsum_le
      exact not_lt_of_ge hsum_le zero_lt_one
    choose f hf using hcover
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ hfeq
      by_contra hne
      have hne_val : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
      have hdiff : ∃ j₀ : Fin (d' + 1), x₁.1 j₀ ≠ x₂.1 j₀ := by
        by_contra hall; push Not at hall; exact hne_val (funext hall)
      obtain ⟨j₀, hj₀⟩ := hdiff
      set t := f x₁
      have ht1 : 0 < D.coeff t * ∏ j : Fin (d' + 1), D.factors t j (x₁.1 j) := hf x₁
      have ht2 : 0 < D.coeff t * ∏ j : Fin (d' + 1), D.factors t j (x₂.1 j) := by
        simpa [t, hfeq] using hf x₂
      have hc_pos : 0 < D.coeff t := by
        rcases eq_or_lt_of_le (D.coeff_nonneg t) with hc0 | hcpos
        · exfalso; rw [← hc0, zero_mul] at ht1; exact lt_irrefl 0 ht1
        · exact hcpos
      have hf1_pos : ∀ j : Fin (d' + 1), 0 < D.factors t j (x₁.1 j) := by
        intro j
        rcases eq_or_lt_of_le (D.factors_nonneg t j (x₁.1 j)) with h0 | hpos
        · exfalso
          have hp0 : (∏ j' : Fin (d' + 1), D.factors t j' (x₁.1 j')) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
          rw [hp0, mul_zero] at ht1
          exact lt_irrefl 0 ht1
        · exact hpos
      have hf2_j0_pos : 0 < D.factors t j₀ (x₂.1 j₀) := by
        rcases eq_or_lt_of_le (D.factors_nonneg t j₀ (x₂.1 j₀)) with h0 | hpos
        · exfalso
          have hp0 : (∏ j' : Fin (d' + 1), D.factors t j' (x₂.1 j')) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) h0.symm
          rw [hp0, mul_zero] at ht2
          exact lt_irrefl 0 ht2
        · exact hpos
      -- Construct hybrid entry `z = Function.update x₁.1 j₀ (x₂.1 j₀)`: same generalized row as `x₁`!
      let z : Fin (d' + 1) → Fin n := Function.update x₁.1 j₀ (x₂.1 j₀)
      have hz_zero : T z = 0 := by
        rcases hperm.1 z with hz0 | hz1
        · exact hz0
        · exfalso
          obtain ⟨a, _, huniq⟩ := hperm.2 x₁.1 j₀
          have hx1_1 : T x₁.1 = 1 := (Finset.mem_filter.mp x₁.2).2
          have ha1 : x₁.1 j₀ = a := huniq (x₁.1 j₀) (by simpa [Function.update_eq_self] using hx1_1)
          have ha2 : x₂.1 j₀ = a := huniq (x₂.1 j₀) hz1
          exact hj₀ (ha1.trans ha2.symm)
      have htz_pos : 0 < D.coeff t * ∏ j : Fin (d' + 1), D.factors t j (z j) := by
        refine mul_pos hc_pos (Finset.prod_pos fun j _ => ?_)
        by_cases hj : j = j₀
        · subst hj; simpa [z] using hf2_j0_pos
        · simpa [z, hj] using hf1_pos j
      have hTz_pos : 0 < T z := by
        rw [D.decomp z]
        have hle := Finset.single_le_sum (fun s _ => hterm_nonneg s z) (Finset.mem_univ t)
        exact lt_of_lt_of_le htz_pos hle
      rw [hz_zero] at hTz_pos
      exact lt_irrefl 0 hTz_pos
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    rwa [Fintype.card_coe, hS_card, Fintype.card_fin] at hcard_le

/-- **AFT '11 Theorem 7.3 (`aft11_theorem_7_3_monotone_separation`):**
Over **every** ordered field `F` and for all `1 ≤ d`, `1 ≤ n`, the explicit cyclic `{0, 1}` group
tensor `T_{ℤ_n}^d = cyclicGroupTensorD F n d` achieves a nearly maximal separation between
unrestricted and monotone tensor rank:
1. `orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * (n - 1) + 1` (and `≤ d * n`),
2. `monotoneTensorDRank (cyclicGroupTensorD F n d) hnn = n ^ (d - 1)`. -/
theorem aft11_theorem_7_3_monotone_separation (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d n : Nat} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * (n - 1) + 1 ∧
    orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * n ∧
    monotoneTensorDRank (cyclicGroupTensorD F n d)
      (nonneg_of_isPermutationTensorD (cyclicGroupTensorD_isPermutation F hn d)) =
      n ^ (d - 1) := by
  let α : Fin (d * (n - 1) + 1) → F := fun t => (t.1 : F)
  have hα : Function.Injective α := fun t₁ t₂ h => Fin.ext (Nat.cast_injective h)
  have hub := aft11_cor_6_8_cyclic_interpolation hd hn α hα
  have hub_dn : d * (n - 1) + 1 ≤ d * n := by
    have hmul : d * (n - 1) + d = d * n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hn)
    omega
  have hmrank := monotoneTensorDRank_eq_of_isPermutation hd hn (cyclicGroupTensorD F n d)
    (cyclicGroupTensorD_isPermutation F hn d)
  exact ⟨hub, hub.trans hub_dn, hmrank⟩

/-- **Order-3 Polynomial & Binary-Mode Exponential Monotone Separations
(`aft11_monotone_order3_and_exp_witnesses`):**
Direct specializations of `aft11_theorem_7_3_monotone_separation` over every ordered field `F`:
1. At order `d = 3`: `bilinearRank (cyclicGroupTensor3 F n) ≤ 3 * n - 2` (`≤ 3 * n`), whereas
   `monotoneTensorDRank (cyclicGroupTensorD F n 3) _ = n ^ 2` (quadratic separation for `n ≥ 4`);
2. At binary mode `n = 2`: `orderDTensorRank (cyclicGroupTensorD F 2 d) ≤ d + 1`, whereas
   `monotoneTensorDRank (cyclicGroupTensorD F 2 d) _ = 2 ^ (d - 1)` (exponential separation). -/
theorem aft11_monotone_order3_and_exp_witnesses (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    (∀ (n : Nat) (hn : 1 ≤ n),
      bilinearRank (cyclicGroupTensor3 F n) ≤ 3 * n - 2 ∧
      monotoneTensorDRank (cyclicGroupTensorD F n 3)
        (nonneg_of_isPermutationTensorD (cyclicGroupTensorD_isPermutation F hn 3)) =
        n ^ 2) ∧
    (∀ d : Nat, 1 ≤ d →
      orderDTensorRank (cyclicGroupTensorD F 2 d) ≤ d + 1 ∧
      monotoneTensorDRank (cyclicGroupTensorD F 2 d)
        (nonneg_of_isPermutationTensorD (cyclicGroupTensorD_isPermutation F (by decide) d)) =
        2 ^ (d - 1)) := by
  constructor
  · intro n hn
    have h := aft11_theorem_7_3_monotone_separation F (d := 3) (n := n) (by decide) hn
    rw [orderDTensorRank_cyclicGroupTensor3 F n] at h
    exact ⟨by omega, by simpa using h.2.2⟩
  · intro d hd
    have h := aft11_theorem_7_3_monotone_separation F (d := d) (n := 2) hd (by decide)
    exact ⟨by simpa using h.1, h.2.2⟩

/-! ## Section 5: Live Repository Bridges & Single Isolated Peano-Consistency Capstone -/

/-- **Bridge 1 — Hopcroft–Kerr Bilinear Core & Landsberg–Ottaviani Border-Rank Contrast
(`bridge_hk71_and_landsberg_ottaviani`):**
Unites the exact all-field `3n - Θ(lg n)` explicit `{0, 1}` cubic 3-tensor rank (`> 2n` for all
`n ≥ 9`) of AFT '11 Corollary 5.7 with `PNP.HK71BilinearTensorRankCore` (`⟨m, k, n⟩` slice bounds,
`⟨2, 2, n⟩ ≥ 2n + 2`, Kronecker submultiplicativity) and `PNP.LandsbergOttavianiMatMulBorderLB`
(characteristic-free `2n² - n` matrix-multiplication border-rank lower bound and the `ℚ` vs. `𝔽₂`
`M₂` projection guard). -/
theorem bridge_hk71_and_landsberg_ottaviani :
    (∀ (F : Type) [Field F] {n : Nat}, 9 ≤ n →
      bilinearRank (aftTensorTPrime F n) =
        3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2 ∧
      2 * n < bilinearRank (aftTensorTPrime F n)) ∧
    (∀ (F : Type) [Field F],
      bilinearRank (aftTensorTPrime F 8) = 14 ∧
      bilinearRank (aftTensorTPrime F 9) = 20) ∧
    (∀ (K : Type) [Field K] {n : Nat}, 1 ≤ n →
      2 * n ^ 2 - n ≤ PNP.KoszulFlatteningTensorCore.curveBorderRank (matMulTensor K n n n) ∧
      2 * n ^ 2 - n ≤ PNP.KoszulFlatteningTensorCore.zariskiBorderRank (matMulTensor K n n n) ∧
      2 * n ^ 2 - n ≤ bilinearRank (matMulTensor K n n n)) ∧
    (∀ (F : Type) [Field F] {n : Nat}, 1 ≤ n →
      2 * n + 2 ≤ bilinearRank (matMulTensor F 2 2 n)) ∧
    (type_of% PNP.LandsbergOttavianiMatMulBorderLB.charZero_vs_gf2_m2_projection_guard) :=
  ⟨fun F _ {n} hn =>
      ⟨(aft11_corollary_5_7 F (by omega)).1, (aft11_cubic_crossover_ge_nine F).2 n hn⟩,
   fun F _ => ⟨(aft11_cubic_le_two_n_for_le_eight F).1, (aft11_cubic_crossover_ge_nine F).1⟩,
   fun K _ {_} hn => PNP.LandsbergOttavianiMatMulBorderLB.landsberg_ottaviani_matmul_border_rank_lb K hn,
   fun _ _ {_} hn => matMulTensor_two_by_two_by_n_ge hn,
   PNP.LandsbergOttavianiMatMulBorderLB.charZero_vs_gf2_m2_projection_guard⟩

/-- **Bridge 2 — All Four Peano-Free Complexity Barriers
(`bridge_four_peano_free_complexity_barriers`):**
Connects the explicit tensor-rank formalization to all four Peano-free complexity barriers in the
repository (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis`) without introducing any Peano-arithmetic consistency hypothesis. -/
theorem bridge_four_peano_free_complexity_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Unconditional Peano-Free Master Atlas (`aft11_explicit_order3_tensor_rank_unconditional_atlas`):**
Synthesizes all four mathematical pillars of Alexeev–Forbes–Tsimerman (2011) (`Theorem 5.6`,
`Corollary 5.7` with exact `n = 8` vs. `n = 9` crossover, `Theorem 6.5` with cyclic and non-abelian
`S_3` witnesses, `Proposition 6.7` / `Corollaries 6.8, 6.9, 6.11` / `Lemma 6.10`, and
`Theorem 7.3` monotone-vs-unrestricted separation) together with `bridge_hk71_and_landsberg_ottaviani`
and `bridge_four_peano_free_complexity_barriers` — completely Peano-free (standard Lean axioms only). -/
theorem aft11_explicit_order3_tensor_rank_unconditional_atlas :
    -- (1) AFT '11 Theorem 5.6 & Corollary 5.7 + exact `2n` crossover over every field `F`:
    ((∀ (F : Type) [Field F] {n : Nat}, 1 ≤ n →
        bilinearRank (aftTensorT F n) = 2 * n - 2 * hammingWeight n + 1) ∧
     (∀ (F : Type) [Field F] {n : Nat}, 2 ≤ n →
        bilinearRank (aftTensorTPrime F n) =
          3 * n - 2 * hammingWeight (n - 1) - Nat.log 2 (n - 1) - 2 ∧
        3 * n - 3 * Nat.log 2 (n - 1) - 4 ≤ bilinearRank (aftTensorTPrime F n) ∧
        bilinearRank (aftTensorTPrime F n) ≤ 3 * n - Nat.log 2 (n - 1) - 4) ∧
     (∀ (F : Type) [Field F],
        (bilinearRank (aftTensorTPrime F 8) = 14 ∧
          ∀ n : Nat, 2 ≤ n → n ≤ 8 → bilinearRank (aftTensorTPrime F n) ≤ 2 * n) ∧
        (bilinearRank (aftTensorTPrime F 9) = 20 ∧
          ∀ n : Nat, 9 ≤ n → 2 * n < bilinearRank (aftTensorTPrime F n)))) ∧
    -- (2) AFT '11 Section 6: Theorem 6.5 (rep theory, `S_3`) & Corollary 6.11 (all fields):
    ((∀ (F : Type) [Field F] {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : Nat},
        2 ≤ d → ∀ sys : CompleteRepSystem F G,
          Fintype.card G ≤ orderDTensorRank (groupTensorD F G d) ∧
          orderDTensorRank (groupTensorD F G d) ≤ ∑ i : Fin sys.numIrreps, (sys.dim i) ^ d ∧
          (∑ i : Fin sys.numIrreps, (sys.dim i) ^ d) ^ 2 ≤ (Fintype.card G) ^ d) ∧
     (∀ (F : Type) [Field F], (6 : F) ≠ 0 →
        6 ≤ orderDTensorRank (groupTensorD F (Equiv.Perm (Fin 3)) 3) ∧
        orderDTensorRank (groupTensorD F (Equiv.Perm (Fin 3)) 3) ≤ 10) ∧
     (∀ (F : Type) [Field F] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {d : Nat},
        1 ≤ d →
        orderDTensorRank (groupTensorD F G d) ≤
          Fintype.card G * d ^ (Nat.log 2 (Fintype.card G)) *
            (max 1 (Nat.clog 2 (d * (Fintype.card G - 1) + 1))) ^ (d - 1))) ∧
    -- (3) AFT '11 Section 7: Theorem 7.3 monotone-vs-unrestricted separation over ordered fields:
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d n : Nat},
        1 ≤ d → (hn : 1 ≤ n) →
        orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * (n - 1) + 1 ∧
        orderDTensorRank (cyclicGroupTensorD F n d) ≤ d * n ∧
        monotoneTensorDRank (cyclicGroupTensorD F n d)
          (nonneg_of_isPermutationTensorD (cyclicGroupTensorD_isPermutation F hn d)) =
          n ^ (d - 1)) ∧
    -- (4) Live repository bridges (`HK71`, `Landsberg–Ottaviani`, and 4 Peano-free barriers):
    ((type_of% bridge_hk71_and_landsberg_ottaviani) ∧
     (type_of% bridge_four_peano_free_complexity_barriers)) :=
  ⟨⟨fun F _ {_} hn => aft11_theorem_5_6 F hn,
    fun F _ {_} hn => aft11_corollary_5_7 F hn,
    fun F _ => ⟨aft11_cubic_le_two_n_for_le_eight F, aft11_cubic_crossover_ge_nine F⟩⟩,
   ⟨fun _ _ {_} _ _ _ {_} hd sys => aft11_theorem_6_5_rep_rank hd sys,
    fun F _ h6 =>
      let h := s3_groupTensorD_rank_bounds F h6 (d := 3) (by decide)
      ⟨h.1, by simpa using h.2.1⟩,
    fun F _ {_} _ _ _ {_} hd => aft11_cor_6_11_abelian_any_field F hd⟩,
   fun F _ _ _ {_ _} hd hn => aft11_theorem_7_3_monotone_separation F hd hn,
   ⟨bridge_hk71_and_landsberg_ottaviani, bridge_four_peano_free_complexity_barriers⟩⟩

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`aft11_explicit_order3_tensor_rank_peano_capstone`):**
The **sole** declaration in this module assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`aft11_explicit_order3_tensor_rank_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP` and
super-linear explicit order-3 tensor rank remain open and are not claimed. -/
theorem aft11_explicit_order3_tensor_rank_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% aft11_explicit_order3_tensor_rank_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨aft11_explicit_order3_tensor_rank_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.AFTExplicitOrderThreeTensorRank
