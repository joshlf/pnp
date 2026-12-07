/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.HK71BilinearTensorRankCore

/-!
# Tensor Slice Rank and Partition Rank Core

This module develops the core theory of **slice rank** (Terence Tao, 2016) and **partition rank**
(Eric Naslund, *J. Combin. Theory Ser. A* 174:105190, 2020, `doi:10.1016/j.jcta.2019.105190`) for
finite `k`-tensors `T : (Fin k → α) → F` over arbitrary commutative semirings and fields `F`,
interfacing directly with `PNP.EGOWSubadditiveRankMeasureCore` and
`PNP.HK71BilinearTensorRankCore`.

## Main Definitions & Theorems

1. **Coordinate Independence, Slice Tensors, and Partition Tensors (`Section 1`):**
   - `KTensor F k α := (Fin k → α) → F` (definitionally equal to `TensorSpace F k N` at `α = Fin N`).
   - `DependsOnlyOn f S` asserts that `f : KTensor F k α` depends only on coordinates in `S`.
   - `IsSliceTensor T` (`T x = f (x m) * g x` with `DependsOnlyOn g {m}ᶜ`) and
     `IsPartitionTensor T` (`T x = f x * g x` with `DependsOnlyOn f S`, `DependsOnlyOn g Sᶜ`,
     `S.Nonempty`, `Sᶜ.Nonempty`).
   - `HasSliceRankAtMost`, `sliceRank`, `HasPartitionRankAtMost`, and `partitionRank`, together
     with `SubadditiveMeasure F (KTensor F k α)` instances (`sliceRankMeasure`,
     `partitionRankMeasure`) for `PNP.EGOWSubadditiveRankMeasureCore.SubadditiveMeasure`.
2. **Hierarchy, `k = 3` Collapse, and 1-Mode Ceiling (`Section 2`):**
   - `partitionRank_le_sliceRank` (`2 ≤ k`), `sliceRank_le_tensorRank` (`1 ≤ k` via
     `HasTensorRankAtMost`), and `partitionRank_le_sliceRank_le_tensorRank`.
   - `partitionRank_eq_sliceRank_three`: exact collapse `partitionRank T = sliceRank T` at `k = 3`.
   - `sliceRank_le_card` (`1 ≤ k`): the **1-mode ceiling** `sliceRank T ≤ Fintype.card α`
     (and `sliceRank T ≤ N` on `TensorSpace F k N`).
3. **Tao–Naslund Diagonal Tensor Rank Theorem (`Section 3`):**
   - `exists_mem_submodule_card_support_ge`: every subspace `K ≤ (β → F)` over any field `F`
     contains a vector whose support has size at least `Module.finrank F K`.
   - `partitionRank_diagTensor_eq_card` and `sliceRank_diagTensor_eq_card`: for every `k ≥ 2`,
     every field `F`, and every diagonal `k`-tensor `diagTensor hk c` supported on `S` with
     nonzero diagonal entries on `S`, `partitionRank = sliceRank = S.card`.
4. **Strict Separation Witnesses (`Section 4`):**
   - **Strict `pr < sr` for all `k ≥ 4` (`prodIdTensor_partitionRank_lt_sliceRank`):**
     The `k`-tensor `I_2 ⊗ I_2` (padded trivially to `k ≥ 4` modes) satisfies
     `partitionRank = 1 < 2 = sliceRank` over every field `F`, instantiated explicitly over `𝔽₂`
     (`prodIdTensor_zmod2_k4_separation`).
   - **Strict `sr < R` on `2 × 2` Matrix Multiplication (`matMul2x2_sliceRank_eq_four`):**
     Over every field `F`, the matrix-multiplication 3-tensor `⟨2, 2, 2⟩` (`matMulTensor F 2 2 2`)
     has exact slice rank `4` (strictly below its bilinear tensor rank `7`), with concrete `𝔽₂`
     witness `matMul2x2_zmod2_sliceRank_eq_four`.

## Prior Formalization Credits

Concurrent and related Lean 4 formalizations include `google-deepmind/formal-papers`
(`91adefe6`, 2026-12-05, containing `SliceRank.lean`, `PartitionRank.lean`, and
`CrootLevPach.lean`) and `mathlib4`. Our non-duplicated deltas in this core include the
`PNP.EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` instances (`sliceRankMeasure`,
`partitionRankMeasure`), the strict `pr = 1 < 2 = sr` separation for all orders `k ≥ 4` over
every field, and the exact `⟨2, 2, 2⟩` slice-rank `= 4` computation bridging to
`PNP.HK71BilinearTensorRankCore`.
-/

namespace PNP.TensorSliceAndPartitionRankCore

open scoped BigOperators Matrix
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.HK71BilinearTensorRankCore

/-! ## Section 1: `k`-Tensors, Slice Rank, Partition Rank, and `SubadditiveMeasure` Instances -/

/-- A `k`-tensor over `F` indexed by `Fin k → α`. When `α = Fin N`, this is definitionally
`PNP.EGOWSubadditiveRankMeasureCore.TensorSpace F k N`. -/
abbrev KTensor (F : Type*) (k : Nat) (α : Type*) : Type _ :=
  (Fin k → α) → F

/-- A tensor `f : KTensor F k α` depends only on the coordinate subset `S : Finset (Fin k)`. -/
def DependsOnlyOn {F : Type*} {k : Nat} {α : Type*}
    (f : KTensor F k α) (S : Finset (Fin k)) : Prop :=
  ∀ x y : Fin k → α, (∀ i ∈ S, x i = y i) → f x = f y

/-- Scaling preserves `DependsOnlyOn`. -/
theorem dependsOnlyOn_smul {F : Type*} [Mul F] {k : Nat} {α : Type*}
    {f : KTensor F k α} {S : Finset (Fin k)} (c : F) (hf : DependsOnlyOn f S) :
    DependsOnlyOn (fun x => c * f x) S := by
  intro x y hxy
  dsimp only
  rw [hf x y hxy]

/-- A function of a single coordinate `x m` depends only on `{m}`. -/
theorem dependsOnlyOn_single {F : Type*} {k : Nat} {α : Type*}
    (m : Fin k) (f : α → F) :
    DependsOnlyOn (fun x : Fin k → α => f (x m)) {m} := by
  intro x y hxy
  dsimp only
  rw [hxy m (Finset.mem_singleton_self m)]

/-- Fixing coordinate `m` to `a` via `Function.update` produces a function depending only on `{m}ᶜ`. -/
theorem dependsOnlyOn_update_compl {F : Type*} {k : Nat} {α : Type*} [DecidableEq α]
    (T : KTensor F k α) (m : Fin k) (a : α) :
    DependsOnlyOn (fun x : Fin k → α => T (Function.update x m a)) ({m}ᶜ) := by
  intro x y hxy
  dsimp only
  congr 1
  funext i
  by_cases hi : i = m
  · subst hi; simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]
    exact hxy i (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hi))

/-- A `k`-tensor `T` is a *slice tensor* (slice rank at most `1`) if it factors along some mode `m`
as `f (x m) * g x` where `g` does not depend on coordinate `m`. -/
def IsSliceTensor {F : Type*} [Mul F] {k : Nat} {α : Type*} (T : KTensor F k α) : Prop :=
  ∃ (m : Fin k) (f : α → F) (g : KTensor F k α),
    DependsOnlyOn g ({m}ᶜ) ∧ ∀ x, T x = f (x m) * g x

/-- A `k`-tensor `T` is a *partition tensor* (partition rank at most `1`) if there is a nontrivial
bipartition `(S, Sᶜ)` of `Fin k` such that `T x = f x * g x` with `f` depending only on `S` and
`g` depending only on `Sᶜ`. -/
def IsPartitionTensor {F : Type*} [Mul F] {k : Nat} {α : Type*} (T : KTensor F k α) : Prop :=
  ∃ (S : Finset (Fin k)), S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∃ (f g : KTensor F k α), DependsOnlyOn f S ∧ DependsOnlyOn g Sᶜ ∧
      ∀ x, T x = f x * g x

/-- Scalar multiplication preserves `IsSliceTensor`. -/
theorem isSliceTensor_smul {F : Type*} [Semigroup F] {k : Nat} {α : Type*}
    {T : KTensor F k α} (c : F) (hT : IsSliceTensor T) :
    IsSliceTensor (fun x => c * T x) := by
  rcases hT with ⟨m, f, g, hg, hEq⟩
  refine ⟨m, fun a => c * f a, g, hg, fun x => ?_⟩
  dsimp only
  rw [hEq x, mul_assoc]

/-- Scalar multiplication preserves `IsPartitionTensor`. -/
theorem isPartitionTensor_smul {F : Type*} [Semigroup F] {k : Nat} {α : Type*}
    {T : KTensor F k α} (c : F) (hT : IsPartitionTensor T) :
    IsPartitionTensor (fun x => c * T x) := by
  rcases hT with ⟨S, hS, hSc, f, g, hf, hg, hEq⟩
  refine ⟨S, hS, hSc, fun x => c * f x, g, dependsOnlyOn_smul c hf, hg, fun x => ?_⟩
  dsimp only
  rw [hEq x, mul_assoc]

/-- Every slice tensor is a partition tensor whenever `2 ≤ k`. -/
theorem isPartitionTensor_of_isSliceTensor {F : Type*} [Mul F] {k : Nat} {α : Type*}
    (hk : 2 ≤ k) {T : KTensor F k α} (hT : IsSliceTensor T) :
    IsPartitionTensor T := by
  rcases hT with ⟨m, f, g, hg, hEq⟩
  have hSc : ({m}ᶜ : Finset (Fin k)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  exact ⟨{m}, Finset.singleton_nonempty m, hSc, fun x => f (x m), g,
    dependsOnlyOn_single m f, hg, hEq⟩

/-- At `k = 3`, every partition tensor is a slice tensor over any commutative semiring. -/
theorem isSliceTensor_of_isPartitionTensor_three {F : Type*} [CommSemiring F] {α : Type*}
    {T : KTensor F 3 α} (hT : IsPartitionTensor T) :
    IsSliceTensor T := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    rcases hT with ⟨S, hS, hSc, f, g, hf, hg, hEq⟩
    have hsum : S.card + Sᶜ.card = 3 := by
      have h := Finset.card_add_card_compl S
      simpa only [Fintype.card_fin] using h
    have hSpos : 0 < S.card := Finset.card_pos.mpr hS
    have hScpos : 0 < Sᶜ.card := Finset.card_pos.mpr hSc
    have hcases : S.card = 1 ∨ Sᶜ.card = 1 := by omega
    rcases hcases with h1 | h1
    · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨m, fun a => f (fun _ => a), g, hg, fun x => ?_⟩
      rw [hEq x]
      congr 1
      exact hf x (fun _ => x m) (fun i hi => by
        rw [Finset.mem_singleton.mp hi])
    · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
      have hScompl : S = ({m}ᶜ : Finset (Fin 3)) := by
        rw [← compl_compl S, hm]
      subst hScompl
      refine ⟨m, fun a => g (fun _ => a), f, hf, fun x => ?_⟩
      rw [hEq x, mul_comm]
      congr 1
      have hgm : DependsOnlyOn g {m} := by simpa [hm] using hg
      exact hgm x (fun _ => x m) (fun i hi => by
        rw [Finset.mem_singleton.mp hi])
  · refine ⟨0, fun a => (hne ⟨a⟩).elim, fun _ => 0, fun _ _ _ => rfl, fun x => ?_⟩
    exact (hne ⟨x 0⟩).elim

/-- A `k`-tensor `T` has slice rank at most `r` if it is a sum of `r` slice tensors. -/
def HasSliceRankAtMost {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    (T : KTensor F k α) (r : Nat) : Prop :=
  ∃ ts : Fin r → KTensor F k α, (∀ i, IsSliceTensor (ts i)) ∧ T = ∑ i : Fin r, ts i

/-- A `k`-tensor `T` has partition rank at most `r` if it is a sum of `r` partition tensors. -/
def HasPartitionRankAtMost {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    (T : KTensor F k α) (r : Nat) : Prop :=
  ∃ ts : Fin r → KTensor F k α, (∀ i, IsPartitionTensor (ts i)) ∧ T = ∑ i : Fin r, ts i

/-- The zero tensor has slice rank `0`. -/
theorem hasSliceRankAtMost_zero {F : Type*} [CommSemiring F] {k : Nat} {α : Type*} :
    HasSliceRankAtMost (0 : KTensor F k α) 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, by funext x; simp⟩

/-- The zero tensor has partition rank `0`. -/
theorem hasPartitionRankAtMost_zero {F : Type*} [CommSemiring F] {k : Nat} {α : Type*} :
    HasPartitionRankAtMost (0 : KTensor F k α) 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, by funext x; simp⟩

/-- Monotonicity of `HasSliceRankAtMost` in `r` (for `1 ≤ k`). -/
theorem hasSliceRankAtMost_mono {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    (hk : 1 ≤ k) {T : KTensor F k α} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂)
    (h : HasSliceRankAtMost T r₁) : HasSliceRankAtMost T r₂ := by
  rcases h with ⟨ts, hts, hEq⟩
  let m₀ : Fin k := ⟨0, hk⟩
  have hzeroSlice : IsSliceTensor (0 : KTensor F k α) :=
    ⟨m₀, fun _ => 0, fun _ => 0, fun _ _ _ => rfl, fun _ => by simp⟩
  refine ⟨fun i => if hi : i.val < r₁ then ts ⟨i.val, hi⟩ else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < r₁
    · simp only [hi, ↓reduceDIte]; exact hts ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]; exact hzeroSlice
  · rw [hEq]
    funext x
    simp only [Finset.sum_apply]
    symm
    calc ∑ i : Fin r₂, (if hi : i.val < r₁ then ts ⟨i.val, hi⟩ else 0) x
        = ∑ i ∈ Finset.univ.filter (fun i : Fin r₂ => i.val < r₁),
            (if hi : i.val < r₁ then ts ⟨i.val, hi⟩ else 0) x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val < r₁ <;> simp [hi]
      _ = ∑ j : Fin r₁, ts j x := by
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ hEqFin
            exact Fin.ext (congrArg (fun j : Fin r₁ => j.val) hEqFin)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, ?_, by ext; rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro i hi
            have hlt : i.val < r₁ := (Finset.mem_filter.mp hi).2
            simp [hlt]

/-- Monotonicity of `HasPartitionRankAtMost` in `r` (for `2 ≤ k`). -/
theorem hasPartitionRankAtMost_mono {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    (hk : 2 ≤ k) {T : KTensor F k α} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂)
    (h : HasPartitionRankAtMost T r₁) : HasPartitionRankAtMost T r₂ := by
  rcases h with ⟨ts, hts, hEq⟩
  have hzeroPart : IsPartitionTensor (0 : KTensor F k α) :=
    isPartitionTensor_of_isSliceTensor hk
      ⟨⟨0, by omega⟩, fun _ => 0, fun _ => 0, fun _ _ _ => rfl, fun _ => by simp⟩
  refine ⟨fun i => if hi : i.val < r₁ then ts ⟨i.val, hi⟩ else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < r₁
    · simp only [hi, ↓reduceDIte]; exact hts ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]; exact hzeroPart
  · rw [hEq]
    funext x
    simp only [Finset.sum_apply]
    symm
    calc ∑ i : Fin r₂, (if hi : i.val < r₁ then ts ⟨i.val, hi⟩ else 0) x
        = ∑ i ∈ Finset.univ.filter (fun i : Fin r₂ => i.val < r₁),
            (if hi : i.val < r₁ then ts ⟨i.val, hi⟩ else 0) x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val < r₁ <;> simp [hi]
      _ = ∑ j : Fin r₁, ts j x := by
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ hEqFin
            exact Fin.ext (congrArg (fun j : Fin r₁ => j.val) hEqFin)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, ?_, by ext; rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro i hi
            have hlt : i.val < r₁ := (Finset.mem_filter.mp hi).2
            simp [hlt]

/-- Additivity of `HasSliceRankAtMost`. -/
theorem hasSliceRankAtMost_add {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    {T₁ T₂ : KTensor F k α} {r₁ r₂ : Nat}
    (h₁ : HasSliceRankAtMost T₁ r₁) (h₂ : HasSliceRankAtMost T₂ r₂) :
    HasSliceRankAtMost (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨ts₁, hts₁, rfl⟩
  rcases h₂ with ⟨ts₂, hts₂, rfl⟩
  refine ⟨Fin.append ts₁ ts₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [Fin.append_left] using hts₁ j
    · intro j; simpa [Fin.append_right] using hts₂ j
  · funext x
    simp only [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Additivity of `HasPartitionRankAtMost`. -/
theorem hasPartitionRankAtMost_add {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    {T₁ T₂ : KTensor F k α} {r₁ r₂ : Nat}
    (h₁ : HasPartitionRankAtMost T₁ r₁) (h₂ : HasPartitionRankAtMost T₂ r₂) :
    HasPartitionRankAtMost (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨ts₁, hts₁, rfl⟩
  rcases h₂ with ⟨ts₂, hts₂, rfl⟩
  refine ⟨Fin.append ts₁ ts₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [Fin.append_left] using hts₁ j
    · intro j; simpa [Fin.append_right] using hts₂ j
  · funext x
    simp only [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Scalar multiplication preserves `HasSliceRankAtMost`. -/
theorem hasSliceRankAtMost_smul {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    {T : KTensor F k α} {r : Nat} (c : F) (h : HasSliceRankAtMost T r) :
    HasSliceRankAtMost (c • T) r := by
  rcases h with ⟨ts, hts, rfl⟩
  refine ⟨fun i x => c * ts i x, fun i => isSliceTensor_smul c (hts i), ?_⟩
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]

/-- Scalar multiplication preserves `HasPartitionRankAtMost`. -/
theorem hasPartitionRankAtMost_smul {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    {T : KTensor F k α} {r : Nat} (c : F) (h : HasPartitionRankAtMost T r) :
    HasPartitionRankAtMost (c • T) r := by
  rcases h with ⟨ts, hts, rfl⟩
  refine ⟨fun i x => c * ts i x, fun i => isPartitionTensor_smul c (hts i), ?_⟩
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]

/-- **1-Mode Slice Decomposition (`hasSliceRankAtMost_card`):**
Every `k`-tensor `T : KTensor F k α` (`1 ≤ k`, `[Fintype α]`) decomposes along mode `0` into at
most `Fintype.card α` slice tensors. -/
theorem hasSliceRankAtMost_card {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T : KTensor F k α) :
    HasSliceRankAtMost T (Fintype.card α) := by
  let m₀ : Fin k := ⟨0, hk⟩
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨fun i x => (if x m₀ = e i then (1 : F) else 0) * T (Function.update x m₀ (e i)), ?_, ?_⟩
  · intro i
    exact ⟨m₀, fun a => if a = e i then 1 else 0,
      fun x => T (Function.update x m₀ (e i)),
      dependsOnlyOn_update_compl T m₀ (e i), fun _ => rfl⟩
  · funext x
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (e.symm (x m₀))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, Function.update_eq_self]
    · intro i _ hne
      have hne' : x m₀ ≠ e i := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every `k`-tensor (`1 ≤ k`, `[Fintype α]`) has finite slice rank. -/
theorem exists_hasSliceRankAtMost {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T : KTensor F k α) :
    ∃ r : Nat, HasSliceRankAtMost T r :=
  ⟨Fintype.card α, hasSliceRankAtMost_card hk T⟩

/-- Every `k`-tensor (`2 ≤ k`, `[Fintype α]`) has finite partition rank. -/
theorem exists_hasPartitionRankAtMost {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (T : KTensor F k α) :
    ∃ r : Nat, HasPartitionRankAtMost T r := by
  obtain ⟨ts, hts, hEq⟩ := hasSliceRankAtMost_card (by omega : 1 ≤ k) T
  exact ⟨Fintype.card α, ts, fun i => isPartitionTensor_of_isSliceTensor hk (hts i), hEq⟩

/-- Exact **slice rank** `sliceRank hk T` of a `k`-tensor (`1 ≤ k`). -/
noncomputable def sliceRank {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T : KTensor F k α) : Nat := by
  classical
  exact Nat.find (exists_hasSliceRankAtMost hk T)

/-- Exact **partition rank** `partitionRank hk T` of a `k`-tensor (`2 ≤ k`). -/
noncomputable def partitionRank {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (T : KTensor F k α) : Nat := by
  classical
  exact Nat.find (exists_hasPartitionRankAtMost hk T)

/-- `T` admits a slice decomposition of length `sliceRank hk T`. -/
theorem hasSliceRankAtMost_sliceRank {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T : KTensor F k α) :
    HasSliceRankAtMost T (sliceRank hk T) := by
  classical
  exact Nat.find_spec (exists_hasSliceRankAtMost hk T)

/-- `T` admits a partition decomposition of length `partitionRank hk T`. -/
theorem hasPartitionRankAtMost_partitionRank {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (T : KTensor F k α) :
    HasPartitionRankAtMost T (partitionRank hk T) := by
  classical
  exact Nat.find_spec (exists_hasPartitionRankAtMost hk T)

/-- Characterization `sliceRank hk T ≤ r ↔ HasSliceRankAtMost T r`. -/
theorem sliceRank_le_iff {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T : KTensor F k α) (r : Nat) :
    sliceRank hk T ≤ r ↔ HasSliceRankAtMost T r := by
  classical
  constructor
  · intro hle
    exact hasSliceRankAtMost_mono hk hle (hasSliceRankAtMost_sliceRank hk T)
  · intro hr
    exact Nat.find_min' (exists_hasSliceRankAtMost hk T) hr

/-- Characterization `partitionRank hk T ≤ r ↔ HasPartitionRankAtMost T r`. -/
theorem partitionRank_le_iff {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (T : KTensor F k α) (r : Nat) :
    partitionRank hk T ≤ r ↔ HasPartitionRankAtMost T r := by
  classical
  constructor
  · intro hle
    exact hasPartitionRankAtMost_mono hk hle (hasPartitionRankAtMost_partitionRank hk T)
  · intro hr
    exact Nat.find_min' (exists_hasPartitionRankAtMost hk T) hr

/-- `sliceRank` of the zero tensor is `0`. -/
theorem sliceRank_zero {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) :
    sliceRank hk (0 : KTensor F k α) = 0 :=
  Nat.eq_zero_of_le_zero ((sliceRank_le_iff hk 0 0).mpr hasSliceRankAtMost_zero)

/-- `partitionRank` of the zero tensor is `0`. -/
theorem partitionRank_zero {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) :
    partitionRank hk (0 : KTensor F k α) = 0 :=
  Nat.eq_zero_of_le_zero ((partitionRank_le_iff hk 0 0).mpr hasPartitionRankAtMost_zero)

/-- Subadditivity of `sliceRank`. -/
theorem sliceRank_add_le {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T₁ T₂ : KTensor F k α) :
    sliceRank hk (T₁ + T₂) ≤ sliceRank hk T₁ + sliceRank hk T₂ :=
  (sliceRank_le_iff hk _ _).mpr
    (hasSliceRankAtMost_add (hasSliceRankAtMost_sliceRank hk T₁)
      (hasSliceRankAtMost_sliceRank hk T₂))

/-- Subadditivity of `partitionRank`. -/
theorem partitionRank_add_le {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (T₁ T₂ : KTensor F k α) :
    partitionRank hk (T₁ + T₂) ≤ partitionRank hk T₁ + partitionRank hk T₂ :=
  (partitionRank_le_iff hk _ _).mpr
    (hasPartitionRankAtMost_add (hasPartitionRankAtMost_partitionRank hk T₁)
      (hasPartitionRankAtMost_partitionRank hk T₂))

/-- Scalar monotonicity of `sliceRank`. -/
theorem sliceRank_smul_le {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (c : F) (T : KTensor F k α) :
    sliceRank hk (c • T) ≤ sliceRank hk T :=
  (sliceRank_le_iff hk _ _).mpr
    (hasSliceRankAtMost_smul c (hasSliceRankAtMost_sliceRank hk T))

/-- Scalar monotonicity of `partitionRank`. -/
theorem partitionRank_smul_le {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (c : F) (T : KTensor F k α) :
    partitionRank hk (c • T) ≤ partitionRank hk T :=
  (partitionRank_le_iff hk _ _).mpr
    (hasPartitionRankAtMost_smul c (hasPartitionRankAtMost_partitionRank hk T))

/-- **Slice Rank as an `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` Instance:**
`sliceRankMeasure hk` equips `KTensor F k α` (and in particular `TensorSpace F k N`) with a
certified subadditive, scalar-monotone complexity measure. -/
noncomputable def sliceRankMeasure (F : Type*) [CommSemiring F] {k : Nat} (α : Type*)
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) :
    SubadditiveMeasure F (KTensor F k α) where
  val := sliceRank hk
  zero_eq := sliceRank_zero hk
  add_le := sliceRank_add_le hk
  smul_le := sliceRank_smul_le hk

/-- **Partition Rank as an `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` Instance:**
`partitionRankMeasure hk` equips `KTensor F k α` (and in particular `TensorSpace F k N`) with a
certified subadditive, scalar-monotone complexity measure. -/
noncomputable def partitionRankMeasure (F : Type*) [CommSemiring F] {k : Nat} (α : Type*)
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) :
    SubadditiveMeasure F (KTensor F k α) where
  val := partitionRank hk
  zero_eq := partitionRank_zero hk
  add_le := partitionRank_add_le hk
  smul_le := partitionRank_smul_le hk

/-- Nonzero scalar invariance of `partitionRank` over a field `F`. -/
theorem partitionRank_smul_eq {F : Type*} [Field F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) {c : F} (hc : c ≠ 0) (T : KTensor F k α) :
    partitionRank hk (c • T) = partitionRank hk T := by
  apply le_antisymm (partitionRank_smul_le hk c T)
  have hinv : c⁻¹ • (c • T) = T := by
    funext x; simp [Pi.smul_apply, inv_mul_cancel_left₀ hc]
  calc partitionRank hk T = partitionRank hk (c⁻¹ • (c • T)) := by rw [hinv]
    _ ≤ partitionRank hk (c • T) := partitionRank_smul_le hk c⁻¹ (c • T)

/-- Nonzero scalar invariance of `sliceRank` over a field `F`. -/
theorem sliceRank_smul_eq {F : Type*} [Field F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) {c : F} (hc : c ≠ 0) (T : KTensor F k α) :
    sliceRank hk (c • T) = sliceRank hk T := by
  apply le_antisymm (sliceRank_smul_le hk c T)
  have hinv : c⁻¹ • (c • T) = T := by
    funext x; simp [Pi.smul_apply, inv_mul_cancel_left₀ hc]
  calc sliceRank hk T = sliceRank hk (c⁻¹ • (c • T)) := by rw [hinv]
    _ ≤ sliceRank hk (c • T) := sliceRank_smul_le hk c⁻¹ (c • T)

/-- Any nonzero tensor has positive `partitionRank`. -/
theorem one_le_partitionRank_of_ne_zero {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) {T : KTensor F k α} (hT : T ≠ 0) :
    1 ≤ partitionRank hk T := by
  by_contra hlt
  have h0 : partitionRank hk T = 0 := by omega
  obtain ⟨ts, _, hEq⟩ := (partitionRank_le_iff hk T 0).mp (le_of_eq h0)
  apply hT
  rw [hEq]
  funext x
  simp

/-! ## Section 2: Rank Hierarchy `pr ≤ sr ≤ R`, `k = 3` Collapse, and 1-Mode Ceiling -/

/-- **1-Mode Slice-Rank Ceiling (`sliceRank_le_card`):**
For every `k ≥ 1`, `sliceRank hk T ≤ Fintype.card α`. -/
theorem sliceRank_le_card {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (T : KTensor F k α) :
    sliceRank hk T ≤ Fintype.card α :=
  (sliceRank_le_iff hk T _).mpr (hasSliceRankAtMost_card hk T)

/-- **1-Mode Ceiling on `TensorSpace F k N`:** `sliceRank hk T ≤ N`. -/
theorem sliceRank_le_dim {F : Type*} [CommSemiring F] {k N : Nat}
    (hk : 1 ≤ k) (T : TensorSpace F k N) :
    sliceRank hk T ≤ N := by
  simpa [Fintype.card_fin] using sliceRank_le_card hk T

/-- **`pr ≤ sr` (`partitionRank_le_sliceRank`):**
For every `k ≥ 2`, `partitionRank hk T ≤ sliceRank (by omega) T`. -/
theorem partitionRank_le_sliceRank {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 2 ≤ k) (T : KTensor F k α) :
    partitionRank hk T ≤ sliceRank (by omega : 1 ≤ k) T := by
  rw [partitionRank_le_iff]
  obtain ⟨ts, hts, hEq⟩ := hasSliceRankAtMost_sliceRank (by omega : 1 ≤ k) T
  exact ⟨ts, fun i => isPartitionTensor_of_isSliceTensor hk (hts i), hEq⟩

/-- Every EGOW rank-1 `k`-tensor (`rankOneTensor v`) is a slice tensor when `1 ≤ k`. -/
theorem isSliceTensor_rankOneTensor {F : Type*} [CommSemiring F] {k N : Nat}
    (hk : 1 ≤ k) (v : Fin k → (Fin N → F)) :
    IsSliceTensor (rankOneTensor v) := by
  let m₀ : Fin k := ⟨0, hk⟩
  refine ⟨m₀, v m₀, fun x => ∏ j ∈ Finset.univ.erase m₀, v j (x j), ?_, ?_⟩
  · intro x y hxy
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ m₀ := (Finset.mem_erase.mp hj).1
    rw [hxy j (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne))]
  · intro x
    simp only [rankOneTensor]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => v j (x j)) (Finset.mem_univ m₀)]

/-- **`sr ≤ R` (`sliceRank_le_of_hasTensorRankAtMost`):**
If `T : TensorSpace F k N` has tensor rank at most `r` (`HasTensorRankAtMost T r`), then
`sliceRank hk T ≤ r`. -/
theorem sliceRank_le_of_hasTensorRankAtMost {F : Type*} [CommSemiring F] {k N r : Nat}
    (hk : 1 ≤ k) {T : TensorSpace F k N} (hr : HasTensorRankAtMost T r) :
    sliceRank hk T ≤ r := by
  rcases hr with ⟨vs, rfl⟩
  rw [sliceRank_le_iff]
  exact ⟨fun t => rankOneTensor (vs t), fun t => isSliceTensor_rankOneTensor hk (vs t), rfl⟩

/-- Combined inequality `partitionRank ≤ sliceRank ≤ r` whenever `HasTensorRankAtMost T r` (`2 ≤ k`). -/
theorem partitionRank_le_sliceRank_le_tensorRank {F : Type*} [CommSemiring F] {k N r : Nat}
    (hk : 2 ≤ k) {T : TensorSpace F k N} (hr : HasTensorRankAtMost T r) :
    partitionRank hk T ≤ sliceRank (by omega : 1 ≤ k) T ∧
      sliceRank (by omega : 1 ≤ k) T ≤ r :=
  ⟨partitionRank_le_sliceRank hk T, sliceRank_le_of_hasTensorRankAtMost (by omega : 1 ≤ k) hr⟩

/-- **Exact Collapse at `k = 3` (`partitionRank_eq_sliceRank_three`):**
For every 3-tensor `T : KTensor F 3 α` over a commutative semiring `F`,
`partitionRank T = sliceRank T`. -/
theorem partitionRank_eq_sliceRank_three {F : Type*} [CommSemiring F] {α : Type*}
    [Fintype α] [DecidableEq α] (T : KTensor F 3 α) :
    partitionRank (by omega : 2 ≤ 3) T = sliceRank (by omega : 1 ≤ 3) T := by
  apply le_antisymm (partitionRank_le_sliceRank (by omega : 2 ≤ 3) T)
  rw [sliceRank_le_iff]
  obtain ⟨ts, hts, hEq⟩ := hasPartitionRankAtMost_partitionRank (by omega : 2 ≤ 3) T
  exact ⟨ts, fun i => isSliceTensor_of_isPartitionTensor_three (hts i), hEq⟩

/-! ## Section 3: Tao–Naslund Diagonal Tensor Rank Theorem (`pr(diag S) = sr(diag S) = |S|`) -/

/-- **Subspace Coordinate-Surjection Lemma:**
For every finite index type `β`, field `F`, and subspace `K ≤ (β → F)`, there is a pivot subset
`J : Finset β` of cardinality `Module.finrank F K` such that the coordinate restriction
`K → (J → F)` is surjective. Works over every field `F`, including `𝔽₂`. -/
theorem exists_pivot_surjective {F β : Type*} [Field F] [Fintype β] [DecidableEq β]
    (K : Submodule F (β → F)) :
    ∃ J : Finset β, J.card = Module.finrank F K ∧
      ∀ y : J → F, ∃ v ∈ K, ∀ j : J, v j.1 = y j := by
  suffices h : ∀ d : Nat, ∀ L : Submodule F (β → F), Module.finrank F L = d →
      ∃ J : Finset β, J.card = d ∧ ∀ y : J → F, ∃ v ∈ L, ∀ j : J, v j.1 = y j from
    h (Module.finrank F K) K rfl
  intro d
  induction d with
  | zero =>
      intro L _
      exact ⟨∅, rfl, fun _ => ⟨0, L.zero_mem, fun j => (Finset.notMem_empty j.1 j.2).elim⟩⟩
  | succ n ih =>
      intro L hdim
      have hne : L ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        omega
      obtain ⟨w₀, hw₀L, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hcoord : ∃ b₀ : β, w₀ b₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw₀ne (funext hall)
      obtain ⟨b₀, hb₀⟩ := hcoord
      let w : β → F := (w₀ b₀)⁻¹ • w₀
      have hwL : w ∈ L := L.smul_mem _ hw₀L
      have hwb₀ : w b₀ = 1 := by simp [w, inv_mul_cancel₀ hb₀]
      let ev : L →ₗ[F] F :=
        { toFun := fun v => v.1 b₀
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let L' : Submodule F (β → F) := L.comap LinearMap.id ⊓ (LinearMap.ker (LinearMap.proj b₀))
      have hL'_mem : ∀ v : β → F, v ∈ L' ↔ v ∈ L ∧ v b₀ = 0 := fun _ => Iff.rfl
      have hrange : LinearMap.range ev = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro c
        exact ⟨⟨c • w, L.smul_mem c hwL⟩, by simp [ev, hwb₀]⟩
      have hker_dim : Module.finrank F (LinearMap.ker ev) = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ev
        rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
        omega
      have hL'_dim : Module.finrank F L' = n := by
        let e : LinearMap.ker ev ≃ₗ[F] L' :=
          { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
            invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [← e.finrank_eq, hker_dim]
      obtain ⟨J', hJ'card, hJ'surj⟩ := ih L' hL'_dim
      have hb₀_notMem : b₀ ∉ J' := by
        intro hmem
        obtain ⟨v', hv'L', hv'eq⟩ := hJ'surj (fun _ => 1)
        have h1 : v' b₀ = 1 := hv'eq ⟨b₀, hmem⟩
        have h0 : v' b₀ = 0 := ((hL'_mem v').mp hv'L').2
        rw [h0] at h1
        exact zero_ne_one h1
      refine ⟨insert b₀ J', by rw [Finset.card_insert_of_notMem hb₀_notMem, hJ'card], ?_⟩
      intro y
      let y' : J' → F := fun j =>
        y ⟨j.1, Finset.mem_insert_of_mem j.2⟩ - y ⟨b₀, Finset.mem_insert_self b₀ J'⟩ * w j.1
      obtain ⟨v', hv'L', hv'eq⟩ := hJ'surj y'
      have hv'L : v' ∈ L := ((hL'_mem v').mp hv'L').1
      have hv'0 : v' b₀ = 0 := ((hL'_mem v').mp hv'L').2
      refine ⟨v' + y ⟨b₀, Finset.mem_insert_self b₀ J'⟩ • w,
        L.add_mem hv'L (L.smul_mem _ hwL), ?_⟩
      intro j
      rcases Finset.mem_insert.mp j.2 with hj0 | hj'
      · have hj_eq : j = ⟨b₀, Finset.mem_insert_self b₀ J'⟩ := Subtype.ext hj0
        rw [hj_eq]
        simp [hv'0, hwb₀]
      · have hval := hv'eq ⟨j.1, hj'⟩
        simp only [y'] at hval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hval]
        ring

/-- **Subspace Support-Size Lemma:**
Every subspace `K ≤ (β → F)` over a field `F` contains a vector `v ∈ K` with at least
`Module.finrank F K` nonzero coordinates. -/
theorem exists_mem_submodule_card_support_ge {F β : Type*} [Field F] [Fintype β] [DecidableEq β]
    [DecidableEq F] (K : Submodule F (β → F)) :
    ∃ v ∈ K, Module.finrank F K ≤ (Finset.univ.filter (fun b : β => v b ≠ 0)).card := by
  obtain ⟨J, hJcard, hJsurj⟩ := exists_pivot_surjective K
  obtain ⟨v, hvK, hveq⟩ := hJsurj (fun _ => 1)
  refine ⟨v, hvK, ?_⟩
  rw [← hJcard]
  refine Finset.card_le_card fun b hb => ?_
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ b, ?_⟩
  rw [hveq ⟨b, hb⟩]
  exact one_ne_zero

/-- **Kernel Support-Size Lemma:**
Given `r` linear constraints on `S → F`, there is a function `v : α → F` supported inside `S`
that satisfies all `r` constraints and has at least `S.card - r` nonzero entries in `S`. -/
theorem exists_annihilator_card_support_ge {F α : Type*} [Field F] [DecidableEq α] [DecidableEq F]
    (S : Finset α) (r : Nat) (M : Fin r → α → F) :
    ∃ v : α → F,
      (∀ a ∉ S, v a = 0) ∧
      (∀ i : Fin r, ∑ a ∈ S, v a * M i a = 0) ∧
      S.card ≤ r + (S.filter (fun a => v a ≠ 0)).card := by
  let L : (S → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun u i => ∑ a : S, u a * M i a.1
      map_add' := fun u₁ u₂ => by
        funext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  obtain ⟨u, huKer, hucard⟩ := exists_mem_submodule_card_support_ge (LinearMap.ker L)
  have hdim : S.card ≤ r + Module.finrank F (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank F (S → F) = S.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hcod : Module.finrank F (LinearMap.range L) ≤ r := by
      calc Module.finrank F (LinearMap.range L)
          ≤ Module.finrank F (Fin r → F) := Submodule.finrank_le _
        _ = r := by rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let v : α → F := fun a => if ha : a ∈ S then u ⟨a, ha⟩ else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro a ha; simp [v, ha]
  · intro i
    have hLi : L u i = 0 := congrFun (LinearMap.mem_ker.mp huKer) i
    rw [← hLi]
    change ∑ a ∈ S, v a * M i a = ∑ a : S, u a * M i a.1
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [v, a.2]
  · have hcard_eq : (Finset.univ.filter (fun b : S => u b ≠ 0)).card =
        (S.filter (fun a => v a ≠ 0)).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        have hne : u b ≠ 0 := (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨b.2, by simp [v, b.2, hne]⟩
      · intro b₁ _ b₂ _ hEq; exact Subtype.ext hEq
      · intro a ha
        obtain ⟨haS, hvne⟩ := Finset.mem_filter.mp ha
        refine ⟨⟨a, haS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [v, haS] using hvne
    omega

/-- Diagonal `k`-tensor with weights `c : α → F` on `S : Finset α`: takes value `c (x 0)` when
all coordinates are equal and belong to `S`, and `0` otherwise. -/
def diagTensor {F : Type*} [Zero F] {k : Nat} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (S : Finset α) (c : α → F) : KTensor F k α :=
  fun x => if (x ⟨0, hk⟩ ∈ S ∧ ∀ i : Fin k, x i = x ⟨0, hk⟩) then c (x ⟨0, hk⟩) else 0

/-- Evaluation of `diagTensor` on a constant tuple `fun _ => a`. -/
theorem diagTensor_const {F : Type*} [Zero F] {k : Nat} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (S : Finset α) (c : α → F) {a : α} (ha : a ∈ S) :
    diagTensor hk S c (fun _ => a) = c a := by
  simp [diagTensor, ha]

/-- Upper bound `sliceRank hk (diagTensor hk S c) ≤ S.card`. -/
theorem sliceRank_diagTensor_le_card {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (S : Finset α) (c : α → F) :
    sliceRank hk (diagTensor hk S c) ≤ S.card := by
  let m₀ : Fin k := ⟨0, hk⟩
  rw [sliceRank_le_iff]
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i x =>
    (if x m₀ = (e i).1 then c (e i).1 else 0) *
      (if ∀ j : Fin k, j ≠ m₀ → x j = (e i).1 then (1 : F) else 0), ?_, ?_⟩
  · intro i
    refine ⟨m₀, fun a => if a = (e i).1 then c (e i).1 else 0,
      fun x => if ∀ j : Fin k, j ≠ m₀ → x j = (e i).1 then (1 : F) else 0, ?_, fun _ => rfl⟩
    intro x y hxy
    have hiff : (∀ j : Fin k, j ≠ m₀ → x j = (e i).1) ↔
        (∀ j : Fin k, j ≠ m₀ → y j = (e i).1) := by
      constructor <;> intro h j hj
      · rw [← hxy j (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj))]; exact h j hj
      · rw [hxy j (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj))]; exact h j hj
    simp [hiff]
  · funext x
    simp only [diagTensor, Finset.sum_apply]
    by_cases hdiag : x m₀ ∈ S ∧ ∀ j : Fin k, x j = x m₀
    · rw [Finset.sum_eq_single (e.symm ⟨x m₀, hdiag.1⟩)]
      · simp [hdiag, m₀]
      · intro i _ hne
        have hne' : x m₀ ≠ (e i).1 := fun h => hne (by
          apply e.injective; apply Subtype.ext; simpa using h.symm)
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [m₀, hdiag, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h0 : x m₀ = (e i).1
      · by_cases hall : ∀ j : Fin k, j ≠ m₀ → x j = (e i).1
        · exfalso
          apply hdiag
          refine ⟨by rw [h0]; exact (e i).2, fun j => ?_⟩
          by_cases hjm : j = m₀
          · subst hjm; rfl
          · rw [hall j hjm, h0]
        · simp [m₀, hall]
      · simp [m₀, h0]

/-- Contracting mode `0` of a `(k + 1)`-tensor with weights `v : α → F` over `S`. -/
def contractModeZero {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    (S : Finset α) (v : α → F) (T : KTensor F (k + 1) α) : KTensor F k α :=
  fun y => ∑ a ∈ S, v a * T (Fin.cons a y)

/-- Contracting mode `0` of a diagonal `(k + 1)`-tensor yields a diagonal `k`-tensor with weights
`v a * c a` on the nonzero support `{a ∈ S | v a ≠ 0}`. -/
theorem contractModeZero_diagTensor {F : Type*} [CommSemiring F] {k : Nat} {α : Type*}
    [DecidableEq α] [DecidableEq F] (hk : 1 ≤ k) (S : Finset α) (c v : α → F) :
    contractModeZero S v (diagTensor (by omega : 1 ≤ k + 1) S c) =
      diagTensor hk (S.filter (fun a => v a ≠ 0)) (fun a => v a * c a) := by
  funext y
  simp only [contractModeZero, diagTensor]
  let m₀ : Fin k := ⟨0, hk⟩
  have hcons0 : ∀ a : α, (Fin.cons a y : Fin (k + 1) → α) ⟨0, by omega⟩ = a := fun _ => rfl
  by_cases hcond : y ⟨0, hk⟩ ∈ S.filter (fun a => v a ≠ 0) ∧ ∀ j : Fin k, y j = y ⟨0, hk⟩
  · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
    obtain ⟨hmem, hall⟩ := hcond
    have hS : y ⟨0, hk⟩ ∈ S := (Finset.mem_filter.mp hmem).1
    rw [Finset.sum_eq_single (y ⟨0, hk⟩)]
    · have hcons : (Fin.cons (y ⟨0, hk⟩) y : Fin (k + 1) → α) ⟨0, by omega⟩ ∈ S ∧
          ∀ i : Fin (k + 1), (Fin.cons (y ⟨0, hk⟩) y : Fin (k + 1) → α) i =
            (Fin.cons (y ⟨0, hk⟩) y : Fin (k + 1) → α) ⟨0, by omega⟩ := by
        refine ⟨hS, fun i => ?_⟩
        induction i using Fin.cases with
        | zero => rfl
        | succ j => simpa [hcons0] using hall j
      rw [ite_eq_left_iff.mpr (fun h => (h hcons).elim), hcons0]
    · intro a haS hne
      have hnot : ¬((Fin.cons a y : Fin (k + 1) → α) ⟨0, by omega⟩ ∈ S ∧
          ∀ i : Fin (k + 1), (Fin.cons a y : Fin (k + 1) → α) i =
            (Fin.cons a y : Fin (k + 1) → α) ⟨0, by omega⟩) := by
        rintro ⟨_, h⟩
        have h1 := h m₀.succ
        rw [Fin.cons_succ, hcons0] at h1
        exact hne h1.symm
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), mul_zero]
    · intro h; exact (h hS).elim
  · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
    refine Finset.sum_eq_zero fun a haS => ?_
    by_cases hdiag : (Fin.cons a y : Fin (k + 1) → α) ⟨0, by omega⟩ ∈ S ∧
        ∀ i : Fin (k + 1), (Fin.cons a y : Fin (k + 1) → α) i =
          (Fin.cons a y : Fin (k + 1) → α) ⟨0, by omega⟩
    · have ha_eq : y ⟨0, hk⟩ = a := by
        have h1 := hdiag.2 m₀.succ
        rw [Fin.cons_succ, hcons0] at h1
        exact h1
      have hall : ∀ j : Fin k, y j = y ⟨0, hk⟩ := fun j => by
        have h1 := hdiag.2 j.succ
        rw [Fin.cons_succ, hcons0] at h1
        rw [h1, ha_eq]
      have hva : v a = 0 := by
        by_contra hne
        exact hcond ⟨Finset.mem_filter.mpr ⟨ha_eq ▸ haS, ha_eq ▸ hne⟩, hall⟩
      rw [hva, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h => (hdiag h).elim), mul_zero]

/-- Helper: contracting mode `0` of a partition tensor whose part `A` contains `0` and has `≥ 2`
elements yields a partition tensor of order `k`. -/
private theorem isPartitionTensor_contractModeZero {F : Type*} [CommSemiring F] {k : Nat}
    {α : Type*} (S : Finset α) (v : α → F) {A : Finset (Fin (k + 1))}
    (h0A : (0 : Fin (k + 1)) ∈ A) (hA2 : 2 ≤ A.card) (hAc : Aᶜ.Nonempty)
    {f g : KTensor F (k + 1) α} (hf : DependsOnlyOn f A) (hg : DependsOnlyOn g Aᶜ)
    {T : KTensor F (k + 1) α} (hEq : ∀ x, T x = f x * g x) :
    IsPartitionTensor (contractModeZero S v T) := by
  let B : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.succ ∈ A)
  have hBne : B.Nonempty := by
    have hne : (A.erase 0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem h0A]; omega
    obtain ⟨i, hi⟩ := hne
    obtain ⟨hi0, hiA⟩ := Finset.mem_erase.mp hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiA⟩⟩
  have hBcne : Bᶜ.Nonempty := by
    obtain ⟨i, hi⟩ := hAc
    have hiA : i ∉ A := Finset.mem_compl.mp hi
    have hi0 : i ≠ 0 := fun h => hiA (h ▸ h0A)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    refine ⟨j, Finset.mem_compl.mpr ?_⟩
    simp [B, hiA]
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    refine ⟨B, hBne, hBcne,
      fun y => ∑ a ∈ S, v a * f (Fin.cons a y),
      fun y => g (Fin.cons a₀ y), ?_, ?_, ?_⟩
    · intro y₁ y₂ hy
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine hf (Fin.cons a y₁) (Fin.cons a y₂) fun i hiA => ?_
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact hy j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiA⟩)
    · intro y₁ y₂ hy
      refine hg (Fin.cons a₀ y₁) (Fin.cons a₀ y₂) fun i hiAc => ?_
      have hiA : i ∉ A := Finset.mem_compl.mp hiAc
      induction i using Fin.cases with
      | zero => exact (hiA h0A).elim
      | succ j => exact hy j (Finset.mem_compl.mpr (by simp [B, hiA]))
    · intro y
      simp only [contractModeZero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hEq (Fin.cons a y), mul_assoc]
      congr 2
      refine hg (Fin.cons a y) (Fin.cons a₀ y) fun i hiAc => ?_
      have hiA : i ∉ A := Finset.mem_compl.mp hiAc
      induction i using Fin.cases with
      | zero => exact (hiA h0A).elim
      | succ _ => rfl
  · refine ⟨B, hBne, hBcne, fun _ => 0, fun _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun y => ?_⟩
    have hkn : 0 < k := by
      obtain ⟨j, _⟩ := hBne
      exact Nat.pos_of_ne_zero (fun h => by subst h; exact j.elim0)
    exact (hα ⟨y ⟨0, hkn⟩⟩).elim

/-- **Tao–Naslund Diagonal Partition-Rank Lower Bound (`card_le_partitionRank_diagTensor`):**
For every `k ≥ 2`, field `F`, finite set `S : Finset α`, and nonzero diagonal weights `c` on `S`,
`S.card ≤ partitionRank hk (diagTensor (by omega) S c)`. -/
theorem card_le_partitionRank_diagTensor {F : Type*} [Field F] [DecidableEq F] :
    ∀ {k : Nat} (hk : 2 ≤ k) {α : Type*} [Fintype α] [DecidableEq α]
      (S : Finset α) (c : α → F), (∀ a ∈ S, c a ≠ 0) →
      S.card ≤ partitionRank hk (diagTensor (by omega : 1 ≤ k) S c) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk α _ _ S c hc
      by_cases hSempty : S = ∅
      · subst hSempty; simp
      obtain ⟨a_wit, ha_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      set R := partitionRank hk (diagTensor (by omega : 1 ≤ k + 1) S c)
      obtain ⟨ts, hts, hEq⟩ := hasPartitionRankAtMost_partitionRank hk
        (diagTensor (by omega : 1 ≤ k + 1) S c)
      -- Normalize each partition term so that coordinate `0` lies in the first part `A_i`.
      have hnorm : ∀ i : Fin R, ∃ (A : Finset (Fin (k + 1))) (f g : KTensor F (k + 1) α),
          (0 : Fin (k + 1)) ∈ A ∧ Aᶜ.Nonempty ∧
          DependsOnlyOn f A ∧ DependsOnlyOn g Aᶜ ∧
          ∀ x, ts i x = f x * g x := by
        intro i
        rcases hts i with ⟨A, hA, hAc, f, g, hf, hg, hti⟩
        by_cases h0 : (0 : Fin (k + 1)) ∈ A
        · exact ⟨A, f, g, h0, hAc, hf, hg, hti⟩
        · refine ⟨Aᶜ, g, f, Finset.mem_compl.mpr h0, by simpa using hA, hg,
            by simpa using hf, fun x => by rw [hti x, mul_comm]⟩
      choose A f g h0A hAc hf hg hti using hnorm
      -- Split indices into mode-0 slices (`A i = {0}`) and multi-coordinate parts (`2 ≤ (A i).card`).
      let I₁ : Finset (Fin R) := Finset.univ.filter (fun i => (A i).card = 1)
      let I₂ : Finset (Fin R) := Finset.univ.filter (fun i => 2 ≤ (A i).card)
      have hpart : ∀ i : Fin R, i ∈ I₁ ∨ i ∈ I₂ := by
        intro i
        have hpos : 1 ≤ (A i).card := Finset.card_pos.mpr ⟨0, h0A i⟩
        by_cases h1 : (A i).card = 1
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      have hdisj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have c1 := (Finset.mem_filter.mp h1).2
        have c2 := (Finset.mem_filter.mp h2).2
        omega
      have hcardSum : I₁.card + I₂.card = R := by
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion : I₁ ∪ I₂ = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; exact hpart i
        rw [hunion, Finset.card_fin]
      -- Build an annihilator `v` on `S` killing all `I₁` mode-0 slices.
      let e₁ : Fin I₁.card ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
      obtain ⟨v, hv_out, hv_ann, hv_supp⟩ :=
        exists_annihilator_card_support_ge S I₁.card (fun j a => f (e₁ j).1 (fun _ => a))
      let S' : Finset α := S.filter (fun a => v a ≠ 0)
      -- Each `i ∈ I₁` annihilates completely under mode-0 contraction with `v`.
      have hI₁_zero : ∀ i ∈ I₁, contractModeZero S v (ts i) = 0 := by
        intro i hi
        have hAeq : A i = {0} := by
          have hcard1 : (A i).card = 1 := (Finset.mem_filter.mp hi).2
          obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard1
          have h0m : (0 : Fin (k + 1)) = m := Finset.mem_singleton.mp (hm ▸ h0A i)
          rw [hm, h0m]
        funext y
        simp only [contractModeZero, Pi.zero_apply]
        have hfactor : ∀ a ∈ S, v a * ts i (Fin.cons a y) =
            (v a * f i (fun _ => a)) * g i (Fin.cons a_wit y) := by
          intro a _
          rw [hti i (Fin.cons a y), mul_assoc]
          congr 1
          have hf_eq : f i (Fin.cons a y) = f i (fun _ => a) := by
            refine hf i _ _ fun m hm => ?_
            rw [hAeq] at hm
            rw [Finset.mem_singleton.mp hm]
            rfl
          have hg_eq : g i (Fin.cons a y) = g i (Fin.cons a_wit y) := by
            refine hg i _ _ fun m hm => ?_
            have hm0 : m ≠ 0 := by
              have : m ∉ A i := Finset.mem_compl.mp hm
              rw [hAeq, Finset.mem_singleton] at this
              exact this
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm0
            rfl
          rw [hf_eq, hg_eq]
        rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
        have hann := hv_ann (e₁.symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply] at hann
        rw [hann, zero_mul]
      -- Now split: `k = 1` (base case `2`-tensor) vs `k ≥ 2` (induction step).
      by_cases hk1 : k = 1
      · -- At `k + 1 = 2`, every `A i` with `0 ∈ A i` and `A iᶜ.Nonempty` has card 1, so `I₂ = ∅`.
        have hI₂_empty : I₂ = ∅ := by
          ext i
          simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_le]
          have hsum := Finset.card_add_card_compl (A i)
          have hAcpos : 0 < (A i)ᶜ.card := Finset.card_pos.mpr (hAc i)
          rw [Fintype.card_fin] at hsum
          omega
        have hI₁_eq : I₁.card = R := by rw [hI₂_empty, Finset.card_empty, add_zero] at hcardSum; exact hcardSum
        have hS'_empty : S' = ∅ := by
          by_contra hne
          obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨ha₀S, hva₀⟩ := Finset.mem_filter.mp ha₀
          have hlhs : contractModeZero S v (diagTensor (by omega : 1 ≤ k + 1) S c)
              (fun _ => a₀) = v a₀ * c a₀ := by
            rw [contractModeZero_diagTensor (by omega : 1 ≤ k) S c v,
              diagTensor_const (by omega : 1 ≤ k) S' (fun a => v a * c a) ha₀]
          have hrhs : contractModeZero S v (diagTensor (by omega : 1 ≤ k + 1) S c)
              (fun _ => a₀) = 0 := by
            rw [hEq]
            simp only [contractModeZero, Finset.sum_apply]
            have hswap : ∑ a ∈ S, v a * ∑ i : Fin R, ts i (Fin.cons a (fun _ => a₀)) =
                ∑ i : Fin R, contractModeZero S v (ts i) (fun _ => a₀) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              rfl
            rw [hswap]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hi₁ : i ∈ I₁ := by
              rcases hpart i with h | h
              · exact h
              · rw [hI₂_empty] at h; exact (Finset.notMem_empty i h).elim
            rw [hI₁_zero i hi₁]; rfl
          rw [hlhs] at hrhs
          exact mul_ne_zero hva₀ (hc a₀ ha₀S) hrhs
        change S.card ≤ I₁.card + S'.card at hv_supp
        rw [hS'_empty, Finset.card_empty, add_zero, hI₁_eq] at hv_supp
        exact hv_supp
      · -- Inductive step: `2 ≤ k`.
        have hk2 : 2 ≤ k := by omega
        have hpr_le : partitionRank hk2 (diagTensor (by omega : 1 ≤ k) S' (fun a => v a * c a)) ≤
            I₂.card := by
          rw [partitionRank_le_iff]
          let e₂ : Fin I₂.card ≃ I₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₂)).symm
          refine ⟨fun j => contractModeZero S v (ts (e₂ j).1), ?_, ?_⟩
          · intro j
            have hj2 : 2 ≤ (A (e₂ j).1).card := (Finset.mem_filter.mp (e₂ j).2).2
            exact isPartitionTensor_contractModeZero S v (h0A _) hj2 (hAc _) (hf _) (hg _) (hti _)
          · rw [← contractModeZero_diagTensor (by omega : 1 ≤ k) S c v, hEq]
            funext y
            simp only [contractModeZero, Finset.sum_apply]
            have hswap : ∑ a ∈ S, v a * ∑ i : Fin R, ts i (Fin.cons a y) =
                ∑ i : Fin R, contractModeZero S v (ts i) y := by
              simp only [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
            rw [hswap]
            have hunion : (Finset.univ : Finset (Fin R)) = I₁ ∪ I₂ := by
              ext i; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; exact hpart i
            rw [hunion, Finset.sum_union hdisj]
            have h1zero : ∑ i ∈ I₁, contractModeZero S v (ts i) y = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hI₁_zero i hi]; rfl
            rw [h1zero, zero_add]
            rw [← Finset.sum_attach I₂]
            exact (Equiv.sum_comp e₂ (fun i : I₂ => contractModeZero S v (ts i.1) y)).symm
        have hih := ih hk2 S' (fun a => v a * c a) fun a ha => by
          obtain ⟨haS, hva⟩ := Finset.mem_filter.mp ha
          exact mul_ne_zero hva (hc a haS)
        change S.card ≤ I₁.card + S'.card at hv_supp
        omega

/-- **Tao–Naslund Diagonal Tensor Rank Theorem (`partitionRank_diagTensor_eq_card` &
`sliceRank_diagTensor_eq_card`):**
For every `k ≥ 2`, field `F`, finite set `S : Finset α`, and nonzero diagonal weights `c` on `S`,
`partitionRank = sliceRank = S.card`. -/
theorem partitionRank_diagTensor_eq_card {F : Type*} [Field F] [DecidableEq F]
    {k : Nat} (hk : 2 ≤ k) {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (c : α → F) (hc : ∀ a ∈ S, c a ≠ 0) :
    partitionRank hk (diagTensor (by omega : 1 ≤ k) S c) = S.card :=
  le_antisymm
    ((partitionRank_le_sliceRank hk _).trans (sliceRank_diagTensor_le_card (by omega : 1 ≤ k) S c))
    (card_le_partitionRank_diagTensor hk S c hc)

/-- Exact slice rank of a diagonal `k`-tensor (`k ≥ 2`): `sliceRank = S.card`. -/
theorem sliceRank_diagTensor_eq_card {F : Type*} [Field F] [DecidableEq F]
    {k : Nat} (hk : 2 ≤ k) {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (c : α → F) (hc : ∀ a ∈ S, c a ≠ 0) :
    sliceRank (by omega : 1 ≤ k) (diagTensor (by omega : 1 ≤ k) S c) = S.card :=
  le_antisymm
    (sliceRank_diagTensor_le_card (by omega : 1 ≤ k) S c)
    ((card_le_partitionRank_diagTensor hk S c hc).trans (partitionRank_le_sliceRank hk _))

/-- Convenience form of Tao's diagonal theorem for a full diagonal `k`-tensor on `α`:
if `T x ≠ 0` on the diagonal `x = const a` and `T x = 0` off the diagonal, then
`partitionRank T = sliceRank T = Fintype.card α`. -/
theorem rank_eq_card_of_isDiagonal {F : Type*} [Field F] [DecidableEq F]
    {k : Nat} (hk : 2 ≤ k) {α : Type*} [Fintype α] [DecidableEq α]
    (T : KTensor F k α)
    (hdiag : ∀ a : α, T (fun _ => a) ≠ 0)
    (hoff : ∀ x : Fin k → α, (∃ i j : Fin k, x i ≠ x j) → T x = 0) :
    partitionRank hk T = Fintype.card α ∧
      sliceRank (by omega : 1 ≤ k) T = Fintype.card α := by
  have hTeq : T = diagTensor (by omega : 1 ≤ k) Finset.univ (fun a => T (fun _ => a)) := by
    funext x
    simp only [diagTensor, Finset.mem_univ, true_and]
    by_cases hall : ∀ i : Fin k, x i = x ⟨0, by omega⟩
    · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
      congr 1
      funext i
      exact hall i
    · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact hoff x ⟨i, ⟨0, by omega⟩, hi⟩
  rw [hTeq]
  refine ⟨?_, ?_⟩
  · simpa using partitionRank_diagTensor_eq_card hk Finset.univ
      (fun a => T (fun _ => a)) (fun a _ => hdiag a)
  · simpa using sliceRank_diagTensor_eq_card hk Finset.univ
      (fun a => T (fun _ => a)) (fun a _ => hdiag a)

/-! ## Section 4: Strict Separation Witnesses (`pr < sr` for `k ≥ 4`, and `sr(⟨2,2,2⟩) = 4 < 7 = R`) -/

/-- The `I₂ ⊗ I₂` separation tensor generalized to all `k ≥ 4` modes on `Fin 2`:
`T x = 1` iff `x 0 = x 1` and all remaining modes `j ≥ 2` agree (`x j = x 2`), and `0` otherwise.
At `k = 4` this is literally `I₂ ⊗ I₂` (`x 0 = x 1 ∧ x 2 = x 3`). -/
def prodIdTensor (F : Type*) [Zero F] [One F] {k : Nat} (hk : 4 ≤ k) : TensorSpace F k 2 :=
  fun x =>
    if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∧
        ∀ j : Fin k, 2 ≤ j.val → x j = x ⟨2, by omega⟩ then 1 else 0

/-- `prodIdTensor` has partition rank `1` for every `k ≥ 4` over every field `F`. -/
theorem prodIdTensor_partitionRank_eq_one (F : Type*) [Field F] {k : Nat} (hk : 4 ≤ k) :
    partitionRank (by omega : 2 ≤ k) (prodIdTensor F hk) = 1 := by
  apply le_antisymm
  · rw [partitionRank_le_iff]
    let m0 : Fin k := ⟨0, by omega⟩
    let m1 : Fin k := ⟨1, by omega⟩
    let m2 : Fin k := ⟨2, by omega⟩
    let S : Finset (Fin k) := {m0, m1}
    have hSne : S.Nonempty := ⟨m0, by simp [S]⟩
    have hScne : Sᶜ.Nonempty := by
      refine ⟨m2, Finset.mem_compl.mpr ?_⟩
      simp [S, m0, m1, m2, Fin.ext_iff]
    refine ⟨fun _ => prodIdTensor F hk, fun _ => ?_, by funext x; simp⟩
    refine ⟨S, hSne, hScne,
      fun x => if x m0 = x m1 then 1 else 0,
      fun x => if ∀ j : Fin k, 2 ≤ j.val → x j = x m2 then 1 else 0, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only
      rw [hxy m0 (by simp [S]), hxy m1 (by simp [S])]
    · intro x y hxy
      have hmem : ∀ j : Fin k, 2 ≤ j.val → j ∈ Sᶜ := fun j hj => by
        refine Finset.mem_compl.mpr ?_
        simp only [S, Finset.mem_insert, Finset.mem_singleton, m0, m1, Fin.ext_iff]
        omega
      have hiff : (∀ j : Fin k, 2 ≤ j.val → x j = x m2) ↔
          (∀ j : Fin k, 2 ≤ j.val → y j = y m2) := by
        constructor <;> intro h j hj
        · rw [← hxy j (hmem j hj), ← hxy m2 (hmem m2 (by simp [m2]))]; exact h j hj
        · rw [hxy j (hmem j hj), hxy m2 (hmem m2 (by simp [m2]))]; exact h j hj
      simp [hiff]
    · intro x
      simp only [prodIdTensor, m0, m1, m2]
      by_cases h01 : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ <;>
        by_cases h2 : ∀ j : Fin k, 2 ≤ j.val → x j = x ⟨2, by omega⟩ <;> simp [h01, h2]
  · refine one_le_partitionRank_of_ne_zero (by omega : 2 ≤ k) ?_
    intro h0
    have hval := congrFun h0 (fun _ => 0)
    simp [prodIdTensor] at hval

/-- `prodIdTensor` is never a slice tensor (`¬ IsSliceTensor`) for any `k ≥ 4` over any field `F`. -/
theorem prodIdTensor_not_isSliceTensor (F : Type*) [Field F] {k : Nat} (hk : 4 ≤ k) :
    ¬ IsSliceTensor (prodIdTensor F hk) := by
  rintro ⟨m, f, g, hg, hEq⟩
  let x0 : Fin k → Fin 2 := fun _ => 0
  let xFlip : Fin k → Fin 2 := Function.update x0 m 1
  have hx0 : prodIdTensor F hk x0 = 1 := by simp [prodIdTensor, x0]
  have hgx : g x0 = g xFlip := hg x0 xFlip fun i hi => by
    have him : i ≠ m := Finset.notMem_singleton.mp (Finset.mem_compl.mp hi)
    simp [xFlip, Function.update_of_ne him]
  have hgnz : g x0 ≠ 0 := by
    intro hgz
    have := hEq x0
    rw [hx0, hgz, mul_zero] at this
    exact one_ne_zero this
  -- Show `prodIdTensor F hk xFlip = 0` for every mode `m : Fin k`.
  have hxFlip : prodIdTensor F hk xFlip = 0 := by
    have hnot : ¬(xFlip ⟨0, by omega⟩ = xFlip ⟨1, by omega⟩ ∧
        ∀ j : Fin k, 2 ≤ j.val → xFlip j = xFlip ⟨2, by omega⟩) := by
      rintro ⟨h01, h2⟩
      by_cases hm0 : m.val = 0
      · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
        simp [xFlip, x0, hm_eq] at h01
      · by_cases hm1 : m.val = 1
        · have hm_eq : m = ⟨1, by omega⟩ := Fin.ext hm1
          simp [xFlip, x0, hm_eq] at h01
        · by_cases hm2 : m.val = 2
          · have hm_eq : m = ⟨2, by omega⟩ := Fin.ext hm2
            have h3 := h2 ⟨3, by omega⟩ (by show 2 ≤ 3; omega)
            simp [xFlip, x0, hm_eq] at h3
          · have hge2 : 2 ≤ m.val := by omega
            have hm := h2 m hge2
            have hne : (⟨2, by omega⟩ : Fin k) ≠ m := fun h => by
              have hv : 2 = m.val := congrArg Fin.val h; omega
            simp [xFlip, x0, Function.update_of_ne hne] at hm
    simp [prodIdTensor, hnot]
  have hf1 : f 1 = 0 := by
    have h1 := hEq xFlip
    rw [hxFlip, ← hgx] at h1
    have hxm : xFlip m = 1 := by simp [xFlip]
    rw [hxm] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hgnz
  -- Construct `xBlock` with `xBlock m = 1` and `prodIdTensor F hk xBlock = 1`, contradicting `f 1 = 0`.
  let xBlock : Fin k → Fin 2 :=
    if m.val < 2 then fun i => if i.val < 2 then 1 else 0
    else fun i => if 2 ≤ i.val then 1 else 0
  have hxBlock_m : xBlock m = 1 := by
    by_cases hm : m.val < 2
    · simp only [xBlock, hm, ↓reduceIte]
    · have hm2 : 2 ≤ m.val := by omega
      simp only [xBlock, hm, ↓reduceIte, hm2]
  have hxBlock_val : prodIdTensor F hk xBlock = 1 := by
    by_cases hm : m.val < 2
    · have hcond : xBlock ⟨0, by omega⟩ = xBlock ⟨1, by omega⟩ ∧
          ∀ j : Fin k, 2 ≤ j.val → xBlock j = xBlock ⟨2, by omega⟩ := by
        refine ⟨by simp [xBlock, hm], fun j hj => ?_⟩
        have hjlt : ¬ j.val < 2 := by omega
        have h2lt : ¬ (2 : Nat) < 2 := by omega
        simp only [xBlock, hm, ↓reduceIte, hjlt, h2lt]
      unfold prodIdTensor
      exact ite_eq_left_iff.mpr (fun h => (h hcond).elim)
    · have hcond : xBlock ⟨0, by omega⟩ = xBlock ⟨1, by omega⟩ ∧
          ∀ j : Fin k, 2 ≤ j.val → xBlock j = xBlock ⟨2, by omega⟩ := by
        refine ⟨by simp [xBlock, hm], fun j hj => ?_⟩
        simp only [xBlock, hm, ↓reduceIte, hj, le_refl]
      unfold prodIdTensor
      exact ite_eq_left_iff.mpr (fun h => (h hcond).elim)
  have hcontra := hEq xBlock
  rw [hxBlock_val, hxBlock_m, hf1, zero_mul] at hcontra
  exact one_ne_zero hcontra

/-- **Strict `pr < sr` Separation for All `k ≥ 4` (`prodIdTensor_partitionRank_lt_sliceRank`):**
Over every field `F` and for every `k ≥ 4`, `prodIdTensor F hk` has exact partition rank `1`
and exact slice rank `2`. -/
theorem prodIdTensor_partitionRank_lt_sliceRank (F : Type*) [Field F] {k : Nat} (hk : 4 ≤ k) :
    partitionRank (by omega : 2 ≤ k) (prodIdTensor F hk) = 1 ∧
      sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) = 2 ∧
      partitionRank (by omega : 2 ≤ k) (prodIdTensor F hk) <
        sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) := by
  have hpr : partitionRank (by omega : 2 ≤ k) (prodIdTensor F hk) = 1 :=
    prodIdTensor_partitionRank_eq_one F hk
  have hsr_le : sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) ≤ 2 :=
    sliceRank_le_dim (by omega : 1 ≤ k) (prodIdTensor F hk)
  have hsr_ge : 2 ≤ sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) := by
    by_contra hlt
    have hle1 : sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) ≤ 1 := by omega
    obtain ⟨ts, hts, hEq⟩ := (sliceRank_le_iff (by omega : 1 ≤ k) _ 1).mp hle1
    have hsingle : prodIdTensor F hk = ts 0 := by
      rw [hEq]; funext x; simp
    exact prodIdTensor_not_isSliceTensor F hk (hsingle ▸ hts 0)
  have hsr : sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) = 2 := le_antisymm hsr_le hsr_ge
  exact ⟨hpr, hsr, by omega⟩

/-- Concrete `I₂ ⊗ I₂ / 𝔽₂` separation witness (`k = 4`): `partitionRank = 1 < 2 = sliceRank`. -/
theorem prodIdTensor_zmod2_k4_separation :
    partitionRank (by omega : 2 ≤ 4) (prodIdTensor (ZMod 2) (by omega : 4 ≤ 4)) = 1 ∧
      sliceRank (by omega : 1 ≤ 4) (prodIdTensor (ZMod 2) (by omega : 4 ≤ 4)) = 2 := by
  have h := prodIdTensor_partitionRank_lt_sliceRank (ZMod 2) (by omega : 4 ≤ 4)
  exact ⟨h.1, h.2.1⟩

/-- Helper: every linear functional `M ↦ α M 0 0 + β M 0 1 + γ M 1 0 + δ M 1 1` on `2 × 2`
matrices over any field `F` vanishes on some invertible `2 × 2` matrix (`B.det ≠ 0`). -/
private theorem exists_det_ne_zero_in_hyperplane {F : Type*} [Field F]
    (α β γ δ : F) :
    ∃ B : Matrix (Fin 2) (Fin 2) F,
      α * B 0 0 + β * B 0 1 + γ * B 1 0 + δ * B 1 1 = 0 ∧ B.det ≠ 0 := by
  by_cases hα : α = 0
  · by_cases hδ : δ = 0
    · refine ⟨!![1, 0; 0, 1], ?_, ?_⟩
      · simp [hα, hδ]
      · simp [Matrix.det_fin_two]
    · by_cases hβ : β = 0
      · by_cases hγ : γ = 0
        · refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
          · simp [hα, hβ, hγ]
          · simp [Matrix.det_fin_two]
        · refine ⟨!![0, 1; -δ, γ], ?_, ?_⟩
          · simp [hα, hβ]; ring
          · simp [Matrix.det_fin_two, hδ]
      · by_cases hγ : γ = 0
        · refine ⟨!![0, -δ; 1, β], ?_, ?_⟩
          · simp [hα, hγ]; ring
          · simp [Matrix.det_fin_two, hδ]
        · refine ⟨!![0, γ; -β, 0], ?_, ?_⟩
          · simp [hα]; ring
          · simp [Matrix.det_fin_two]; exact ⟨hγ, hβ⟩
  · by_cases hδ : δ = 0
    · by_cases hβ : β = 0
      · by_cases hγ : γ = 0
        · refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
          · simp [hδ, hβ, hγ]
          · simp [Matrix.det_fin_two]
        · refine ⟨!![-γ, 1; α, 0], ?_, ?_⟩
          · simp [hδ, hβ]; ring
          · simp [Matrix.det_fin_two, hα]
      · by_cases hγ : γ = 0
        · refine ⟨!![-β, α; 1, 0], ?_, ?_⟩
          · simp [hδ, hγ]; ring
          · simp [Matrix.det_fin_two, hα]
        · refine ⟨!![0, γ; -β, 0], ?_, ?_⟩
          · simp [hδ]; ring
          · simp [Matrix.det_fin_two]; exact ⟨hγ, hβ⟩
    · refine ⟨!![δ, 0; 0, -α], ?_, ?_⟩
      · simp; ring
      · simp [Matrix.det_fin_two]; exact ⟨hδ, hα⟩

/-- Every subspace `V ≤ Matrix (Fin 2) (Fin 2) F` of dimension at least `3` over any field `F`
contains an invertible `2 × 2` matrix (`B.det ≠ 0`). -/
theorem exists_det_ne_zero_of_finrank_ge_three {F : Type*} [Field F]
    (V : Submodule F (Matrix (Fin 2) (Fin 2) F)) (hV : 3 ≤ Module.finrank F V) :
    ∃ B ∈ V, B.det ≠ 0 := by
  by_cases htop : V = ⊤
  · refine ⟨1, by rw [htop]; trivial, ?_⟩
    simp
  · -- `V` has codimension `1` in `M₂(F)`, so `V = ker L` for a nonzero linear functional `L`.
    have hfin4 : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
      simp [Module.finrank_matrix]
    have hlt : Module.finrank F V < 4 := by
      have hne : Module.finrank F V ≠ 4 := fun heq =>
        htop (Submodule.eq_top_of_finrank_eq (heq.trans hfin4.symm))
      have hle : Module.finrank F V ≤ 4 := hfin4 ▸ Submodule.finrank_le V
      omega
    have hdimV : Module.finrank F V = 3 := by omega
    have hqdim : Module.finrank F (Matrix (Fin 2) (Fin 2) F ⧸ V) = 1 := by
      have h := Submodule.finrank_quotient_add_finrank V
      omega
    let e := LinearEquiv.ofFinrankEq (Matrix (Fin 2) (Fin 2) F ⧸ V) F
      (by rw [hqdim, Module.finrank_self])
    let L : Matrix (Fin 2) (Fin 2) F →ₗ[F] F := e.toLinearMap.comp (Submodule.mkQ V)
    have hker : LinearMap.ker L = V := by
      ext M
      simp only [LinearMap.mem_ker, L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_eq_zero_iff _ e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let e00 : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]
    let e01 : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
    let e10 : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 0]
    let e11 : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, 1]
    have hL_expand : ∀ M : Matrix (Fin 2) (Fin 2) F,
        L M = L e00 * M 0 0 + L e01 * M 0 1 + L e10 * M 1 0 + L e11 * M 1 1 := by
      intro M
      have hM : M = M 0 0 • e00 + M 0 1 • e01 + M 1 0 • e10 + M 1 1 • e11 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
      conv_lhs => rw [hM]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    obtain ⟨B, hBL, hBdet⟩ := exists_det_ne_zero_in_hyperplane (L e00) (L e01) (L e10) (L e11)
    refine ⟨B, ?_, hBdet⟩
    rw [← hker, LinearMap.mem_ker, hL_expand B]
    exact hBL

/-- Helper: flattening `Matrix (Fin 2) (Fin 2) F` to `Fin 4 → F` as a linear equivalence. -/
private def flattenMat2Equiv (F : Type*) [CommSemiring F] :
    Matrix (Fin 2) (Fin 2) F ≃ₗ[F] (Fin 4 → F) where
  toFun := flattenMat
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp [flattenMat]
  right_inv v := by funext idx; simp [flattenMat]
  map_add' _ _ := by funext idx; simp [flattenMat]
  map_smul' _ _ := by funext idx; simp [flattenMat]

/-- Convert a `Tensor3 F n n n` directly to `TensorSpace F 3 n`. -/
def tensor3ToKTensor {F : Type*} {n : Nat} (T : Tensor3 F n n n) : TensorSpace F 3 n :=
  fun idx => T (idx 0) (idx 1) (idx 2)

/-- Helper: trace-orthogonality dimension bound on `2 × 2` matrices over any field `F`:
if `∀ M ∈ P, ∀ C ∈ Q, (M * Cᵀ).trace = 0`, then `finrank P + finrank Q ≤ 4`. -/
private theorem finrank_add_le_four_of_trace_zero {F : Type*} [Field F]
    (P Q : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (horth : ∀ M ∈ P, ∀ C ∈ Q, (M * Cᵀ).trace = 0) :
    Module.finrank F P + Module.finrank F Q ≤ 4 := by
  let e := flattenMat2Equiv F
  let P' : Submodule F (Fin 4 → F) := P.map e.toLinearMap
  let Q' : Submodule F (Fin 4 → F) := Q.map e.toLinearMap
  have hP'dim : Module.finrank F P' = Module.finrank F P :=
    LinearEquiv.finrank_eq (e.submoduleMap P).symm
  have hQ'dim : Module.finrank F Q' = Module.finrank F Q :=
    LinearEquiv.finrank_eq (e.submoduleMap Q).symm
  have hdot : ∀ u ∈ P', ∀ v ∈ Q', ∑ i : Fin 4, u i * v i = 0 := by
    rintro _ ⟨M, hMP, rfl⟩ _ ⟨C, hCQ, rfl⟩
    have htr := horth M hMP C hCQ
    have heq : (M * Cᵀ).trace = ∑ i : Fin 4, flattenMat M i * flattenMat C i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        flattenMat, Fin.sum_univ_two, Fin.sum_univ_four]
      have h0 : (finProdFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = (0, 0) := by decide
      have h1 : (finProdFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = (0, 1) := by decide
      have h2 : (finProdFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = (1, 0) := by decide
      have h3 : (finProdFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = (1, 1) := by decide
      rw [h0, h1, h2, h3]
      ring
    simpa [e, flattenMat2Equiv, ← heq] using htr
  obtain ⟨J, hJcard, hJsurj⟩ := exists_pivot_surjective P'
  let res : Q' →ₗ[F] (({i : Fin 4 // i ∉ J}) → F) :=
    { toFun := fun q i => q.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · let δ : J → F := fun j => if j.1 = i then 1 else 0
      obtain ⟨p, hpP', hpeq⟩ := hJsurj δ
      have hsum0 := hdot p hpP' q.1 q.2
      rw [← Finset.sum_add_sum_compl J] at hsum0
      have hcompl0 : ∑ j ∈ Jᶜ, p j * q.1 j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjnot : j ∉ J := Finset.mem_compl.mp hj
        have hqj : q.1 j = 0 := congrFun hq ⟨j, hjnot⟩
        rw [hqj, mul_zero]
      rw [hcompl0, add_zero] at hsum0
      rw [Finset.sum_eq_single i] at hsum0
      · have hpi : p i = 1 := by simpa [δ] using hpeq ⟨i, hi⟩
        rw [hpi, one_mul] at hsum0
        exact hsum0
      · intro j hj hne
        have hpj : p j = 0 := by simpa [δ, hne] using hpeq ⟨j, hj⟩
        rw [hpj, zero_mul]
      · intro h; exact (h hi).elim
    · exact congrFun hq ⟨i, hi⟩
  have hQ'le : Module.finrank F Q' ≤ Jᶜ.card := by
    calc Module.finrank F Q'
        ≤ Module.finrank F (({i : Fin 4 // i ∉ J}) → F) := LinearMap.finrank_le_finrank_of_injective hres_inj
      _ = Fintype.card {i : Fin 4 // i ∉ J} := by rw [Module.finrank_pi]
      _ = Jᶜ.card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
              invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
  have hJsum : J.card + Jᶜ.card = 4 := by
    have h := Finset.card_add_card_compl J
    simpa only [Fintype.card_fin] using h
  omega

/-- **Exact Slice Rank of `2 × 2` Matrix Multiplication (`matMul2x2_sliceRank_eq_four`):**
Over every field `F`, the `2 × 2` matrix-multiplication tensor `⟨2, 2, 2⟩`
(`tensor3ToKTensor (matMulTensor F 2 2 2) : TensorSpace F 3 4`) has exact slice rank `4`
(and exact partition rank `4`), strictly below its exact bilinear tensor rank `7`. -/
theorem matMul2x2_sliceRank_eq_four (F : Type*) [Field F] :
    sliceRank (by omega : 1 ≤ 3) (tensor3ToKTensor (matMulTensor F 2 2 2)) = 4 ∧
      partitionRank (by omega : 2 ≤ 3) (tensor3ToKTensor (matMulTensor F 2 2 2)) = 4 := by
  let T : TensorSpace F 3 4 := tensor3ToKTensor (matMulTensor F 2 2 2)
  have hle4 : sliceRank (by omega : 1 ≤ 3) T ≤ 4 := sliceRank_le_dim (by omega : 1 ≤ 3) T
  have hge4 : 4 ≤ sliceRank (by omega : 1 ≤ 3) T := by
    by_contra hlt
    have hle3 : sliceRank (by omega : 1 ≤ 3) T ≤ 3 := by omega
    obtain ⟨ts, hts, hEq⟩ := (sliceRank_le_iff (by omega : 1 ≤ 3) T 3).mp hle3
    choose mode f g hg hti using hts
    let S0 : Finset (Fin 3) := Finset.univ.filter (fun t => mode t = 0)
    let S1 : Finset (Fin 3) := Finset.univ.filter (fun t => mode t = 1)
    let S2 : Finset (Fin 3) := Finset.univ.filter (fun t => mode t = 2)
    have hcard_sum : S0.card + S1.card + S2.card = 3 := by
      have hdisj01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro t h0 h1
        have c0 := (Finset.mem_filter.mp h0).2
        have c1 := (Finset.mem_filter.mp h1).2
        rw [c0] at c1; exact absurd c1 (by decide)
      have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro t h01 h2
        have c2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have c0 := (Finset.mem_filter.mp h0).2; rw [c0] at c2; exact absurd c2 (by decide)
        · have c1 := (Finset.mem_filter.mp h1).2; rw [c1] at c2; exact absurd c2 (by decide)
      have hunion : (S0 ∪ S1) ∪ S2 = Finset.univ := by
        ext t
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        match mode t with
        | ⟨0, _⟩ => left; left; rfl
        | ⟨1, _⟩ => left; right; rfl
        | ⟨2, _⟩ => right; rfl
      rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
        hunion, Finset.card_fin]
    let LA : Matrix (Fin 2) (Fin 2) F →ₗ[F] (S0 → F) :=
      { toFun := fun A t => ∑ i : Fin 4, flattenMat A i * f t.1 i
        map_add' := fun A₁ A₂ => by
          funext t
          have hadd : flattenMat (A₁ + A₂) = flattenMat A₁ + flattenMat A₂ :=
            (flattenMat2Equiv F).map_add A₁ A₂
          simp only [hadd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c A => by
          funext t
          have hsm : flattenMat (c • A) = c • flattenMat A := (flattenMat2Equiv F).map_smul c A
          simp only [hsm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    let LB : Matrix (Fin 2) (Fin 2) F →ₗ[F] (S1 → F) :=
      { toFun := fun B t => ∑ j : Fin 4, flattenMat B j * f t.1 j
        map_add' := fun B₁ B₂ => by
          funext t
          have hadd : flattenMat (B₁ + B₂) = flattenMat B₁ + flattenMat B₂ :=
            (flattenMat2Equiv F).map_add B₁ B₂
          simp only [hadd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c B => by
          funext t
          have hsm : flattenMat (c • B) = c • flattenMat B := (flattenMat2Equiv F).map_smul c B
          simp only [hsm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    let LC : Matrix (Fin 2) (Fin 2) F →ₗ[F] (S2 → F) :=
      { toFun := fun C t => ∑ k : Fin 4, flattenMat C k * f t.1 k
        map_add' := fun C₁ C₂ => by
          funext t
          have hadd : flattenMat (C₁ + C₂) = flattenMat C₁ + flattenMat C₂ :=
            (flattenMat2Equiv F).map_add C₁ C₂
          simp only [hadd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c C => by
          funext t
          have hsm : flattenMat (c • C) = c • flattenMat C := (flattenMat2Equiv F).map_smul c C
          simp only [hsm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    let U := LinearMap.ker LA
    let V := LinearMap.ker LB
    let W := LinearMap.ker LC
    have hdimM : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by simp [Module.finrank_matrix]
    have hdimU : 4 ≤ Module.finrank F U + S0.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker LA
      rw [hdimM] at hrn
      have hle : Module.finrank F (LinearMap.range LA) ≤ S0.card :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_coe])
      change 4 ≤ Module.finrank F (LinearMap.ker LA) + S0.card
      omega
    have hdimV : 4 ≤ Module.finrank F V + S1.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker LB
      rw [hdimM] at hrn
      have hle : Module.finrank F (LinearMap.range LB) ≤ S1.card :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_coe])
      change 4 ≤ Module.finrank F (LinearMap.ker LB) + S1.card
      omega
    have hdimW : 4 ≤ Module.finrank F W + S2.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker LC
      rw [hdimM] at hrn
      have hle : Module.finrank F (LinearMap.range LC) ≤ S2.card :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_coe])
      change 4 ≤ Module.finrank F (LinearMap.ker LC) + S2.card
      omega
    have htrace_zero : ∀ A ∈ U, ∀ B ∈ V, ∀ C ∈ W, (A * B * Cᵀ).trace = 0 := by
      intro A hAU B hBV C hCW
      rw [← evalTrilinear_matMulTensor_eq_trace]
      simp only [evalTrilinear]
      have hTval : ∀ i j k : Fin 4, matMulTensor F 2 2 2 i j k = ∑ t : Fin 3, ts t ![i, j, k] := by
        intro i j k
        have := congrFun hEq ![i, j, k]
        simpa [T, tensor3ToKTensor, Finset.sum_apply] using this
      have hswap' :
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            (∑ t : Fin 3, ts t ![i, j, k]) * flattenMat A i * flattenMat B j * flattenMat C k) =
          ∑ t : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            ts t ![i, j, k] * flattenMat A i * flattenMat B j * flattenMat C k := by
        simp_rw [Finset.sum_mul]
        trans ∑ i : Fin 4, ∑ j : Fin 4, ∑ t : Fin 3, ∑ k : Fin 4,
            ts t ![i, j, k] * flattenMat A i * flattenMat B j * flattenMat C k
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        trans ∑ i : Fin 4, ∑ t : Fin 3, ∑ j : Fin 4, ∑ k : Fin 4,
            ts t ![i, j, k] * flattenMat A i * flattenMat B j * flattenMat C k
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        exact Finset.sum_comm
      simp_rw [hTval]
      rw [hswap']
      refine Finset.sum_eq_zero fun t _ => ?_
      match ht : mode t with
      | ⟨0, _⟩ =>
        have ht0 : mode t = 0 := ht
        have hAt : ∑ i : Fin 4, flattenMat A i * f t i = 0 :=
          congrFun (LinearMap.mem_ker.mp hAU) ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht0⟩⟩
        have hg0 : ∀ i j k : Fin 4, g t ![i, j, k] = g t ![0, j, k] := fun i j k =>
          hg t ![i, j, k] ![0, j, k] fun m hm' => by
            have hmne : m ≠ 0 := by
              have := Finset.notMem_singleton.mp (Finset.mem_compl.mp hm')
              rwa [ht0] at this
            fin_cases m
            · exact (hmne rfl).elim
            · rfl
            · rfl
        have hstep : ∀ i j k : Fin 4,
            ts t ![i, j, k] * flattenMat A i * flattenMat B j * flattenMat C k =
              (flattenMat A i * f t i) * (g t ![0, j, k] * flattenMat B j * flattenMat C k) := by
          intro i j k
          rw [hti t ![i, j, k], ht0, hg0 i j k]
          simp only [Matrix.cons_val_zero]
          ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        trans ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4,
            (flattenMat A i * f t i) * (g t ![0, j, k] * flattenMat B j * flattenMat C k)
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.sum_mul, hAt, zero_mul]
      | ⟨1, _⟩ =>
        have ht1 : mode t = 1 := ht
        have hBt : ∑ j : Fin 4, flattenMat B j * f t j = 0 :=
          congrFun (LinearMap.mem_ker.mp hBV) ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1⟩⟩
        have hg1 : ∀ i j k : Fin 4, g t ![i, j, k] = g t ![i, 0, k] := fun i j k =>
          hg t ![i, j, k] ![i, 0, k] fun m hm' => by
            have hmne : m ≠ 1 := by
              have := Finset.notMem_singleton.mp (Finset.mem_compl.mp hm')
              rwa [ht1] at this
            fin_cases m
            · rfl
            · exact (hmne rfl).elim
            · rfl
        have hstep : ∀ i j k : Fin 4,
            ts t ![i, j, k] * flattenMat A i * flattenMat B j * flattenMat C k =
              (flattenMat B j * f t j) * (g t ![i, 0, k] * flattenMat A i * flattenMat C k) := by
          intro i j k
          rw [hti t ![i, j, k], ht1, hg1 i j k]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        simp_rw [hstep]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.sum_mul, hBt, zero_mul]
      | ⟨2, _⟩ =>
        have ht2 : mode t = 2 := ht
        have hCt : ∑ k : Fin 4, flattenMat C k * f t k = 0 :=
          congrFun (LinearMap.mem_ker.mp hCW) ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht2⟩⟩
        have hg2 : ∀ i j k : Fin 4, g t ![i, j, k] = g t ![i, j, 0] := fun i j k =>
          hg t ![i, j, k] ![i, j, 0] fun m hm' => by
            have hmne : m ≠ 2 := by
              have := Finset.notMem_singleton.mp (Finset.mem_compl.mp hm')
              rwa [ht2] at this
            fin_cases m
            · rfl
            · rfl
            · exact (hmne rfl).elim
        have hstep : ∀ i j k : Fin 4,
            ts t ![i, j, k] * flattenMat A i * flattenMat B j * flattenMat C k =
              (flattenMat C k * f t k) * (g t ![i, j, 0] * flattenMat A i * flattenMat B j) := by
          intro i j k
          rw [hti t ![i, j, k], ht2, hg2 i j k]
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          ring
        simp_rw [hstep]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul, hCt, zero_mul]
    -- Since `S0.card + S1.card ≤ 3`, either `S1.card ≤ 1` (`finrank V ≥ 3`) or `S0.card ≤ 1` (`finrank U ≥ 3`).
    by_cases hS1 : S1.card ≤ 1
    · obtain ⟨B, hBV, hBdet⟩ := exists_det_ne_zero_of_finrank_ge_three V (by omega)
      let _ : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hBdet)
      let mulR : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
        { toFun := fun A => A * B
          map_add' := fun _ _ => Matrix.add_mul _ _ _
          map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
      have hmulR_inj : Function.Injective mulR := by
        intro A₁ A₂ hEqM
        have := congrArg (fun M => M * ⅟B) hEqM
        simpa [mulR, Matrix.mul_assoc] using this
      let P := U.map mulR
      have hPdim : Module.finrank F P = Module.finrank F U :=
        (Submodule.equivMapOfInjective mulR hmulR_inj U).symm.finrank_eq
      have hPW := finrank_add_le_four_of_trace_zero P W (by
        rintro _ ⟨A, hAU, rfl⟩ C hCW
        exact htrace_zero A hAU B hBV C hCW)
      omega
    · have hS0 : S0.card ≤ 1 := by omega
      obtain ⟨A, hAU, hAdet⟩ := exists_det_ne_zero_of_finrank_ge_three U (by omega)
      let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hAdet)
      let mulL : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
        { toFun := fun B => A * B
          map_add' := fun _ _ => Matrix.mul_add _ _ _
          map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
      have hmulL_inj : Function.Injective mulL := by
        intro B₁ B₂ hEqM
        have := congrArg (fun M => ⅟A * M) hEqM
        simpa [mulL, Matrix.mul_assoc] using this
      let P := V.map mulL
      have hPdim : Module.finrank F P = Module.finrank F V :=
        (Submodule.equivMapOfInjective mulL hmulL_inj V).symm.finrank_eq
      have hPW := finrank_add_le_four_of_trace_zero P W (by
        rintro _ ⟨B, hBV, rfl⟩ C hCW
        exact htrace_zero A hAU B hBV C hCW)
      omega
  have hsr : sliceRank (by omega : 1 ≤ 3) T = 4 := le_antisymm hle4 hge4
  exact ⟨hsr, (partitionRank_eq_sliceRank_three T).trans hsr⟩

/-- Concrete `⟨2, 2, 2⟩ / 𝔽₂` witness: exact slice rank `4` (and partition rank `4`),
strictly below bilinear tensor rank `7`. -/
theorem matMul2x2_zmod2_sliceRank_eq_four :
    sliceRank (by omega : 1 ≤ 3) (tensor3ToKTensor (matMulTensor (ZMod 2) 2 2 2)) = 4 ∧
      partitionRank (by omega : 2 ≤ 3) (tensor3ToKTensor (matMulTensor (ZMod 2) 2 2 2)) = 4 :=
  matMul2x2_sliceRank_eq_four (ZMod 2)

end PNP.TensorSliceAndPartitionRankCore

