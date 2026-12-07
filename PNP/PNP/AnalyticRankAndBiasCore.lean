/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic Rank, Zero-Fiber Counting, and Multilinear Tensor Bias Core

This module establishes the algebraic and analytic foundations of **tensor bias** and **analytic
rank** over arbitrary finite fields `𝔽_q`, following Gowers & Wolf and Lovett (*Discrete Analysis*
2019:7, `doi:10.19086/da.8654`):

1. **Multilinear `d`-Tensors & Mode Slicing (`Section 1`):**
   - Defines `MTensor F dims := ((m : Fin d) → Fin (dims m)) → F` (specializing definitionally to
     `((Fin d → Fin n) → F)` for uniform side length `n`) and multilinear evaluation `evalMTensor`.
   - Defines mode-`m₀` slicing `sliceAt T m₀ x'`, last-mode slicing `sliceLast T x'`, and head-mode
     contraction `restrictHead T u`, proving exact linearity and multilinear factorization identities.
2. **Exact Zero-Fiber Bias & Character-Sum Identity (`Section 2`):**
   - Defines `zeroFiberCountAt T m₀` (number of `(d - 1)`-tuples whose remaining linear slice is
     identically zero) and the exact rational bias `biasQ T := zeroFiberCount T / q^(∑ j, dims j)`.
   - Proves `0 < biasQ T ≤ 1` for every `(d + 2)`-tensor (`d ≥ 0`), `biasQ 0 = 1`, `biasQ T = 1 ↔ T = 0`,
     and nonzero scalar invariance `biasQ (c • T) = biasQ T`.
   - Constructs a nontrivial complex additive character `finiteFieldStdChar F : AddChar F ℂ` on
     every finite field `F` via `Algebra.trace (ZMod (ringChar F)) F` and proves the exact
     character-average identity `charAvg_eq_biasQAt`:
     `𝔼_{x}[χ(T(x))] = biasQAt T m₀` for every nontrivial `χ : AddChar F C` and every mode `m₀`.
     In particular, normalized zero-fiber probability is invariant across all tensor modes!
3. **Analytic Rank & Exact Matrix-Rank Identity (`Section 3`):**
   - Defines `analyticRank T := -Real.logb (Fintype.card F) (biasQ T)` for `(d + 2)`-tensors,
     proving `0 ≤ analyticRank T ≤ ∑_{j < d+1} dims j`, `analyticRank 0 = 0`,
     `analyticRank T = 0 ↔ T = 0`, scalar monotonicity/invariance, and for `2`-tensors (matrices)
     the exact identity `analyticRank (matrixToMTensor A) = Matrix.rank A`.
4. **Choice-Free `decide` Witnesses Over `𝔽_2` and `𝔽_4` (`Section 4`):**
   - Exhaustively verifies all `256` `2 × 2 × 2` tensors over `𝔽_2` (including `min zeroFiberCount = 7`
     and exact subadditivity `16 * zf(A + B) ≥ zf(A) * zf(B)` across all `256 × 256` pairs),
     verifies the `⟨2, 2, 2⟩` `4 × 4 × 4` matrix multiplication tensor has exactly `58 / 256`
     zero-fibers (`2 < analyticRank ⟨2,2,2⟩ < 3`, matching `log₂(256 / 58) ≈ 2.142`), and constructs
     an explicit `4`-element non-prime field `F4` (`𝔽_4`, `char = 2`) with a concrete integer-valued
     trace character witnessing `∑ χ₄(T) = 4² * zeroFiberCount T`.

**Prior-art credit:** Independent Lean 4 formalizations of Lovett's analytic rank appear in
`https://github.com/google-deepmind/formal-papers` (`91adefe6`, released 2026-12-05:
`AnalyticRank.lean`). Unique additions here include the exact `MTensor` non-uniform dimension
framework, choice-free kernel `decide` witnesses (`256` `2×2×2` `𝔽_2` tensors, `⟨2,2,2⟩ = 58/256`,
explicit `F4` field & trace character), and downstream bridges to complexity rank barriers.
-/

namespace PNP.AnalyticRankAndBiasCore

open scoped BigOperators Matrix

/-! ## Section 1: Multilinear `d`-Tensors, Slicing, and Mode Contraction -/

/-- A multilinear `d`-tensor over `F` with mode dimensions `dims : Fin d → Nat`. When
`dims = fun _ => n`, this is definitionally `(Fin d → Fin n) → F`. -/
abbrev MTensor (F : Type*) {d : Nat} (dims : Fin d → Nat) : Type _ :=
  ((m : Fin d) → Fin (dims m)) → F

/-- Vector tuple argument `(x_0, ..., x_{d-1})` for a multilinear `d`-tensor. -/
abbrev MArg (F : Type*) {d : Nat} (dims : Fin d → Nat) : Type _ :=
  (m : Fin d) → (Fin (dims m) → F)

/-- Multilinear form evaluation `T(x_0, ..., x_{d-1}) = ∑_{idx} T_{idx} ∏_m x_m(idx_m)`. -/
def evalMTensor {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin d → Nat}
    (T : MTensor F dims) (x : MArg F dims) : F :=
  ∑ idx : ((m : Fin d) → Fin (dims m)), T idx * ∏ m : Fin d, x m (idx m)

/-- Evaluation of the zero tensor vanishes identically. -/
@[simp] theorem evalMTensor_zero {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin d → Nat}
    (x : MArg F dims) : evalMTensor (0 : MTensor F dims) x = 0 := by
  simp [evalMTensor]

/-- Multilinear evaluation is additive in the tensor argument. -/
theorem evalMTensor_add {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin d → Nat}
    (A B : MTensor F dims) (x : MArg F dims) :
    evalMTensor (A + B) x = evalMTensor A x + evalMTensor B x := by
  simp only [evalMTensor, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Multilinear evaluation commutes with scalar multiplication of the tensor. -/
theorem evalMTensor_smul {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin d → Nat}
    (c : F) (T : MTensor F dims) (x : MArg F dims) :
    evalMTensor (c • T) x = c * evalMTensor T x := by
  simp only [evalMTensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  ring

/-- Helper equivalence splitting `(m : Fin (d + 1)) → α m` at mode `m₀ : Fin (d + 1)` into
`α m₀ × ((j : Fin d) → α (m₀.succAbove j))`. -/
def piSplitAtMode {d : Nat} (m₀ : Fin (d + 1)) (α : Fin (d + 1) → Type*) :
    ((m : Fin (d + 1)) → α m) ≃ α m₀ × ((j : Fin d) → α (m₀.succAbove j)) where
  toFun x := (x m₀, fun j => x (m₀.succAbove j))
  invFun p := m₀.insertNth p.1 p.2
  left_inv x := by
    ext m
    by_cases hm : m = m₀
    · subst hm; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      simp
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext <;> simp

/-- Helper equivalence splitting `(m : Fin (d + 1)) → α m` at mode `0` into
`α 0 × ((j : Fin d) → α j.succ)`. -/
def piSplitHead {d : Nat} (α : Fin (d + 1) → Type*) :
    ((m : Fin (d + 1)) → α m) ≃ α 0 × ((j : Fin d) → α j.succ) where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    ext m
    refine Fin.cases (by simp) (fun j => by simp) m
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext <;> simp

/-- Helper equivalence splitting `(m : Fin (d + 1)) → α m` at the last mode `Fin.last d` into
`((j : Fin d) → α j.castSucc) × α (Fin.last d)`. -/
def piSplitLast {d : Nat} (α : Fin (d + 1) → Type*) :
    ((m : Fin (d + 1)) → α m) ≃ ((j : Fin d) → α j.castSucc) × α (Fin.last d) where
  toFun x := (fun j => x j.castSucc, x (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by
    ext m
    refine Fin.lastCases (by simp) (fun j => by simp) m
  right_inv p := by
    rcases p with ⟨f, a⟩
    ext <;> simp

/-- Dependent index insertion at mode `m₀ : Fin (d + 1)`. -/
abbrev insertIdx {d : Nat} {dims : Fin (d + 1) → Nat} (m₀ : Fin (d + 1))
    (i : Fin (dims m₀)) (idx' : (j : Fin d) → Fin (dims (m₀.succAbove j))) :
    (m : Fin (d + 1)) → Fin (dims m) :=
  m₀.insertNth (α := fun m => Fin (dims m)) i idx'

/-- Dependent index snoc at mode `Fin.last d`. -/
abbrev snocIdx {d : Nat} {dims : Fin (d + 1) → Nat}
    (idx' : (j : Fin d) → Fin (dims j.castSucc)) (i : Fin (dims (Fin.last d))) :
    (m : Fin (d + 1)) → Fin (dims m) :=
  Fin.snoc (α := fun m => Fin (dims m)) idx' i

/-- Dependent index cons at mode `0`. -/
abbrev consIdx {d : Nat} {dims : Fin (d + 1) → Nat}
    (i : Fin (dims 0)) (idx' : (j : Fin d) → Fin (dims j.succ)) :
    (m : Fin (d + 1)) → Fin (dims m) :=
  Fin.cons (α := fun m => Fin (dims m)) i idx'

/-- Dependent argument cons at mode `0`. -/
abbrev consArg {F : Type*} {d : Nat} {dims : Fin (d + 1) → Nat}
    (u : Fin (dims 0) → F) (x' : MArg F (fun j => dims j.succ)) : MArg F dims :=
  Fin.cons (α := fun m => Fin (dims m) → F) u x'

/-- Fiber slice of a `(d + 1)`-tensor `T` at mode `m₀` given remaining arguments `x'`:
returns the linear functional on mode `m₀`. -/
def sliceAt {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (m₀ : Fin (d + 1))
    (x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F) : Fin (dims m₀) → F :=
  fun i => ∑ idx' : ((j : Fin d) → Fin (dims (m₀.succAbove j))),
    T (insertIdx m₀ i idx') * ∏ j : Fin d, x' j (idx' j)

/-- Last-mode fiber slice `T(x_0, ..., x_{d-1}, ·) : Fin (dims (Fin.last d)) → F`. -/
def sliceLast {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims)
    (x' : (j : Fin d) → Fin (dims j.castSucc) → F) : Fin (dims (Fin.last d)) → F :=
  fun i => ∑ idx' : ((j : Fin d) → Fin (dims j.castSucc)),
    T (snocIdx idx' i) * ∏ j : Fin d, x' j (idx' j)

/-- Head-mode fiber slice `T(·, x_1, ..., x_d) : Fin (dims 0) → F`. -/
def sliceHead {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims)
    (x' : (j : Fin d) → Fin (dims j.succ) → F) : Fin (dims 0) → F :=
  fun i => ∑ idx' : ((j : Fin d) → Fin (dims j.succ)),
    T (consIdx i idx') * ∏ j : Fin d, x' j (idx' j)

/-- Factoring `evalMTensor` as the inner product of `sliceAt T m₀` with `x m₀`. -/
theorem evalMTensor_eq_sum_sliceAt {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (m₀ : Fin (d + 1)) (x : MArg F dims) :
    evalMTensor T x =
      ∑ i : Fin (dims m₀),
        sliceAt T m₀ (fun j => x (m₀.succAbove j)) i * x m₀ i := by
  dsimp only [evalMTensor, sliceAt]
  let e := piSplitAtMode m₀ (fun m => Fin (dims m))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  change (∑ i : Fin (dims m₀), ∑ idx' : ((j : Fin d) → Fin (dims (m₀.succAbove j))),
      T (insertIdx m₀ i idx') * ∏ m : Fin (d + 1), x m (insertIdx m₀ i idx' m)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  have hprod : (∏ m : Fin (d + 1), x m (insertIdx m₀ i idx' m)) =
      x m₀ i * ∏ j : Fin d, x (m₀.succAbove j) (idx' j) := by
    let g : Fin (d + 1) → F := fun m => x m (insertIdx m₀ i idx' m)
    change (∏ m : Fin (d + 1), g m) = _
    rw [Fin.prod_univ_succAbove g m₀]
    congr 1
    · simp [g, insertIdx]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [g, insertIdx]
  rw [hprod]
  ring

/-- Factoring `evalMTensor` as the inner product of `sliceLast T` with `x (Fin.last d)`. -/
theorem evalMTensor_eq_sum_sliceLast {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (x : MArg F dims) :
    evalMTensor T x =
      ∑ i : Fin (dims (Fin.last d)),
        sliceLast T (fun j => x j.castSucc) i * x (Fin.last d) i := by
  dsimp only [evalMTensor, sliceLast]
  let e := piSplitLast (fun m => Fin (dims m))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ i : Fin (dims (Fin.last d)), ∑ idx' : ((j : Fin d) → Fin (dims j.castSucc)),
      T (snocIdx idx' i) * ∏ m : Fin (d + 1), x m (snocIdx idx' i m)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  have hprod : (∏ m : Fin (d + 1), x m (snocIdx idx' i m)) =
      (∏ j : Fin d, x j.castSucc (idx' j)) * x (Fin.last d) i := by
    let g : Fin (d + 1) → F := fun m => x m (snocIdx idx' i m)
    change (∏ m : Fin (d + 1), g m) = _
    rw [Fin.prod_univ_castSucc g]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [g, snocIdx]
    · simp [g, snocIdx]
  rw [hprod]
  ring

/-- Factoring `evalMTensor` as the inner product of `sliceHead T` with `x 0`. -/
theorem evalMTensor_eq_sum_sliceHead {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (x : MArg F dims) :
    evalMTensor T x =
      ∑ i : Fin (dims 0), sliceHead T (fun j => x j.succ) i * x 0 i := by
  dsimp only [evalMTensor, sliceHead]
  let e := piSplitHead (fun m => Fin (dims m))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  change (∑ i : Fin (dims 0), ∑ idx' : ((j : Fin d) → Fin (dims j.succ)),
      T (consIdx i idx') * ∏ m : Fin (d + 1), x m (consIdx i idx' m)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  have hprod : (∏ m : Fin (d + 1), x m (consIdx i idx' m)) =
      x 0 i * ∏ j : Fin d, x j.succ (idx' j) := by
    let g : Fin (d + 1) → F := fun m => x m (consIdx i idx' m)
    change (∏ m : Fin (d + 1), g m) = _
    rw [Fin.prod_univ_succ g]
    simp [g, consIdx]
  rw [hprod]
  ring

/-- `sliceAt` vanishes identically on all inputs `x'` iff the tensor `T` is zero. -/
theorem sliceAt_eq_zero_forall_iff {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    (∀ x', sliceAt T m₀ x' = 0) ↔ T = 0 := by
  constructor
  · intro hall
    funext idx
    let x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F :=
      fun j r => if r = idx (m₀.succAbove j) then 1 else 0
    have h0 := congrFun (hall x') (idx m₀)
    dsimp only [sliceAt, Pi.zero_apply] at h0
    have hsplit : insertIdx m₀ (idx m₀) (fun j => idx (m₀.succAbove j)) = idx :=
      (piSplitAtMode m₀ (fun m => Fin (dims m))).left_inv idx
    rw [Finset.sum_eq_single (fun j => idx (m₀.succAbove j))] at h0
    · have hprod : (∏ j : Fin d, x' j (idx (m₀.succAbove j))) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [x']
      rw [hsplit, hprod, mul_one] at h0
      exact h0
    · intro idx' _ hne
      have hex : ∃ j : Fin d, idx' j ≠ idx (m₀.succAbove j) := by
        by_contra hc
        push Not at hc
        exact hne (funext hc)
      obtain ⟨j, hj⟩ := hex
      have hp0 : (∏ k : Fin d, x' k (idx' k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [x', hj])
      rw [hp0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro hT x'
    subst hT
    funext i
    simp [sliceAt]

/-- `sliceLast` vanishes identically on all inputs `x'` iff the tensor `T` is zero. -/
theorem sliceLast_eq_zero_forall_iff {F : Type*} [CommRing F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) :
    (∀ x', sliceLast T x' = 0) ↔ T = 0 := by
  constructor
  · intro hall
    funext idx
    let x' : (j : Fin d) → Fin (dims j.castSucc) → F :=
      fun j r => if r = idx j.castSucc then 1 else 0
    have h0 := congrFun (hall x') (idx (Fin.last d))
    dsimp only [sliceLast, Pi.zero_apply] at h0
    have hsplit : Fin.snoc (fun j : Fin d => idx j.castSucc) (idx (Fin.last d)) = idx :=
      (piSplitLast (fun m => Fin (dims m))).left_inv idx
    change (∑ idx' ∈ Finset.univ,
      T (Fin.snoc idx' (idx (Fin.last d))) * ∏ j : Fin d, x' j (idx' j)) = 0 at h0
    rw [Finset.sum_eq_single (fun j : Fin d => idx j.castSucc)] at h0
    · have hprod : (∏ j : Fin d, x' j (idx j.castSucc)) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [x']
      rw [hsplit, hprod, mul_one] at h0
      exact h0
    · intro idx' _ hne
      have hex : ∃ j : Fin d, idx' j ≠ idx j.castSucc := by
        by_contra hc
        push Not at hc
        exact hne (funext hc)
      obtain ⟨j, hj⟩ := hex
      have hp0 : (∏ k : Fin d, x' k (idx' k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [x', hj])
      rw [hp0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro hT x'
    subst hT
    funext i
    simp [sliceLast]

/-- `sliceAt T m₀` is additive in the tensor `T`. -/
theorem sliceAt_add {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (A B : MTensor F dims) (m₀ : Fin (d + 1))
    (x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F) :
    sliceAt (A + B) m₀ x' = sliceAt A m₀ x' + sliceAt B m₀ x' := by
  funext i
  simp [sliceAt, add_mul, Finset.sum_add_distrib]

/-- `sliceLast T` is additive in the tensor `T`. -/
theorem sliceLast_add {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (A B : MTensor F dims) (x' : (j : Fin d) → Fin (dims j.castSucc) → F) :
    sliceLast (A + B) x' = sliceLast A x' + sliceLast B x' := by
  funext i
  simp [sliceLast, add_mul, Finset.sum_add_distrib]

/-- `sliceHead T` is additive in the tensor `T`. -/
theorem sliceHead_add {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (A B : MTensor F dims) (x' : (j : Fin d) → Fin (dims j.succ) → F) :
    sliceHead (A + B) x' = sliceHead A x' + sliceHead B x' := by
  funext i
  simp [sliceHead, add_mul, Finset.sum_add_distrib]

/-- `sliceAt T m₀` commutes with scalar multiplication of `T`. -/
theorem sliceAt_smul {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (c : F) (T : MTensor F dims) (m₀ : Fin (d + 1))
    (x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F) :
    sliceAt (c • T) m₀ x' = c • sliceAt T m₀ x' := by
  funext i
  simp only [sliceAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  ring

/-- `sliceLast T` commutes with scalar multiplication of `T`. -/
theorem sliceLast_smul {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (c : F) (T : MTensor F dims) (x' : (j : Fin d) → Fin (dims j.castSucc) → F) :
    sliceLast (c • T) x' = c • sliceLast T x' := by
  funext i
  simp only [sliceLast, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  ring

/-- For `d + 2` modes, the zero-tuple slice at any mode vanishes identically. -/
theorem sliceAt_zero_arg {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) (m₀ : Fin (d + 2)) :
    sliceAt T m₀ 0 = 0 := by
  funext i
  dsimp only [sliceAt, Pi.zero_apply]
  refine Finset.sum_eq_zero fun idx' _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) (by simp), mul_zero]

/-- For `d + 2` modes, the zero-tuple last slice vanishes identically. -/
theorem sliceLast_zero_arg {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) :
    sliceLast T 0 = 0 := by
  funext i
  dsimp only [sliceLast, Pi.zero_apply]
  refine Finset.sum_eq_zero fun idx' _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) (by simp), mul_zero]

/-- For `d + 2` modes, the zero-tuple head slice vanishes identically. -/
theorem sliceHead_zero_arg {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) :
    sliceHead T 0 = 0 := by
  funext i
  dsimp only [sliceHead, Pi.zero_apply]
  refine Finset.sum_eq_zero fun idx' _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) (by simp), mul_zero]

/-- Contracting mode `0` of a `(d + 1)`-tensor `T` with vector `u : Fin (dims 0) → F`
produces a `d`-tensor on the remaining modes `fun j => dims j.succ`. -/
def restrictHead {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (u : Fin (dims 0) → F) : MTensor F (fun j => dims j.succ) :=
  fun idx' => ∑ i : Fin (dims 0), T (consIdx i idx') * u i

/-- Evaluating `restrictHead T u` on `x'` equals `evalMTensor T (consArg u x')`. -/
theorem evalMTensor_restrictHead {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (u : Fin (dims 0) → F) (x' : MArg F (fun j => dims j.succ)) :
    evalMTensor (restrictHead T u) x' = evalMTensor T (consArg u x') := by
  dsimp only [evalMTensor, restrictHead]
  let e := piSplitHead (fun m => Fin (dims m))
  symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ idx' : ((j : Fin d) → Fin (dims j.succ)), ∑ i : Fin (dims 0),
      T (consIdx i idx') * ∏ m : Fin (d + 1), consArg u x' m (consIdx i idx' m)) = _
  refine Finset.sum_congr rfl fun idx' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod : (∏ m : Fin (d + 1), consArg u x' m (consIdx i idx' m)) =
      u i * ∏ j : Fin d, x' j (idx' j) := by
    let g : Fin (d + 1) → F := fun m => consArg u x' m (consIdx i idx' m)
    change (∏ m : Fin (d + 1), g m) = _
    rw [Fin.prod_univ_succ g]
    simp [g, consArg, consIdx]
  rw [hprod]
  ring

/-- `restrictHead` is additive in the tensor argument. -/
theorem restrictHead_add {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (A B : MTensor F dims) (u : Fin (dims 0) → F) :
    restrictHead (A + B) u = restrictHead A u + restrictHead B u := by
  funext idx'
  simp [restrictHead, add_mul, Finset.sum_add_distrib]

/-- `restrictHead` commutes with scalar multiplication of the tensor. -/
theorem restrictHead_smul {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 1) → Nat}
    (c : F) (T : MTensor F dims) (u : Fin (dims 0) → F) :
    restrictHead (c • T) u = c • restrictHead T u := by
  funext idx'
  simp only [restrictHead, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Pattern-matched head cons for `j ↦ Fin (dims j.castSucc)`. -/
def consCastSucc {d : Nat} {dims : Fin (d + 2) → Nat}
    (u₀ : Fin (dims 0)) (idx'' : (j : Fin d) → Fin (dims j.succ.castSucc)) :
    (j : Fin (d + 1)) → Fin (dims j.castSucc)
  | ⟨0, _⟩ => u₀
  | ⟨j + 1, hj⟩ => idx'' ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- `sliceLast` of a `(d + 2)`-tensor equals `sliceLast` of its head contraction `restrictHead`. -/
theorem sliceLast_restrictHead {F : Type*} [CommSemiring F] {d : Nat} {dims : Fin (d + 2) → Nat}
    (T : MTensor F dims) (x' : (j : Fin (d + 1)) → Fin (dims j.castSucc) → F) :
    sliceLast T x' = sliceLast (restrictHead T (x' 0)) (fun j => x' j.succ) := by
  funext i
  dsimp only [sliceLast, restrictHead]
  let e : ((j : Fin (d + 1)) → Fin (dims j.castSucc)) ≃
      Fin (dims 0) × ((j : Fin d) → Fin (dims j.succ.castSucc)) :=
    { toFun := fun f => (f 0, fun j => f j.succ)
      invFun := fun p => consCastSucc p.1 p.2
      left_inv := fun f => by
        funext j
        rcases j with ⟨_ | k, hk⟩
        · rfl
        · rfl
      right_inv := fun p => by
        rcases p with ⟨a, f⟩
        ext <;> rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ idx'' : ((j : Fin d) → Fin (dims j.succ.castSucc)), ∑ u₀ : Fin (dims 0),
      T (snocIdx (consCastSucc u₀ idx'') i) *
        ∏ j : Fin (d + 1), x' j (consCastSucc u₀ idx'' j)) = _
  refine Finset.sum_congr rfl fun idx'' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  have hidx : snocIdx (consCastSucc u₀ idx'') i = consIdx u₀ (snocIdx idx'' i) := by
    funext m
    apply Fin.ext
    rcases m with ⟨_ | k, hm⟩
    · change (Fin.snoc (α := fun r => Fin (dims r)) (consCastSucc u₀ idx'') i
        (0 : Fin (d + 1)).castSucc).val =
        (Fin.cons (α := fun r => Fin (dims r)) u₀ (snocIdx idx'' i) 0).val
      rw [Fin.snoc_castSucc]
      rfl
    · by_cases hlast : k = d
      · have h1 : (⟨k + 1, hm⟩ : Fin (d + 2)) = Fin.last (d + 1) := by
          ext; simp [hlast]
        have h2 : (⟨k + 1, hm⟩ : Fin (d + 2)) = (Fin.last d).succ := by
          ext; simp [hlast]
        conv_lhs => rw [h1]
        conv_rhs => rw [h2]
        dsimp only [snocIdx, consIdx]
        rw [Fin.snoc_last, Fin.cons_succ, Fin.snoc_last]
      · have hlt : k < d := by omega
        let j : Fin d := ⟨k, hlt⟩
        have h1 : (⟨k + 1, hm⟩ : Fin (d + 2)) = j.succ.castSucc := rfl
        have h2 : (⟨k + 1, hm⟩ : Fin (d + 2)) = j.castSucc.succ := rfl
        conv_lhs => rw [h1]
        conv_rhs => rw [h2]
        dsimp only [snocIdx, consIdx]
        rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
        rfl
  have hprod : (∏ j : Fin (d + 1), x' j (consCastSucc u₀ idx'' j)) =
      x' 0 u₀ * ∏ j : Fin d, x' j.succ (idx'' j) := by
    let g : Fin (d + 1) → F := fun j => x' j (consCastSucc u₀ idx'' j)
    change (∏ j : Fin (d + 1), g j) = _
    rw [Fin.prod_univ_succ g]
    rfl
  rw [hidx, hprod]
  ring

/-! ## Section 2: Zero-Fiber Counting, Exact Rational Bias, and Character Averages -/

/-- Number of `d`-tuples `x'` on modes `≠ m₀` whose mode-`m₀` slice `sliceAt T m₀ x'` is `0`. -/
def zeroFiberCountAt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) : Nat :=
  (Finset.univ.filter fun x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F =>
    sliceAt T m₀ x' = 0).card

/-- Standard last-mode zero-fiber count `#{x' | sliceLast T x' = 0}`. -/
def zeroFiberCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) : Nat :=
  (Finset.univ.filter fun x' : (j : Fin d) → Fin (dims j.castSucc) → F =>
    sliceLast T x' = 0).card

/-- Head-mode zero-fiber count `#{x' | sliceHead T x' = 0}`. -/
def zeroFiberCountHead {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) : Nat :=
  (Finset.univ.filter fun x' : (j : Fin d) → Fin (dims j.succ) → F =>
    sliceHead T x' = 0).card

/-- Cardinality of the non-`m₀` argument domain `(j : Fin d) → Fin (dims (m₀.succAbove j)) → F`. -/
def prefixCardAt (F : Type*) [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat)
    (m₀ : Fin (d + 1)) : Nat :=
  (Fintype.card F) ^ (∑ j : Fin d, dims (m₀.succAbove j))

/-- Cardinality of the last-mode prefix domain `x_0, ..., x_{d-1}`. -/
def prefixCard (F : Type*) [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat) : Nat :=
  (Fintype.card F) ^ (∑ j : Fin d, dims j.castSucc)

/-- Cardinality of the head-mode suffix domain `x_1, ..., x_d`. -/
def suffixCardHead (F : Type*) [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat) : Nat :=
  (Fintype.card F) ^ (∑ j : Fin d, dims j.succ)

/-- `Fintype.card` of the non-`m₀` argument domain equals `prefixCardAt F dims m₀`. -/
theorem card_prefixArgAt (F : Type*) [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat)
    (m₀ : Fin (d + 1)) :
    Fintype.card ((j : Fin d) → Fin (dims (m₀.succAbove j)) → F) = prefixCardAt F dims m₀ := by
  simp [prefixCardAt, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

/-- `Fintype.card` of the last-mode prefix domain equals `prefixCard F dims`. -/
theorem card_prefixArg (F : Type*) [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat) :
    Fintype.card ((j : Fin d) → Fin (dims j.castSucc) → F) = prefixCard F dims := by
  simp [prefixCard, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

/-- `Fintype.card` of the head-mode suffix domain equals `suffixCardHead F dims`. -/
theorem card_suffixArgHead (F : Type*) [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat) :
    Fintype.card ((j : Fin d) → Fin (dims j.succ) → F) = suffixCardHead F dims := by
  simp [suffixCardHead, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

/-- `prefixCardAt F dims m₀` is strictly positive for every finite field `F`. -/
theorem prefixCardAt_pos (F : Type*) [Field F] [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat)
    (m₀ : Fin (d + 1)) : 0 < prefixCardAt F dims m₀ :=
  Nat.pow_pos Fintype.card_pos

/-- `prefixCard F dims` is strictly positive for every finite field `F`. -/
theorem prefixCard_pos (F : Type*) [Field F] [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat) :
    0 < prefixCard F dims :=
  Nat.pow_pos Fintype.card_pos

/-- `suffixCardHead F dims` is strictly positive for every finite field `F`. -/
theorem suffixCardHead_pos (F : Type*) [Field F] [Fintype F] {d : Nat} (dims : Fin (d + 1) → Nat) :
    0 < suffixCardHead F dims :=
  Nat.pow_pos Fintype.card_pos

/-- Exact rational bias of a `(d + 1)`-tensor at mode `m₀`:
`biasQAt T m₀ = zeroFiberCountAt T m₀ / prefixCardAt F dims m₀`. -/
def biasQAt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) : ℚ :=
  (zeroFiberCountAt T m₀ : ℚ) / (prefixCardAt F dims m₀ : ℚ)

/-- Standard exact rational bias `biasQ T = zeroFiberCount T / prefixCard F dims`. -/
def biasQ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) : ℚ :=
  (zeroFiberCount T : ℚ) / (prefixCard F dims : ℚ)

/-- Head-mode exact rational bias `biasQHead T = zeroFiberCountHead T / suffixCardHead F dims`. -/
def biasQHead {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) : ℚ :=
  (zeroFiberCountHead T : ℚ) / (suffixCardHead F dims : ℚ)

/-- `zeroFiberCountAt T m₀ ≤ prefixCardAt F dims m₀`. -/
theorem zeroFiberCountAt_le_prefixCardAt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    zeroFiberCountAt T m₀ ≤ prefixCardAt F dims m₀ := by
  rw [zeroFiberCountAt, ← card_prefixArgAt F dims m₀]
  exact Finset.card_filter_le _ _

/-- `zeroFiberCount T ≤ prefixCard F dims`. -/
theorem zeroFiberCount_le_prefixCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    zeroFiberCount T ≤ prefixCard F dims := by
  rw [zeroFiberCount, ← card_prefixArg F dims]
  exact Finset.card_filter_le _ _

/-- `0 ≤ biasQAt T m₀ ≤ 1`. -/
theorem biasQAt_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    0 ≤ biasQAt T m₀ ∧ biasQAt T m₀ ≤ 1 := by
  have hpos : (0 : ℚ) < (prefixCardAt F dims m₀ : ℚ) := by
    exact_mod_cast prefixCardAt_pos F dims m₀
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hpos.le
  · rw [biasQAt, div_le_one hpos]
    exact_mod_cast zeroFiberCountAt_le_prefixCardAt T m₀

/-- `0 ≤ biasQ T ≤ 1`. -/
theorem biasQ_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    0 ≤ biasQ T ∧ biasQ T ≤ 1 := by
  have hpos : (0 : ℚ) < (prefixCard F dims : ℚ) := by
    exact_mod_cast prefixCard_pos F dims
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hpos.le
  · rw [biasQ, div_le_one hpos]
    exact_mod_cast zeroFiberCount_le_prefixCard T

/-- For any `(d + 2)`-tensor (`≥ 2` modes), the zero prefix tuple always yields a zero slice, so
`1 ≤ zeroFiberCountAt T m₀`. -/
theorem one_le_zeroFiberCountAt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 2)) :
    1 ≤ zeroFiberCountAt T m₀ := by
  refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact sliceAt_zero_arg T m₀

/-- `1 ≤ zeroFiberCount T` for every `(d + 2)`-tensor. -/
theorem one_le_zeroFiberCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    1 ≤ zeroFiberCount T := by
  refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact sliceLast_zero_arg T

/-- Strict positivity `0 < biasQAt T m₀` for every `(d + 2)`-tensor. -/
theorem biasQAt_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 2)) :
    0 < biasQAt T m₀ := by
  have hpos : (0 : ℚ) < (prefixCardAt F dims m₀ : ℚ) := by
    exact_mod_cast prefixCardAt_pos F dims m₀
  have h1 : (1 : ℚ) ≤ (zeroFiberCountAt T m₀ : ℚ) := by
    exact_mod_cast one_le_zeroFiberCountAt T m₀
  exact div_pos (lt_of_lt_of_le zero_lt_one h1) hpos

/-- Strict positivity `0 < biasQ T` for every `(d + 2)`-tensor. -/
theorem biasQ_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    0 < biasQ T := by
  have hpos : (0 : ℚ) < (prefixCard F dims : ℚ) := by
    exact_mod_cast prefixCard_pos F dims
  have h1 : (1 : ℚ) ≤ (zeroFiberCount T : ℚ) := by
    exact_mod_cast one_le_zeroFiberCount T
  exact div_pos (lt_of_lt_of_le zero_lt_one h1) hpos

/-- Exact lower bound `(prefixCard F dims)⁻¹ ≤ biasQ T` for `(d + 2)`-tensors. -/
theorem biasQ_ge_inv_prefixCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    (prefixCard F dims : ℚ)⁻¹ ≤ biasQ T := by
  have hpos : (0 : ℚ) < (prefixCard F dims : ℚ) := by
    exact_mod_cast prefixCard_pos F dims
  have h1 : (1 : ℚ) ≤ (zeroFiberCount T : ℚ) := by
    exact_mod_cast one_le_zeroFiberCount T
  rw [biasQ, inv_eq_one_div]
  exact div_le_div_of_nonneg_right h1 hpos.le

/-- `biasQAt 0 m₀ = 1`. -/
@[simp] theorem biasQAt_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (m₀ : Fin (d + 1)) :
    biasQAt (0 : MTensor F dims) m₀ = 1 := by
  have hne : (prefixCardAt F dims m₀ : ℚ) ≠ 0 := by
    exact_mod_cast (prefixCardAt_pos F dims m₀).ne'
  have hcnt : zeroFiberCountAt (0 : MTensor F dims) m₀ = prefixCardAt F dims m₀ := by
    rw [zeroFiberCountAt, ← card_prefixArgAt F dims m₀]
    rw [Finset.filter_true_of_mem]
    · exact Finset.card_univ
    · intro x' _; exact (sliceAt_eq_zero_forall_iff (0 : MTensor F dims) m₀).mpr rfl x'
  rw [biasQAt, hcnt, div_self hne]

/-- `biasQ 0 = 1`. -/
@[simp] theorem biasQ_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} :
    biasQ (0 : MTensor F dims) = 1 := by
  have hne : (prefixCard F dims : ℚ) ≠ 0 := by
    exact_mod_cast (prefixCard_pos F dims).ne'
  have hcnt : zeroFiberCount (0 : MTensor F dims) = prefixCard F dims := by
    rw [zeroFiberCount, ← card_prefixArg F dims]
    rw [Finset.filter_true_of_mem]
    · exact Finset.card_univ
    · intro x' _; exact (sliceLast_eq_zero_forall_iff (0 : MTensor F dims)).mpr rfl x'
  rw [biasQ, hcnt, div_self hne]

/-- `biasQAt T m₀ = 1 ↔ T = 0`. -/
theorem biasQAt_eq_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    biasQAt T m₀ = 1 ↔ T = 0 := by
  constructor
  · intro h
    have hne : (prefixCardAt F dims m₀ : ℚ) ≠ 0 := by
      exact_mod_cast (prefixCardAt_pos F dims m₀).ne'
    have hcard : zeroFiberCountAt T m₀ = prefixCardAt F dims m₀ := by
      have hq : (zeroFiberCountAt T m₀ : ℚ) = (prefixCardAt F dims m₀ : ℚ) := by
        rw [biasQAt, div_eq_one_iff_eq hne] at h
        exact h
      exact_mod_cast hq
    rw [zeroFiberCountAt, ← card_prefixArgAt F dims m₀] at hcard
    have hsub := Finset.eq_univ_of_card _ hcard
    refine (sliceAt_eq_zero_forall_iff T m₀).mp fun x' => ?_
    have hx : x' ∈ Finset.univ.filter
        (fun x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F => sliceAt T m₀ x' = 0) := by
      rw [hsub]; exact Finset.mem_univ x'
    exact (Finset.mem_filter.mp hx).2
  · intro hT; subst hT; exact biasQAt_zero m₀

/-- `biasQ T = 1 ↔ T = 0`. -/
theorem biasQ_eq_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    biasQ T = 1 ↔ T = 0 := by
  constructor
  · intro h
    have hne : (prefixCard F dims : ℚ) ≠ 0 := by
      exact_mod_cast (prefixCard_pos F dims).ne'
    have hcard : zeroFiberCount T = prefixCard F dims := by
      have hq : (zeroFiberCount T : ℚ) = (prefixCard F dims : ℚ) := by
        rw [biasQ, div_eq_one_iff_eq hne] at h
        exact h
      exact_mod_cast hq
    rw [zeroFiberCount, ← card_prefixArg F dims] at hcard
    have hsub := Finset.eq_univ_of_card _ hcard
    refine (sliceLast_eq_zero_forall_iff T).mp fun x' => ?_
    have hx : x' ∈ Finset.univ.filter
        (fun x' : (j : Fin d) → Fin (dims j.castSucc) → F => sliceLast T x' = 0) := by
      rw [hsub]; exact Finset.mem_univ x'
    exact (Finset.mem_filter.mp hx).2
  · intro hT; subst hT; exact biasQ_zero

/-- Nonzero scalar multiplication preserves `biasQ`. -/
theorem biasQ_smul_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} {c : F} (hc : c ≠ 0) (T : MTensor F dims) :
    biasQ (c • T) = biasQ T := by
  have hzf : zeroFiberCount (c • T) = zeroFiberCount T := by
    unfold zeroFiberCount
    congr 1
    refine Finset.filter_congr fun x' _ => ?_
    rw [sliceLast_smul]
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc
    · intro h
      rw [h, smul_zero]
  rw [biasQ, biasQ, hzf]

/-- Nonzero scalar multiplication preserves `biasQAt`. -/
theorem biasQAt_smul_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} {c : F} (hc : c ≠ 0)
    (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    biasQAt (c • T) m₀ = biasQAt T m₀ := by
  have hzf : zeroFiberCountAt (c • T) m₀ = zeroFiberCountAt T m₀ := by
    unfold zeroFiberCountAt
    congr 1
    refine Finset.filter_congr fun x' _ => ?_
    rw [sliceAt_smul]
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc
    · intro h
      rw [h, smul_zero]
  rw [biasQAt, biasQAt, hzf]

/-- Recursive decomposition of `biasQ` over head-mode contractions `restrictHead T u`
for any `(d + 2)`-tensor `T`. -/
theorem biasQ_eq_avg_restrictHead {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    biasQ T =
      (∑ u : Fin (dims 0) → F, biasQ (restrictHead T u)) /
        ((Fintype.card F ^ dims 0 : Nat) : ℚ) := by
  have hprefix : prefixCard F dims =
      Fintype.card F ^ dims 0 * prefixCard F (fun j => dims j.succ) := by
    simp only [prefixCard, Fin.sum_univ_succ]
    simp [pow_add]
  have hzf : zeroFiberCount T = ∑ u : Fin (dims 0) → F, zeroFiberCount (restrictHead T u) := by
    simp only [zeroFiberCount]
    let e := piSplitHead (fun j : Fin (d + 1) => Fin (dims j.castSucc) → F)
    have hcard :
        (Finset.univ.filter fun x' : (j : Fin (d + 1)) → Fin (dims j.castSucc) → F =>
          sliceLast T x' = 0).card =
        (Finset.univ.sigma fun u : Fin (dims 0) → F =>
          Finset.univ.filter fun y' : (j : Fin d) → Fin (dims j.succ.castSucc) → F =>
            sliceLast (restrictHead T u) y' = 0).card := by
      refine Finset.card_bij
        (fun x' _ => ⟨(e x').1, (e x').2⟩)
        (fun x' hx' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          refine ⟨Finset.mem_univ _, ?_⟩
          change sliceLast (restrictHead T (x' 0)) (fun j => x' j.succ) = 0
          rw [← sliceLast_restrictHead]
          exact hx')
        (fun x₁ _ x₂ _ h => by
          have h1 : (e x₁).1 = (e x₂).1 := congrArg Sigma.fst h
          have h2 : (e x₁).2 = (e x₂).2 := eq_of_heq (Sigma.ext_iff.mp h).2
          exact e.injective (Prod.ext h1 h2))
        (fun p hp => by
          refine ⟨e.symm (p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
            rw [sliceLast_restrictHead]
            exact hp
          · rw [e.apply_symm_apply])
    rw [hcard, Finset.card_sigma]
    rfl
  rw [biasQ, hzf, hprefix]
  simp only [biasQ, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.sum_div, div_div, mul_comm ((Fintype.card F ^ dims 0 : Nat) : ℚ)]

/-- **Explicit Standard Nontrivial Complex Additive Character on Any Finite Field `F`:**
defined as `x ↦ exp (2πi · val(Tr_{F/𝔽_p}(x)) / p)` where `p = ringChar F`. -/
noncomputable def finiteFieldStdChar (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F _
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : ζ ^ p = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [hmul, Complex.exp_two_pi_mul_I]
  (AddChar.zmodChar p hζ).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

/-- The standard additive character `finiteFieldStdChar F` is nontrivial (`≠ 1`). -/
theorem finiteFieldStdChar_ne_one (F : Type*) [Field F] [Fintype F] :
    finiteFieldStdChar F ≠ 1 := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F _
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  refine AddChar.ne_one_iff.mpr ⟨a, ?_⟩
  dsimp only [finiteFieldStdChar, AddChar.compAddMonoidHom_apply,
    LinearMap.toAddMonoidHom_coe, AddChar.zmodChar_apply]
  intro heq
  set t : ZMod p := Algebra.trace (ZMod p) F a
  have hval_pos : 0 < t.val := Nat.pos_of_ne_zero fun hz => ha ((ZMod.val_eq_zero t).mp hz)
  have hval_lt : t.val < p := ZMod.val_lt t
  rw [← Complex.exp_nat_mul] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have him := congrArg Complex.im hk
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have him_lhs : ((t.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑p)).im =
      (t.val : ℝ) * (2 * Real.pi) / (p : ℝ) := by
    have h1 : (t.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑p) =
        (((t.val : ℝ) * (2 * Real.pi) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_rhs : ((k : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    have h1 : (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [him_lhs, him_rhs] at him
  have hdiv : (t.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have h1 : ((t.val : ℝ) / (p : ℝ)) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
      calc ((t.val : ℝ) / (p : ℝ)) * (2 * Real.pi)
          = (t.val : ℝ) * (2 * Real.pi) / (p : ℝ) := by ring
        _ = (k : ℝ) * (2 * Real.pi) := him
    exact mul_right_cancel₀ hpi h1
  have hk_gt0 : (0 : ℝ) < (k : ℝ) := by
    rw [← hdiv]
    exact div_pos (Nat.cast_pos.mpr hval_pos) (Nat.cast_pos.mpr hp.pos)
  have hk_lt1 : (k : ℝ) < 1 := by
    rw [← hdiv, div_lt_one (Nat.cast_pos.mpr hp.pos)]
    exact_mod_cast hval_lt
  have hk_int_gt0 : (0 : Int) < k := by exact_mod_cast hk_gt0
  have hk_int_lt1 : k < (1 : Int) := by exact_mod_cast hk_lt1
  omega

/-- Every value of `finiteFieldStdChar F` satisfies `star (χ a) = χ (-a)`. -/
theorem finiteFieldStdChar_conj {F : Type*} [Field F] [Fintype F] (a : F) :
    star (finiteFieldStdChar F a) = finiteFieldStdChar F (-a) := by
  dsimp only [finiteFieldStdChar, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    AddChar.zmodChar_apply]
  have hp : (ringChar F).Prime := CharP.char_is_prime F _
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : NeZero (ringChar F) := ⟨hp.ne_zero⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
  have hpne : (ringChar F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [map_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [Complex.star_def, ← Complex.exp_conj]
  set t : ZMod (ringChar F) := Algebra.trace (ZMod (ringChar F)) F a
  have hconj : starRingEnd ℂ ((t.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑(ringChar F))) =
      -((t.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑(ringChar F))) := by
    have h1 : (t.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑(ringChar F)) =
        (((t.val : ℝ) * (2 * Real.pi) / (ringChar F : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨if t = 0 then 0 else -1, ?_⟩
  by_cases ht : t = 0
  · simp [t, ht]
  · have hlt : t.val < ringChar F := ZMod.val_lt t
    have hneg_val : (-t).val = ringChar F - t.val := by
      rw [ZMod.neg_val]
      simp [ht]
    simp only [ht, ↓reduceIte]
    change -((t.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑(ringChar F))) =
      ((-t).val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑(ringChar F)) +
        ((-1 : Int) : ℂ) * (2 * ↑Real.pi * Complex.I)
    rw [hneg_val, Nat.cast_sub hlt.le]
    field_simp
    ring

/-- **Linear-Functional Character Orthogonality:**
For any nontrivial additive character `χ : AddChar F C` (into a commutative domain `C`) and any
linear functional `v : Fin m → F`, `∑ x : Fin m → F, χ (∑ i, v i * x i)` equals `|F|^m` if
`v = 0` and `0` otherwise. -/
theorem sum_char_linear_functional {F C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing C] [IsDomain C] {χ : AddChar F C} (hχ : χ ≠ 1) {m : Nat} (v : Fin m → F) :
    (∑ x : Fin m → F, χ (∑ i : Fin m, v i * x i)) =
      if v = 0 then ((Fintype.card F ^ m : Nat) : C) else 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    have hne : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    let e : (Fin m → F) ≃ F × ({ j : Fin m // j ≠ i₀ } → F) :=
      { toFun := fun x => (x i₀, fun j => x j.1)
        invFun := fun p j => if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun x => by ext j; dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun p => Prod.ext (by simp) (funext fun j => by
          dsimp only; exact dite_eq_right j.2) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x' _ => ?_
    have hsum_split : ∀ a : F,
        (∑ i : Fin m, v i * (e.symm (a, x') i)) =
          (∑ i ∈ Finset.univ.erase i₀, v i * (e.symm (a, x') i)) + v i₀ * a := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ (fun i => v i * (e.symm (a, x') i))
        (Finset.mem_univ i₀), add_comm]
      simp [e]
    have hrest_indep : ∀ a : F,
        (∑ i ∈ Finset.univ.erase i₀, v i * (e.symm (a, x') i)) =
          ∑ i ∈ Finset.univ.erase i₀,
            if h : i = i₀ then 0 else v i * x' ⟨i, h⟩ := by
      intro a
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [e, hne']
    set c : F := ∑ i ∈ Finset.univ.erase i₀,
      if h : i = i₀ then 0 else v i * x' ⟨i, h⟩
    have hterm : ∀ a : F, χ (∑ i : Fin m, v i * (e.symm (a, x') i)) = χ c * χ (v i₀ * a) := by
      intro a
      rw [hsum_split a, hrest_indep a, AddChar.map_add_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hbij : Function.Bijective (fun a : F => v i₀ * a) :=
      (Equiv.mulLeft₀ (v i₀) hi₀).bijective
    have hvan : (∑ a : F, χ (v i₀ * a)) = 0 := by
      rw [Fintype.sum_bijective (fun a : F => v i₀ * a) hbij _ χ (fun _ => rfl)]
      exact AddChar.sum_eq_zero_of_ne_one hχ
    rw [hvan, mul_zero]

/-- **Fundamental Character-Average = Zero-Fiber Bias Identity (`sum_char_evalMTensor_eq`):**
For any nontrivial additive character `χ : AddChar F C`, any `(d + 1)`-tensor `T`, and any mode
`m₀ : Fin (d + 1)`:
`∑ x, χ (evalMTensor T x) = zeroFiberCountAt T m₀ * |F|^(dims m₀)`. -/
theorem sum_char_evalMTensor_eq {F C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing C] [IsDomain C] {χ : AddChar F C} (hχ : χ ≠ 1)
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    (∑ x : MArg F dims, χ (evalMTensor T x)) =
      ((zeroFiberCountAt T m₀ * Fintype.card F ^ dims m₀ : Nat) : C) := by
  let e := piSplitAtMode m₀ (fun m => Fin (dims m) → F)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ x' : (j : Fin d) → Fin (dims (m₀.succAbove j)) → F,
      (∑ u : Fin (dims m₀) → F, χ (evalMTensor T (e.symm (u, x')))) =
        if sliceAt T m₀ x' = 0 then ((Fintype.card F ^ dims m₀ : Nat) : C) else 0 := by
    intro x'
    have hev : ∀ u : Fin (dims m₀) → F,
        evalMTensor T (e.symm (u, x')) = ∑ i : Fin (dims m₀), sliceAt T m₀ x' i * u i := by
      intro u
      rw [evalMTensor_eq_sum_sliceAt T m₀]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (fun j => e.symm (u, x') (m₀.succAbove j)) = x' := by
        ext j r; simp [e, piSplitAtMode]
      rw [h2]
      simp [e, piSplitAtMode]
    simp_rw [hev]
    exact sum_char_linear_functional hχ (sliceAt T m₀ x')
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [zeroFiberCountAt, Nat.cast_mul]

/-- Last-mode version of `sum_char_evalMTensor_eq`:
`∑ x, χ (evalMTensor T x) = zeroFiberCount T * |F|^(dims (Fin.last d))`. -/
theorem sum_char_evalMTensor_eq_last {F C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing C] [IsDomain C] {χ : AddChar F C} (hχ : χ ≠ 1)
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    (∑ x : MArg F dims, χ (evalMTensor T x)) =
      ((zeroFiberCount T * Fintype.card F ^ dims (Fin.last d) : Nat) : C) := by
  let e := piSplitLast (fun m => Fin (dims m) → F)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ x' : (j : Fin d) → Fin (dims j.castSucc) → F,
      (∑ u : Fin (dims (Fin.last d)) → F, χ (evalMTensor T (e.symm (x', u)))) =
        if sliceLast T x' = 0 then ((Fintype.card F ^ dims (Fin.last d) : Nat) : C) else 0 := by
    intro x'
    have hev : ∀ u : Fin (dims (Fin.last d)) → F,
        evalMTensor T (e.symm (x', u)) =
          ∑ i : Fin (dims (Fin.last d)), sliceLast T x' i * u i := by
      intro u
      rw [evalMTensor_eq_sum_sliceLast T]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (fun j : Fin d => e.symm (x', u) j.castSucc) = x' := by
        ext j r; simp [e, piSplitLast]
      rw [h1]
      simp [e, piSplitLast]
    simp_rw [hev]
    exact sum_char_linear_functional hχ (sliceLast T x')
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [zeroFiberCount, Nat.cast_mul]

/-- Head-mode version of `sum_char_evalMTensor_eq`:
`∑ x, χ (evalMTensor T x) = zeroFiberCountHead T * |F|^(dims 0)`. -/
theorem sum_char_evalMTensor_eq_head {F C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing C] [IsDomain C] {χ : AddChar F C} (hχ : χ ≠ 1)
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    (∑ x : MArg F dims, χ (evalMTensor T x)) =
      ((zeroFiberCountHead T * Fintype.card F ^ dims 0 : Nat) : C) := by
  let e := piSplitHead (fun m => Fin (dims m) → F)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ x' : (j : Fin d) → Fin (dims j.succ) → F,
      (∑ u : Fin (dims 0) → F, χ (evalMTensor T (e.symm (u, x')))) =
        if sliceHead T x' = 0 then ((Fintype.card F ^ dims 0 : Nat) : C) else 0 := by
    intro x'
    have hev : ∀ u : Fin (dims 0) → F,
        evalMTensor T (e.symm (u, x')) = ∑ i : Fin (dims 0), sliceHead T x' i * u i := by
      intro u
      rw [evalMTensor_eq_sum_sliceHead T]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (fun j : Fin d => e.symm (u, x') j.succ) = x' := by
        ext j r; simp [e, piSplitHead]
      rw [h1]
      simp [e, piSplitHead]
    simp_rw [hev]
    exact sum_char_linear_functional hχ (sliceHead T x')
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [zeroFiberCountHead, Nat.cast_mul]

/-- Normalized character average equals `biasQAt T m₀` for every mode `m₀`. -/
theorem charAvg_eq_biasQAt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    (∑ x : MArg F dims, χ (evalMTensor T x)) /
        ((Fintype.card F ^ (∑ m : Fin (d + 1), dims m) : Nat) : ℂ) =
      (biasQAt T m₀ : ℂ) := by
  have hsum := sum_char_evalMTensor_eq hχ T m₀
  have hsum_dims : ∑ m : Fin (d + 1), dims m = (∑ j : Fin d, dims (m₀.succAbove j)) + dims m₀ := by
    rw [Fin.sum_univ_succAbove dims m₀, add_comm]
  have hpow : Fintype.card F ^ (∑ m : Fin (d + 1), dims m) =
      prefixCardAt F dims m₀ * Fintype.card F ^ dims m₀ := by
    rw [hsum_dims, pow_add, prefixCardAt]
  rw [hsum, hpow, biasQAt]
  push_cast
  have hne : ((Fintype.card F ^ dims m₀ : Nat) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pow_pos Fintype.card_pos).ne'
  field_simp [hne]

/-- Normalized character average equals `biasQ T`. -/
theorem charAvg_eq_biasQ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) :
    (∑ x : MArg F dims, χ (evalMTensor T x)) /
        ((Fintype.card F ^ (∑ m : Fin (d + 1), dims m) : Nat) : ℂ) =
      (biasQ T : ℂ) := by
  have hsum := sum_char_evalMTensor_eq_last hχ T
  have hsum_dims : ∑ m : Fin (d + 1), dims m = (∑ j : Fin d, dims j.castSucc) + dims (Fin.last d) := by
    rw [Fin.sum_univ_castSucc dims]
  have hpow : Fintype.card F ^ (∑ m : Fin (d + 1), dims m) =
      prefixCard F dims * Fintype.card F ^ dims (Fin.last d) := by
    rw [hsum_dims, pow_add, prefixCard]
  rw [hsum, hpow, biasQ]
  push_cast
  have hne : ((Fintype.card F ^ dims (Fin.last d) : Nat) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pow_pos Fintype.card_pos).ne'
  field_simp [hne]

/-- Normalized character average equals `biasQHead T`. -/
theorem charAvg_eq_biasQHead {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor F dims) :
    (∑ x : MArg F dims, χ (evalMTensor T x)) /
        ((Fintype.card F ^ (∑ m : Fin (d + 1), dims m) : Nat) : ℂ) =
      (biasQHead T : ℂ) := by
  have hsum := sum_char_evalMTensor_eq_head hχ T
  have hsum_dims : ∑ m : Fin (d + 1), dims m = (∑ j : Fin d, dims j.succ) + dims 0 := by
    rw [Fin.sum_univ_succ dims, add_comm]
  have hpow : Fintype.card F ^ (∑ m : Fin (d + 1), dims m) =
      suffixCardHead F dims * Fintype.card F ^ dims 0 := by
    rw [hsum_dims, pow_add, suffixCardHead]
  rw [hsum, hpow, biasQHead]
  push_cast
  have hne : ((Fintype.card F ^ dims 0 : Nat) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pow_pos Fintype.card_pos).ne'
  field_simp [hne]

/-- **Mode-Permutation Invariance of `biasQAt`:**
The normalized zero-fiber probability `biasQAt T m₀` is identical across every tensor mode `m₀`,
and therefore equals `biasQ T` and `biasQHead T`. -/
theorem biasQAt_eq_biasQ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) (m₀ : Fin (d + 1)) :
    biasQAt T m₀ = biasQ T := by
  have h1 := charAvg_eq_biasQAt (finiteFieldStdChar_ne_one F) T m₀
  have h2 := charAvg_eq_biasQ (finiteFieldStdChar_ne_one F) T
  have heq : (biasQAt T m₀ : ℂ) = (biasQ T : ℂ) := h1.symm.trans h2
  exact_mod_cast heq

/-- Head-mode zero-fiber probability `biasQHead T` equals `biasQ T`. -/
theorem biasQHead_eq_biasQ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 1) → Nat} (T : MTensor F dims) :
    biasQHead T = biasQ T := by
  have h1 := charAvg_eq_biasQHead (finiteFieldStdChar_ne_one F) T
  have h2 := charAvg_eq_biasQ (finiteFieldStdChar_ne_one F) T
  have heq : (biasQHead T : ℂ) = (biasQ T : ℂ) := h1.symm.trans h2
  exact_mod_cast heq

/-! ## Section 3: Analytic Rank and Exact Matrix-Rank Identity -/

/-- **Analytic Rank** of a `(d + 2)`-tensor `T` over a finite field `F`:
`analyticRank T = -log_q(bias(T)) = log_q(1 / bias(T))`. -/
noncomputable def analyticRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) : ℝ :=
  -Real.logb (Fintype.card F : ℝ) (biasQ T : ℝ)

/-- Analytic rank is always non-negative (`0 ≤ analyticRank T`). -/
theorem analyticRank_nonneg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    0 ≤ analyticRank T := by
  have hpos : (0 : ℝ) < (biasQ T : ℝ) := by exact_mod_cast biasQ_pos T
  have hle1 : (biasQ T : ℝ) ≤ 1 := by exact_mod_cast (biasQ_bounds T).2
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlog : Real.logb (Fintype.card F : ℝ) (biasQ T : ℝ) ≤ 0 := by
    rw [Real.logb, div_nonpos_iff]
    right
    exact ⟨Real.log_nonpos hpos.le hle1, (Real.log_pos hq).le⟩
  dsimp only [analyticRank]
  linarith

/-- Analytic rank is bounded above by the sum of the first `d + 1` mode dimensions. -/
theorem analyticRank_le_sum_dims {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    analyticRank T ≤ (∑ j : Fin (d + 1), dims j.castSucc : ℝ) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq
  have hinv : ((prefixCard F dims : ℚ)⁻¹ : ℝ) ≤ (biasQ T : ℝ) := by
    exact_mod_cast biasQ_ge_inv_prefixCard T
  have hinv_pos : (0 : ℝ) < ((prefixCard F dims : ℚ)⁻¹ : ℝ) := by
    have : 0 < prefixCard F dims := prefixCard_pos F dims
    positivity
  have hlog_mono : Real.log ((prefixCard F dims : ℚ)⁻¹ : ℝ) ≤ Real.log (biasQ T : ℝ) :=
    Real.log_le_log hinv_pos hinv
  have hlog_inv : Real.log ((prefixCard F dims : ℚ)⁻¹ : ℝ) =
      -((∑ j : Fin (d + 1), (dims j.castSucc : ℝ)) * Real.log (Fintype.card F : ℝ)) := by
    have hpc : ((prefixCard F dims : ℚ) : ℝ) =
        (Fintype.card F : ℝ) ^ (∑ j : Fin (d + 1), dims j.castSucc) := by
      simp [prefixCard]
    rw [Real.log_inv, hpc, Real.log_pow]
    simp
  dsimp only [analyticRank, Real.logb]
  rw [← neg_div, div_le_iff₀ hlogq]
  linarith

/-- `analyticRank 0 = 0`. -/
@[simp] theorem analyticRank_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} :
    analyticRank (0 : MTensor F dims) = 0 := by
  simp [analyticRank]

/-- `analyticRank T = 0 ↔ T = 0`. -/
theorem analyticRank_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (T : MTensor F dims) :
    analyticRank T = 0 ↔ T = 0 := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogq : Real.log (Fintype.card F : ℝ) ≠ 0 := (Real.log_pos hq).ne'
  have hpos : (0 : ℝ) < (biasQ T : ℝ) := by exact_mod_cast biasQ_pos T
  constructor
  · intro h
    dsimp only [analyticRank, Real.logb] at h
    have hlog0 : Real.log (biasQ T : ℝ) = 0 := by
      have : Real.log (biasQ T : ℝ) / Real.log (Fintype.card F : ℝ) = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right hlogq
    have h1 : (biasQ T : ℝ) = 1 := by
      rw [← Real.exp_log hpos, hlog0, Real.exp_zero]
    have hq1 : biasQ T = 1 := by exact_mod_cast h1
    exact (biasQ_eq_one_iff T).mp hq1
  · intro h; subst h; exact analyticRank_zero

/-- Nonzero scalar multiplication preserves analytic rank (`analyticRank (c • T) = analyticRank T`). -/
theorem analyticRank_smul_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} {c : F} (hc : c ≠ 0) (T : MTensor F dims) :
    analyticRank (c • T) = analyticRank T := by
  simp only [analyticRank, biasQ_smul_eq hc]

/-- Scalar multiplication never increases analytic rank (`analyticRank (c • T) ≤ analyticRank T`). -/
theorem analyticRank_smul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : Nat} {dims : Fin (d + 2) → Nat} (c : F) (T : MTensor F dims) :
    analyticRank (c • T) ≤ analyticRank T := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, analyticRank_zero]; exact analyticRank_nonneg T
  · rw [analyticRank_smul_eq hc]

/-- Two-mode dimension descriptor `twoDims m n 0 = m`, `twoDims m n 1 = n`. -/
def twoDims (m n : Nat) : Fin 2 → Nat
  | 0 => m
  | 1 => n

/-- Convert a matrix `A : Matrix (Fin m) (Fin n) F` into a `2`-tensor `MTensor F (twoDims m n)`. -/
def matrixToMTensor {F : Type*} {m n : Nat} (A : Matrix (Fin m) (Fin n) F) :
    MTensor F (twoDims m n) :=
  fun idx => A (idx 0) (idx 1)

/-- For a `2`-tensor `matrixToMTensor A`, `sliceLast` is `Aᵀ.mulVec`. -/
theorem sliceLast_matrixToMTensor {F : Type*} [CommRing F] {m n : Nat}
    (A : Matrix (Fin m) (Fin n) F) (x' : (j : Fin 1) → Fin (twoDims m n j.castSucc) → F) :
    sliceLast (matrixToMTensor A) x' = Aᵀ.mulVec (x' 0) := by
  funext j
  simp only [sliceLast, matrixToMTensor, Matrix.mulVec, dotProduct]
  let e : ((k : Fin 1) → Fin (twoDims m n k.castSucc)) ≃ Fin m :=
    { toFun := fun f => f 0
      invFun := fun i k => Fin.cast (congrArg (twoDims m n ∘ Fin.castSucc) (Fin.eq_zero k).symm) i
      left_inv := fun f => by
        ext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        rfl
      right_inv := fun i => rfl }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsnoc0 : snocIdx (e.symm i) j 0 = i := by
    apply Fin.ext
    change (Fin.snoc (α := fun r => Fin (twoDims m n r)) (e.symm i) j (0 : Fin 1).castSucc).val =
      i.val
    rw [Fin.snoc_castSucc]
    rfl
  have hsnoc1 : snocIdx (e.symm i) j 1 = j := by
    apply Fin.ext
    change (Fin.snoc (α := fun r => Fin (twoDims m n r)) (e.symm i) j (Fin.last 1)).val = j.val
    rw [Fin.snoc_last]
  have hprod : (∏ k : Fin 1, x' k (e.symm i k)) = x' 0 i := by
    have h0 : e.symm i 0 = i := Fin.ext rfl
    simp [h0]
  rw [hsnoc0, hsnoc1, hprod]
  change A i j * x' 0 i = Aᵀ j i * x' 0 i
  have htr : Aᵀ j i = A i j := rfl
  rw [htr]

/-- **Exact Matrix-Rank Identity (`d = 2`):**
For any matrix `A : Matrix (Fin m) (Fin n) F` over a finite field `F`:
1. `zeroFiberCount (matrixToMTensor A) = (Fintype.card F) ^ (m - A.rank)`,
2. `biasQ (matrixToMTensor A) = ((Fintype.card F : ℚ) ^ A.rank)⁻¹`, and
3. `analyticRank (matrixToMTensor A) = (A.rank : ℝ)`. -/
theorem analyticRank_matrixToMTensor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : Nat} (A : Matrix (Fin m) (Fin n) F) :
    zeroFiberCount (matrixToMTensor A) = Fintype.card F ^ (m - A.rank) ∧
    biasQ (matrixToMTensor A) = ((Fintype.card F : ℚ) ^ A.rank)⁻¹ ∧
    analyticRank (matrixToMTensor A) = (A.rank : ℝ) := by
  classical
  let eArg : ((j : Fin 1) → Fin (twoDims m n j.castSucc) → F) ≃ (Fin m → F) :=
    { toFun := fun f => f 0
      invFun := fun v j => (Fin.eq_zero j) ▸ v
      left_inv := fun f => by
        ext j i
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        rfl
      right_inv := fun _ => rfl }
  have hcard_ker : zeroFiberCount (matrixToMTensor A) =
      Fintype.card (LinearMap.ker Aᵀ.mulVecLin) := by
    rw [zeroFiberCount]
    refine Finset.card_bij
      (fun x' hx' => ⟨eArg x', by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        change Aᵀ.mulVec (x' 0) = 0
        rw [← sliceLast_matrixToMTensor A x']
        exact hx'⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro x₁ _ x₂ _ h
      exact eArg.injective (congrArg Subtype.val h)
    · intro v _
      refine ⟨eArg.symm v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [sliceLast_matrixToMTensor]
        exact v.2
      · ext1; rfl
  have hfinrank : Module.finrank F (LinearMap.ker Aᵀ.mulVecLin) = m - A.rank := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    have hdom : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
    have hr : Module.finrank F (LinearMap.range Aᵀ.mulVecLin) = Aᵀ.rank := rfl
    rw [hdom, hr, Matrix.rank_transpose] at hnull
    omega
  have hzf : zeroFiberCount (matrixToMTensor A) = Fintype.card F ^ (m - A.rank) := by
    rw [hcard_ker, Module.card_eq_pow_finrank (K := F), hfinrank]
  have hr_le : A.rank ≤ m := by
    simpa using Matrix.rank_le_card_height A
  have hpc : prefixCard F (twoDims m n) = Fintype.card F ^ m := by
    simp [prefixCard, twoDims]
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hqne : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hbias : biasQ (matrixToMTensor A) = ((Fintype.card F : ℚ) ^ A.rank)⁻¹ := by
    rw [biasQ, hzf, hpc]
    have hpow : Fintype.card F ^ m = Fintype.card F ^ (m - A.rank) * Fintype.card F ^ A.rank := by
      rw [← pow_add, Nat.sub_add_cancel hr_le]
    rw [hpow]
    push_cast
    have hne1 : ((Fintype.card F : ℚ) ^ (m - A.rank)) ≠ 0 := pow_ne_zero _ hqne
    have hne2 : ((Fintype.card F : ℚ) ^ A.rank) ≠ 0 := pow_ne_zero _ hqne
    field_simp [hne1, hne2]
  have har : analyticRank (matrixToMTensor A) = (A.rank : ℝ) := by
    dsimp only [analyticRank]
    rw [hbias]
    push_cast
    rw [Real.logb_inv, neg_neg, Real.logb_pow, Real.logb_self_eq_one hq, mul_one]
  exact ⟨hzf, hbias, har⟩

/-! ## Section 4: Choice-Free `decide` Witnesses Over `𝔽_2` and `𝔽_4` -/

/-- Pure-`Bool` zero-fiber count over `𝔽_2` for `2 × 2 × 2` tensor with bits `b0..b7`.
The `7` pairs with `x = 0` (`4` pairs) or `y = 0, x ≠ 0` (`3` pairs) always vanish, leaving `9`
nonzero pairs `(x, y) ∈ {(0,1), (1,0), (1,1)}²`. -/
def f2ZeroFibers222Bits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  let pairCount (r00 r01 r10 r11 : Bool) : Nat :=
    (if !r00 && !r10 then 1 else 0) +
    (if !r01 && !r11 then 1 else 0) +
    (if !(xor r00 r01) && !(xor r10 r11) then 1 else 0)
  7 + pairCount b0 b2 b1 b3 + pairCount b4 b6 b5 b7 +
    pairCount (xor b0 b4) (xor b2 b6) (xor b1 b5) (xor b3 b7)

/-- Pure-`Bool` zero-fiber count over `𝔽_2` for `2 × 2 × 2` tensor `code ∈ [0, 255]`. -/
def f2ZeroFibers222Fast (code : Nat) : Nat :=
  f2ZeroFibers222Bits (Nat.testBit code 0) (Nat.testBit code 1) (Nat.testBit code 2)
    (Nat.testBit code 3) (Nat.testBit code 4) (Nat.testBit code 5)
    (Nat.testBit code 6) (Nat.testBit code 7)

/-- Bit-packed exact partition rank (`0`, `1`, or `2`) of `2 × 2 × 2` tensor `code ∈ [0, 255]`
over `𝔽_2`. -/
def f2PartitionRank222Fast (code : Nat) : Nat :=
  if code == 0 then 0
  else
    let bit (idx : Nat) : Bool := Nat.testBit code idx
    let nzVecs := [1, 2, 3]
    let nzMats := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    let pr1Mode0 : Bool := nzVecs.any fun u => nzMats.any fun b =>
      (List.range 8).all fun idx =>
        bit idx == (Nat.testBit u (idx / 4) && Nat.testBit b (idx % 4))
    let pr1Mode1 : Bool := nzVecs.any fun v => nzMats.any fun b =>
      (List.range 8).all fun idx =>
        bit idx == (Nat.testBit v ((idx / 2) % 2) && Nat.testBit b ((idx / 4) * 2 + (idx % 2)))
    let pr1Mode2 : Bool := nzVecs.any fun w => nzMats.any fun b =>
      (List.range 8).all fun idx =>
        bit idx == (Nat.testBit w (idx % 2) && Nat.testBit b (idx / 2))
    if pr1Mode0 || pr1Mode1 || pr1Mode2 then 1 else 2

/-- Pure-`Bool` recursive verification over all `2^k` bit assignments. -/
def allBool8 (p : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  let b2 (f : Bool → Bool) := f false && f true
  let b4 (f : Bool → Bool → Bool → Bool → Bool) :=
    b2 fun a => b2 fun b => b2 fun c => b2 fun d => f a b c d
  b4 fun b0 b1 b2 b3 => b4 fun b4' b5 b6 b7 => p b0 b1 b2 b3 b4' b5 b6 b7

/-- Choice-free `decide` verification over ALL `256` `2 × 2 × 2` tensors over `𝔽_2`:
1. Every tensor satisfies `7 ≤ zeroFiberCount` (`bias ≥ 7/16`).
2. Every tensor satisfies `ar(T) ≤ pr(T)` in exact integer form `16 ≤ 2 ^ pr(T) * zf(T)`.
3. Every pair `(A, B)` of the `256 × 256` tensors satisfies exact Lovett subadditivity
   `16 * zf(A + B) ≥ zf(A) * zf(B)` (`0` violations across `65,536` pairs). -/
theorem f2_all_222_decide_witness :
    ((List.range 256).all fun c =>
      let zf := f2ZeroFibers222Fast c
      7 ≤ zf && 16 ≤ 2 ^ f2PartitionRank222Fast c * zf) ∧
    (allBool8 fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      let zfa := f2ZeroFibers222Bits a0 a1 a2 a3 a4 a5 a6 a7
      allBool8 fun b0 b1 b2 b3 b4 b5 b6 b7 =>
        let zfb := f2ZeroFibers222Bits b0 b1 b2 b3 b4 b5 b6 b7
        let zfab := f2ZeroFibers222Bits (xor a0 b0) (xor a1 b1) (xor a2 b2) (xor a3 b3)
          (xor a4 b4) (xor a5 b5) (xor a6 b6) (xor a7 b7)
        zfa * zfb ≤ 16 * zfab) := by
  decide +kernel

/-- Pure-Boolean zero-fiber count of `⟨2, 2, 2⟩` (`2 × 2` matrix product `A * B = 0`) over
`(A, B) ∈ 𝔽_2^{2×2} × 𝔽_2^{2×2}` (`256` pairs). -/
def f2MatMul222ZeroFibersFast : Nat :=
  (List.range 16).foldl (fun acc a =>
    let a00 := Nat.testBit a 0
    let a01 := Nat.testBit a 1
    let a10 := Nat.testBit a 2
    let a11 := Nat.testBit a 3
    (List.range 16).foldl (fun acc2 b =>
      let b00 := Nat.testBit b 0
      let b01 := Nat.testBit b 1
      let b10 := Nat.testBit b 2
      let b11 := Nat.testBit b 3
      let c00 := xor (a00 && b00) (a01 && b10)
      let c01 := xor (a00 && b01) (a01 && b11)
      let c10 := xor (a10 && b00) (a11 && b10)
      let c11 := xor (a10 && b01) (a11 && b11)
      if !c00 && !c01 && !c10 && !c11 then acc2 + 1 else acc2) acc) 0

/-- Choice-free `decide` witness that `⟨2, 2, 2⟩` over `𝔽_2` has **exactly `58 / 256` zero-fibers**
(`ar(⟨2,2,2⟩) = log₂(256 / 58) ≈ 2.142`, strictly between `2` and `3`). -/
theorem f2_matMul222_zeroFibers_decide_witness : f2MatMul222ZeroFibersFast = 58 := by
  decide +kernel

/-- Explicit computable `4`-element finite field `F4` (`𝔽_4 ≅ 𝔽_2[α] / (α² + α + 1)`, `char = 2`). -/
inductive F4 : Type
  | zero
  | one
  | alpha
  | alpha1
  deriving DecidableEq, Repr

namespace F4

/-- Addition in `F4` (characteristic `2`). -/
def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | alpha, alpha => zero
  | alpha1, alpha1 => zero
  | one, alpha => alpha1
  | alpha, one => alpha1
  | one, alpha1 => alpha
  | alpha1, one => alpha
  | alpha, alpha1 => one
  | alpha1, alpha => one

/-- Multiplication in `F4` with `α² = α + 1`. -/
def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | alpha, alpha => alpha1
  | alpha1, alpha1 => alpha
  | alpha, alpha1 => one
  | alpha1, alpha => one

/-- Multiplicative inverse in `F4` (`0⁻¹ = 0`). -/
def inv : F4 → F4
  | zero => zero
  | one => one
  | alpha => alpha1
  | alpha1 => alpha

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Inv F4 := ⟨inv⟩

instance : Fintype F4 where
  elems := {zero, one, alpha, alpha1}
  complete x := by cases x <;> simp

instance : Field F4 where
  add := add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := zero
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  neg := id
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  inv := inv
  mul_inv_cancel a ha := by
    change mul a (inv a) = one
    have hnz : a ≠ zero := ha
    cases a with
    | zero => exact absurd rfl hnz
    | one => rfl
    | alpha => rfl
    | alpha1 => rfl
  inv_zero := rfl
  qsmul := _
  nnqsmul := _

/-- Concrete integer-valued trace character `χ₄(x) = (-1)^{Tr_{𝔽_4/𝔽_2}(x)}`:
`+1` on `{0, 1}` (`Tr = 0`), `-1` on `{α, α + 1}` (`Tr = 1`). -/
def traceChar : F4 → Int
  | zero => 1
  | one => 1
  | alpha => -1
  | alpha1 => -1

/-- `traceChar` maps addition in `F4` to multiplication in `ℤ` and sums to `0`. -/
theorem traceChar_spec :
    (∀ a b : F4, traceChar (a + b) = traceChar a * traceChar b) ∧
    (∑ a : F4, traceChar a) = 0 := by
  decide

/-- Constant-depth `Nat` sum over all `4` elements of `F4`. -/
def sumF4Nat (f : F4 → Nat) : Nat :=
  (f zero + f one) + (f alpha + f alpha1)

/-- Constant-depth `Int` sum over all `4` elements of `F4`. -/
def sumF4Int (f : F4 → Int) : Int :=
  (f zero + f one) + (f alpha + f alpha1)

/-- Choice-free `decide` verification over non-prime field `F4` (`char = 2`, `q = 4`):
for `T(x, y, z) = x₀ y₀ z₀ + α x₁ y₁ z₁`, the character sum `∑_{x,y,z ∈ F4²} χ₄(T(x, y, z))`
equals `4² * zeroFiberCount(T)` (`16 * 49 = 784`). -/
theorem f4_sample_char_eq_zeroFiber_decide_witness :
    let zfCount : Nat := sumF4Nat fun x0 => sumF4Nat fun x1 =>
      sumF4Nat fun y0 => sumF4Nat fun y1 =>
        if mul x0 y0 == zero && mul alpha (mul x1 y1) == zero then 1 else 0
    let charSum : Int := sumF4Int fun x0 => sumF4Int fun x1 =>
      sumF4Int fun y0 => sumF4Int fun y1 =>
        let c0 := mul x0 y0
        let c1 := mul alpha (mul x1 y1)
        sumF4Int fun z0 =>
          let p0 := mul c0 z0
          sumF4Int fun z1 => traceChar (add p0 (mul c1 z1))
    zfCount = 49 ∧ charSum = 16 * (zfCount : Int) := by
  decide +kernel

end F4

end PNP.AnalyticRankAndBiasCore
