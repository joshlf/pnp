/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.RZ21SemigroupPreorderDualityCore
import PNP.Raz92LinearCeilingProofCore

/-!
# Farkas Strong LP Duality & Amortized Circuit Duality (`TR21-035 Rev 1` §4, Cor. 1.2)

This module formalizes Section 4 (and Corollary 1.2) of Robert Robere and Jeroen Zuiddam,
*"Amortized Circuit Complexity, Formal Complexity Measures, and Catalytic Algorithms"*,
ECCC Report TR21-035, Revision 1 (October 18, 2021, `https://eccc.weizmann.ac.il/report/2021/035/`),
FOCS 2021 (`https://doi.org/10.1109/focs52979.2021.00079`), without Hahn–Banach black-boxes:

1. **Rational Strong Linear Programming Duality (`Section 1`, Theorem 4.4):**
   - Proves weak and strong LP duality over finite rational systems (`strong_lp_duality_rat`) via
     a single homogeneous self-dual application of
     `PNP.ConicalJuntaAndNonnegRankCore.farkas_system_dichotomy`, yielding exact rational primal
     and dual optima `x*, y*` with zero duality gap (`lpDot c x* = lpDot b y*`).
2. **Canonical Pre-Order LP Encoding (`Section 2`, Lemmas 4.6–4.8 & Theorems 4.2, 4.5):**
   - Encodes any `GoodGenSystem F` as a finite rational LP whose primal feasible region bijects with
     `QAdditiveMonotone G` (`Lemma 4.6`), whose rational dual feasible region bijects with
     amortized catalytic derivations (`Lemma 4.7`), and whose integral dual optimum equals
     `catRank G u` (`Lemma 4.8`, `Theorem 4.2`).
   - Derives `duality_diff_rat` and `duality_diff_real` (`Theorem 4.5`), proving
     `max_{μ ∈ M_ℚ} (μ(u) - μ(v)) = sup_{μ ∈ M_ℝ} (μ(u) - μ(v)) = min_r`.
3. **Amortized Rank & Inequality Duality (`Section 3`, Theorems 4.1, 4.3, Corollary 4.9):**
   - Proves the amortized inequality equivalences `duality_ineq_iff` (`Corollary 4.9`) and
     `duality_zero_ineq_iff` (`Theorem 4.3`), and the main duality characterization
     `amortRank_eq_max_qAdditiveMonotone` (`Theorem 4.1`): for every multiset `s`, there exists a
     rational `μ* : QAdditiveMonotone G` attaining `(evalQ μ*.val s : ℝ) = amortRank G s`.
4. **Concrete Models & Razborov Linear Ceiling (`Section 4`, Theorem 4.1, Corollary 1.2):**
   - Specializes Theorem 4.1 to formulas (`F̃ = F = max μ`), branching programs (`BP̃ = max_{M_BP} μ`),
     comparator circuits (`CC̃ = max_{M_CC} μ`, via Definition 2.6 `CCMeasure n` without zero-constant
     axioms), and monotone comparator circuits (`mCC̃ = max_{M_monCC} μ`).
   - Bridges `CCMeasure n` via `PNP.Raz92LinearCeilingProofCore.raz92_submodular_sum_ceiling` to
     prove **Corollary 1.2**: `CC̃(f) ≤ 4n - 2` for `n ≥ 1` and `CC̃(f) = 0` for `n = 0`.
5. **Decision Trees, Average Depth, & Symmetric BP Ceiling (`Section 5`, Lemma 5.2, `[RZ21-E4]`):**
   - Defines cast-free binary decision trees `DTree n`, validity `ValidOn S`, variable contraction
     `dropVar`, optimal average depth `dAvg f`, and proves **`Lemma 5.2`** (`[RZ21-E4]`): every
     symmetric `BPMeasure n` (`n ≥ 1`) satisfies `μ.val f ≤ 2 * (dAvg f + 2)`.
-/

set_option autoImplicit false

namespace PNP.RZ21FarkasAmortizedDualityTheorem

attribute [local instance 10000] Fintype.decidablePiFintype

open scoped BigOperators
open Filter Topology
open PNP.ConicalJuntaAndNonnegRankCore (vecDot vecDot_add_left vecDot_smul_left InCone)
open PNP.RZ21SemigroupPreorderDualityCore
open PNP.Raz92SubmodularMeasureCore (BoolFn fnZero fnOne fnVar fnLit fnNot fnOr fnAnd
  flipBit flipBit_flipBit FormalComplexityMeasure SubmodularMeasure minDeMorganLeafSize)
open PNP.Raz92LinearCeilingProofCore (RelaxedSubmodularMeasure raz92_submodular_sum_ceiling)

/-! ## Section 1: Strong Rational Linear Programming Duality (`Theorem 4.4`) via Farkas -/

/-- Rational inner product `c · x = ∑ i, c i * x i`. -/
def lpDot {N : Nat} (a b : Fin N → ℚ) : ℚ :=
  ∑ i : Fin N, a i * b i

/-- Primal LP feasibility `x ≥ 0` and `A x ≤ b` over `ℚ`. -/
def IsPrimalFeasible {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ)
    (b : Fin d1 → ℚ) (x : Fin d2 → ℚ) : Prop :=
  (∀ j : Fin d2, 0 ≤ x j) ∧ (∀ i : Fin d1, (∑ j : Fin d2, A i j * x j) ≤ b i)

/-- Dual LP feasibility `y ≥ 0` and `A^T y ≥ c` over `ℚ`. -/
def IsDualFeasible {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ)
    (c : Fin d2 → ℚ) (y : Fin d1 → ℚ) : Prop :=
  (∀ i : Fin d1, 0 ≤ y i) ∧ (∀ j : Fin d2, c j ≤ ∑ i : Fin d1, A i j * y i)

/-- Weak LP duality: `c · x ≤ b · y` for any primal-feasible `x` and dual-feasible `y`. -/
theorem weak_lp_duality_rat {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ)
    (b : Fin d1 → ℚ) (c : Fin d2 → ℚ) {x : Fin d2 → ℚ} {y : Fin d1 → ℚ}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) :
    lpDot c x ≤ lpDot b y := by
  have h1 : lpDot c x ≤ ∑ j : Fin d2, (∑ i : Fin d1, A i j * y i) * x j := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
  have hswap : (∑ j : Fin d2, (∑ i : Fin d1, A i j * y i) * x j) =
      ∑ i : Fin d1, y i * (∑ j : Fin d2, A i j * x j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : (∑ i : Fin d1, y i * (∑ j : Fin d2, A i j * x j)) ≤ lpDot b y := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (b i) (y i)]
    exact mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i)
  exact le_trans h1 (hswap ▸ h2)

-- Ambient dimension `1 + (d2 + d1)` for the self-dual homogeneous Farkas system `(t, x, y)`.
private def idxT {d1 d2 : Nat} : Fin (1 + (d2 + d1)) := ⟨0, by omega⟩

private def idxX {d1 d2 : Nat} (j : Fin d2) : Fin (1 + (d2 + d1)) := ⟨1 + j.1, by omega⟩

private def idxY {d1 d2 : Nat} (i : Fin d1) : Fin (1 + (d2 + d1)) := ⟨1 + d2 + i.1, by omega⟩

private theorem idxT_ne_idxX {d1 d2 : Nat} (j : Fin d2) :
    (idxT : Fin (1 + (d2 + d1))) ≠ idxX j := by
  intro h; have := congrArg Fin.val h; dsimp [idxT, idxX] at this; omega

private theorem idxT_ne_idxY {d1 d2 : Nat} (i : Fin d1) :
    (idxT : Fin (1 + (d2 + d1))) ≠ idxY i := by
  intro h; have := congrArg Fin.val h; dsimp [idxT, idxY] at this; omega

private theorem idxX_ne_idxY {d1 d2 : Nat} (j : Fin d2) (i : Fin d1) :
    (idxX j : Fin (1 + (d2 + d1))) ≠ idxY i := by
  intro h; have := congrArg Fin.val h; dsimp [idxX, idxY] at this; omega

private theorem idxX_inj {d1 d2 : Nat} {j1 j2 : Fin d2}
    (h : (idxX j1 : Fin (1 + (d2 + d1))) = idxX j2) : j1 = j2 := by
  ext; have := congrArg Fin.val h; dsimp [idxX] at this; omega

private theorem idxY_inj {d1 d2 : Nat} {i1 i2 : Fin d1}
    (h : (idxY i1 : Fin (1 + (d2 + d1))) = idxY i2) : i1 = i2 := by
  ext; have := congrArg Fin.val h; dsimp [idxY] at this; omega

private theorem sum_split_TXY {d1 d2 : Nat} {α : Type} [AddCommMonoid α]
    (f : Fin (1 + (d2 + d1)) → α) :
    (∑ k : Fin (1 + (d2 + d1)), f k) =
      f idxT + (∑ j : Fin d2, f (idxX j)) + (∑ i : Fin d1, f (idxY i)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_add, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · refine congrArg₂ (· + ·) (congrArg f (Fin.ext rfl)) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg f (Fin.ext rfl)
  · exact congrArg f (Fin.ext (by dsimp [idxY]; omega))

private def lpVecT (d1 d2 : Nat) : Fin (1 + (d2 + d1)) → ℚ :=
  fun k => if k = idxT then -1 else 0

private def lpVecNegX {d1 d2 : Nat} (j₀ : Fin d2) : Fin (1 + (d2 + d1)) → ℚ :=
  fun k => if k = idxX j₀ then -1 else 0

private def lpVecNegY {d1 d2 : Nat} (i₀ : Fin d1) : Fin (1 + (d2 + d1)) → ℚ :=
  fun k => if k = idxY i₀ then -1 else 0

private def lpVecPrimal {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (b : Fin d1 → ℚ)
    (i₀ : Fin d1) : Fin (1 + (d2 + d1)) → ℚ :=
  fun k =>
    if h0 : k.1 = 0 then -b i₀
    else if h : k.1 < 1 + d2 then A i₀ ⟨k.1 - 1, by omega⟩
    else 0

private def lpVecDual {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (c : Fin d2 → ℚ)
    (j₀ : Fin d2) : Fin (1 + (d2 + d1)) → ℚ :=
  fun k =>
    if h0 : k.1 = 0 then c j₀
    else if h : 1 + d2 ≤ k.1 then -A ⟨k.1 - (1 + d2), by omega⟩ j₀
    else 0

private def lpVecGap {d1 d2 : Nat} (b : Fin d1 → ℚ) (c : Fin d2 → ℚ) : Fin (1 + (d2 + d1)) → ℚ :=
  fun k =>
    if h0 : k.1 = 0 then 0
    else if h : k.1 < 1 + d2 then -c ⟨k.1 - 1, by omega⟩
    else b ⟨k.1 - (1 + d2), by omega⟩

private theorem lpVecPrimal_idxX {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (b : Fin d1 → ℚ)
    (i₀ : Fin d1) (j : Fin d2) : lpVecPrimal A b i₀ (idxX j) = A i₀ j := by
  have hne : (idxX j : Fin (1 + (d2 + d1))).1 ≠ 0 := by dsimp [idxX]; omega
  have hlt : (idxX j : Fin (1 + (d2 + d1))).1 < 1 + d2 := by dsimp [idxX]; omega
  simp only [lpVecPrimal, dite_eq_right hne, dite_eq_left hlt]
  congr 1
  ext; simp [idxX]

private theorem lpVecPrimal_idxY {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (b : Fin d1 → ℚ)
    (i₀ i : Fin d1) : lpVecPrimal A b i₀ (idxY i) = 0 := by
  have hne : (idxY i : Fin (1 + (d2 + d1))).1 ≠ 0 := by dsimp [idxY]; omega
  have hnlt : ¬ ((idxY i : Fin (1 + (d2 + d1))).1 < 1 + d2) := by dsimp [idxY]; omega
  simp only [lpVecPrimal, dite_eq_right hne, dite_eq_right hnlt]

private theorem lpVecDual_idxX {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (c : Fin d2 → ℚ)
    (j₀ j : Fin d2) : lpVecDual A c j₀ (idxX j) = 0 := by
  have hne : (idxX j : Fin (1 + (d2 + d1))).1 ≠ 0 := by dsimp [idxX]; omega
  have hnle : ¬ (1 + d2 ≤ (idxX j : Fin (1 + (d2 + d1))).1) := by dsimp [idxX]; omega
  simp only [lpVecDual, dite_eq_right hne, dite_eq_right hnle]

private theorem lpVecDual_idxY {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (c : Fin d2 → ℚ)
    (j₀ : Fin d2) (i : Fin d1) : lpVecDual A c j₀ (idxY i) = -A i j₀ := by
  have hne : (idxY i : Fin (1 + (d2 + d1))).1 ≠ 0 := by dsimp [idxY]; omega
  have hle : 1 + d2 ≤ (idxY i : Fin (1 + (d2 + d1))).1 := by dsimp [idxY]; omega
  simp only [lpVecDual, dite_eq_right hne, dite_eq_left hle]
  congr 2
  ext; simp [idxY]

private theorem lpVecGap_idxX {d1 d2 : Nat} (b : Fin d1 → ℚ) (c : Fin d2 → ℚ) (j : Fin d2) :
    lpVecGap b c (idxX j) = -c j := by
  have hne : (idxX j : Fin (1 + (d2 + d1))).1 ≠ 0 := by dsimp [idxX]; omega
  have hlt : (idxX j : Fin (1 + (d2 + d1))).1 < 1 + d2 := by dsimp [idxX]; omega
  simp only [lpVecGap, dite_eq_right hne, dite_eq_left hlt]
  congr 2
  ext; simp [idxX]

private theorem lpVecGap_idxY {d1 d2 : Nat} (b : Fin d1 → ℚ) (c : Fin d2 → ℚ) (i : Fin d1) :
    lpVecGap b c (idxY i) = b i := by
  have hne : (idxY i : Fin (1 + (d2 + d1))).1 ≠ 0 := by dsimp [idxY]; omega
  have hnlt : ¬ ((idxY i : Fin (1 + (d2 + d1))).1 < 1 + d2) := by dsimp [idxY]; omega
  simp only [lpVecGap, dite_eq_right hne, dite_eq_right hnlt]
  congr 1
  ext; simp [idxY]

private theorem vecDot_lpVecT {d1 d2 : Nat} (ψ : Fin (1 + (d2 + d1)) → ℚ) :
    vecDot (lpVecT d1 d2) ψ = -ψ idxT := by
  dsimp only [vecDot]
  rw [sum_split_TXY]
  have hX : (∑ j : Fin d2, lpVecT d1 d2 (idxX j) * ψ (idxX j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [lpVecT, (idxT_ne_idxX j).symm]
  have hY : (∑ i : Fin d1, lpVecT d1 d2 (idxY i) * ψ (idxY i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [lpVecT, (idxT_ne_idxY i).symm]
  rw [hX, hY]
  simp [lpVecT]

private theorem vecDot_lpVecNegX {d1 d2 : Nat} (j₀ : Fin d2) (ψ : Fin (1 + (d2 + d1)) → ℚ) :
    vecDot (lpVecNegX (d1 := d1) j₀) ψ = -ψ (idxX j₀) := by
  dsimp only [vecDot]
  rw [sum_split_TXY]
  have hT : lpVecNegX (d1 := d1) j₀ idxT * ψ idxT = 0 := by simp [lpVecNegX, idxT_ne_idxX j₀]
  have hX : (∑ j : Fin d2, lpVecNegX (d1 := d1) j₀ (idxX j) * ψ (idxX j)) = -ψ (idxX j₀) := by
    rw [Finset.sum_eq_single j₀]
    · simp [lpVecNegX]
    · intro j _ hne
      simp [lpVecNegX, show (idxX (d1 := d1) j : Fin (1 + (d2 + d1))) ≠ idxX j₀ from
        fun h => hne (idxX_inj h)]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hY : (∑ i : Fin d1, lpVecNegX (d1 := d1) j₀ (idxY i) * ψ (idxY i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [lpVecNegX, (idxX_ne_idxY j₀ i).symm]
  rw [hT, hX, hY]; ring

private theorem vecDot_lpVecNegY {d1 d2 : Nat} (i₀ : Fin d1) (ψ : Fin (1 + (d2 + d1)) → ℚ) :
    vecDot (lpVecNegY (d2 := d2) i₀) ψ = -ψ (idxY i₀) := by
  dsimp only [vecDot]
  rw [sum_split_TXY]
  have hT : lpVecNegY (d2 := d2) i₀ idxT * ψ idxT = 0 := by simp [lpVecNegY, idxT_ne_idxY i₀]
  have hX : (∑ j : Fin d2, lpVecNegY (d2 := d2) i₀ (idxX j) * ψ (idxX j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [lpVecNegY, idxX_ne_idxY j i₀]
  have hY : (∑ i : Fin d1, lpVecNegY (d2 := d2) i₀ (idxY i) * ψ (idxY i)) = -ψ (idxY i₀) := by
    rw [Finset.sum_eq_single i₀]
    · simp [lpVecNegY]
    · intro i _ hne
      simp [lpVecNegY, show (idxY (d2 := d2) i : Fin (1 + (d2 + d1))) ≠ idxY i₀ from
        fun h => hne (idxY_inj h)]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hT, hX, hY]; ring

private theorem vecDot_lpVecPrimal {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (b : Fin d1 → ℚ)
    (i₀ : Fin d1) (ψ : Fin (1 + (d2 + d1)) → ℚ) :
    vecDot (lpVecPrimal A b i₀) ψ = (∑ j : Fin d2, A i₀ j * ψ (idxX j)) - b i₀ * ψ idxT := by
  dsimp only [vecDot]
  rw [sum_split_TXY]
  have hT : lpVecPrimal A b i₀ idxT * ψ idxT = -(b i₀ * ψ idxT) := by
    simp [lpVecPrimal, idxT]
  have hX : (∑ j : Fin d2, lpVecPrimal A b i₀ (idxX j) * ψ (idxX j)) =
      ∑ j : Fin d2, A i₀ j * ψ (idxX j) :=
    Finset.sum_congr rfl fun j _ => by rw [lpVecPrimal_idxX]
  have hY : (∑ i : Fin d1, lpVecPrimal A b i₀ (idxY i) * ψ (idxY i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [lpVecPrimal_idxY, zero_mul]
  rw [hT, hX, hY]; ring

private theorem vecDot_lpVecDual {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ) (c : Fin d2 → ℚ)
    (j₀ : Fin d2) (ψ : Fin (1 + (d2 + d1)) → ℚ) :
    vecDot (lpVecDual A c j₀) ψ = c j₀ * ψ idxT - ∑ i : Fin d1, A i j₀ * ψ (idxY i) := by
  dsimp only [vecDot]
  rw [sum_split_TXY]
  have hT : lpVecDual A c j₀ idxT * ψ idxT = c j₀ * ψ idxT := by simp [lpVecDual, idxT]
  have hX : (∑ j : Fin d2, lpVecDual A c j₀ (idxX j) * ψ (idxX j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [lpVecDual_idxX, zero_mul]
  have hY : (∑ i : Fin d1, lpVecDual A c j₀ (idxY i) * ψ (idxY i)) =
      -(∑ i : Fin d1, A i j₀ * ψ (idxY i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [lpVecDual_idxY, neg_mul]
  rw [hT, hX, hY]; ring

private theorem vecDot_lpVecGap {d1 d2 : Nat} (b : Fin d1 → ℚ) (c : Fin d2 → ℚ)
    (ψ : Fin (1 + (d2 + d1)) → ℚ) :
    vecDot (lpVecGap b c) ψ =
      (∑ i : Fin d1, b i * ψ (idxY i)) - ∑ j : Fin d2, c j * ψ (idxX j) := by
  dsimp only [vecDot]
  rw [sum_split_TXY]
  have hT : lpVecGap b c idxT * ψ idxT = 0 := by simp [lpVecGap, idxT]
  have hX : (∑ j : Fin d2, lpVecGap b c (idxX j) * ψ (idxX j)) =
      -(∑ j : Fin d2, c j * ψ (idxX j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [lpVecGap_idxX, neg_mul]
  have hY : (∑ i : Fin d1, lpVecGap b c (idxY i) * ψ (idxY i)) =
      ∑ i : Fin d1, b i * ψ (idxY i) :=
    Finset.sum_congr rfl fun i _ => by rw [lpVecGap_idxY]
  rw [hT, hX, hY]; ring

private def lpWeakList {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ)
    (b : Fin d1 → ℚ) (c : Fin d2 → ℚ) : List (Fin (1 + (d2 + d1)) → ℚ) :=
  (List.finRange d2).map lpVecNegX ++
  (List.finRange d1).map lpVecNegY ++
  (List.finRange d1).map (lpVecPrimal A b) ++
  (List.finRange d2).map (lpVecDual A c) ++
  [lpVecGap b c]

private theorem inCone_lp_decomposition {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ)
    (b : Fin d1 → ℚ) (c : Fin d2 → ℚ) :
    ∀ {v : Fin (1 + (d2 + d1)) → ℚ},
      InCone ℚ (lpWeakList A b c ++ [lpVecT d1 d2]) v →
      ∃ (u : Fin d1 → ℚ) (w : Fin d2 → ℚ) (γ σ : ℚ),
        (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ w j) ∧ 0 ≤ γ ∧ 0 ≤ σ ∧
        v idxT = (∑ j : Fin d2, w j * c j) - (∑ i : Fin d1, u i * b i) - σ ∧
        (∀ j : Fin d2, v (idxX j) ≤ (∑ i : Fin d1, u i * A i j) - γ * c j) ∧
        (∀ i : Fin d1, v (idxY i) ≤ γ * b i - (∑ j : Fin d2, w j * A i j)) := by
  intro v hv
  induction hv with
  | zero =>
      refine ⟨0, 0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, le_rfl, le_rfl, ?_, fun _ => ?_,
        fun _ => ?_⟩ <;> simp
  | @add x y _ _ ihx ihy =>
      obtain ⟨ux, wx, γx, σx, hux, hwx, hγx, hσx, hTx, hXx, hYx⟩ := ihx
      obtain ⟨uy, wy, γy, σy, huy, hwy, hγy, hσy, hTy, hXy, hYy⟩ := ihy
      refine ⟨fun i => ux i + uy i, fun j => wx j + wy j, γx + γy, σx + σy,
        fun i => add_nonneg (hux i) (huy i), fun j => add_nonneg (hwx j) (hwy j),
        add_nonneg hγx hγy, add_nonneg hσx hσy, ?_, fun j => ?_, fun i => ?_⟩
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        linarith
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        linarith [hXx j, hXy j]
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        linarith [hYx i, hYy i]
  | @smul_mem α v0 hα hv0 =>
      simp only [lpWeakList, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hv0
      rcases hv0 with ((((⟨j₀, rfl⟩ | ⟨i₀, rfl⟩) | ⟨i₀, rfl⟩) | ⟨j₀, rfl⟩) | rfl) | rfl
      · refine ⟨0, 0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, le_rfl, le_rfl, ?_, fun j => ?_,
          fun i => ?_⟩
        · simp [lpVecNegX, idxT_ne_idxX j₀]
        · simp only [Pi.smul_apply, smul_eq_mul, lpVecNegX, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, sub_zero]
          by_cases hjj : j = j₀
          · subst hjj; simp; exact hα
          · simp [show (idxX (d1 := d1) j : Fin (1 + (d2 + d1))) ≠ idxX j₀ from
              fun h => hjj (idxX_inj h)]
        · simp [lpVecNegX, (idxX_ne_idxY j₀ i).symm]
      · refine ⟨0, 0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, le_rfl, le_rfl, ?_, fun j => ?_,
          fun i => ?_⟩
        · simp [lpVecNegY, idxT_ne_idxY i₀]
        · simp [lpVecNegY, idxX_ne_idxY j i₀]
        · simp only [Pi.smul_apply, smul_eq_mul, lpVecNegY, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, zero_sub]
          by_cases hii : i = i₀
          · subst hii; simp; exact hα
          · simp [show (idxY (d2 := d2) i : Fin (1 + (d2 + d1))) ≠ idxY i₀ from
              fun h => hii (idxY_inj h)]
      · refine ⟨fun i => if i = i₀ then α else 0, 0, 0, 0,
          fun i => by dsimp only; split_ifs <;> linarith,
          fun _ => le_rfl, le_rfl, le_rfl, ?_, fun j => ?_, fun i => ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, lpVecPrimal, idxT, ↓reduceDIte, Pi.zero_apply,
            zero_mul, Finset.sum_const_zero, zero_sub, sub_zero]
          rw [Finset.sum_eq_single i₀]
          · simp only [↓reduceIte]; ring
          · intro i _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · simp only [Pi.smul_apply, smul_eq_mul, lpVecPrimal_idxX, zero_mul, sub_zero]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · simp [lpVecPrimal_idxY]
      · refine ⟨0, fun j => if j = j₀ then α else 0, 0, 0, fun _ => le_rfl,
          fun j => by dsimp only; split_ifs <;> linarith, le_rfl, le_rfl, ?_, fun j => ?_,
          fun i => ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, lpVecDual, idxT, ↓reduceDIte, Pi.zero_apply,
            zero_mul, Finset.sum_const_zero, sub_zero]
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · simp [lpVecDual_idxX]
        · simp only [Pi.smul_apply, smul_eq_mul, lpVecDual_idxY, zero_mul, zero_sub]
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
      · refine ⟨0, 0, α, 0, fun _ => le_rfl, fun _ => le_rfl, hα, le_rfl, ?_, fun j => ?_,
          fun i => ?_⟩
        · simp [lpVecGap, idxT]
        · simp [lpVecGap_idxX]
        · simp [lpVecGap_idxY]
      · refine ⟨0, 0, 0, α, fun _ => le_rfl, fun _ => le_rfl, le_rfl, hα, ?_, fun j => ?_,
          fun i => ?_⟩
        · simp [lpVecT]
        · simp [lpVecT, (idxT_ne_idxX j).symm]
        · simp [lpVecT, (idxT_ne_idxY i).symm]

/-- **Theorem 4.4 (Strong Duality for Rational Linear Programming):**
If both the primal feasible region `{x ≥ 0 | A x ≤ b}` and the dual feasible region
`{y ≥ 0 | A^T y ≥ c}` are nonempty over `ℚ`, then exact rational optima `x*` and `y*`
exist with `lpDot c x* = lpDot b y*`. -/
theorem strong_lp_duality_rat {d1 d2 : Nat} (A : Fin d1 → Fin d2 → ℚ)
    (b : Fin d1 → ℚ) (c : Fin d2 → ℚ)
    (hp : ∃ x₀ : Fin d2 → ℚ, IsPrimalFeasible A b x₀)
    (hd : ∃ y₀ : Fin d1 → ℚ, IsDualFeasible A c y₀) :
    ∃ (x : Fin d2 → ℚ) (y : Fin d1 → ℚ),
      IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧ lpDot c x = lpDot b y := by
  obtain ⟨x₀, hx₀⟩ := hp
  obtain ⟨y₀, hy₀⟩ := hd
  rcases PNP.ConicalJuntaAndNonnegRankCore.farkas_system_dichotomy (1 + (d2 + d1))
      (lpWeakList A b c) [lpVecT d1 d2] with
      ⟨ψ, hW, hS⟩ | ⟨s₀, hs₀, hcone⟩
  · have hWmem : ∀ w ∈ lpWeakList A b c, vecDot w ψ ≤ 0 := hW
    have hTpos : 0 < ψ idxT := by
      have hs := hS (lpVecT d1 d2) List.mem_cons_self
      rw [vecDot_lpVecT] at hs
      linarith
    let t : ℚ := ψ idxT
    have ht_ne : t ≠ 0 := hTpos.ne'
    let x : Fin d2 → ℚ := fun j => t⁻¹ * ψ (idxX j)
    let y : Fin d1 → ℚ := fun i => t⁻¹ * ψ (idxY i)
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr hTpos
    have hx_nonneg : ∀ j, 0 ≤ x j := fun j => by
      have hw := hWmem (lpVecNegX j) (by simp [lpWeakList])
      rw [vecDot_lpVecNegX] at hw
      exact mul_nonneg hinv_pos.le (by linarith)
    have hy_nonneg : ∀ i, 0 ≤ y i := fun i => by
      have hw := hWmem (lpVecNegY i) (by simp [lpWeakList])
      rw [vecDot_lpVecNegY] at hw
      exact mul_nonneg hinv_pos.le (by linarith)
    have hx_feas : IsPrimalFeasible A b x := ⟨hx_nonneg, fun i => by
      have hw := hWmem (lpVecPrimal A b i) (by simp [lpWeakList])
      rw [vecDot_lpVecPrimal] at hw
      have hmul : (∑ j : Fin d2, A i j * x j) = t⁻¹ * (∑ j : Fin d2, A i j * ψ (idxX j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by dsimp [x]; ring
      rw [hmul]
      calc t⁻¹ * (∑ j : Fin d2, A i j * ψ (idxX j))
          ≤ t⁻¹ * (b i * t) := mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
        _ = b i := by field_simp [ht_ne]⟩
    have hy_feas : IsDualFeasible A c y := ⟨hy_nonneg, fun j => by
      have hw := hWmem (lpVecDual A c j) (by simp [lpWeakList])
      rw [vecDot_lpVecDual] at hw
      have hmul : (∑ i : Fin d1, A i j * y i) = t⁻¹ * (∑ i : Fin d1, A i j * ψ (idxY i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by dsimp [y]; ring
      rw [hmul]
      calc c j = t⁻¹ * (c j * t) := by field_simp [ht_ne]
        _ ≤ t⁻¹ * (∑ i : Fin d1, A i j * ψ (idxY i)) :=
            mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le⟩
    have hgap : lpDot b y ≤ lpDot c x := by
      have hw := hWmem (lpVecGap b c) (by simp [lpWeakList])
      rw [vecDot_lpVecGap] at hw
      have h1 : lpDot b y = t⁻¹ * (∑ i : Fin d1, b i * ψ (idxY i)) := by
        dsimp [lpDot, y]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : lpDot c x = t⁻¹ * (∑ j : Fin d2, c j * ψ (idxX j)) := by
        dsimp [lpDot, x]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
    exact ⟨x, y, hx_feas, hy_feas, le_antisymm (weak_lp_duality_rat A b c hx_feas hy_feas) hgap⟩
  · exfalso
    rcases List.mem_singleton.mp hs₀ with rfl
    obtain ⟨u, w, γ, σ, hu, hw, hγ, hσ, hT, hX, hY⟩ := inCone_lp_decomposition A b c hcone
    have hT1 : (-lpVecT d1 d2) idxT = 1 := by simp [lpVecT]
    have hX0 : ∀ j : Fin d2, (-lpVecT d1 d2) (idxX j) = 0 := fun j => by
      simp [lpVecT, (idxT_ne_idxX j).symm]
    have hY0 : ∀ i : Fin d1, (-lpVecT d1 d2) (idxY i) = 0 := fun i => by
      simp [lpVecT, (idxT_ne_idxY i).symm]
    rw [hT1] at hT
    have hXc : ∀ j : Fin d2, γ * c j ≤ ∑ i : Fin d1, u i * A i j := fun j => by
      have hj := hX j; rw [hX0 j] at hj; linarith
    have hYb : ∀ i : Fin d1, (∑ j : Fin d2, w j * A i j) ≤ γ * b i := fun i => by
      have hi := hY i; rw [hY0 i] at hi; linarith
    by_cases hγ0 : γ = 0
    · subst hγ0
      have hsum1 : 0 ≤ ∑ i : Fin d1, u i * b i := by
        calc (0 : ℚ) = ∑ j : Fin d2, (0 * c j) * x₀ j := by simp
          _ ≤ ∑ j : Fin d2, (∑ i : Fin d1, u i * A i j) * x₀ j := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (by simpa using hXc j) (hx₀.1 j)
          _ = ∑ i : Fin d1, u i * (∑ j : Fin d2, A i j * x₀ j) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : Fin d1, u i * b i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx₀.2 i) (hu i)
      have hsum2 : (∑ j : Fin d2, w j * c j) ≤ 0 := by
        calc (∑ j : Fin d2, w j * c j)
            ≤ ∑ j : Fin d2, w j * (∑ i : Fin d1, A i j * y₀ i) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy₀.2 j) (hw j)
          _ = ∑ i : Fin d1, y₀ i * (∑ j : Fin d2, w j * A i j) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : Fin d1, y₀ i * (0 * b i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by simpa using hYb i) (hy₀.1 i)
          _ = 0 := by simp
      linarith
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      let x' : Fin d2 → ℚ := fun j => γ⁻¹ * w j
      let y' : Fin d1 → ℚ := fun i => γ⁻¹ * u i
      have hx'_feas : IsPrimalFeasible A b x' := ⟨fun j => mul_nonneg (inv_nonneg.mpr hγ) (hw j),
        fun i => by
          have hmul : (∑ j : Fin d2, A i j * x' j) = γ⁻¹ * (∑ j : Fin d2, w j * A i j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [x']; ring
          rw [hmul]
          calc γ⁻¹ * (∑ j : Fin d2, w j * A i j) ≤ γ⁻¹ * (γ * b i) :=
                mul_le_mul_of_nonneg_left (hYb i) (inv_nonneg.mpr hγ)
            _ = b i := by field_simp [hγ0]⟩
      have hy'_feas : IsDualFeasible A c y' := ⟨fun i => mul_nonneg (inv_nonneg.mpr hγ) (hu i),
        fun j => by
          have hmul : (∑ i : Fin d1, A i j * y' i) = γ⁻¹ * (∑ i : Fin d1, u i * A i j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp [y']; ring
          rw [hmul]
          calc c j = γ⁻¹ * (γ * c j) := by field_simp [hγ0]
            _ ≤ γ⁻¹ * (∑ i : Fin d1, u i * A i j) :=
                mul_le_mul_of_nonneg_left (hXc j) (inv_nonneg.mpr hγ)⟩
      have hweak := weak_lp_duality_rat A b c hx'_feas hy'_feas
      have h1 : lpDot c x' = γ⁻¹ * (∑ j : Fin d2, w j * c j) := by
        dsimp [lpDot, x']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : lpDot b y' = γ⁻¹ * (∑ i : Fin d1, u i * b i) := by
        dsimp [lpDot, y']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2] at hweak
      have hdiff : γ⁻¹ * (∑ j : Fin d2, w j * c j) - γ⁻¹ * (∑ i : Fin d1, u i * b i) =
          γ⁻¹ * (1 + σ) := by
        calc γ⁻¹ * (∑ j : Fin d2, w j * c j) - γ⁻¹ * (∑ i : Fin d1, u i * b i)
            = γ⁻¹ * ((∑ j : Fin d2, w j * c j) - (∑ i : Fin d1, u i * b i)) := by ring
          _ = γ⁻¹ * (1 + σ) := by rw [show (∑ j, w j * c j) - (∑ i, u i * b i) = 1 + σ by linarith]
      have hpos_gap : 0 < γ⁻¹ * (1 + σ) := mul_pos (inv_pos.mpr hγpos) (by linarith)
      linarith

/-! ## Section 2: Pre-Order LP Encoding (`Lemmas 4.6–4.8`, `Theorem 4.2`, `Theorem 4.5`) -/

/-- Canonical LP constraint matrix `A` (`(d + 1) × e` over `ℚ`) of a `GoodGenSystem F`:
the first `d` rows encode `v_i - w_i` and the last row encodes the unit basis vector `{{1}}`. -/
noncomputable def sysLPMatrix {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F)) :
    Fin (G.gens.length + 1) → Fin (Fintype.card F) → ℚ :=
  fun i j =>
    if h : i.1 < G.gens.length then
      let g := G.gens[i.1]'h
      (g.1 (enum.symm j) : ℚ) - (g.2 (enum.symm j) : ℚ)
    else
      if enum.symm j = G.unit then 1 else 0

/-- Canonical LP RHS vector `b` (`(0, ..., 0, 1)`) of a `GoodGenSystem F`. -/
def sysLPB {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) :
    Fin (G.gens.length + 1) → ℚ :=
  fun i => if i.1 < G.gens.length then 0 else 1

/-- Canonical LP objective vector `c_j := u_j - v_j` for comparing multisets `u, v : Multi F`. -/
def sysLPC {F : Type} [Fintype F] (enum : F ≃ Fin (Fintype.card F))
    (u v : Multi F) : Fin (Fintype.card F) → ℚ :=
  fun j => (u (enum.symm j) : ℚ) - (v (enum.symm j) : ℚ)

private theorem sysLP_eval_row {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F)) (μv : F → ℚ)
    (i : Fin G.gens.length) :
    (∑ j : Fin (Fintype.card F),
      sysLPMatrix G enum ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ j * μv (enum.symm j)) =
    evalQ μv (G.gens[i.1]'i.isLt).1 - evalQ μv (G.gens[i.1]'i.isLt).2 := by
  have h1 : ∀ proj : Multi F × Multi F → Multi F,
      (∑ j : Fin (Fintype.card F),
        ((proj (G.gens[i.1]'i.isLt)) (enum.symm j) : ℚ) * μv (enum.symm j)) =
      evalQ μv (proj (G.gens[i.1]'i.isLt)) := fun proj =>
    Fintype.sum_equiv enum.symm _
      (fun f => ((proj (G.gens[i.1]'i.isLt)) f : ℚ) * μv f) (fun _ => rfl)
  simp only [sysLPMatrix, i.isLt, ↓reduceDIte, sub_mul, Finset.sum_sub_distrib, h1]

private theorem sysLP_eval_last {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F)) (μv : F → ℚ) :
    (∑ j : Fin (Fintype.card F),
      sysLPMatrix G enum ⟨G.gens.length, Nat.lt_succ_self _⟩ j * μv (enum.symm j)) =
    μv G.unit := by
  have hnlt : ¬ (G.gens.length < G.gens.length) := Nat.lt_irrefl _
  simp only [sysLPMatrix, hnlt, ↓reduceDIte]
  rw [Finset.sum_eq_single (enum G.unit)]
  · simp
  · intro j _ hne
    have hne' : enum.symm j ≠ G.unit := fun h => hne (by rw [← h, enum.apply_symm_apply])
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ (enum G.unit)) h

/-- **Lemma 4.6 (Primal LP Bijection):**
Primal feasible vectors `x` of `(sysLPMatrix G enum, sysLPB G)` correspond bijectively to
`QAdditiveMonotone G`, with `lpDot (sysLPC enum u v) x = evalQ μ.val u - evalQ μ.val v`. -/
theorem primal_feasible_iff_qAdditiveMonotone {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F)) (x : Fin (Fintype.card F) → ℚ) :
    IsPrimalFeasible (sysLPMatrix G enum) (sysLPB G) x ↔
      ∃ μ : QAdditiveMonotone G, ∀ j : Fin (Fintype.card F), μ.val (enum.symm j) = x j := by
  constructor
  · rintro ⟨hx0, hxA⟩
    let μv : F → ℚ := fun f => x (enum f)
    have hμv : ∀ j, μv (enum.symm j) = x j := fun j => by simp [μv]
    refine ⟨{
      val := μv
      nonneg := fun f => hx0 (enum f)
      mono_gens := fun p hp => by
        obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hp
        have hr := hxA ⟨idx, Nat.lt_succ_of_lt hlt⟩
        have hrow := sysLP_eval_row G enum μv ⟨idx, hlt⟩
        have hcongr : (∑ j : Fin (Fintype.card F),
            sysLPMatrix G enum ⟨idx, Nat.lt_succ_of_lt hlt⟩ j * x j) =
            ∑ j : Fin (Fintype.card F),
              sysLPMatrix G enum ⟨idx, Nat.lt_succ_of_lt hlt⟩ j * μv (enum.symm j) :=
          Finset.sum_congr rfl fun j _ => by rw [hμv j]
        rw [hcongr, hrow, hget] at hr
        have hb : sysLPB G ⟨idx, Nat.lt_succ_of_lt hlt⟩ = 0 := by simp [sysLPB, hlt]
        linarith
      norm_unit := by
        have hr := hxA ⟨G.gens.length, Nat.lt_succ_self _⟩
        have hlast := sysLP_eval_last G enum μv
        have hcongr : (∑ j : Fin (Fintype.card F),
            sysLPMatrix G enum ⟨G.gens.length, Nat.lt_succ_self _⟩ j * x j) =
            ∑ j : Fin (Fintype.card F),
              sysLPMatrix G enum ⟨G.gens.length, Nat.lt_succ_self _⟩ j * μv (enum.symm j) :=
          Finset.sum_congr rfl fun j _ => by rw [hμv j]
        rw [hcongr, hlast] at hr
        have hb : sysLPB G ⟨G.gens.length, Nat.lt_succ_self _⟩ = 1 := by simp [sysLPB]
        linarith }, hμv⟩
  · rintro ⟨μ, hμ⟩
    refine ⟨fun j => hμ j ▸ μ.nonneg (enum.symm j), fun i => ?_⟩
    by_cases hi : i.1 < G.gens.length
    · have hi' : i = ⟨i.1, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
      rw [hi']
      have hcongr : (∑ j : Fin (Fintype.card F),
          sysLPMatrix G enum ⟨i.1, Nat.lt_succ_of_lt hi⟩ j * x j) =
          ∑ j : Fin (Fintype.card F),
            sysLPMatrix G enum ⟨i.1, Nat.lt_succ_of_lt hi⟩ j * μ.val (enum.symm j) :=
        Finset.sum_congr rfl fun j _ => by rw [← hμ j]
      rw [hcongr, sysLP_eval_row G enum μ.val ⟨i.1, hi⟩]
      have hm := μ.mono_gens _ (List.getElem_mem hi)
      have hb : sysLPB G ⟨i.1, Nat.lt_succ_of_lt hi⟩ = 0 := by simp [sysLPB, hi]
      linarith
    · have hi_len : i.1 = G.gens.length := by have := i.isLt; omega
      have hil : i = ⟨G.gens.length, Nat.lt_succ_self _⟩ := Fin.ext hi_len
      rw [hil]
      have hcongr : (∑ j : Fin (Fintype.card F),
          sysLPMatrix G enum ⟨G.gens.length, Nat.lt_succ_self _⟩ j * x j) =
          ∑ j : Fin (Fintype.card F),
            sysLPMatrix G enum ⟨G.gens.length, Nat.lt_succ_self _⟩ j * μ.val (enum.symm j) :=
        Finset.sum_congr rfl fun j _ => by rw [← hμ j]
      rw [hcongr, sysLP_eval_last]
      have hb : sysLPB G ⟨G.gens.length, Nat.lt_succ_self _⟩ = 1 := by simp [sysLPB]
      rw [hb]
      exact μ.norm_unit

/-- Objective dot identity `lpDot (sysLPC enum u v) x = evalQ μ.val u - evalQ μ.val v`. -/
theorem sysLP_primal_dot_eq {F : Type} [Fintype F]
    (enum : F ≃ Fin (Fintype.card F)) (u v : Multi F) (μv : F → ℚ)
    (x : Fin (Fintype.card F) → ℚ) (hx : ∀ j, μv (enum.symm j) = x j) :
    lpDot (sysLPC enum u v) x = evalQ μv u - evalQ μv v := by
  have hdot : lpDot (sysLPC enum u v) x =
      ∑ j : Fin (Fintype.card F), ((u (enum.symm j) : ℚ) - (v (enum.symm j) : ℚ)) *
        μv (enum.symm j) := by
    refine Finset.sum_congr rfl fun j _ => by rw [← hx j]; rfl
  rw [hdot]
  have hsub : (∑ j : Fin (Fintype.card F),
      ((u (enum.symm j) : ℚ) - (v (enum.symm j) : ℚ)) * μv (enum.symm j)) =
      (∑ j : Fin (Fintype.card F), (u (enum.symm j) : ℚ) * μv (enum.symm j)) -
      (∑ j : Fin (Fintype.card F), (v (enum.symm j) : ℚ) * μv (enum.symm j)) := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  have hu : (∑ j : Fin (Fintype.card F), (u (enum.symm j) : ℚ) * μv (enum.symm j)) =
      evalQ μv u := Fintype.sum_equiv enum.symm _ (fun f => (u f : ℚ) * μv f) (fun _ => rfl)
  have hv : (∑ j : Fin (Fintype.card F), (v (enum.symm j) : ℚ) * μv (enum.symm j)) =
      evalQ μv v := Fintype.sum_equiv enum.symm _ (fun f => (v f : ℚ) * μv f) (fun _ => rfl)
  rw [hu, hv]

private theorem sysLP_dual_col_eq {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F))
    (y : Fin (G.gens.length + 1) → ℚ) (j : Fin (Fintype.card F)) :
    (∑ i : Fin (G.gens.length + 1), sysLPMatrix G enum i j * y i) =
      (∑ i : Fin G.gens.length,
        ((G.gens[i.1]'i.isLt).1 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) -
      (∑ i : Fin G.gens.length,
        ((G.gens[i.1]'i.isLt).2 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) +
      (if enum.symm j = G.unit then y ⟨G.gens.length, Nat.lt_succ_self _⟩ else 0) := by
  rw [Fin.sum_univ_castSucc]
  have hpre : (∑ i : Fin G.gens.length, sysLPMatrix G enum i.castSucc j * y i.castSucc) =
      (∑ i : Fin G.gens.length,
        ((G.gens[i.1]'i.isLt).1 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) -
      (∑ i : Fin G.gens.length,
        ((G.gens[i.1]'i.isLt).2 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (i.castSucc : Fin (G.gens.length + 1)).1 < G.gens.length := i.isLt
    rw [sysLPMatrix, dite_eq_left hlt]
    change (((G.gens[i.1]'i.isLt).1 (enum.symm j) : ℚ) -
        ((G.gens[i.1]'i.isLt).2 (enum.symm j) : ℚ)) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ = _
    ring
  have hnlt : ¬ ((Fin.last G.gens.length : Fin (G.gens.length + 1)).1 < G.gens.length) := by
    simp
  have hlast : sysLPMatrix G enum (Fin.last G.gens.length) j * y (Fin.last G.gens.length) =
      if enum.symm j = G.unit then y ⟨G.gens.length, Nat.lt_succ_self _⟩ else 0 := by
    rw [sysLPMatrix, dite_eq_right hnlt]
    have hlast_eq : Fin.last G.gens.length = ⟨G.gens.length, Nat.lt_succ_self _⟩ := Fin.ext rfl
    rw [hlast_eq]
    split_ifs <;> simp
  rw [hpre, hlast]

private theorem sysLP_dual_dot_b {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (y : Fin (G.gens.length + 1) → ℚ) :
    lpDot (sysLPB G) y = y ⟨G.gens.length, Nat.lt_succ_self _⟩ := by
  dsimp only [lpDot]
  rw [Fin.sum_univ_castSucc]
  have h0 : (∑ i : Fin G.gens.length, sysLPB G i.castSucc * y i.castSucc) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [sysLPB, i.isLt]
  have h1 : sysLPB G (Fin.last G.gens.length) * y (Fin.last G.gens.length) =
      y ⟨G.gens.length, Nat.lt_succ_self _⟩ := by
    simp [sysLPB, Fin.last]
  rw [h0, h1, zero_add]

/-- Every dual LP objective `(sysLPMatrix G enum, sysLPB G, sysLPC enum u v)` has a feasible `y`. -/
theorem sysLP_dual_nonempty {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F)) (u v : Multi F) :
    ∃ y : Fin (G.gens.length + 1) → ℚ, IsDualFeasible (sysLPMatrix G enum) (sysLPC enum u v) y := by
  obtain ⟨m, hm⟩ := G.bounded_all u
  have hcat : ∃ t : Multi F, GenPreorder G.gens (addMulti u t) (addMulti (ofUnit G.unit m) t) :=
    ⟨zeroMulti, by simpa using hm⟩
  obtain ⟨wn, hwn⟩ := (catalytic_iff_pointwise_cone G.gens (ofUnit G.unit m) u).mp hcat
  let y : Fin (G.gens.length + 1) → ℚ := fun i =>
    if h : i.1 < G.gens.length then (wn ⟨i.1, h⟩ : ℚ) else (m : ℚ)
  refine ⟨y, fun i => ?_, fun j => ?_⟩
  · dsimp [y]; split_ifs <;> exact Nat.cast_nonneg _
  · rw [sysLP_dual_col_eq]
    have hy_last : y ⟨G.gens.length, Nat.lt_succ_self _⟩ = (m : ℚ) := by simp [y]
    rw [hy_last]
    have hpt := hwn (enum.symm j)
    simp only [addMulti_apply, ofUnit_apply] at hpt
    have hsum1 : (∑ i : Fin G.gens.length,
        ((G.gens[i.1]'i.isLt).1 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
        ((genWeightedSum G.gens wn Prod.fst (enum.symm j) : Nat) : ℚ) := by
      rw [genWeightedSum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, i.isLt, ↓reduceDIte, Nat.cast_mul]; ring
    have hsum2 : (∑ i : Fin G.gens.length,
        ((G.gens[i.1]'i.isLt).2 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
        ((genWeightedSum G.gens wn Prod.snd (enum.symm j) : Nat) : ℚ) := by
      rw [genWeightedSum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, i.isLt, ↓reduceDIte, Nat.cast_mul]; ring
    rw [hsum1, hsum2]
    have hq : (u (enum.symm j) : ℚ) + ((genWeightedSum G.gens wn Prod.snd (enum.symm j) : Nat) : ℚ) ≤
        ((if enum.symm j = G.unit then m else 0 : Nat) : ℚ) +
        ((genWeightedSum G.gens wn Prod.fst (enum.symm j) : Nat) : ℚ) := by
      exact_mod_cast hpt
    dsimp [sysLPC]
    push_cast at hq
    have hv0 : (0 : ℚ) ≤ (v (enum.symm j) : ℚ) := Nat.cast_nonneg _
    split_ifs at hq ⊢ <;> linarith

/-- **Lemma 4.7 (Dual LP ↔ Rational Amortized Catalytic Derivations):**
A dual feasible `y` with `lpDot (sysLPB G) y = r` exists if and only if there exist integers
`k ≥ 1`, `m : Nat` with `(m : ℚ) / k = r` and a catalyst `t : Multi F` such that
`k • u + t ≤_P k • v + m • unit + t`. -/
theorem dual_feasible_iff_catalytic_rat {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F))
    (u v : Multi F) (r : ℚ) :
    (∃ y : Fin (G.gens.length + 1) → ℚ,
      IsDualFeasible (sysLPMatrix G enum) (sysLPC enum u v) y ∧ lpDot (sysLPB G) y = r) ↔
    (∃ (k m : Nat) (t : Multi F), 1 ≤ k ∧ ((m : ℚ) / (k : ℚ) = r) ∧
      GenPreorder G.gens (addMulti (smulMulti k u) t)
        (addMulti (addMulti (smulMulti k v) (ofUnit G.unit m)) t)) := by
  constructor
  · rintro ⟨y, hy, hby⟩
    let k : Nat := ∏ i : Fin (G.gens.length + 1), (y i).den
    have hk_pos : 0 < k := Finset.prod_pos fun i _ => Rat.den_pos (y i)
    have hky_nat : ∀ i : Fin (G.gens.length + 1),
        ∃ c : Nat, (c : ℚ) = (k : ℚ) * y i := fun i => by
      have hdvd : (y i).den ∣ k := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨q, hq⟩ := hdvd
      have hnum_nn : 0 ≤ (y i).num := Rat.num_nonneg.mpr (hy.1 i)
      refine ⟨q * (y i).num.toNat, ?_⟩
      have hden_ne : ((y i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero (y i))
      have hk_eq : (k : ℚ) = ((y i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hnum_eq : ((y i).num.toNat : ℚ) = ((y i).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      calc ((q * (y i).num.toNat : Nat) : ℚ)
          = (q : ℚ) * ((y i).num : ℚ) := by rw [Nat.cast_mul, hnum_eq]
        _ = ((y i).den : ℚ) * (q : ℚ) * (((y i).num : ℚ) / ((y i).den : ℚ)) := by
            field_simp [hden_ne]
        _ = (k : ℚ) * y i := by rw [← hk_eq, Rat.num_div_den]
    choose c hc using hky_nat
    let wn : Fin G.gens.length → Nat := fun i => c ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    let m : Nat := c ⟨G.gens.length, Nat.lt_succ_self _⟩
    have hmr : (m : ℚ) / (k : ℚ) = r := by
      have hm_eq : (m : ℚ) = (k : ℚ) * y ⟨G.gens.length, Nat.lt_succ_self _⟩ := hc _
      rw [hm_eq, sysLP_dual_dot_b] at *
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      calc ((k : ℚ) * y ⟨G.gens.length, Nat.lt_succ_self _⟩) / (k : ℚ)
          = y ⟨G.gens.length, Nat.lt_succ_self _⟩ := by field_simp [hk_ne]
        _ = r := hby
    have hpt : ptLe (addMulti (smulMulti k u) (genWeightedSum G.gens wn Prod.snd))
        (addMulti (addMulti (smulMulti k v) (ofUnit G.unit m))
          (genWeightedSum G.gens wn Prod.fst)) := by
      intro f
      let j := enum f
      have hfj : enum.symm j = f := enum.symm_apply_apply f
      have hcol := hy.2 j
      rw [sysLP_dual_col_eq, hfj] at hcol
      have hk_q : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      have hscaled := mul_le_mul_of_nonneg_left hcol hk_q
      have hc_l : (k : ℚ) * sysLPC enum u v j =
          ((k * u f : Nat) : ℚ) - ((k * v f : Nat) : ℚ) := by
        dsimp [sysLPC]; rw [hfj, Nat.cast_mul, Nat.cast_mul]; ring
      have hs1 : (k : ℚ) * (∑ i : Fin G.gens.length,
            ((G.gens[i.1]'i.isLt).1 f : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          ((genWeightedSum G.gens wn Prod.fst f : Nat) : ℚ) := by
        rw [genWeightedSum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [wn]
        rw [Nat.cast_mul, hc ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩]
        ring
      have hs2 : (k : ℚ) * (∑ i : Fin G.gens.length,
            ((G.gens[i.1]'i.isLt).2 f : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          ((genWeightedSum G.gens wn Prod.snd f : Nat) : ℚ) := by
        rw [genWeightedSum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [wn]
        rw [Nat.cast_mul, hc ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩]
        ring
      have hunit_q : (k : ℚ) * (if f = G.unit then y ⟨G.gens.length, Nat.lt_succ_self _⟩ else 0) =
          ((if f = G.unit then m else 0 : Nat) : ℚ) := by
        split_ifs
        · exact (hc ⟨G.gens.length, Nat.lt_succ_self _⟩).symm
        · simp
      rw [hc_l, mul_add, mul_sub, hs1, hs2, hunit_q] at hscaled
      have hnat_q : ((k * u f + genWeightedSum G.gens wn Prod.snd f : Nat) : ℚ) ≤
          ((k * v f + (if f = G.unit then m else 0) + genWeightedSum G.gens wn Prod.fst f : Nat) :
            ℚ) := by
        push_cast at hscaled ⊢; split_ifs at hscaled ⊢ <;> linarith
      have hnat : k * u f + genWeightedSum G.gens wn Prod.snd f ≤
          k * v f + (if f = G.unit then m else 0) + genWeightedSum G.gens wn Prod.fst f := by
        exact_mod_cast hnat_q
      simpa [addMulti_apply, smulMulti_apply, ofUnit_apply] using hnat
    obtain ⟨t, ht⟩ :=
      (catalytic_iff_pointwise_cone G.gens (addMulti (smulMulti k v) (ofUnit G.unit m))
        (smulMulti k u)).mpr ⟨wn, hpt⟩
    exact ⟨k, m, t, hk_pos, hmr, ht⟩
  · rintro ⟨k, m, t, hk, hmr, ht⟩
    obtain ⟨wn, hwn⟩ :=
      (catalytic_iff_pointwise_cone G.gens (addMulti (smulMulti k v) (ofUnit G.unit m))
        (smulMulti k u)).mp ⟨t, ht⟩
    let y : Fin (G.gens.length + 1) → ℚ := fun i =>
      if h : i.1 < G.gens.length then (wn ⟨i.1, h⟩ : ℚ) / (k : ℚ) else (m : ℚ) / (k : ℚ)
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
    refine ⟨y, ⟨fun i => ?_, fun j => ?_⟩, ?_⟩
    · dsimp [y]; split_ifs <;> exact div_nonneg (Nat.cast_nonneg _) hk_pos.le
    · rw [sysLP_dual_col_eq]
      have hy_last : y ⟨G.gens.length, Nat.lt_succ_self _⟩ = (m : ℚ) / (k : ℚ) := by simp [y]
      rw [hy_last]
      have hpt := hwn (enum.symm j)
      simp only [addMulti_apply, smulMulti_apply, ofUnit_apply] at hpt
      have hq : ((k : ℚ) * (u (enum.symm j) : ℚ)) +
            ((genWeightedSum G.gens wn Prod.snd (enum.symm j) : Nat) : ℚ) ≤
          ((k : ℚ) * (v (enum.symm j) : ℚ)) + ((if enum.symm j = G.unit then m else 0 : Nat) : ℚ) +
            ((genWeightedSum G.gens wn Prod.fst (enum.symm j) : Nat) : ℚ) := by
        exact_mod_cast hpt
      have hs1 : (∑ i : Fin G.gens.length,
            ((G.gens[i.1]'i.isLt).1 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          ((genWeightedSum G.gens wn Prod.fst (enum.symm j) : Nat) : ℚ) / (k : ℚ) := by
        rw [genWeightedSum, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [y, i.isLt, ↓reduceDIte, Nat.cast_mul]; ring
      have hs2 : (∑ i : Fin G.gens.length,
            ((G.gens[i.1]'i.isLt).2 (enum.symm j) : ℚ) * y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          ((genWeightedSum G.gens wn Prod.snd (enum.symm j) : Nat) : ℚ) / (k : ℚ) := by
        rw [genWeightedSum, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [y, i.isLt, ↓reduceDIte, Nat.cast_mul]; ring
      rw [hs1, hs2]
      have hdiv := div_le_div_of_nonneg_right hq hk_pos.le
      dsimp [sysLPC]
      have hk_ne : (k : ℚ) ≠ 0 := hk_pos.ne'
      by_cases hunit : enum.symm j = G.unit
      · simp only [hunit, ↓reduceIte] at hdiv ⊢
        field_simp [hk_ne] at hdiv ⊢
        linarith
      · simp only [hunit, ↓reduceIte, Nat.cast_zero, add_zero] at hdiv ⊢
        field_simp [hk_ne] at hdiv ⊢
        linarith
    · rw [sysLP_dual_dot_b]; simp [y, hmr]

/-- **Lemma 4.8 (Integral Dual LP ↔ Catalytic Derivations):**
An integral dual feasible `y : Fin (G.gens.length + 1) → Nat` with `y last = m` exists if and
only if there exists a catalyst `t : Multi F` with `u + t ≤_P v + m • unit + t`. -/
theorem dual_integral_iff_catalytic {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F))
    (u v : Multi F) (m : Nat) :
    (∃ y : Fin (G.gens.length + 1) → Nat,
      IsDualFeasible (sysLPMatrix G enum) (sysLPC enum u v) (fun i => (y i : ℚ)) ∧
      y ⟨G.gens.length, Nat.lt_succ_self _⟩ = m) ↔
    (∃ t : Multi F, GenPreorder G.gens (addMulti u t) (addMulti (addMulti v (ofUnit G.unit m)) t)) := by
  constructor
  · rintro ⟨y, hy, hym⟩
    let wn : Fin G.gens.length → Nat := fun i => y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    have hpt : ptLe (addMulti u (genWeightedSum G.gens wn Prod.snd))
        (addMulti (addMulti v (ofUnit G.unit m)) (genWeightedSum G.gens wn Prod.fst)) := by
      intro f
      let j := enum f
      have hfj : enum.symm j = f := enum.symm_apply_apply f
      have hcol := hy.2 j
      rw [sysLP_dual_col_eq, hfj, hym] at hcol
      have hs1 : (∑ i : Fin G.gens.length,
            ((G.gens[i.1]'i.isLt).1 f : ℚ) * (y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : ℚ)) =
          ((genWeightedSum G.gens wn Prod.fst f : Nat) : ℚ) := by
        rw [genWeightedSum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [wn, Nat.cast_mul]; ring
      have hs2 : (∑ i : Fin G.gens.length,
            ((G.gens[i.1]'i.isLt).2 f : ℚ) * (y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : ℚ)) =
          ((genWeightedSum G.gens wn Prod.snd f : Nat) : ℚ) := by
        rw [genWeightedSum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [wn, Nat.cast_mul]; ring
      rw [hs1, hs2] at hcol
      have hnat_q : ((u f + genWeightedSum G.gens wn Prod.snd f : Nat) : ℚ) ≤
          ((v f + (if f = G.unit then m else 0) + genWeightedSum G.gens wn Prod.fst f : Nat) :
            ℚ) := by
        dsimp [sysLPC] at hcol; rw [hfj] at hcol
        split_ifs at hcol ⊢ <;> push_cast at hcol ⊢ <;> linarith
      have hnat : u f + genWeightedSum G.gens wn Prod.snd f ≤
          v f + (if f = G.unit then m else 0) + genWeightedSum G.gens wn Prod.fst f := by
        exact_mod_cast hnat_q
      simpa [addMulti_apply, ofUnit_apply] using hnat
    exact (catalytic_iff_pointwise_cone G.gens (addMulti v (ofUnit G.unit m)) u).mpr ⟨wn, hpt⟩
  · rintro ⟨t, ht⟩
    obtain ⟨wn, hwn⟩ :=
      (catalytic_iff_pointwise_cone G.gens (addMulti v (ofUnit G.unit m)) u).mp ⟨t, ht⟩
    let y : Fin (G.gens.length + 1) → Nat := fun i =>
      if h : i.1 < G.gens.length then wn ⟨i.1, h⟩ else m
    refine ⟨y, ⟨fun _ => Nat.cast_nonneg _, fun j => ?_⟩, by simp [y]⟩
    rw [sysLP_dual_col_eq]
    have hpt := hwn (enum.symm j)
    simp only [addMulti_apply, ofUnit_apply] at hpt
    have hq : (u (enum.symm j) : ℚ) +
          ((genWeightedSum G.gens wn Prod.snd (enum.symm j) : Nat) : ℚ) ≤
        (v (enum.symm j) : ℚ) + ((if enum.symm j = G.unit then m else 0 : Nat) : ℚ) +
          ((genWeightedSum G.gens wn Prod.fst (enum.symm j) : Nat) : ℚ) := by
      exact_mod_cast hpt
    have hy_last : (y ⟨G.gens.length, Nat.lt_succ_self _⟩ : ℚ) = (m : ℚ) := by simp [y]
    have hs1 : (∑ i : Fin G.gens.length,
          ((G.gens[i.1]'i.isLt).1 (enum.symm j) : ℚ) *
            (y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : ℚ)) =
        ((genWeightedSum G.gens wn Prod.fst (enum.symm j) : Nat) : ℚ) := by
      rw [genWeightedSum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, i.isLt, ↓reduceDIte, Nat.cast_mul]; ring
    have hs2 : (∑ i : Fin G.gens.length,
          ((G.gens[i.1]'i.isLt).2 (enum.symm j) : ℚ) *
            (y ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : ℚ)) =
        ((genWeightedSum G.gens wn Prod.snd (enum.symm j) : Nat) : ℚ) := by
      rw [genWeightedSum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, i.isLt, ↓reduceDIte, Nat.cast_mul]; ring
    rw [hy_last, hs1, hs2]
    dsimp [sysLPC]
    push_cast at hq
    split_ifs at hq ⊢ <;> linarith

/-- **Theorem 4.2 (Integral LP Characterization of Catalytic Rank):**
For every `u : Multi F`, `catRank G u` equals the minimum integer dual objective over
`y : Fin (G.gens.length + 1) → Nat` satisfying `IsDualFeasible`. -/
theorem catRank_eq_integral_dual_lp {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (enum : F ≃ Fin (Fintype.card F)) (u : Multi F) :
    catRank G u =
      sInf { m : Nat | ∃ y : Fin (G.gens.length + 1) → Nat,
        IsDualFeasible (sysLPMatrix G enum) (sysLPC enum u zeroMulti) (fun i => (y i : ℚ)) ∧
        y ⟨G.gens.length, Nat.lt_succ_self _⟩ = m } := by
  refine congrArg sInf (Set.ext fun m => ?_)
  change (∃ t : Multi F,
      GenPreorder G.gens (addMulti u t) (addMulti (ofUnit G.unit m) t)) ↔ _
  rw [← zero_addMulti (ofUnit G.unit m)]
  exact (dual_integral_iff_catalytic G enum u zeroMulti m).symm

/-- **Theorem 4.5 (Rational & Real Duality Theorem for `μ(u) - μ(v)`):**
For any `u, v : Multi F`, there exist rational additive monotone `μ* : QAdditiveMonotone G`,
integers `1 ≤ k*` and `m* : Nat`, and a catalyst `t* : Multi F` such that
1. `evalQ μ*.val u - evalQ μ*.val v = (m* : ℚ) / k*`,
2. `k* • u + t* ≤_P k* • v + m* • unit + t*`,
3. for every real monotone `μ : RAdditiveMonotone G`, `evalR μ.val u - evalR μ.val v ≤ (m* : ℝ) / k*`,
4. and every catalytic triple `(k ≥ 1, m, t)` achieving `k • u + t ≤_P k • v + m • unit + t`
   satisfies `(m* : ℚ) / k* ≤ (m : ℚ) / k`. -/
theorem duality_diff_witness {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (u v : Multi F) :
    ∃ (μstar : QAdditiveMonotone G) (k m : Nat) (t : Multi F),
      1 ≤ k ∧
      (evalQ μstar.val u - evalQ μstar.val v = (m : ℚ) / (k : ℚ)) ∧
      GenPreorder G.gens (addMulti (smulMulti k u) t)
        (addMulti (addMulti (smulMulti k v) (ofUnit G.unit m)) t) ∧
      (∀ μ : RAdditiveMonotone G,
        evalR μ.val u - evalR μ.val v ≤ (m : ℝ) / (k : ℝ)) ∧
      (∀ (k' m' : Nat) (t' : Multi F), 1 ≤ k' →
        GenPreorder G.gens (addMulti (smulMulti k' u) t')
          (addMulti (addMulti (smulMulti k' v) (ofUnit G.unit m')) t') →
        (m : ℚ) / (k : ℚ) ≤ (m' : ℚ) / (k' : ℚ)) := by
  let enum := Fintype.equivFin F
  have hp : ∃ x₀, IsPrimalFeasible (sysLPMatrix G enum) (sysLPB G) x₀ :=
    ⟨fun _ => 0, (primal_feasible_iff_qAdditiveMonotone G enum (fun _ => 0)).mpr
      ⟨QAdditiveMonotone.zero G, fun _ => rfl⟩⟩
  have hd : ∃ y₀, IsDualFeasible (sysLPMatrix G enum) (sysLPC enum u v) y₀ :=
    sysLP_dual_nonempty G enum u v
  obtain ⟨x, y, hxf, hyf, heq⟩ :=
    strong_lp_duality_rat (sysLPMatrix G enum) (sysLPB G) (sysLPC enum u v) hp hd
  obtain ⟨μstar, hμstar⟩ := (primal_feasible_iff_qAdditiveMonotone G enum x).mp hxf
  have hobj : evalQ μstar.val u - evalQ μstar.val v = lpDot (sysLPB G) y := by
    rw [← sysLP_primal_dot_eq enum u v μstar.val x hμstar, heq]
  obtain ⟨k, m, t, hk, hmk, ht⟩ :=
    (dual_feasible_iff_catalytic_rat G enum u v (lpDot (sysLPB G) y)).mp ⟨y, hyf, rfl⟩
  refine ⟨μstar, k, m, t, hk, hobj.trans hmk.symm, ht, fun μ => ?_, fun k' m' t' hk' ht' => ?_⟩
  · have hgen := μ.eval_le_of_gen ht
    rw [evalR_add, evalR_add, evalR_add, evalR_smul, evalR_smul, evalR_ofUnit] at hgen
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hm_bound : (m : ℝ) * μ.val G.unit ≤ (m : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) μ.norm_unit
    rw [le_div_iff₀ hk_pos]
    linarith
  · have hgen := μstar.eval_le_of_gen ht'
    rw [evalQ_add, evalQ_add, evalQ_add, evalQ_smul, evalQ_smul, evalQ_ofUnit] at hgen
    have hm_bound : (m' : ℚ) * μstar.val G.unit ≤ (m' : ℚ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg m') μstar.norm_unit
    have hk'_pos : (0 : ℚ) < (k' : ℚ) := Nat.cast_pos.mpr hk'
    have hdiff : evalQ μstar.val u - evalQ μstar.val v ≤ (m' : ℚ) / (k' : ℚ) := by
      rw [le_div_iff₀ hk'_pos]
      linarith
    linarith [hobj.trans hmk.symm]

/-! ## Section 3: Corollary 4.9, Theorem 4.3, & Theorem 4.1 (Amortized Duality) -/

/-- **Corollary 4.9 (Amortized Inequality Duality, Rational & Real Equivalence):**
For any `u, v : Multi F` and rational threshold `r ≥ 0` (`r = p / q` with `q = r.den`,
`p = r.num.toNat`), the following are equivalent:
1. `evalR μ.val u ≤ evalR μ.val v + (r : ℝ)` for every `RAdditiveMonotone G`;
2. `evalQ μ.val u ≤ evalQ μ.val v + r` for every `QAdditiveMonotone G`;
3. `∃ (k : Nat) (t : Multi F), 1 ≤ k ∧`
   `addMulti (smulMulti (k * r.den) u) t ≤_P`
   `addMulti (addMulti (smulMulti (k * r.den) v) (ofUnit G.unit (k * r.num.toNat))) t`;
4. `∃ (c k : Nat), 1 ≤ k ∧ ∀ n : Nat,`
   `smulMulti (n * k * r.den) u ≤_P`
   `addMulti (smulMulti (n * k * r.den) v) (ofUnit G.unit (n * k * r.num.toNat + c))`. -/
theorem duality_ineq_iff {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (u v : Multi F) (r : ℚ) (hr : 0 ≤ r) :
    ((∀ μ : RAdditiveMonotone G, evalR μ.val u ≤ evalR μ.val v + (r : ℝ)) ↔
      (∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v + r)) ∧
    ((∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v + r) ↔
      (∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
        GenPreorder G.gens (addMulti (smulMulti (k * r.den) u) t)
          (addMulti (addMulti (smulMulti (k * r.den) v) (ofUnit G.unit (k * r.num.toNat))) t))) ∧
    ((∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
        GenPreorder G.gens (addMulti (smulMulti (k * r.den) u) t)
          (addMulti (addMulti (smulMulti (k * r.den) v) (ofUnit G.unit (k * r.num.toNat))) t)) ↔
      (∃ (c k : Nat), 1 ≤ k ∧ ∀ n : Nat,
        GenPreorder G.gens (smulMulti (n * k * r.den) u)
          (addMulti (smulMulti (n * k * r.den) v) (ofUnit G.unit (n * k * r.num.toNat + c))))) := by
  have hr_eq : ((r.num.toNat : ℚ) / (r.den : ℚ)) = r := by
    have hnn : (r.num.toNat : ℚ) = (r.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
    rw [hnn, Rat.num_div_den]
  have h12 : (∀ μ : RAdditiveMonotone G, evalR μ.val u ≤ evalR μ.val v + (r : ℝ)) ↔
      (∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v + r) := by
    constructor
    · intro hR μ
      have h := hR μ.toR
      rw [QAdditiveMonotone.toR, evalR_cast_evalQ, evalR_cast_evalQ] at h
      exact_mod_cast h
    · intro hQ μ
      obtain ⟨μstar, k, m, t, hk, hmk, _, hRle, _⟩ := duality_diff_witness G u v
      have hq : (m : ℚ) / (k : ℚ) ≤ r := by linarith [hQ μstar]
      have hqr : ((m : ℝ) / (k : ℝ)) ≤ (r : ℝ) := by
        simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hq
      linarith [hRle μ]
  have h23 : (∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v + r) ↔
      (∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
        GenPreorder G.gens (addMulti (smulMulti (k * r.den) u) t)
          (addMulti (addMulti (smulMulti (k * r.den) v) (ofUnit G.unit (k * r.num.toNat))) t)) := by
    constructor
    · intro hQ
      obtain ⟨μstar, k, m, t, hk, hmk, ht, _, _⟩ := duality_diff_witness G u v
      have hqr : (m : ℚ) / (k : ℚ) ≤ r := by linarith [hQ μstar]
      have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      have hq_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr (Rat.den_pos r)
      have hmq_le : m * r.den ≤ k * r.num.toNat := by
        have h1 : (m : ℚ) / (k : ℚ) ≤ (r.num.toNat : ℚ) / (r.den : ℚ) := hqr.trans_eq hr_eq.symm
        rw [div_le_div_iff₀ hk_pos hq_pos, mul_comm (r.num.toNat : ℚ) (k : ℚ)] at h1
        exact_mod_cast h1
      have hboost := catalytic_boosting G.gens ht r.den
      rw [smulMulti_assoc, smulMulti_add, smulMulti_assoc, smulMulti_ofUnit,
        Nat.mul_comm r.den k] at hboost
      have hpad : ptLe (addMulti (addMulti (smulMulti (k * r.den) v)
            (ofUnit G.unit (r.den * m))) t)
          (addMulti (addMulti (smulMulti (k * r.den) v) (ofUnit G.unit (k * r.num.toNat))) t) :=
        ptLe_add (ptLe_add (ptLe_refl _) fun f => by
          simp only [ofUnit_apply]; split_ifs <;> [nlinarith; exact le_rfl]) (ptLe_refl _)
      exact ⟨k, t, hk, GenPreorder.trans hboost (GenPreorder.of_ptLe hpad)⟩
    · rintro ⟨k, t, hk, hgen⟩ μ
      have hev := μ.eval_le_of_gen hgen
      rw [evalQ_add, evalQ_add, evalQ_add, evalQ_smul, evalQ_smul, evalQ_ofUnit] at hev
      have hbd : ((k * r.num.toNat : Nat) : ℚ) * μ.val G.unit ≤ ((k * r.num.toNat : Nat) : ℚ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) μ.norm_unit
      have h1 : (k : ℚ) * (r.den : ℚ) * evalQ μ.val u ≤
          (k : ℚ) * (r.den : ℚ) * evalQ μ.val v + (k : ℚ) * (r.num.toNat : ℚ) := by
        push_cast at hev hbd; linarith
      have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      have hq_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr (Rat.den_pos r)
      have hkq_pos : (0 : ℚ) < (k : ℚ) * (r.den : ℚ) := mul_pos hk_pos hq_pos
      have h2 := div_le_div_of_nonneg_right h1 hkq_pos.le
      have hk_ne : (k : ℚ) ≠ 0 := hk_pos.ne'
      have hq_ne : (r.den : ℚ) ≠ 0 := hq_pos.ne'
      have hsimp : ((k : ℚ) * (r.den : ℚ) * evalQ μ.val v + (k : ℚ) * (r.num.toNat : ℚ)) /
          ((k : ℚ) * (r.den : ℚ)) = evalQ μ.val v + r := by
        conv_rhs => rw [← hr_eq]
        field_simp [hk_ne, hq_ne]
      have hsimpL : ((k : ℚ) * (r.den : ℚ) * evalQ μ.val u) / ((k : ℚ) * (r.den : ℚ)) =
          evalQ μ.val u := by field_simp [hk_ne, hq_ne]
      linarith
  have h34 : (∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
        GenPreorder G.gens (addMulti (smulMulti (k * r.den) u) t)
          (addMulti (addMulti (smulMulti (k * r.den) v) (ofUnit G.unit (k * r.num.toNat))) t)) ↔
      (∃ (c k : Nat), 1 ≤ k ∧ ∀ n : Nat,
        GenPreorder G.gens (smulMulti (n * k * r.den) u)
          (addMulti (smulMulti (n * k * r.den) v) (ofUnit G.unit (n * k * r.num.toNat + c)))) := by
    constructor
    · rintro ⟨k, t, hk, hgen⟩
      obtain ⟨c, hc⟩ := G.bounded_all t
      refine ⟨c, k, hk, fun n => ?_⟩
      have hboost := catalytic_boosting G.gens hgen n
      rw [smulMulti_assoc, smulMulti_add, smulMulti_assoc, smulMulti_ofUnit] at hboost
      have hdrop := GenPreorder.nonneg G.gens (smulMulti (n * (k * r.den)) u) t
      have hrhs : GenPreorder G.gens
          (addMulti (addMulti (smulMulti (n * (k * r.den)) v)
            (ofUnit G.unit (n * (k * r.num.toNat)))) t)
          (addMulti (smulMulti (n * (k * r.den)) v)
            (ofUnit G.unit (n * (k * r.num.toNat) + c))) := by
        rw [ofUnit_add, addMulti_assoc]
        exact GenPreorder.add (GenPreorder.refl _ _)
          (GenPreorder.add (GenPreorder.refl _ _) hc)
      have hfin := GenPreorder.trans hdrop (GenPreorder.trans hboost hrhs)
      rwa [← Nat.mul_assoc n k r.den, ← Nat.mul_assoc n k r.num.toNat] at hfin
    · rintro ⟨c, k, hk, hn⟩
      refine h23.mp fun μ => ?_
      have hbound : ∀ n : Nat, 1 ≤ n →
          (evalQ μ.val u : ℝ) ≤ (evalQ μ.val v : ℝ) + (r : ℝ) +
            ((c : ℝ) / ((n * k * r.den : Nat) : ℝ)) := by
        intro n hn1
        have hgen := (μ.toR).eval_le_of_gen (hn n)
        rw [evalR_add, evalR_smul, evalR_smul, evalR_ofUnit] at hgen
        have hu1 : (μ.toR).val G.unit ≤ 1 := μ.toR.norm_unit
        have hn_pos : (0 : ℝ) < ((n * k * r.den : Nat) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos hn1 hk) (Rat.den_pos r)
        have hm_bd : ((n * k * r.num.toNat + c : Nat) : ℝ) * (μ.toR).val G.unit ≤
            ((n * k * r.num.toNat + c : Nat) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) hu1
        have heq1 : evalR μ.toR.val u = (evalQ μ.val u : ℝ) := by
          simp [QAdditiveMonotone.toR, evalR_cast_evalQ]
        have heq2 : evalR μ.toR.val v = (evalQ μ.val v : ℝ) := by
          simp [QAdditiveMonotone.toR, evalR_cast_evalQ]
        rw [heq1, heq2] at hgen
        have hr_real : ((r.num.toNat : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
          simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (Rat.cast (K := ℝ)) hr_eq
        have hle' : ((n * k * r.den : Nat) : ℝ) * (evalQ μ.val u : ℝ) ≤
            ((n * k * r.den : Nat) : ℝ) * (evalQ μ.val v : ℝ) +
            ((n * k * r.num.toNat : Nat) : ℝ) + (c : ℝ) := by
          push_cast at hgen hm_bd ⊢; linarith
        have hdiv := div_le_div_of_nonneg_right hle' hn_pos.le
        have hnk_ne : ((n * k : Nat) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos hn1 hk).ne'
        have hq_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast (Rat.den_ne_zero r)
        have hL : ((n * k * r.den : Nat) : ℝ) * (evalQ μ.val u : ℝ) /
            ((n * k * r.den : Nat) : ℝ) = (evalQ μ.val u : ℝ) := by
          field_simp [hn_pos.ne']
        have hR : (((n * k * r.den : Nat) : ℝ) * (evalQ μ.val v : ℝ) +
            ((n * k * r.num.toNat : Nat) : ℝ) + (c : ℝ)) /
            ((n * k * r.den : Nat) : ℝ) =
            (evalQ μ.val v : ℝ) + (r : ℝ) + (c : ℝ) / ((n * k * r.den : Nat) : ℝ) := by
          conv_rhs => rw [← hr_real]
          push_cast
          field_simp [hnk_ne, hq_ne]
        linarith
      have hdiv_tend : Tendsto (fun n : Nat => (evalQ μ.val v : ℝ) + (r : ℝ) +
            (c : ℝ) / ((n * k * r.den : Nat) : ℝ))
          atTop (𝓝 ((evalQ μ.val v : ℝ) + (r : ℝ) + 0)) := by
        refine tendsto_const_nhds.add ?_
        refine tendsto_const_nhds.div_atTop ?_
        have hmul : Tendsto (fun n : Nat => n * (k * r.den)) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by
            have hkden : 1 ≤ k * r.den := Nat.mul_pos hk (Rat.den_pos r)
            nlinarith⟩
        have hmul' : (fun n : Nat => ((n * k * r.den : Nat) : ℝ)) =
            (fun n : Nat => ((n * (k * r.den) : Nat) : ℝ)) := by
          funext n; rw [Nat.mul_assoc]
        rw [hmul']
        exact tendsto_natCast_atTop_atTop.comp hmul
      have hreal : (evalQ μ.val u : ℝ) ≤ (evalQ μ.val v : ℝ) + (r : ℝ) := by
        have h := ge_of_tendsto hdiv_tend (eventually_atTop.mpr ⟨1, fun n hn => hbound n hn⟩)
        simpa using h
      exact_mod_cast hreal
  exact ⟨h12, h23, h34⟩

/-- **Theorem 4.3 (Zero-Offset Amortized Inequality Duality):**
Setting `r = 0` in `duality_ineq_iff` yields exact equivalences for `∀ μ, μ(v) ≥ μ(u)`
(i.e. `μ(u) ≤ μ(v)`). -/
theorem duality_zero_ineq_iff {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (u v : Multi F) :
    ((∀ μ : RAdditiveMonotone G, evalR μ.val u ≤ evalR μ.val v) ↔
      (∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v)) ∧
    ((∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v) ↔
      (∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
        GenPreorder G.gens (addMulti (smulMulti k u) t) (addMulti (smulMulti k v) t))) ∧
    ((∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
        GenPreorder G.gens (addMulti (smulMulti k u) t) (addMulti (smulMulti k v) t)) ↔
      (∃ (c k : Nat), 1 ≤ k ∧ ∀ n : Nat,
        GenPreorder G.gens (smulMulti (n * k) u)
          (addMulti (smulMulti (n * k) v) (ofUnit G.unit c)))) := by
  have h := duality_ineq_iff G u v 0 le_rfl
  simpa using h

private theorem smulMulti_zero {F : Type} (k : Nat) :
    smulMulti k (zeroMulti : Multi F) = zeroMulti := by
  funext f; simp

/-- **Theorem 4.1 (Main Amortized Duality Theorem):**
For any good preorder system `G` and multiset `s : Multi F`, there exists a rational additive
monotone `μ* : QAdditiveMonotone G` attaining `amortRank G s` exactly:
`(evalQ μ*.val s : ℝ) = amortRank G s`, and every real additive monotone `μ` satisfies
`evalR μ.val s ≤ (evalQ μ*.val s : ℝ)`. -/
theorem amortRank_eq_max_qAdditiveMonotone {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    ∃ μstar : QAdditiveMonotone G,
      (evalQ μstar.val s : ℝ) = amortRank G s ∧
      ∀ μ : RAdditiveMonotone G, evalR μ.val s ≤ (evalQ μstar.val s : ℝ) := by
  obtain ⟨μstar, k, m, t, hk, hmk, ht, hRle, _⟩ := duality_diff_witness G s zeroMulti
  have hevq : evalQ μstar.val s = (m : ℚ) / (k : ℚ) := by
    simpa [evalQ_zero, sub_zero] using hmk
  have hevr : (evalQ μstar.val s : ℝ) = (m : ℝ) / (k : ℝ) := by
    rw [hevq]; push_cast; rfl
  obtain ⟨c, hc⟩ := G.bounded_all t
  have hrank_le : ∀ n : Nat, 1 ≤ n →
      (rank G (smulMulti (n * k) s) : ℝ) / ((n * k : Nat) : ℝ) ≤
        (m : ℝ) / (k : ℝ) + (c : ℝ) / ((n * k : Nat) : ℝ) := by
    intro n hn1
    have hboost := catalytic_boosting G.gens ht n
    rw [smulMulti_assoc, smulMulti_add, smulMulti_assoc, smulMulti_zero, smulMulti_ofUnit,
      zero_addMulti] at hboost
    have hdrop := GenPreorder.nonneg G.gens (smulMulti (n * k) s) t
    have hrhs : GenPreorder G.gens (addMulti (ofUnit G.unit (n * m)) t) (ofUnit G.unit (n * m + c)) := by
      rw [ofUnit_add]
      exact GenPreorder.add (GenPreorder.refl _ _) hc
    have hr : rank G (smulMulti (n * k) s) ≤ n * m + c :=
      (rank_le_iff G _ _).mpr (GenPreorder.trans hdrop (GenPreorder.trans hboost hrhs))
    have hn_pos : (0 : ℝ) < ((n * k : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hn1 hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrr : (rank G (smulMulti (n * k) s) : ℝ) ≤ (n : ℝ) * (m : ℝ) + (c : ℝ) := by
      exact_mod_cast hr
    have hdiv := div_le_div_of_nonneg_right hrr hn_pos.le
    calc (rank G (smulMulti (n * k) s) : ℝ) / ((n * k : Nat) : ℝ)
        ≤ ((n : ℝ) * (m : ℝ) + (c : ℝ)) / ((n * k : Nat) : ℝ) := hdiv
      _ = (m : ℝ) / (k : ℝ) + (c : ℝ) / ((n * k : Nat) : ℝ) := by
          rw [Nat.cast_mul]; field_simp [hn_ne, hk_ne]
  have hsub := tendsto_amortRank G s
  have hnk_tend : Tendsto (fun n : Nat => n * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by nlinarith⟩
  have hcomp := hsub.comp hnk_tend
  have htend_rhs : Tendsto (fun n : Nat => (m : ℝ) / (k : ℝ) + (c : ℝ) / ((n * k : Nat) : ℝ))
      atTop (𝓝 ((m : ℝ) / (k : ℝ) + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_natCast_atTop_atTop.comp hnk_tend
  have hub : amortRank G s ≤ (m : ℝ) / (k : ℝ) := by
    have h := le_of_tendsto_of_tendsto hcomp htend_rhs
      (eventually_atTop.mpr ⟨1, fun n hn => hrank_le n hn⟩)
    simpa using h
  have hlb : (evalQ μstar.val s : ℝ) ≤ amortRank G s := qAdditiveMonotone_le_amortRank G μstar s
  refine ⟨μstar, le_antisymm hlb (hub.trans_eq hevr.symm), fun μ => ?_⟩
  have h := hRle μ
  rw [evalR_zero, sub_zero] at h
  exact h.trans_eq hevr.symm

/-! ## Section 4: Concrete Model Duality (`Theorem 4.1`) & Corollary 1.2 (`CC̃(f) ≤ 4n - 2`) -/

/-- Comparator-circuit submodular complexity measure (`Definition 2.6` of `TR21-035`, `M_{CC}`):
non-negative, `μ(ℓ) ≤ 1`, and submodular `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g)`, without forcing
`μ(0) = 0` or `μ(1) = 0` (which only holds in `0`-variable inputs or constant-free settings). -/
structure CCMeasure (n : Nat) where
  -- Real value assigned to each `n`-variable Boolean function.
  val : BoolFn n → ℝ
  -- Non-negativity `0 ≤ val f`.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Unit upper bound `val (fnLit i pos) ≤ 1` on literals.
  lit_le : ∀ (i : Fin n) (pos : Bool), val (fnLit i pos) ≤ 1
  -- Lattice submodularity `val (f ∨ g) + val (f ∧ g) ≤ val f + val g`.
  submod : ∀ f g : BoolFn n, val (fnOr f g) + val (fnAnd f g) ≤ val f + val g

/-- Embed any `Raz92SubmodularMeasureCore.SubmodularMeasure n` into `CCMeasure n`. -/
def submodularToCCMeasure {n : Nat} (μ : SubmodularMeasure n) : CCMeasure n where
  val := μ.val
  nonneg := μ.nonneg
  lit_le := μ.lit_le
  submod := μ.submod

/-- Every `CCMeasure n` embeds into `BPMeasure n` (`§2.3`) via the two-step comparator simulation,
requiring only `0 ≤ μ(1)` (not `μ(1) = 0`). -/
def CCMeasure.toBPMeasure {n : Nat} (μ : CCMeasure n) : BPMeasure n where
  val := μ.val
  nonneg := μ.nonneg
  or_le f g := by linarith [μ.submod f g, μ.nonneg (fnAnd f g)]
  branch_le f i := by
    have h1 := μ.submod f (fnLit i true)
    have h2 := μ.submod (fnOr f (fnLit i true)) (fnLit i false)
    have hor : fnOr (fnOr f (fnLit i true)) (fnLit i false) = fnOne n := by
      funext x; simp only [fnOr, fnLit, fnOne]; cases x i <;> simp
    have hand : fnAnd (fnOr f (fnLit i true)) (fnLit i false) = fnAnd f (fnLit i false) := by
      funext x; simp only [fnAnd, fnOr, fnLit]; cases x i <;> simp
    rw [hor, hand] at h2
    linarith [μ.nonneg (fnOne n), μ.lit_le i true, μ.lit_le i false]
  var_pair_le i := by linarith [μ.lit_le i true, μ.lit_le i false]

/-- Extract a `CCMeasure n` from any `RAdditiveMonotone (ccPreorder n)` (`n ≥ 1`). -/
def rAdditiveMonotoneToCCMeasure {n : Nat} (μ : RAdditiveMonotone (ccPreorder n)) :
    CCMeasure n where
  val f := μ.val (some f)
  nonneg f := μ.nonneg (some f)
  lit_le i pos := by
    have h := μ.mono_gens _ (ccGens_mem_lit i pos)
    rw [evalR_single, evalR_single] at h
    exact le_trans h μ.norm_unit
  submod f g := by
    have h := μ.mono_gens _ (ccGens_mem_comp f g)
    rw [evalR_add, evalR_add, evalR_single, evalR_single, evalR_single, evalR_single] at h
    exact h

/-- Embed any `CCMeasure n` (`n ≥ 1`) into `RAdditiveMonotone (ccPreorder n)`. -/
def CCMeasure.toRAdditiveMonotone {n : Nat} (hn : 1 ≤ n) (μ : CCMeasure n) :
    RAdditiveMonotone (ccPreorder n) where
  val
    | none => 1
    | some f => μ.val f
  nonneg
    | none => zero_le_one
    | some f => μ.nonneg f
  mono_gens := by
    rintro ⟨v, w⟩ hp
    have hne : n ≠ 0 := by omega
    simp only [ccPreorder, ccGens, hne, ↓reduceIte, List.nil_append, List.mem_append,
      List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, hlit⟩ | ⟨f, g, hcomp⟩
    · rcases List.mem_cons.mp hlit with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [evalR_single, evalR_single]
        exact μ.lit_le i true
      · have h' := List.mem_singleton.mp h
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        rw [evalR_single, evalR_single]
        exact μ.lit_le i false
    · rcases Prod.mk.inj hcomp with ⟨rfl, rfl⟩
      rw [evalR_add, evalR_add, evalR_single, evalR_single, evalR_single, evalR_single]
      exact μ.submod f g
  norm_unit := le_rfl

/-- Embed any `CCMeasure n` into `RelaxedSubmodularMeasure n 0` (to apply Razborov's linear ceiling). -/
def CCMeasure.toRelaxed {n : Nat} (μ : CCMeasure n) : RelaxedSubmodularMeasure n 0 where
  val := μ.val
  nonneg := μ.nonneg
  eps_nonneg := le_rfl
  submod_slack f g := by simpa using μ.submod f g

/-- **Razborov Linear Ceiling for Arbitrary `CCMeasure n` (`n ≥ 1`, without `μ(0) = μ(1) = 0`):**
`μ(f) + μ(¬f) ≤ 4n - 2` and `μ(f) ≤ 4n - 2`. -/
theorem ccMeasure_linear_ceiling {n : Nat} (hn : 1 ≤ n) (μ : CCMeasure n) (f : BoolFn n) :
    μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2 ∧ μ.val f ≤ 4 * (n : ℝ) - 2 := by
  have hmain := raz92_submodular_sum_ceiling μ.toRelaxed hn f
  simp only [CCMeasure.toRelaxed, mul_zero, add_zero] at hmain
  have h01 : 0 ≤ 2 * ((n - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg (μ.nonneg _) (μ.nonneg _))
  have hl0 : μ.val (fnLit ⟨0, hn⟩ true) + μ.val (fnLit ⟨0, hn⟩ false) ≤ 2 := by
    linarith [μ.lit_le ⟨0, hn⟩ true, μ.lit_le ⟨0, hn⟩ false]
  have hltail : (∑ j : Fin (n - 1),
      (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
        μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) ≤ ((n - 1 : Nat) : ℝ) * 2 := by
    calc ∑ j : Fin (n - 1), _
        ≤ ∑ _j : Fin (n - 1), (2 : ℝ) := Finset.sum_le_sum fun j _ => by
          linarith [μ.lit_le ⟨j.val + 1, by omega⟩ true, μ.lit_le ⟨j.val + 1, by omega⟩ false]
      _ = ((n - 1 : Nat) : ℝ) * 2 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hsum : μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2 := by
    rw [hcast] at hltail; linarith
  exact ⟨hsum, by linarith [μ.nonneg (fnNot f)]⟩

/-- Extract a `FormalComplexityMeasure n` from any `RAdditiveMonotone (formulaPreorder n)`. -/
def rAdditiveMonotoneToFormalMeasure {n : Nat} (μ : RAdditiveMonotone (formulaPreorder n)) :
    FormalComplexityMeasure n where
  val f := μ.val (some f)
  nonneg f := μ.nonneg (some f)
  zero_eq := by
    have h := μ.mono_gens _ (formulaGens_mem_zero n)
    rw [evalR_zero, evalR_single] at h
    exact le_antisymm h (μ.nonneg _)
  one_eq := by
    have h := μ.mono_gens _ (formulaGens_mem_one n)
    rw [evalR_zero, evalR_single] at h
    exact le_antisymm h (μ.nonneg _)
  lit_le_one i pos := by
    have h := μ.mono_gens _ (formulaGens_mem_lit i pos)
    rw [evalR_single, evalR_single] at h
    exact le_trans h μ.norm_unit
  or_le f g := by
    have h := μ.mono_gens _ (formulaGens_mem_or f g)
    rw [evalR_add, evalR_single, evalR_single, evalR_single] at h
    exact h
  and_le f g := by
    have h := μ.mono_gens _ (formulaGens_mem_and f g)
    rw [evalR_add, evalR_single, evalR_single, evalR_single] at h
    exact h

/-- Extract a `MonSubmodularMeasure n` from any `RAdditiveMonotone (monCCPreorder n)`. -/
def rAdditiveMonotoneToMonSubmodular {n : Nat} (μ : RAdditiveMonotone (monCCPreorder n)) :
    MonSubmodularMeasure n where
  val f := μ.val (some f)
  nonneg f := μ.nonneg (some f)
  zero_eq := by
    have h := μ.mono_gens _ (monCCGens_mem_zero n)
    rw [evalR_zero, evalR_single] at h
    exact le_antisymm h (μ.nonneg _)
  one_eq := by
    have h := μ.mono_gens _ (monCCGens_mem_one n)
    rw [evalR_zero, evalR_single] at h
    exact le_antisymm h (μ.nonneg _)
  var_le_one i := by
    have h := μ.mono_gens _ (monCCGens_mem_var i)
    rw [evalR_single, evalR_single] at h
    exact le_trans h μ.norm_unit
  submod f g := by
    have h := μ.mono_gens _ (monCCGens_mem_comp f g)
    rw [evalR_add, evalR_add, evalR_single, evalR_single, evalR_single, evalR_single] at h
    exact h

/-- **Concrete Theorem 4.1 (Formulas):** `F̃(f) = minDeMorganLeafSize f = max_{μ ∈ M_F} μ(f)`. -/
theorem formula_amort_duality {n : Nat} (f : BoolFn n) :
    ∃ μstar : FormalComplexityMeasure n,
      μstar.val f = amortRank (formulaPreorder n) (single (some f)) ∧
      amortRank (formulaPreorder n) (single (some f)) = (minDeMorganLeafSize f : ℝ) ∧
      ∀ μ : FormalComplexityMeasure n, μ.val f ≤ μstar.val f := by
  obtain ⟨μq, hq_eq, hq_max⟩ := amortRank_eq_max_qAdditiveMonotone (formulaPreorder n) (single (some f))
  let μstar := rAdditiveMonotoneToFormalMeasure μq.toR
  have hval : μstar.val f = amortRank (formulaPreorder n) (single (some f)) := by
    simpa [μstar, rAdditiveMonotoneToFormalMeasure, QAdditiveMonotone.toR] using hq_eq
  have hpot := (formula_rank_eq_potential (single (some f))).2.2
  rw [formulaPotential_single_some] at hpot
  refine ⟨μstar, hval, hpot, fun μ => ?_⟩
  have hle := hq_max (formalMeasureToFormulaMonotone μ)
  rw [evalR_single, hq_eq] at hle
  exact hle.trans hval.symm.le

/-- **Concrete Theorem 4.1 (Branching Programs):**
For `n ≥ 1`, `BP̃(f) = max_{μ ∈ M_{BP}} μ(f)`, attained by a rational `QBPMeasure n`. -/
theorem bp_amort_duality {n : Nat} (hn : 1 ≤ n) (f : BoolFn n) :
    ∃ μstar : QBPMeasure n,
      (μstar.val f : ℝ) = amortRank (bpPreorder n) (single (some f)) ∧
      ∀ μ : BPMeasure n, μ.val f ≤ (μstar.val f : ℝ) := by
  obtain ⟨μq, hq_eq, hq_max⟩ := amortRank_eq_max_qAdditiveMonotone (bpPreorder n) (single (some f))
  let μstar := qAdditiveMonotoneToQBPMeasure μq
  have hval : (μstar.val f : ℝ) = amortRank (bpPreorder n) (single (some f)) := by
    simpa [μstar, qAdditiveMonotoneToQBPMeasure] using hq_eq
  refine ⟨μstar, hval, fun μ => ?_⟩
  have hle := hq_max (μ.toRAdditiveMonotone hn)
  rw [evalR_single, hq_eq] at hle
  exact hle.trans hval.symm.le

/-- **Concrete Theorem 4.1 (Comparator Circuits):**
For `n ≥ 1`, `CC̃(f) = max_{μ ∈ M_{CC}} μ(f)` over submodular `CCMeasure n`. -/
theorem cc_amort_duality {n : Nat} (hn : 1 ≤ n) (f : BoolFn n) :
    ∃ μstar : CCMeasure n,
      μstar.val f = amortRank (ccPreorder n) (single (some f)) ∧
      ∀ μ : CCMeasure n, μ.val f ≤ μstar.val f := by
  obtain ⟨μq, hq_eq, hq_max⟩ := amortRank_eq_max_qAdditiveMonotone (ccPreorder n) (single (some f))
  let μstar := rAdditiveMonotoneToCCMeasure μq.toR
  have hval : μstar.val f = amortRank (ccPreorder n) (single (some f)) := by
    simpa [μstar, rAdditiveMonotoneToCCMeasure, QAdditiveMonotone.toR] using hq_eq
  refine ⟨μstar, hval, fun μ => ?_⟩
  have hle := hq_max (μ.toRAdditiveMonotone hn)
  rw [evalR_single, hq_eq] at hle
  exact hle.trans hval.symm.le

/-- **Concrete Theorem 4.1 (Monotone Comparator Circuits):**
For every monotone `f : MonBoolFn n`, `mCC̃(f) = max_{μ ∈ M_{monCC}} μ(f)`. -/
theorem monCC_amort_duality {n : Nat} (f : MonBoolFn n) :
    ∃ μstar : MonSubmodularMeasure n,
      μstar.val f = amortRank (monCCPreorder n) (single (some f)) ∧
      ∀ μ : MonSubmodularMeasure n, μ.val f ≤ μstar.val f := by
  obtain ⟨μq, hq_eq, hq_max⟩ := amortRank_eq_max_qAdditiveMonotone (monCCPreorder n) (single (some f))
  let μstar := rAdditiveMonotoneToMonSubmodular μq.toR
  have hval : μstar.val f = amortRank (monCCPreorder n) (single (some f)) := by
    simpa [μstar, rAdditiveMonotoneToMonSubmodular, QAdditiveMonotone.toR] using hq_eq
  refine ⟨μstar, hval, fun μ => ?_⟩
  have hle := hq_max μ.toRAdditiveMonotone
  rw [evalR_single, hq_eq] at hle
  exact hle.trans hval.symm.le

/-- **Corollary 1.2 (`CC̃(f) ≤ 4n - 2`):**
Combining `cc_amort_duality` (`Theorem 4.1`) with Razborov's linear ceiling `ccMeasure_linear_ceiling`
proves `amortRank (ccPreorder n) (single (some f)) ≤ 4n - 2` (`1 ≤ n`) and `CC̃(f) = 0` (`n = 0`). -/
theorem cc_amort_linear_ceiling {n : Nat} (f : BoolFn n) :
    (1 ≤ n → amortRank (ccPreorder n) (single (some f)) ≤ 4 * (n : ℝ) - 2) ∧
    (n = 0 → amortRank (ccPreorder n) (single (some f)) = 0) := by
  constructor
  · intro hn
    obtain ⟨μstar, hval, _⟩ := cc_amort_duality hn f
    rw [← hval]
    exact (ccMeasure_linear_ceiling hn μstar f).2
  · intro hn0
    subst hn0
    have hconst : f = fnZero 0 ∨ f = fnOne 0 := by
      cases h0 : f Fin.elim0
      · left; funext x; exact (congrArg f (Subsingleton.elim x Fin.elim0)).trans h0
      · right; funext x; exact (congrArg f (Subsingleton.elim x Fin.elim0)).trans h0
    have hmem : (single (some f), zeroMulti) ∈ (ccPreorder 0).gens := by
      rcases hconst with rfl | rfl
      · exact ccGens_zero_mem_zero
      · exact ccGens_zero_mem_one
    have hrank0 : rank (ccPreorder 0) (single (some f)) = 0 :=
      Nat.eq_zero_of_le_zero ((rank_le_iff _ _ _).mpr
        (by simpa [ofUnit_zero] using GenPreorder.of_gen hmem))
    exact le_antisymm (le_trans (amortRank_le_rank _ _) (by simp [hrank0]))
      (amortRank_nonneg _ _)

/-! ## Section 5: Decision Trees, Average Depth, & Symmetric BP Ceiling (`Lemma 5.2`, `[RZ21-E4]`) -/

/-- Negate input bit `i : Fin n` of a Boolean function `f : BoolFn n`. -/
def negInput {n : Nat} (f : BoolFn n) (i : Fin n) : BoolFn n :=
  fun x => f (flipBit x i)

/-- Negating coordinate `i` twice recovers `f`. -/
@[simp] theorem negInput_negInput {n : Nat} (f : BoolFn n) (i : Fin n) :
    negInput (negInput f i) i = f := by
  funext x; simp [negInput]

/-- Double bit negation symmetry proves `negInput · i` is injective. -/
theorem negInput_injective {n : Nat} (i : Fin n) :
    Function.Injective (fun f : BoolFn n => negInput f i) := by
  intro f g h
  have := congrArg (fun q => negInput q i) h
  simpa using this

/-- Restrict coordinate `i` of `f : BoolFn n` to constant `b : Bool` (`f_{i ← b}`), preserving
the cast-free type `BoolFn n`. -/
def restrictBit {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool) : BoolFn n :=
  fun x => f (Function.update x i b)

/-- `restrictBit f i b` does not depend on coordinate `i`. -/
@[simp] theorem negInput_restrictBit {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool) :
    negInput (restrictBit f i b) i = restrictBit f i b := by
  funext x
  simp only [negInput, restrictBit]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [flipBit, Function.update_of_ne hj]

/-- Restricting `negInput f i` to `b` equals restricting `f` to `!b`. -/
theorem restrictBit_negInput {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool) :
    restrictBit (negInput f i) i b = restrictBit f i (!b) := by
  funext x
  simp only [restrictBit, negInput]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp [flipBit]
  · simp [flipBit, Function.update_of_ne hj]

/-- Shannon expansion `f = (f₀ ∧ ¬x_i) ∨ (f₁ ∧ x_i)` on coordinate `i`. -/
theorem shannon_expand_bit {n : Nat} (f : BoolFn n) (i : Fin n) :
    f = fnOr (fnAnd (restrictBit f i false) (fnLit i false))
             (fnAnd (restrictBit f i true) (fnLit i true)) := by
  funext x
  simp only [fnOr, fnAnd, restrictBit, fnLit]
  cases hxi : x i
  · have hupd : Function.update x i false = x := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update_of_ne hj]
    simp [hupd]
  · have hupd : Function.update x i true = x := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update_of_ne hj]
    simp [hupd]

/-- `DependsOnlyOn f S` asserts that `f` ignores every coordinate `i ∉ S`. -/
def DependsOnlyOn {n : Nat} (f : BoolFn n) (S : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∉ S → negInput f i = f

/-- Every Boolean function depends only on `Finset.univ`. -/
theorem dependsOnlyOn_univ {n : Nat} (f : BoolFn n) : DependsOnlyOn f Finset.univ :=
  fun i hi => absurd (Finset.mem_univ i) hi

/-- `DependsOnlyOn` is monotone with respect to `⊆`. -/
theorem dependsOnlyOn_mono {n : Nat} {f : BoolFn n} {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) (h : DependsOnlyOn f S₁) : DependsOnlyOn f S₂ :=
  fun i hi => h i fun hi1 => hi (hsub hi1)

/-- `DependsOnlyOn` passes downward when restricting `i` (`i ∉ S.erase i`). -/
theorem dependsOnlyOn_restrictBit {n : Nat} {f : BoolFn n} {S : Finset (Fin n)}
    (hS : DependsOnlyOn f S) (i : Fin n) (b : Bool) :
    DependsOnlyOn (restrictBit f i b) (S.erase i) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; exact negInput_restrictBit f j b
  · have hjS : j ∉ S := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
    funext x
    simp only [negInput, restrictBit]
    have hinv := congrFun (hS j hjS) (Function.update x i b)
    have hcomm : flipBit (Function.update x i b) j = Function.update (flipBit x j) i b := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [flipBit, Function.update_of_ne (Ne.symm hji)]
      · by_cases hkj : k = j
        · subst hkj; simp [flipBit, Function.update_of_ne hji]
        · simp [flipBit, Function.update_of_ne hki, Function.update_of_ne hkj]
    dsimp only [negInput] at hinv
    rw [hcomm] at hinv
    exact hinv

/-- Every Boolean function depending on `∅` is constant (`fnZero n` or `fnOne n`). -/
theorem eq_const_of_dependsOnlyOn_empty {n : Nat} {f : BoolFn n} (h : DependsOnlyOn f ∅) :
    f = fnZero n ∨ f = fnOne n := by
  have hstep : ∀ (A : Finset (Fin n)) (x y : Fin n → Bool),
      (∀ j : Fin n, j ∉ A → x j = y j) → f x = f y := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
        intro x y hxy
        have heq : x = y := funext fun j => hxy j (Finset.notMem_empty j)
        rw [heq]
    | @insert a A ha ih =>
        intro x y hxy
        by_cases hax : x a = y a
        · exact ih x y fun j hj => if hja : j = a then hja ▸ hax
            else hxy j fun hm => hj ((Finset.mem_insert.mp hm).resolve_left hja)
        · have hne : x a = !(y a) := by cases hx : x a <;> cases hy : y a <;> simp_all
          have hfl : (flipBit x a) = fun j => if j = a then y a else x j := by
            ext j; by_cases hj : j = a
            · subst hj; simp [flipBit, hne]
            · simp [flipBit, hj]
          have hf := congrFun (h a (Finset.notMem_empty a)) x
          change negInput f a x = f x at hf
          rw [negInput, hfl] at hf
          rw [← hf]
          refine ih _ y fun j hj => ?_
          by_cases hja : j = a
          · subst hja; simp
          · simp only [hja, ↓reduceIte]
            exact hxy j fun hm => hj ((Finset.mem_insert.mp hm).resolve_left hja)
  cases h0 : f (fun _ => false)
  · left; funext x; exact (hstep Finset.univ x (fun _ => false) fun j hj => absurd (Finset.mem_univ j) hj).trans h0
  · right; funext x; exact (hstep Finset.univ x (fun _ => false) fun j hj => absurd (Finset.mem_univ j) hj).trans h0

/-- Cast-free binary decision tree over `Fin n → Bool`. -/
inductive DTree (n : Nat) : Type where
  -- Leaf outputting Boolean constant `val`.
  | leaf (val : Bool) : DTree n
  -- Internal query on coordinate `var` with subtrees for `false` and `true`.
  | branch (var : Fin n) (left0 left1 : DTree n) : DTree n
  deriving DecidableEq

/-- Boolean evaluation of a `DTree n` on assignment `x`. -/
def DTree.eval {n : Nat} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch i l r, x => if x i then r.eval x else l.eval x

/-- Path query depth of `T` on assignment `x`. -/
def DTree.depthAt {n : Nat} : DTree n → (Fin n → Bool) → Nat
  | .leaf _, _ => 0
  | .branch i l r, x => (if x i then r.depthAt x else l.depthAt x) + 1

/-- Total query depth summed across all `2^n` assignments `x : Fin n → Bool`. -/
def DTree.depthSum {n : Nat} (T : DTree n) : Nat :=
  ∑ x : Fin n → Bool, T.depthAt x

/-- Read-once validity invariant restricted to variable subset `S : Finset (Fin n)`. -/
def DTree.ValidOn {n : Nat} : Finset (Fin n) → DTree n → Prop
  | _, .leaf _ => True
  | S, .branch i l r => i ∈ S ∧ l.ValidOn (S.erase i) ∧ r.ValidOn (S.erase i)

/-- `ValidOn` is monotone with respect to `⊆`. -/
theorem DTree.validOn_mono {n : Nat} {T : DTree n} {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) (hT : T.ValidOn S₁) : T.ValidOn S₂ := by
  induction T generalizing S₁ S₂ with
  | leaf _ => trivial
  | branch i l r ihl ihr =>
      rcases hT with ⟨hi, hl, hr⟩
      exact ⟨hsub hi, ihl (Finset.erase_subset_erase i hsub) hl,
        ihr (Finset.erase_subset_erase i hsub) hr⟩

/-- Every subtree of a `ValidOn S` tree ignores variables outside `S`. -/
theorem DTree.eval_invariant_outside {n : Nat} {S : Finset (Fin n)} {T : DTree n}
    (hT : T.ValidOn S) {i : Fin n} (hi : i ∉ S) (x : Fin n → Bool) :
    T.eval (flipBit x i) = T.eval x ∧ T.depthAt (flipBit x i) = T.depthAt x := by
  induction T generalizing S with
  | leaf _ => exact ⟨rfl, rfl⟩
  | branch v l r ihl ihr =>
      rcases hT with ⟨hv, hl, hr⟩
      have hvi : v ≠ i := fun h => hi (h ▸ hv)
      have hi_erase : i ∉ S.erase v := fun h => hi (Finset.erase_subset v S h)
      have ihl' := ihl hl hi_erase
      have ihr' := ihr hr hi_erase
      simp only [DTree.eval, DTree.depthAt, flipBit, Function.update_of_ne hvi]
      cases x v
      · exact ⟨ihl'.1, congrArg Nat.succ ihl'.2⟩
      · exact ⟨ihr'.1, congrArg Nat.succ ihr'.2⟩

/-- Branching node recurrence for `depthSum`: `2 * (branch i l r).depthSum = l.depthSum + r.depthSum + 2 * 2^n`. -/
theorem DTree.depthSum_branch {n : Nat} {S : Finset (Fin n)} {i : Fin n} {l r : DTree n}
    (hl : l.ValidOn (S.erase i)) (hr : r.ValidOn (S.erase i)) :
    2 * (DTree.branch i l r).depthSum = l.depthSum + r.depthSum + 2 * 2 ^ n := by
  have hl_inv := fun x => (DTree.eval_invariant_outside hl (Finset.notMem_erase i S) x).2
  have hr_inv := fun x => (DTree.eval_invariant_outside hr (Finset.notMem_erase i S) x).2
  have hsum_l : 2 * (∑ x : Fin n → Bool, if x i = false then l.depthAt x else 0) = l.depthSum := by
    have hsw : (∑ x : Fin n → Bool, if x i = false then l.depthAt x else 0) =
        ∑ x : Fin n → Bool, if x i = true then l.depthAt x else 0 := by
      refine Fintype.sum_equiv (Equiv.mk (fun x => flipBit x i) (fun x => flipBit x i)
        (fun x => flipBit_flipBit x i) (fun x => flipBit_flipBit x i)) _ _ fun x => ?_
      simp only [Equiv.coe_fn_mk]
      rw [hl_inv x]
      simp only [flipBit, Function.update_self]
      cases x i <;> simp
    have hadd := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun x : Fin n → Bool => if x i = false then l.depthAt x else 0)
      (g := fun x : Fin n → Bool => if x i = true then l.depthAt x else 0)
    have htot : (∑ x : Fin n → Bool,
        ((if x i = false then l.depthAt x else 0) +
          (if x i = true then l.depthAt x else 0))) = l.depthSum := by
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x i <;> simp
    dsimp only [DTree.depthSum] at htot ⊢
    omega
  have hsum_r : 2 * (∑ x : Fin n → Bool, if x i = true then r.depthAt x else 0) = r.depthSum := by
    have hsw : (∑ x : Fin n → Bool, if x i = true then r.depthAt x else 0) =
        ∑ x : Fin n → Bool, if x i = false then r.depthAt x else 0 := by
      refine Fintype.sum_equiv (Equiv.mk (fun x => flipBit x i) (fun x => flipBit x i)
        (fun x => flipBit_flipBit x i) (fun x => flipBit_flipBit x i)) _ _ fun x => ?_
      simp only [Equiv.coe_fn_mk]
      rw [hr_inv x]
      simp only [flipBit, Function.update_self]
      cases x i <;> simp
    have hadd := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun x : Fin n → Bool => if x i = true then r.depthAt x else 0)
      (g := fun x : Fin n → Bool => if x i = false then r.depthAt x else 0)
    have htot : (∑ x : Fin n → Bool,
        ((if x i = true then r.depthAt x else 0) +
          (if x i = false then r.depthAt x else 0))) = r.depthSum := by
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x i <;> simp
    dsimp only [DTree.depthSum] at htot ⊢
    omega
  have hcard : (Fintype.card (Fin n → Bool)) = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hbr : (DTree.branch i l r).depthSum =
      (∑ x : Fin n → Bool, if x i = false then l.depthAt x else 0) +
      (∑ x : Fin n → Bool, if x i = true then r.depthAt x else 0) + 2 ^ n := by
    dsimp only [DTree.depthSum]
    rw [← hcard]
    have hsum1 : (∑ x : Fin n → Bool, (DTree.branch i l r).depthAt x) =
        (∑ x : Fin n → Bool, if x i = false then l.depthAt x else 0) +
        (∑ x : Fin n → Bool, if x i = true then r.depthAt x else 0) +
        (∑ _x : Fin n → Bool, (1 : Nat)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [DTree.depthAt]
      cases x i <;> simp
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum1
  omega

/-- Swap `left0` and `left1` on every internal node querying variable `i`. -/
def DTree.negVar {n : Nat} (i : Fin n) : DTree n → DTree n
  | .leaf b => .leaf b
  | .branch v l r =>
      if v = i then .branch v (r.negVar i) (l.negVar i)
      else .branch v (l.negVar i) (r.negVar i)

/-- Negating coordinate `i` inside `T` preserves `ValidOn S`, evaluates `negInput T.eval i`,
and preserves `depthSum` identically. -/
theorem DTree.negVar_spec {n : Nat} (i : Fin n) :
    ∀ {S : Finset (Fin n)} (T : DTree n), T.ValidOn S →
      (T.negVar i).ValidOn S ∧
      (T.negVar i).eval = negInput T.eval i ∧
      (T.negVar i).depthSum = T.depthSum := by
  intro S T hT
  induction T generalizing S with
  | leaf b => exact ⟨trivial, rfl, rfl⟩
  | branch v l r ihl ihr =>
      rcases hT with ⟨hv, hl, hr⟩
      obtain ⟨hlv, hle, hld⟩ := ihl hl
      obtain ⟨hrv, hre, hrd⟩ := ihr hr
      dsimp only [DTree.negVar]
      by_cases hvi : v = i
      · subst hvi
        simp only [↓reduceIte]
        have hev : (DTree.branch v (r.negVar v) (l.negVar v)).eval =
            negInput (DTree.branch v l r).eval v := by
          funext x
          have hl' := congrFun hle x
          have hr' := congrFun hre x
          simp only [DTree.eval, negInput] at hl' hr' ⊢
          cases hxv : x v
          · have hfx : flipBit x v v = true := by simp [flipBit, hxv]
            simp [hfx, hr']
          · have hfx : flipBit x v v = false := by simp [flipBit, hxv]
            simp [hfx, hl']
        have hd : (DTree.branch v (r.negVar v) (l.negVar v)).depthSum =
            (DTree.branch v l r).depthSum := by
          have h1 := DTree.depthSum_branch hrv hlv
          have h2 := DTree.depthSum_branch hl hr
          omega
        exact ⟨⟨hv, hrv, hlv⟩, hev, hd⟩
      · simp only [hvi, ↓reduceIte]
        have hev : (DTree.branch v (l.negVar i) (r.negVar i)).eval =
            negInput (DTree.branch v l r).eval i := by
          funext x
          simp only [DTree.eval, negInput, flipBit, Function.update_of_ne hvi]
          rw [hle, hre]
          cases x v <;> rfl
        have hd : (DTree.branch v (l.negVar i) (r.negVar i)).depthSum =
            (DTree.branch v l r).depthSum := by
          have h1 := DTree.depthSum_branch hlv hrv
          have h2 := DTree.depthSum_branch hl hr
          omega
        exact ⟨⟨hv, hlv, hrv⟩, hev, hd⟩

/-- Contract any query on variable `i` inside `T`, picking the lower-depth branch. -/
def DTree.dropVar {n : Nat} (i : Fin n) : DTree n → DTree n
  | .leaf b => .leaf b
  | .branch v l r =>
      let l' := l.dropVar i
      let r' := r.dropVar i
      if v = i then
        if l'.depthSum ≤ r'.depthSum then l' else r'
      else
        .branch v l' r'

/-- Dropping variable `i` yields a `ValidOn (S.erase i)` tree of no larger `depthSum`, computing
the same function whenever `T.eval` is invariant under `flipBit · i`. -/
theorem DTree.dropVar_spec {n : Nat} (i : Fin n) :
    ∀ {S : Finset (Fin n)} (T : DTree n), T.ValidOn S →
      (T.dropVar i).ValidOn (S.erase i) ∧
      (∀ x : Fin n → Bool, (T.dropVar i).eval x = T.eval x ∨
        (T.dropVar i).eval x = T.eval (flipBit x i)) ∧
      (T.dropVar i).depthSum ≤ T.depthSum := by
  intro S T hT
  induction T generalizing S with
  | leaf b => exact ⟨trivial, fun _ => Or.inl rfl, le_rfl⟩
  | branch v l r ihl ihr =>
      rcases hT with ⟨hv, hl, hr⟩
      obtain ⟨hlv, hle, hld⟩ := ihl hl
      obtain ⟨hrv, hre, hrd⟩ := ihr hr
      have hv_erase : (S.erase v).erase i = (S.erase i).erase v := Finset.erase_right_comm
      dsimp only [DTree.dropVar]
      have hbr_ds := DTree.depthSum_branch hl hr
      by_cases hvi : v = i
      · subst hvi
        simp only [↓reduceIte]
        split_ifs with hmin
        · refine ⟨by rwa [Finset.erase_idem] at hlv, fun x => ?_, by omega⟩
          have hl_inv := (DTree.eval_invariant_outside hl (Finset.notMem_erase v S) x).1
          rcases hle x with h1 | h2
          · cases hx : x v
            · left; simpa [DTree.eval, hx] using h1
            · have hfx : flipBit x v v = false := by simp [flipBit, hx]
              right; simpa [DTree.eval, hfx, hl_inv] using h1
          · cases hx : x v
            · left; simpa [DTree.eval, hx, hl_inv] using h2
            · have hfx : flipBit x v v = false := by simp [flipBit, hx]
              right; simpa [DTree.eval, hfx] using h2
        · refine ⟨by rwa [Finset.erase_idem] at hrv, fun x => ?_, by omega⟩
          have hr_inv := (DTree.eval_invariant_outside hr (Finset.notMem_erase v S) x).1
          rcases hre x with h1 | h2
          · cases hx : x v
            · have htx : flipBit x v v = true := by simp [flipBit, hx]
              right; simpa [DTree.eval, htx, hr_inv] using h1
            · left; simpa [DTree.eval, hx] using h1
          · cases hx : x v
            · have htx : flipBit x v v = true := by simp [flipBit, hx]
              right; simpa [DTree.eval, htx] using h2
            · left; simpa [DTree.eval, hx, hr_inv] using h2
      · simp only [hvi, ↓reduceIte]
        have hvalid : (DTree.branch v (l.dropVar i) (r.dropVar i)).ValidOn (S.erase i) :=
          ⟨Finset.mem_erase.mpr ⟨hvi, hv⟩, hv_erase ▸ hlv, hv_erase ▸ hrv⟩
        refine ⟨hvalid, fun x => ?_, ?_⟩
        · by_cases hxv : x v = true
          · have hfv : flipBit x i v = true := by simp [flipBit, Function.update_of_ne hvi, hxv]
            rcases hre x with h1 | h2
            · left; simp [DTree.eval, hxv, h1]
            · right; simp [DTree.eval, hxv, hfv, h2]
          · have hxf : x v = false := Bool.eq_false_iff.mpr hxv
            have hfv : flipBit x i v = false := by simp [flipBit, Function.update_of_ne hvi, hxf]
            rcases hle x with h1 | h2
            · left; simp [DTree.eval, hxf, h1]
            · right; simp [DTree.eval, hxf, hfv, h2]
        · have hds' := DTree.depthSum_branch (hv_erase ▸ hlv) (hv_erase ▸ hrv)
          omega

/-- Build a canonical read-once `DTree n` over a duplicate-free list `l : List (Fin n)`. -/
def DTree.buildOnList {n : Nat} : List (Fin n) → BoolFn n → DTree n
  | [], f => .leaf (f (fun _ => false))
  | i :: rest, f =>
      .branch i (DTree.buildOnList rest (restrictBit f i false))
                (DTree.buildOnList rest (restrictBit f i true))

private theorem DTree.buildOnList_spec {n : Nat} :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (f : BoolFn n),
      DependsOnlyOn f l.toFinset →
      (DTree.buildOnList l f).ValidOn l.toFinset ∧
      (DTree.buildOnList l f).eval = f ∧
      (∀ x : Fin n → Bool, (DTree.buildOnList l f).depthAt x ≤ l.length) := by
  intro l
  induction l with
  | nil =>
      intro _ f hdep
      simp only [List.toFinset_nil] at hdep
      have hconst := eq_const_of_dependsOnlyOn_empty hdep
      refine ⟨trivial, funext fun x => ?_, fun _ => Nat.zero_le _⟩
      rcases hconst with rfl | rfl <;> rfl
  | @cons i rest ih =>
      intro hnd f hdep
      obtain ⟨hi_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      have her : (i :: rest).toFinset.erase i = rest.toFinset := by
        ext j; simp only [Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hne, h | h⟩
          · exact absurd h hne
          · exact h
        · intro hj
          exact ⟨fun h => hi_not (h ▸ List.mem_toFinset.mp hj), Or.inr hj⟩
      have h0 : DependsOnlyOn (restrictBit f i false) rest.toFinset :=
        her ▸ dependsOnlyOn_restrictBit hdep i false
      have h1 : DependsOnlyOn (restrictBit f i true) rest.toFinset :=
        her ▸ dependsOnlyOn_restrictBit hdep i true
      obtain ⟨hv0, he0, hd0⟩ := ih hrest_nd _ h0
      obtain ⟨hv1, he1, hd1⟩ := ih hrest_nd _ h1
      refine ⟨⟨by simp, her ▸ hv0, her ▸ hv1⟩, funext fun x => ?_, fun x => ?_⟩
      · simp only [DTree.buildOnList, DTree.eval, he0, he1]
        cases hxi : x i
        · simp [restrictBit]
          have hupd : Function.update x i false = x := by
            ext j; by_cases hj : j = i
            · subst hj; simp [hxi]
            · simp [Function.update_of_ne hj]
          rw [hupd]
        · simp [restrictBit]
          have hupd : Function.update x i true = x := by
            ext j; by_cases hj : j = i
            · subst hj; simp [hxi]
            · simp [Function.update_of_ne hj]
          rw [hupd]
      · simp only [DTree.buildOnList, DTree.depthAt, List.length_cons]
        cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact Nat.succ_le_succ (hd0 x)
        · exact Nat.succ_le_succ (hd1 x)

/-- Existence of a `ValidOn S` decision tree computing `f` with `depthSum ≤ S.card * 2^n`. -/
theorem exists_dtree_on {n : Nat} {S : Finset (Fin n)} {f : BoolFn n} (hS : DependsOnlyOn f S) :
    ∃ T : DTree n, T.ValidOn S ∧ T.eval = f ∧ T.depthSum ≤ S.card * 2 ^ n := by
  let T := DTree.buildOnList S.toList f
  have hdep : DependsOnlyOn f S.toList.toFinset := by
    simpa [List.toFinset_toList] using hS
  obtain ⟨hv, he, hd⟩ := DTree.buildOnList_spec S.toList (Finset.nodup_toList S) f hdep
  have hsum : T.depthSum ≤ S.card * 2 ^ n := by
    calc T.depthSum = ∑ x : Fin n → Bool, T.depthAt x := rfl
      _ ≤ ∑ _x : Fin n → Bool, S.toList.length := Finset.sum_le_sum fun x _ => hd x
      _ = Fintype.card (Fin n → Bool) * S.toList.length := by
          simp [Finset.sum_const]
      _ = 2 ^ n * S.card := by
          simp [Fintype.card_bool, Fintype.card_fin, Finset.length_toList]
      _ = S.card * 2 ^ n := Nat.mul_comm _ _
  refine ⟨T, ?_, he, hsum⟩
  simpa [List.toFinset_toList] using hv

/-- Minimum `depthSum` of a `ValidOn S` decision tree computing `f : BoolFn n`. -/
noncomputable def minDepthSumOn {n : Nat} (S : Finset (Fin n)) (f : BoolFn n) : Nat :=
  sInf { d : Nat | ∃ T : DTree n, T.ValidOn S ∧ T.eval = f ∧ T.depthSum = d }

/-- Global minimum `depthSum` across all `ValidOn Finset.univ` decision trees computing `f`. -/
noncomputable def minDepthSum {n : Nat} (f : BoolFn n) : Nat :=
  minDepthSumOn Finset.univ f

/-- Optimal average-case decision-tree depth `D_avg(f) := minDepthSum f / 2^n`. -/
noncomputable def dAvg {n : Nat} (f : BoolFn n) : ℝ :=
  (minDepthSum f : ℝ) / (2 ^ n : ℝ)

/-- Every `f` with `DependsOnlyOn f S` admits an optimal `ValidOn S` witness attaining `minDepthSumOn S f`. -/
theorem minDepthSumOn_spec {n : Nat} {S : Finset (Fin n)} {f : BoolFn n}
    (hS : DependsOnlyOn f S) :
    (∃ T : DTree n, T.ValidOn S ∧ T.eval = f ∧ T.depthSum = minDepthSumOn S f) ∧
    minDepthSumOn S f ≤ S.card * 2 ^ n := by
  obtain ⟨T, hTv, hTe, hTd⟩ := exists_dtree_on hS
  have hne : { d : Nat | ∃ T : DTree n, T.ValidOn S ∧ T.eval = f ∧ T.depthSum = d }.Nonempty :=
    ⟨T.depthSum, T, hTv, hTe, rfl⟩
  exact ⟨Nat.sInf_mem hne, le_trans (Nat.sInf_le ⟨T, hTv, hTe, rfl⟩) hTd⟩

/-- Removing unused variables from `S` leaves `minDepthSumOn` unchanged. -/
theorem minDepthSumOn_eq_of_dependsOnlyOn {n : Nat} {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) {f : BoolFn n} (hS₁ : DependsOnlyOn f S₁) :
    minDepthSumOn S₁ f = minDepthSumOn S₂ f := by
  have hdrop : ∀ (l : List (Fin n)) (A : Finset (Fin n)) (T : DTree n),
      T.ValidOn A → T.eval = f →
      (∀ i ∈ l, negInput f i = f) →
      ∃ T' : DTree n, T'.ValidOn (A \ l.toFinset) ∧ T'.eval = f ∧ T'.depthSum ≤ T.depthSum := by
    intro l
    induction l with
    | nil =>
        intro A T hTv hTe _
        exact ⟨T, by simpa using hTv, hTe, le_rfl⟩
    | @cons a rest ih =>
        intro A T hTv hTe hinv
        have ha_inv : negInput f a = f := hinv a List.mem_cons_self
        obtain ⟨Ta_v, Ta_e, Ta_d⟩ := DTree.dropVar_spec a T hTv
        have hTa_eq : (T.dropVar a).eval = f := by
          funext x
          rcases Ta_e x with h1 | h2
          · rw [h1, hTe]
          · rw [h2, hTe]; exact congrFun ha_inv x
        obtain ⟨T', hT'v, hT'e, hT'd⟩ := ih (A.erase a) (T.dropVar a) Ta_v hTa_eq
          fun j hj => hinv j (List.mem_cons_of_mem a hj)
        have hset : (A.erase a) \ rest.toFinset = A \ (a :: rest).toFinset := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
          tauto
        exact ⟨T', hset ▸ hT'v, hT'e, le_trans hT'd Ta_d⟩
  apply le_antisymm
  · obtain ⟨T₂, hT₂v, hT₂e, hT₂d⟩ := (minDepthSumOn_spec (dependsOnlyOn_mono hsub hS₁)).1
    let l := (S₂ \ S₁).toList
    obtain ⟨T₁, hT₁v, hT₁e, hT₁d⟩ := hdrop l S₂ T₂ hT₂v hT₂e fun i hi => by
      have hi' : i ∈ S₂ \ S₁ := Finset.mem_toList.mp hi
      exact hS₁ i (Finset.mem_sdiff.mp hi').2
    have hset : S₂ \ l.toFinset ⊆ S₁ := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx₂, hxl⟩
      by_contra hx₁
      exact hxl (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx₂, hx₁⟩)))
    exact le_trans (Nat.sInf_le ⟨T₁, DTree.validOn_mono hset hT₁v, hT₁e, rfl⟩)
      (hT₁d.trans hT₂d.le)
  · obtain ⟨T₁, hT₁v, hT₁e, hT₁d⟩ := (minDepthSumOn_spec hS₁).1
    exact le_trans (Nat.sInf_le ⟨T₁, DTree.validOn_mono hsub hT₁v, hT₁e, rfl⟩) hT₁d.le

/-- `dAvg f ≤ n` for every `f : BoolFn n`. -/
theorem dAvg_le_n {n : Nat} (f : BoolFn n) : dAvg f ≤ (n : ℝ) := by
  have hle := (minDepthSumOn_spec (dependsOnlyOn_univ f)).2
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [dAvg, div_le_iff₀ hpos]
  exact_mod_cast hle

/-- `dAvg` is non-negative. -/
theorem dAvg_nonneg {n : Nat} (f : BoolFn n) : 0 ≤ dAvg f :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- `dAvg` is invariant under negating any input variable `i : Fin n`. -/
theorem dAvg_negInput {n : Nat} (f : BoolFn n) (i : Fin n) : dAvg (negInput f i) = dAvg f := by
  have hmin : ∀ g : BoolFn n, minDepthSum (negInput g i) ≤ minDepthSum g := fun g => by
    obtain ⟨T, hTv, hTe, hTd⟩ := (minDepthSumOn_spec (dependsOnlyOn_univ g)).1
    obtain ⟨hT'v, hT'e, hT'd⟩ := DTree.negVar_spec i T hTv
    have hT'f : (T.negVar i).eval = negInput g i := hT'e.trans (by rw [hTe])
    exact le_trans (Nat.sInf_le ⟨T.negVar i, hT'v, hT'f, rfl⟩) (hT'd.trans hTd).le
  have heq : minDepthSum (negInput f i) = minDepthSum f := by
    apply le_antisymm (hmin f)
    have h2 := hmin (negInput f i)
    rwa [negInput_negInput] at h2
  simp [dAvg, heq]

/-- Optimal decomposition of any `f : BoolFn n` depending on `S : Finset (Fin n)`:
either `f` is constant (`0` or `1`) with `dAvg f = 0`, or there exists `i ∈ S` along which
`negInput f i ≠ f`, `2 * minDepthSum f = minDepthSum f₀ + minDepthSum f₁ + 2 * 2^n`, and
`dAvg f = (dAvg f₀ + dAvg f₁) / 2 + 1`. -/
theorem dAvg_split_on {n : Nat} {S : Finset (Fin n)} {f : BoolFn n} (hS : DependsOnlyOn f S) :
    ((f = fnZero n ∨ f = fnOne n) ∧ minDepthSum f = 0 ∧ dAvg f = 0) ∨
    (∃ i ∈ S, negInput f i ≠ f ∧
      DependsOnlyOn (restrictBit f i false) (S.erase i) ∧
      DependsOnlyOn (restrictBit f i true) (S.erase i) ∧
      2 * minDepthSum f = minDepthSum (restrictBit f i false) +
        minDepthSum (restrictBit f i true) + 2 * 2 ^ n ∧
      dAvg f = (dAvg (restrictBit f i false) + dAvg (restrictBit f i true)) / 2 + 1) := by
  obtain ⟨T, hTv, hTe, hTd⟩ := (minDepthSumOn_spec hS).1
  have heqS : minDepthSumOn S f = minDepthSum f :=
    minDepthSumOn_eq_of_dependsOnlyOn (Finset.subset_univ S) hS
  cases hT : T with
  | leaf b =>
      left
      have hfc : f = fnZero n ∨ f = fnOne n := by
        cases b
        · left; funext x; have h := congrFun hTe x; rw [hT] at h; exact h.symm
        · right; funext x; have h := congrFun hTe x; rw [hT] at h; exact h.symm
      have hm0 : minDepthSum f = 0 := by
        rw [← heqS, ← hTd, hT]
        simp [DTree.depthSum, DTree.depthAt]
      exact ⟨hfc, hm0, by simp [dAvg, hm0]⟩
  | branch i l r =>
      have hTv' := hT ▸ hTv
      rcases hTv' with ⟨hiS, hl, hr⟩
      have hl_ev : l.eval = restrictBit f i false := by
        funext x
        have hlx := (DTree.eval_invariant_outside hl (Finset.notMem_erase i S) x).1
        have hfx := congrFun hTe (Function.update x i false)
        rw [hT] at hfx
        simp only [DTree.eval, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hfx
        have hle_upd : l.eval (Function.update x i false) = l.eval x := by
          cases hxi : x i
          · have hupd : Function.update x i false = x := by
              ext j; by_cases hj : j = i
              · subst hj; simp [hxi]
              · simp [Function.update_of_ne hj]
            rw [hupd]
          · have hfl : Function.update x i false = flipBit x i := by
              ext j; by_cases hj : j = i
              · subst hj; simp [flipBit, hxi]
              · simp [flipBit, Function.update_of_ne hj]
            rw [hfl, hlx]
        exact hle_upd.symm.trans hfx
      have hr_ev : r.eval = restrictBit f i true := by
        funext x
        have hrx := (DTree.eval_invariant_outside hr (Finset.notMem_erase i S) x).1
        have hfx := congrFun hTe (Function.update x i true)
        rw [hT] at hfx
        simp only [DTree.eval, Function.update_self, ↓reduceIte] at hfx
        have hre_upd : r.eval (Function.update x i true) = r.eval x := by
          cases hxi : x i
          · have hfl : Function.update x i true = flipBit x i := by
              ext j; by_cases hj : j = i
              · subst hj; simp [flipBit, hxi]
              · simp [flipBit, Function.update_of_ne hj]
            rw [hfl, hrx]
          · have hupd : Function.update x i true = x := by
              ext j; by_cases hj : j = i
              · subst hj; simp [hxi]
              · simp [Function.update_of_ne hj]
            rw [hupd]
        exact hre_upd.symm.trans hfx
      have hbr_ds : 2 * T.depthSum = l.depthSum + r.depthSum + 2 * 2 ^ n := by
        rw [hT]; exact DTree.depthSum_branch hl hr
      have hpow_pos : 0 < 2 ^ n := Nat.one_le_two_pow
      have hne : negInput f i ≠ f := by
        intro heqf
        have h01 : restrictBit f i false = restrictBit f i true := by
          have hr1 := restrictBit_negInput f i true
          rw [heqf] at hr1
          exact hr1.symm
        have hle_eq : l.eval = f := by
          funext x
          rw [hl_ev]
          cases hxi : x i
          · have hupd : Function.update x i false = x := by
              ext j; by_cases hj : j = i
              · subst hj; simp [hxi]
              · simp [Function.update_of_ne hj]
            simp [restrictBit, hupd]
          · rw [h01]
            have hupd : Function.update x i true = x := by
              ext j; by_cases hj : j = i
              · subst hj; simp [hxi]
              · simp [Function.update_of_ne hj]
            simp [restrictBit, hupd]
        have hre_eq : r.eval = f := by rw [hr_ev, ← h01, ← hl_ev, hle_eq]
        have hl_ge : T.depthSum ≤ l.depthSum :=
          hTd ▸ Nat.sInf_le ⟨l, DTree.validOn_mono (Finset.erase_subset i S) hl, hle_eq, rfl⟩
        have hr_ge : T.depthSum ≤ r.depthSum :=
          hTd ▸ Nat.sInf_le ⟨r, DTree.validOn_mono (Finset.erase_subset i S) hr, hre_eq, rfl⟩
        omega
      have hdep0 := dependsOnlyOn_restrictBit hS i false
      have hdep1 := dependsOnlyOn_restrictBit hS i true
      have hmin0 : l.depthSum = minDepthSum (restrictBit f i false) := by
        dsimp only [minDepthSum]
        rw [← minDepthSumOn_eq_of_dependsOnlyOn (Finset.erase_subset i S |>.trans (Finset.subset_univ _)) hdep0]
        apply le_antisymm
        · by_contra hgt
          have hlt : minDepthSumOn (S.erase i) (restrictBit f i false) < l.depthSum := by omega
          obtain ⟨l', hl'v, hl'e, hl'd⟩ := (minDepthSumOn_spec hdep0).1
          let T' := DTree.branch i l' r
          have hT'v : T'.ValidOn S := ⟨hiS, hl'v, hr⟩
          have hT'e : T'.eval = f := by
            funext x; rw [shannon_expand_bit f i]
            simp only [T', DTree.eval, hl'e, hr_ev, fnOr, fnAnd, fnLit, restrictBit]
            cases hxi : x i <;> simp
          have hT'd : 2 * T'.depthSum = l'.depthSum + r.depthSum + 2 * 2 ^ n :=
            DTree.depthSum_branch hl'v hr
          have hT'_ge : T.depthSum ≤ T'.depthSum :=
            hTd ▸ Nat.sInf_le ⟨T', hT'v, hT'e, rfl⟩
          omega
        · exact Nat.sInf_le ⟨l, hl, hl_ev, rfl⟩
      have hmin1 : r.depthSum = minDepthSum (restrictBit f i true) := by
        dsimp only [minDepthSum]
        rw [← minDepthSumOn_eq_of_dependsOnlyOn (Finset.erase_subset i S |>.trans (Finset.subset_univ _)) hdep1]
        apply le_antisymm
        · by_contra hgt
          have hlt : minDepthSumOn (S.erase i) (restrictBit f i true) < r.depthSum := by omega
          obtain ⟨r', hr'v, hr'e, hr'd⟩ := (minDepthSumOn_spec hdep1).1
          let T' := DTree.branch i l r'
          have hT'v : T'.ValidOn S := ⟨hiS, hl, hr'v⟩
          have hT'e : T'.eval = f := by
            funext x; rw [shannon_expand_bit f i]
            simp only [T', DTree.eval, hl_ev, hr'e, fnOr, fnAnd, fnLit, restrictBit]
            cases hxi : x i <;> simp
          have hT'd : 2 * T'.depthSum = l.depthSum + r'.depthSum + 2 * 2 ^ n :=
            DTree.depthSum_branch hl hr'v
          have hT'_ge : T.depthSum ≤ T'.depthSum :=
            hTd ▸ Nat.sInf_le ⟨T', hT'v, hT'e, rfl⟩
          omega
        · exact Nat.sInf_le ⟨r, hr, hr_ev, rfl⟩
      have hnat : 2 * minDepthSum f =
          minDepthSum (restrictBit f i false) + minDepthSum (restrictBit f i true) + 2 * 2 ^ n := by
        omega
      have hreal : dAvg f =
          (dAvg (restrictBit f i false) + dAvg (restrictBit f i true)) / 2 + 1 := by
        dsimp only [dAvg]
        have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
        have hnatR : (2 : ℝ) * (minDepthSum f : ℝ) =
            (minDepthSum (restrictBit f i false) : ℝ) + (minDepthSum (restrictBit f i true) : ℝ) +
            2 * (2 ^ n : ℝ) := by exact_mod_cast hnat
        field_simp [h2n_ne]
        linarith
      exact Or.inr ⟨i, hiS, hne, hdep0, hdep1, hnat, hreal⟩

/-- Branching program formal measure upper bound on constants `fnZero n` and `fnOne n` (`1 ≤ n`). -/
theorem bpMeasure_const_le_four {n : Nat} (hn : 1 ≤ n) (μ : BPMeasure n) :
    μ.val (fnZero n) ≤ 4 ∧ μ.val (fnOne n) ≤ 4 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hone : fnOne n = fnOr (fnLit i₀ true) (fnLit i₀ false) := by
    funext x; simp [fnOne, fnOr, fnLit]
  have hzero : fnZero n = fnAnd (fnLit i₀ true) (fnLit i₀ false) := by
    funext x; simp [fnZero, fnAnd, fnLit]
  have h1 : μ.val (fnOne n) ≤ 2 := by
    rw [hone]
    exact le_trans (μ.or_le _ _) (μ.var_pair_le i₀)
  have h0 : μ.val (fnZero n) ≤ 4 := by
    have hbr := μ.branch_le (fnLit i₀ true) i₀
    rw [← hzero] at hbr
    have hl : μ.val (fnLit i₀ true) ≤ 2 := by linarith [μ.var_pair_le i₀, μ.nonneg (fnLit i₀ false)]
    have hnn := μ.nonneg (fnAnd (fnLit i₀ true) (fnLit i₀ true))
    linarith
  exact ⟨h0, by linarith⟩

/-- Two-step `BPMeasure n` branching + disjunction inequality for `(f, negInput f i)` at bit `i`. -/
theorem bpMeasure_pair_negInput_le {n : Nat} (μ : BPMeasure n) (f : BoolFn n) (i : Fin n) :
    μ.val f + μ.val (negInput f i) ≤
      μ.val (restrictBit f i false) + μ.val (restrictBit f i true) + 4 := by
  have hf_eq : f = fnOr (fnAnd (restrictBit f i false) (fnLit i false))
      (fnAnd (restrictBit f i true) (fnLit i true)) := shannon_expand_bit f i
  have hnf_eq : negInput f i = fnOr (fnAnd (restrictBit f i false) (fnLit i true))
      (fnAnd (restrictBit f i true) (fnLit i false)) := by
    rw [shannon_expand_bit (negInput f i) i, restrictBit_negInput, restrictBit_negInput]
    funext x; simp [fnOr, Bool.or_comm]
  have h1 : μ.val f ≤ μ.val (fnAnd (restrictBit f i false) (fnLit i false)) +
      μ.val (fnAnd (restrictBit f i true) (fnLit i true)) := by
    conv_lhs => rw [hf_eq]
    exact μ.or_le _ _
  have h2 : μ.val (negInput f i) ≤ μ.val (fnAnd (restrictBit f i false) (fnLit i true)) +
      μ.val (fnAnd (restrictBit f i true) (fnLit i false)) := by
    conv_lhs => rw [hnf_eq]
    exact μ.or_le _ _
  have hb0 := μ.branch_le (restrictBit f i false) i
  have hb1 := μ.branch_le (restrictBit f i true) i
  linarith

/-- Symmetric branching program complexity measure (`Definition 5.1`): invariant under negating
any input variable `i : Fin n`. -/
def IsSymmetricBPMeasure {n : Nat} (μ : BPMeasure n) : Prop :=
  ∀ (f : BoolFn n) (i : Fin n), μ.val f ≤ μ.val (negInput f i)

/-- **Lemma 5.2 (`[RZ21-E4]` Explicit `+ 2` Constant):**
For every `n ≥ 1`, every symmetric `BPMeasure n`, and every Boolean function `f : BoolFn n`,
`μ.val f ≤ 2 * (dAvg f + 2)`. -/
theorem symmetric_bp_measure_le_dAvg {n : Nat} (hn : 1 ≤ n) (μ : BPMeasure n)
    (hSym : IsSymmetricBPMeasure μ) (f : BoolFn n) :
    μ.val f ≤ 2 * (dAvg f + 2) := by
  have hind : ∀ (k : Nat) (S : Finset (Fin n)) (g : BoolFn n),
      S.card ≤ k → DependsOnlyOn g S → μ.val g ≤ 2 * (dAvg g + 2) := by
    intro k
    induction k with
    | zero =>
        intro S g hk hdep
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst hS0
        have hc := eq_const_of_dependsOnlyOn_empty hdep
        have hnn : 0 ≤ dAvg g := dAvg_nonneg g
        rcases hc with rfl | rfl
        · linarith [(bpMeasure_const_le_four hn μ).1]
        · linarith [(bpMeasure_const_le_four hn μ).2]
    | succ k ih =>
        intro S g hk hdep
        rcases dAvg_split_on hdep with ⟨hc, _, hd0⟩ | ⟨i, hiS, _, hdep0, hdep1, _, hd_eq⟩
        · rw [hd0]
          rcases hc with rfl | rfl
          · linarith [(bpMeasure_const_le_four hn μ).1]
          · linarith [(bpMeasure_const_le_four hn μ).2]
        · have hk' : (S.erase i).card ≤ k := by
            have hc := Finset.card_erase_lt_of_mem hiS
            omega
          have ih0 := ih (S.erase i) (restrictBit g i false) hk' hdep0
          have ih1 := ih (S.erase i) (restrictBit g i true) hk' hdep1
          have hpair := bpMeasure_pair_negInput_le μ g i
          have hsym := hSym g i
          rw [hd_eq]
          linarith
  exact hind n Finset.univ f (by simp) (dependsOnlyOn_univ f)


end PNP.RZ21FarkasAmortizedDualityTheorem
