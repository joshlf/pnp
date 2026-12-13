/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Volkov08BlockHittingFamilyCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Ring

/-!
# Volkov08 Non-Constructive Monotone Reachability Depth Upper Bound (`(1/2 + ε)(log₂ n)²`)

Mechanizes `Statement 4`, its `Corollary`, and `Theorem 1` of:

- **S. A. Volkov**, *Improved Monotone Circuit Depth Upper Bound for Directed Graph Reachability*,
  `https://arxiv.org/abs/0809.3614` (`arXiv:0809.3614v1`, Sept. 22, 2008):

1. **Probabilistic Matrix Counting (`Section 1`, `Statement 4` & `Corollary`):**
   - Over the finite uniform matrix space `Fin m → Fin s → Fin n` (`n ^ (m * s)` matrices), any
     submatrix `(M, D)` with `|M| = ⌈m * d / l⌉` rows avoiding `|D| = d` columns has exact count
     `(n - d) ^ (s * |M|) * n ^ (s * (m - |M|))`.
   - Under `0 < n, m, l`, `1 ≤ d ≤ n`, and Volkov's inequality
     `d * m * ln m / l + d * ln n < s * m * d² / (n * l)` (handling both `d ≤ l` via
     `(Nat.choose m k : ℝ) ≤ m ^ k`, `1 - d / n ≤ Real.exp (-d / n)`, and `m * d / l ≤ k`, and
     the vacuous `l < d` branch), at least one matrix avoids every `(M, D)` bad event and thus
     defines a `BlockHittingFamily n m s l d` (`blockHittingFamily_statement4`), yielding
     `statement4_corollary` for `m = n`, `1 ≤ l < n`, `1 ≤ d ≤ n`, `2 * n * ln n / d < s`.
2. **Stage Parameter Schedule & Recursive Chain Construction (`Section 2`, `Theorem 1`):**
   - Sets `K = Nat.log 2 n`, `r = Nat.sqrt K`, `d = 2 ^ r`, `q = 2 * K + 5` (for `K ≥ 64`, where
     `q ≤ 2 * (r + 1)² + 3 ≤ 2 ^ r = d` and `q - 3 = 2 * K + 2 > 2 * Real.log n`), and stages
     `l_i = l / d ^ i`, `n_i = (n * q ^ i) / d ^ i` (`0 ≤ i ≤ k := Nat.log d l`), preserving
     integer floor slack `n_{i+1} - 2 > 2 * n_i * Real.log n_i / d` for every `i < k`.
3. **Asymptotic `(1/2 + ε)(log₂ n)²` & Concrete Savitch Improvement (`Section 3`):**
   - Proves `volkov_theorem1_depth_ub` (`log₂ n * log₂ l - (1/2)(log₂ l)² + ε (log₂ n)²`),
     `volkov_theorem1_stConn_ub` (both `MonotoneCircuit` DAG depth and unfolded `MonoFormula` depth
     at `(1/2 + ε)(log₂ n)²`), and `volkov_beats_savitch_concrete` proving
     `circuitDepth C < Nat.clog 2 n * (Nat.clog 2 n + 1)` unconditionally for all `n ≥ 2 ^ 256`.
-/

set_option autoImplicit false

namespace PNP.Volkov08MonotoneReachDepthTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.MonotoneNCHierarchyCore
  (ComputesMonoFn circuitDepth circuitToMonoFormula circuitToMonoFormula_eval
    circuitToMonoFormula_depth_le)
open PNP.STConnMonotoneKWGameCore (stConnFn)
open PNP.Volkov08BlockHittingFamilyCore

/-! ## Section 1: Finite Uniform Matrix Counting, `Statement 4`, and `Corollary` -/

/-- Elementary binomial upper bound `(Nat.choose r k : ℝ) ≤ (r : ℝ) ^ k`. -/
theorem choose_le_pow (r k : Nat) : (Nat.choose r k : ℝ) ≤ (r : ℝ) ^ k := by
  have hk_nat : Nat.choose r k ≤ r ^ k := by
    cases k with
    | zero => simp
    | succ k' =>
        have hfac : 1 ≤ (k' + 1).factorial := Nat.factorial_pos (k' + 1)
        have hdesc : Nat.choose r (k' + 1) * (k' + 1).factorial ≤ r ^ (k' + 1) := by
          rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow r (k' + 1)
        calc Nat.choose r (k' + 1)
            ≤ Nat.choose r (k' + 1) * (k' + 1).factorial := Nat.le_mul_of_pos_right _ hfac
          _ ≤ r ^ (k' + 1) := hdesc
  exact_mod_cast hk_nat

/-- Bad matrix set `badMatrices M D`: matrices `X : Fin m → Fin s → Fin n` whose rows in `M`
avoid all vertices in `D`. -/
def badMatrices {m s n : Nat} (M : Finset (Fin m)) (D : Finset (Fin n)) :
    Finset (Fin m → Fin s → Fin n) :=
  (Finset.univ : Finset (Fin m → Fin s → Fin n)).filter fun X =>
    ∀ i ∈ M, ∀ j : Fin s, X i j ∉ D

/-- Exact cardinality of `badMatrices M D`: `(n - |D|) ^ (s * |M|) * n ^ (s * (m - |M|))`. -/
theorem badMatrices_card {m s n : Nat} (M : Finset (Fin m)) (D : Finset (Fin n)) :
    (badMatrices (m := m) (s := s) (n := n) M D).card =
      (n - D.card) ^ (s * M.card) * n ^ (s * (m - M.card)) := by
  classical
  let SubM := { X : Fin m → Fin s → Fin n // ∀ i ∈ M, ∀ j : Fin s, X i j ∉ D }
  let ProdT :=
    ({ i : Fin m // i ∈ M } → Fin s → { v : Fin n // v ∉ D }) ×
    ({ i : Fin m // i ∉ M } → Fin s → Fin n)
  have e : SubM ≃ ProdT :=
    { toFun := fun X => (fun i j => ⟨X.1 i.1 j, X.2 i.1 i.2 j⟩, fun i j => X.1 i.1 j)
      invFun := fun p =>
        ⟨fun i j => if hi : i ∈ M then (p.1 ⟨i, hi⟩ j).1 else p.2 ⟨i, hi⟩ j,
         fun i hi j => by simp only [hi, ↓reduceDIte]; exact (p.1 ⟨i, hi⟩ j).2⟩
      left_inv := fun X => by
        apply Subtype.ext
        funext i j
        by_cases hi : i ∈ M <;> simp [hi]
      right_inv := fun p => by
        ext1
        · funext i j; simp [i.2]
        · funext i j; simp [i.2] }
  have hcard_coe : (badMatrices (m := m) (s := s) (n := n) M D).card = Fintype.card SubM := by
    rw [← Fintype.card_coe (badMatrices M D)]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun X => ⟨X.1, (Finset.mem_filter.mp X.2).2⟩
        invFun := fun X => ⟨X.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hD : Fintype.card { v : Fin n // v ∉ D } = n - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hM1 : Fintype.card { i : Fin m // i ∈ M } = M.card := Fintype.card_coe M
  have hM2 : Fintype.card { i : Fin m // i ∉ M } = m - M.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcard_coe, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, hD, hM1, hM2]
  rw [← pow_mul, ← pow_mul]

/-- Convert any matrix `X : Fin m → Fin s → Fin n` into a collection of row subsets `S_i ⊆ Fin n`
each of cardinality `≤ s`. -/
def matrixRowSets {m s n : Nat} (X : Fin m → Fin s → Fin n) : Fin m → Finset (Fin n) :=
  fun i => (Finset.univ : Finset (Fin s)).image (X i)

/-- Every row subset of `matrixRowSets X` has cardinality `≤ s`. -/
theorem matrixRowSets_card_le {m s n : Nat} (X : Fin m → Fin s → Fin n) (i : Fin m) :
    (matrixRowSets X i).card ≤ s := by
  calc (matrixRowSets X i).card
      ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
    _ = s := Fintype.card_fin s

/-- Core finite counting inequality backing `Statement 4` for `2 ≤ n`, `1 ≤ d < n`, `1 ≤ k ≤ m`,
`m * d ≤ l * k`, and `0 < l, m, s`. -/
theorem statement4_count_lt {n m s l d k : Nat} (hn : 2 ≤ n) (hm : 0 < m) (hl : 0 < l)
    (hd : 1 ≤ d) (hdn : d < n) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmdlk : m * d ≤ l * k)
    (hvolk : (d : ℝ) * (m : ℝ) * Real.log (m : ℝ) / (l : ℝ) + (d : ℝ) * Real.log (n : ℝ) <
      (s : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 / ((n : ℝ) * (l : ℝ))) :
    ((Nat.choose m k * Nat.choose n d * ((n - d) ^ (s * k) * n ^ (s * (m - k))) : Nat) : ℝ) <
      (n : ℝ) ^ (m * s) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hx_le_k : (m : ℝ) * (d : ℝ) / (l : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hlR, mul_comm (k : ℝ)]
    exact_mod_cast hmdlk
  have hlog_neg :
      (k : ℝ) * Real.log (m : ℝ) + (d : ℝ) * Real.log (n : ℝ) -
        ((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ) < 0 := by
    set x : ℝ := (m : ℝ) * (d : ℝ) / (l : ℝ)
    have hx_pos : 0 < x := by positivity
    have hv' : x * Real.log (m : ℝ) + (d : ℝ) * Real.log (n : ℝ) <
        ((s : ℝ) * (d : ℝ) / (n : ℝ)) * x := by
      have h1 : x * Real.log (m : ℝ) = (d : ℝ) * (m : ℝ) * Real.log (m : ℝ) / (l : ℝ) := by
        dsimp only [x]; ring
      have h2 : ((s : ℝ) * (d : ℝ) / (n : ℝ)) * x =
          (s : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 / ((n : ℝ) * (l : ℝ)) := by
        dsimp only [x]; ring
      linarith
    have hxm : x * Real.log (m : ℝ) < ((s : ℝ) * (d : ℝ) / (n : ℝ)) * x := by
      have : 0 < (d : ℝ) * Real.log (n : ℝ) := mul_pos hdR hlogn_pos
      linarith
    have hdiff_neg : Real.log (m : ℝ) - (s : ℝ) * (d : ℝ) / (n : ℝ) < 0 := by
      nlinarith
    have hkx_nonneg : 0 ≤ (k : ℝ) - x := sub_nonneg.mpr hx_le_k
    have hprod_le : ((k : ℝ) - x) * (Real.log (m : ℝ) - (s : ℝ) * (d : ℝ) / (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hkx_nonneg hdiff_neg.le
    have hcast_sk : ((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ) =
        (k : ℝ) * ((s : ℝ) * (d : ℝ) / (n : ℝ)) := by
      push_cast; ring
    rw [hcast_sk]
    nlinarith
  have hexp_lt :
      Real.exp ((k : ℝ) * Real.log (m : ℝ) + (d : ℝ) * Real.log (n : ℝ) -
        ((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr hlog_neg
  have hcm : (Nat.choose m k : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (m : ℝ)) := by
    calc (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k := choose_le_pow m k
      _ = (m : ℝ) ^ (k : ℝ) := (Real.rpow_natCast (m : ℝ) k).symm
      _ = Real.exp (Real.log (m : ℝ) * (k : ℝ)) := Real.rpow_def_of_pos hmR _
      _ = Real.exp ((k : ℝ) * Real.log (m : ℝ)) := by rw [mul_comm]
  have hcn : (Nat.choose n d : ℝ) ≤ Real.exp ((d : ℝ) * Real.log (n : ℝ)) := by
    calc (Nat.choose n d : ℝ) ≤ (n : ℝ) ^ d := choose_le_pow n d
      _ = (n : ℝ) ^ (d : ℝ) := (Real.rpow_natCast (n : ℝ) d).symm
      _ = Real.exp (Real.log (n : ℝ) * (d : ℝ)) := Real.rpow_def_of_pos hnR _
      _ = Real.exp ((d : ℝ) * Real.log (n : ℝ)) := by rw [mul_comm]
  have hbase_nn : 0 ≤ ((n - d : Nat) : ℝ) / (n : ℝ) := by positivity
  have hbase_exp : ((n - d : Nat) : ℝ) / (n : ℝ) ≤ Real.exp (-(d : ℝ) / (n : ℝ)) := by
    have hsub : ((n - d : Nat) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hdn)
    have hratio : ((n - d : Nat) : ℝ) / (n : ℝ) = 1 - (d : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']
    rw [hratio]
    have hadd := Real.add_one_le_exp (-(d : ℝ) / (n : ℝ))
    have heq : -(d : ℝ) / (n : ℝ) = -((d : ℝ) / (n : ℝ)) := neg_div _ _
    linarith
  have hpow_exp :
      (((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k) ≤
        Real.exp (-(((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ))) := by
    calc (((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k)
        ≤ (Real.exp (-(d : ℝ) / (n : ℝ))) ^ (s * k) :=
          pow_le_pow_left₀ hbase_nn hbase_exp (s * k)
      _ = Real.exp (((s * k : Nat) : ℝ) * (-(d : ℝ) / (n : ℝ))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ))) := by
          congr 1; ring
  have hratio_lt :
      (Nat.choose m k : ℝ) * (Nat.choose n d : ℝ) * (((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k) <
        1 := by
    have hmul1 :
        (Nat.choose m k : ℝ) * (Nat.choose n d : ℝ) ≤
          Real.exp ((k : ℝ) * Real.log (m : ℝ)) * Real.exp ((d : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul hcm hcn (by positivity) (Real.exp_pos _).le
    have hmul2 :
        (Nat.choose m k : ℝ) * (Nat.choose n d : ℝ) *
            (((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k) ≤
          (Real.exp ((k : ℝ) * Real.log (m : ℝ)) * Real.exp ((d : ℝ) * Real.log (n : ℝ))) *
            Real.exp (-(((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ))) :=
      mul_le_mul hmul1 hpow_exp (by positivity) (by positivity)
    rw [← Real.exp_add, ← Real.exp_add] at hmul2
    have heq :
        (k : ℝ) * Real.log (m : ℝ) + (d : ℝ) * Real.log (n : ℝ) +
            -(((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ)) =
          (k : ℝ) * Real.log (m : ℝ) + (d : ℝ) * Real.log (n : ℝ) -
            ((s * k : Nat) : ℝ) * (d : ℝ) / (n : ℝ) := by
      ring
    rw [heq] at hmul2
    exact lt_of_le_of_lt hmul2 hexp_lt
  have hdiv_eq :
      (((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k) * (n : ℝ) ^ (s * k) =
        ((n - d : Nat) : ℝ) ^ (s * k) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hnR.ne')]
  have hexp_sum : s * k + s * (m - k) = m * s := by
    have : k + (m - k) = m := Nat.add_sub_cancel' hkm
    calc s * k + s * (m - k) = s * (k + (m - k)) := by rw [Nat.mul_add]
      _ = s * m := by rw [this]
      _ = m * s := Nat.mul_comm s m
  have hpow_tot : (n : ℝ) ^ (s * k) * (n : ℝ) ^ (s * (m - k)) = (n : ℝ) ^ (m * s) := by
    rw [← pow_add, hexp_sum]
  have hn_pos_tot : 0 < (n : ℝ) ^ (m * s) := by positivity
  calc ((Nat.choose m k * Nat.choose n d * ((n - d) ^ (s * k) * n ^ (s * (m - k))) : Nat) : ℝ)
      = (Nat.choose m k : ℝ) * (Nat.choose n d : ℝ) *
          ((((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k) * (n : ℝ) ^ (s * k) *
            (n : ℝ) ^ (s * (m - k))) := by
        push_cast; rw [hdiv_eq]
    _ = ((Nat.choose m k : ℝ) * (Nat.choose n d : ℝ) *
            (((n - d : Nat) : ℝ) / (n : ℝ)) ^ (s * k)) * (n : ℝ) ^ (m * s) := by
        rw [← hpow_tot]; ring
    _ < 1 * (n : ℝ) ^ (m * s) := mul_lt_mul_of_pos_right hratio_lt hn_pos_tot
    _ = (n : ℝ) ^ (m * s) := one_mul _

/-- **`Statement 4` (Volkov08):** If `0 < n`, `0 < m`, `0 < l`, `1 ≤ d ≤ n`, and
`(d * m * ln m) / l + d * ln n < (s * m * d²) / (n * l)`, then there exists an
`(n, m, s, l, d)`-block hitting family `BlockHittingFamily n m s l d`. -/
theorem blockHittingFamily_statement4 {n m s l d : Nat} (hn : 0 < n) (hm : 0 < m)
    (hl : 0 < l) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hvolk : (d : ℝ) * (m : ℝ) * Real.log (m : ℝ) / (l : ℝ) + (d : ℝ) * Real.log (n : ℝ) <
      (s : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 / ((n : ℝ) * (l : ℝ))) :
    Nonempty (BlockHittingFamily n m s l d) := by
  by_cases hdl : l < d
  · refine ⟨⟨matrixRowSets (fun (_ : Fin m) (_ : Fin s) => ⟨0, hn⟩),
      matrixRowSets_card_le _, fun A hA => ?_⟩⟩
    have hcard : A.card ≤ m := by simpa using Finset.card_le_univ A
    have hlm : l * A.card ≤ l * m := Nat.mul_le_mul_left l hcard
    have hlt : l * m < m * d := by
      rw [Nat.mul_comm l m]
      exact Nat.mul_lt_mul_of_pos_left hdl hm
    omega
  · have hdle : d ≤ l := Nat.le_of_not_lt hdl
    let k := (m * d + l - 1) / l
    have hk1 : 1 ≤ k := by
      dsimp only [k]
      rw [Nat.le_div_iff_mul_le hl, Nat.one_mul]
      have : 1 ≤ m * d := Nat.mul_pos hm hd
      omega
    have hmdlk : m * d ≤ l * k := by
      dsimp only [k]
      have hdiv := Nat.lt_div_mul_add (a := m * d + l - 1) hl
      have hmul : (m * d + l - 1) / l * l = l * ((m * d + l - 1) / l) := Nat.mul_comm _ _
      omega
    have hkm : k ≤ m := by
      dsimp only [k]
      rw [Nat.div_le_iff_le_mul_add_pred hl]
      have hmd : m * d ≤ m * l := Nat.mul_le_mul_left m hdle
      rw [Nat.mul_comm m l] at hmd
      omega
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      subst hs_eq
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hm)
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hn)
      have hlhs_nn :
          0 ≤ (d : ℝ) * (m : ℝ) * Real.log (m : ℝ) / (l : ℝ) + (d : ℝ) * Real.log (n : ℝ) := by
        positivity
      simp only [Nat.cast_zero, zero_mul, zero_div] at hvolk
      linarith
    have hgood_exists :
        ∃ X : Fin m → Fin s → Fin n,
          ∀ A : Finset (Fin m), m * d ≤ l * A.card →
            n + 1 ≤ (A.biUnion (matrixRowSets X)).card + d := by
      by_cases hdeqn : d = n
      · refine ⟨fun _ _ => ⟨0, hn⟩, fun A hA => ?_⟩
        have hpos_m : 0 < A.card := by
          have h1 : 1 ≤ m * d := Nat.mul_pos hm hd
          by_contra h0
          have hc0 : A.card = 0 := by omega
          rw [hc0, Nat.mul_zero] at hA
          omega
        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos_m
        have hmem_zero :
            (⟨0, hn⟩ : Fin n) ∈ A.biUnion (matrixRowSets (fun _ _ => ⟨0, hn⟩)) :=
          Finset.mem_biUnion.mpr ⟨i0, hi0, Finset.mem_image.mpr
            ⟨⟨0, hs1⟩, Finset.mem_univ _, rfl⟩⟩
        have hcard1 : 1 ≤ (A.biUnion (matrixRowSets (fun _ _ => ⟨0, hn⟩))).card :=
          Finset.card_pos.mpr ⟨⟨0, hn⟩, hmem_zero⟩
        omega
      · have hdn_lt : d < n := Nat.lt_of_le_of_ne hdn hdeqn
        have hn2 : 2 ≤ n := by omega
        classical
        let rowChoices := (Finset.univ : Finset (Fin m)).powersetCard k
        let colChoices := (Finset.univ : Finset (Fin n)).powersetCard d
        let badTotal : Finset (Fin m → Fin s → Fin n) :=
          rowChoices.biUnion fun M => colChoices.biUnion fun D => badMatrices M D
        have hbad_card :
            badTotal.card ≤
              Nat.choose m k * Nat.choose n d *
                ((n - d) ^ (s * k) * n ^ (s * (m - k))) := by
          calc badTotal.card
              ≤ ∑ M ∈ rowChoices, (colChoices.biUnion fun D => badMatrices M D).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ M ∈ rowChoices, ∑ D ∈ colChoices, (badMatrices M D).card := by
                refine Finset.sum_le_sum fun M _ => Finset.card_biUnion_le
            _ = ∑ M ∈ rowChoices, ∑ D ∈ colChoices,
                  (n - d) ^ (s * k) * n ^ (s * (m - k)) := by
                refine Finset.sum_congr rfl fun M hM => Finset.sum_congr rfl fun D hD => ?_
                have hMc : M.card = k := (Finset.mem_powersetCard.mp hM).2
                have hDc : D.card = d := (Finset.mem_powersetCard.mp hD).2
                rw [badMatrices_card, hMc, hDc]
            _ = rowChoices.card * (colChoices.card * ((n - d) ^ (s * k) * n ^ (s * (m - k)))) := by
                simp only [Finset.sum_const, smul_eq_mul]
            _ = Nat.choose m k * Nat.choose n d *
                  ((n - d) ^ (s * k) * n ^ (s * (m - k))) := by
                dsimp only [rowChoices, colChoices]
                rw [Finset.card_powersetCard, Finset.card_powersetCard,
                  Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
                  Nat.mul_assoc]
        have hlt_R :
            ((Nat.choose m k * Nat.choose n d * ((n - d) ^ (s * k) * n ^ (s * (m - k))) : Nat) :
                ℝ) < (n : ℝ) ^ (m * s) :=
          statement4_count_lt hn2 hm hl hd hdn_lt hk1 hkm hmdlk hvolk
        have hlt_nat :
            badTotal.card < (Finset.univ : Finset (Fin m → Fin s → Fin n)).card := by
          have hcard_univ :
              (Finset.univ : Finset (Fin m → Fin s → Fin n)).card = n ^ (m * s) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm s m]
          rw [hcard_univ]
          have hbound_nat :
              Nat.choose m k * Nat.choose n d * ((n - d) ^ (s * k) * n ^ (s * (m - k))) <
                n ^ (m * s) := by
            exact_mod_cast hlt_R
          exact lt_of_le_of_lt hbad_card hbound_nat
        obtain ⟨X, _, hX_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
        refine ⟨X, fun A hA => ?_⟩
        by_contra hlt_cov
        have hk_le_A : k ≤ A.card := by
          have hlt_mul : m * d + l - 1 < (A.card + 1) * l := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm A.card l]
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hl).mpr hlt_mul)
        obtain ⟨M, hMA, hMcard⟩ := Finset.exists_subset_card_eq hk_le_A
        have hM_cov : (M.biUnion (matrixRowSets X)).card ≤ (A.biUnion (matrixRowSets X)).card :=
          Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hMA)
        have hrem_ge : d ≤ ((Finset.univ : Finset (Fin n)) \ M.biUnion (matrixRowSets X)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          omega
        obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hrem_ge
        have hX_mem : X ∈ badTotal := by
          refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, hMcard⟩, Finset.mem_biUnion.mpr
            ⟨D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi j hmemD => ?_⟩⟩⟩
          have hmemU : X i j ∈ M.biUnion (matrixRowSets X) :=
            Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
          exact (Finset.mem_sdiff.mp (hDsub hmemD)).2 hmemU
        exact hX_not hX_mem
    obtain ⟨X, hX⟩ := hgood_exists
    exact ⟨⟨matrixRowSets X, matrixRowSets_card_le X, hX⟩⟩

/-- **`Statement 4` Corollary (Volkov08):** For `m = n`, `1 ≤ l < n`, `1 ≤ d ≤ n`, and
`s > 2 * n * ln n / d`, there exists an `(n, n, s, l, d)`-block hitting family. -/
theorem statement4_corollary {n s l d : Nat} (hl : 1 ≤ l) (hln : l < n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hs : 2 * (n : ℝ) * Real.log (n : ℝ) / (d : ℝ) < (s : ℝ)) :
    Nonempty (BlockHittingFamily n n s l d) := by
  have hn : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hl_lt_nR : (l : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hln
  have hlhs :
      (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (l : ℝ) + (d : ℝ) * Real.log (n : ℝ) <
        2 * (n : ℝ) * (d : ℝ) * Real.log (n : ℝ) / (l : ℝ) := by
    have h1 : (d : ℝ) * Real.log (n : ℝ) < (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (l : ℝ) := by
      rw [lt_div_iff₀ hlR]
      have hmul : (d : ℝ) * Real.log (n : ℝ) * (l : ℝ) < (d : ℝ) * Real.log (n : ℝ) * (n : ℝ) :=
        mul_lt_mul_of_pos_left hl_lt_nR (mul_pos hdR hlog_pos)
      have heq1 : (d : ℝ) * Real.log (n : ℝ) * (n : ℝ) =
          (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring
      linarith
    have heq2 : 2 * (n : ℝ) * (d : ℝ) * Real.log (n : ℝ) / (l : ℝ) =
        (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (l : ℝ) +
        (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (l : ℝ) := by ring
    linarith
  have hrhs :
      2 * (n : ℝ) * (d : ℝ) * Real.log (n : ℝ) / (l : ℝ) <
        (s : ℝ) * (n : ℝ) * (d : ℝ) ^ 2 / ((n : ℝ) * (l : ℝ)) := by
    have hmul : (2 * (n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) * ((d : ℝ) ^ 2 / (l : ℝ)) <
        (s : ℝ) * ((d : ℝ) ^ 2 / (l : ℝ)) :=
      mul_lt_mul_of_pos_right hs (by positivity)
    have h_l_eq : (2 * (n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) * ((d : ℝ) ^ 2 / (l : ℝ)) =
        2 * (n : ℝ) * (d : ℝ) * Real.log (n : ℝ) / (l : ℝ) := by
      field_simp [hdR.ne', hlR.ne']
    have h_r_eq : (s : ℝ) * ((d : ℝ) ^ 2 / (l : ℝ)) =
        (s : ℝ) * (n : ℝ) * (d : ℝ) ^ 2 / ((n : ℝ) * (l : ℝ)) := by
      field_simp [hnR.ne', hlR.ne']
    rw [← h_l_eq, ← h_r_eq]
    exact hmul
  exact blockHittingFamily_statement4 hn hn hl hd hdn (lt_trans hlhs hrhs)

/-! ## Section 2: Stage Parameter Schedule, Floor Invariants, & `Theorem 1` Circuit Chain -/

/-- Binary log floor `K = Nat.log 2 n`. -/
def thm1K (n : Nat) : Nat := Nat.log 2 n

/-- Root scale `r = Nat.sqrt (Nat.log 2 n)`. -/
def thm1R (n : Nat) : Nat := Nat.sqrt (thm1K n)

/-- Step stride `d = 2 ^ r`. -/
def thm1D (n : Nat) : Nat := 2 ^ (thm1R n)

/-- Integer surrogate `q = 2 * K + 5` strictly satisfying `q - 3 > 2 * Real.log n`. -/
def thm1Q (n : Nat) : Nat := 2 * thm1K n + 5

/-- Stage vertex count `n_i = (n * q^i) / d^i`. -/
def thm1StageN (n q d i : Nat) : Nat := (n * q ^ i) / d ^ i

/-- Stage path-length promise bound `l_i = l / d^i`. -/
def thm1StageL (l d i : Nat) : Nat := l / d ^ i

/-- Core arithmetic domination: for every `r ≥ 8`, `2 * (r + 1)^2 + 3 ≤ 2 ^ r`. -/
theorem two_mul_sq_add_three_le_pow {r : Nat} (hr : 8 ≤ r) :
    2 * (r + 1) ^ 2 + 3 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
      by_cases hk : 8 ≤ k
      · have ih' := ih hk
        have hstep : 4 * k + 6 ≤ 2 * (k + 1) ^ 2 + 3 := by nlinarith
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
        have hid : 2 * (k + 1 + 1) ^ 2 + 3 = (2 * (k + 1) ^ 2 + 3) + (4 * k + 6) := by ring
        omega
      · have hk8 : k = 7 := by omega
        subst hk8
        decide

/-- When `64 ≤ thm1K n`, `8 ≤ thm1R n`, `256 ≤ thm1D n`, `133 ≤ thm1Q n`, and `thm1Q n ≤ thm1D n`. -/
theorem thm1_params_bounds {n : Nat} (hK : 64 ≤ thm1K n) :
    8 ≤ thm1R n ∧ 256 ≤ thm1D n ∧ 133 ≤ thm1Q n ∧ thm1Q n ≤ thm1D n := by
  have hr8 : 8 ≤ thm1R n := by
    dsimp only [thm1R]
    exact Nat.le_sqrt.mpr (by omega)
  have hd256 : 256 ≤ thm1D n := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ thm1R n := Nat.pow_le_pow_right (by decide) hr8
  have hq133 : 133 ≤ thm1Q n := by dsimp only [thm1Q]; omega
  have hK_lt : thm1K n < (thm1R n + 1) ^ 2 := by
    dsimp only [thm1R]
    rw [Nat.pow_two]
    exact Nat.lt_succ_sqrt (thm1K n)
  have hq_le_d : thm1Q n ≤ thm1D n := by
    dsimp only [thm1Q, thm1D]
    have hpow := two_mul_sq_add_three_le_pow hr8
    omega
  exact ⟨hr8, hd256, hq133, hq_le_d⟩

/-- `Real.log 2 < 1` from `Real.log_two_lt_d9`. -/
theorem real_log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.log_two_lt_d9]

/-- `(1 : ℝ) / 2 < Real.log 2` from `Real.log_two_gt_d9`. -/
theorem half_lt_real_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Surrogate slack: for every `n ≥ 2`, `2 * Real.log n < thm1Q n - 3`. -/
theorem two_mul_real_log_lt_thm1Q_sub_three {n : Nat} (hn : 2 ≤ n) :
    2 * Real.log (n : ℝ) < ((thm1Q n - 3 : Nat) : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hn_lt : n < 2 ^ (thm1K n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hnR_lt : (n : ℝ) < (2 : ℝ) ^ (thm1K n + 1) := by exact_mod_cast hn_lt
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (thm1K n + 1)) :=
    Real.log_lt_log hnR_pos hnR_lt
  rw [Real.log_pow] at hlog
  have hlog_lt : Real.log (n : ℝ) < ((thm1K n + 1 : Nat) : ℝ) * 1 := by
    have hpow_pos : (0 : ℝ) < ((thm1K n + 1 : Nat) : ℝ) := by positivity
    have hmul := mul_lt_mul_of_pos_left real_log_two_lt_one hpow_pos
    push_cast at hmul hlog ⊢
    linarith
  have hq_eq : thm1Q n - 3 = 2 * (thm1K n + 1) := by dsimp only [thm1Q]; omega
  rw [hq_eq]
  push_cast at hlog_lt ⊢
  linarith

/-- Stage invariants for every `i ≤ Nat.log (thm1D n) l`: monotonicity `n_i ≤ n`,
non-degeneracy `2 ≤ n_i`, `1 ≤ l_i < n_i`, and integer division consistency. -/
theorem thm1_stage_inv {n l i : Nat} (_hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) (hi : i ≤ Nat.log (thm1D n) l) :
    thm1StageN n (thm1Q n) (thm1D n) i ≤ n ∧
    1 ≤ thm1StageL l (thm1D n) i ∧
    thm1StageL l (thm1D n) i < thm1StageN n (thm1Q n) (thm1D n) i ∧
    2 ≤ thm1StageN n (thm1Q n) (thm1D n) i := by
  obtain ⟨_, hd256, hq133, hqd⟩ := thm1_params_bounds hK
  have hd_gt1 : 1 < thm1D n := by omega
  have hdi_pos : 0 < thm1D n ^ i := Nat.pow_pos (by omega)
  have hqi_le_di : thm1Q n ^ i ≤ thm1D n ^ i := Nat.pow_le_pow_left hqd i
  have hni_le_n : thm1StageN n (thm1Q n) (thm1D n) i ≤ n := by
    dsimp only [thm1StageN]
    rw [Nat.div_le_iff_le_mul_add_pred hdi_pos]
    have hmul_n : n * thm1Q n ^ i ≤ n * thm1D n ^ i := Nat.mul_le_mul_left n hqi_le_di
    have hmul_n' : n * thm1Q n ^ i ≤ thm1D n ^ i * n := by
      rwa [Nat.mul_comm n (thm1D n ^ i)] at hmul_n
    omega
  have hdi_le_l : thm1D n ^ i ≤ l := by
    calc thm1D n ^ i ≤ thm1D n ^ Nat.log (thm1D n) l := Nat.pow_le_pow_right (by omega) hi
      _ ≤ l := Nat.pow_log_le_self (thm1D n) (by omega)
  have hli_pos : 1 ≤ thm1StageL l (thm1D n) i := by
    dsimp only [thm1StageL]
    exact (Nat.le_div_iff_mul_le hdi_pos).mpr (by simpa only [Nat.one_mul] using hdi_le_l)
  have hli_lt_ni : thm1StageL l (thm1D n) i < thm1StageN n (thm1Q n) (thm1D n) i := by
    dsimp only [thm1StageL, thm1StageN]
    cases i with
    | zero => simpa using hln
    | succ i' =>
        have hq2 : 2 ≤ thm1Q n ^ (i' + 1) := by
          calc 2 ≤ thm1Q n ^ 1 := by rw [Nat.pow_one]; omega
            _ ≤ thm1Q n ^ (i' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hl2 : 2 * l < n * thm1Q n ^ (i' + 1) := by
          calc 2 * l < 2 * n := Nat.mul_lt_mul_of_pos_left hln (by decide)
            _ = n * 2 := Nat.mul_comm 2 n
            _ ≤ n * thm1Q n ^ (i' + 1) := Nat.mul_le_mul_left n hq2
        have hl2_div : 2 * (l / thm1D n ^ (i' + 1)) ≤ (2 * l) / thm1D n ^ (i' + 1) := by
          rw [Nat.le_div_iff_mul_le hdi_pos]
          have h1 := Nat.div_mul_le_self l (thm1D n ^ (i' + 1))
          nlinarith
        have hlt_div : (2 * l) / thm1D n ^ (i' + 1) ≤ (n * thm1Q n ^ (i' + 1)) / thm1D n ^ (i' + 1) :=
          Nat.div_le_div_right (le_of_lt hl2)
        have : 1 ≤ l / thm1D n ^ (i' + 1) := by
          exact (Nat.le_div_iff_mul_le hdi_pos).mpr (by simpa only [Nat.one_mul] using hdi_le_l)
        omega
  exact ⟨hni_le_n, hli_pos, hli_lt_ni, by omega⟩

/-- One-step `Statement 4` corollary verification for stage `i < Nat.log (thm1D n) l`. -/
theorem thm1_step_params {n l i : Nat} (hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) (hi : i < Nat.log (thm1D n) l) :
    let d := thm1D n
    let q := thm1Q n
    let n_i := thm1StageN n q d i
    let n_next := thm1StageN n q d (i + 1)
    let l_i := thm1StageL l d i
    d ≤ l_i ∧ d ≤ n_i ∧ 2 ≤ n_next ∧
    2 * (n_i : ℝ) * Real.log (n_i : ℝ) / (d : ℝ) < ((n_next - 2 : Nat) : ℝ) := by
  obtain ⟨_, hd256, hq133, hqd⟩ := thm1_params_bounds hK
  set d := thm1D n
  set q := thm1Q n
  set n_i := thm1StageN n q d i
  set n_next := thm1StageN n q d (i + 1)
  set l_i := thm1StageL l d i
  have hd_gt1 : 1 < d := by omega
  have hdi_pos : 0 < d ^ i := Nat.pow_pos (by omega)
  have hdi1_le_l : d ^ (i + 1) ≤ l := by
    calc d ^ (i + 1) ≤ d ^ Nat.log d l := Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hi)
      _ ≤ l := Nat.pow_log_le_self d (by omega)
  have hd_le_li : d ≤ l_i := by
    dsimp only [l_i, thm1StageL]
    rw [Nat.le_div_iff_mul_le hdi_pos]
    simpa only [Nat.pow_succ, Nat.mul_comm d (d ^ i)] using hdi1_le_l
  have inv_i := thm1_stage_inv hn hK hl hln (le_of_lt hi)
  have hni_le_n : n_i ≤ n := inv_i.1
  have hli_lt_ni : l_i < n_i := inv_i.2.2.1
  have hd_le_ni : d ≤ n_i := by omega
  have hmul_next : n_i * q ≤ d * n_next + d - 1 := by
    have h1 : n_i * d ^ i ≤ n * q ^ i := Nat.div_mul_le_self (n * q ^ i) (d ^ i)
    have h2 : n_i * q * d ^ i ≤ n * q ^ (i + 1) := by
      calc n_i * q * d ^ i = (n_i * d ^ i) * q := by ring
        _ ≤ (n * q ^ i) * q := Nat.mul_le_mul_right q h1
        _ = n * q ^ (i + 1) := by rw [Nat.pow_succ]; ring
    have hdi1_pos : 0 < d ^ (i + 1) := Nat.pow_pos (by omega)
    have hdiv_lt : n * q ^ (i + 1) < (n_next + 1) * d ^ (i + 1) := by
      dsimp only [n_next, thm1StageN]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add hdi1_pos
    have hlt_mul : n_i * q * d ^ i < (d * n_next + d) * d ^ i := by
      have : (n_next + 1) * d ^ (i + 1) = (d * n_next + d) * d ^ i := by
        rw [Nat.pow_succ]; ring
      omega
    have hlt_cancel : n_i * q < d * n_next + d := Nat.lt_of_mul_lt_mul_right hlt_mul
    omega
  have hn_next_ge2 : 2 ≤ n_next := by
    have hmul_133 : d * 133 ≤ n_i * q := Nat.mul_le_mul hd_le_ni hq133
    have hlt_dn : d * 1 < d * n_next := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_dn
  have hs_nat : n_i * (q - 3) < d * (n_next - 2) := by
    have hq3 : n_i * (q - 3) + 3 * n_i = n_i * q := by
      rw [Nat.mul_sub, Nat.mul_comm 3 n_i, Nat.sub_add_cancel (Nat.mul_le_mul_left n_i (by omega))]
    have hd2 : d * (n_next - 2) + 2 * d = d * n_next := by
      rw [Nat.mul_sub, Nat.mul_comm 2 d, Nat.sub_add_cancel (Nat.mul_le_mul_left d hn_next_ge2)]
    omega
  have hs_real : 2 * (n_i : ℝ) * Real.log (n_i : ℝ) / (d : ℝ) < ((n_next - 2 : Nat) : ℝ) := by
    have hni_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlog_le : Real.log (n_i : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hni_pos (by exact_mod_cast hni_le_n)
    have hq_slack := two_mul_real_log_lt_thm1Q_sub_three hn
    have hq_slack' : 2 * Real.log (n_i : ℝ) < ((q - 3 : Nat) : ℝ) := by linarith
    have hmul1 : (n_i : ℝ) * (2 * Real.log (n_i : ℝ)) < (n_i : ℝ) * ((q - 3 : Nat) : ℝ) :=
      mul_lt_mul_of_pos_left hq_slack' hni_pos
    have hmul1' : 2 * (n_i : ℝ) * Real.log (n_i : ℝ) < (n_i : ℝ) * ((q - 3 : Nat) : ℝ) := by
      linarith [hmul1, show 2 * (n_i : ℝ) * Real.log (n_i : ℝ) =
        (n_i : ℝ) * (2 * Real.log (n_i : ℝ)) by ring]
    have hs_real' : (n_i : ℝ) * ((q - 3 : Nat) : ℝ) < ((n_next - 2 : Nat) : ℝ) * (d : ℝ) := by
      have hs0 : (n_i : ℝ) * ((q - 3 : Nat) : ℝ) < (d : ℝ) * ((n_next - 2 : Nat) : ℝ) := by
        exact_mod_cast hs_nat
      linarith [hs0, show ((n_next - 2 : Nat) : ℝ) * (d : ℝ) =
        (d : ℝ) * ((n_next - 2 : Nat) : ℝ) by ring]
    rw [div_lt_iff₀ hdR_pos]
    exact hmul1'.trans hs_real'
  exact ⟨hd_le_li, hd_le_ni, hn_next_ge2, hs_real⟩

/-- Recursive depth accumulator for the `Theorem 1` chain over remaining steps `rem`. -/
def thm1RemDepth (n l i rem : Nat) : Nat :=
  match rem with
  | 0 => Nat.clog 2 (thm1StageL l (thm1D n) i) *
      (Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1)
  | rem' + 1 =>
      Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) +
      Nat.clog 2 (2 * thm1D n) * (Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1) +
      thm1RemDepth n l (i + 1) rem'

/-- Transport a `MonotoneCircuit` across a graph-size equality while preserving well-formedness,
promise realization, and circuit depth. -/
def reachPromiseCircuitCast {n₁ n₂ l : Nat} (h : n₁ = n₂) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (C : MonotoneCircuit (n₁ * n₁)) (hWF : C.WellFormed)
    (hprom : RealizesReachPromise n₁ hn₁ l C.eval) :
    { C' : MonotoneCircuit (n₂ * n₂) //
      C'.WellFormed ∧ RealizesReachPromise n₂ hn₂ l C'.eval ∧ circuitDepth C' = circuitDepth C } := by
  subst h
  exact ⟨C, hWF, hprom, rfl⟩

/-- Recursive circuit chain realizing `Reach^p_{n_i, l_i}` across stages `i .. k`. -/
noncomputable def volkovChainCircuit (n l : Nat) (hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) :
    (i rem : Nat) → (hsum : i + rem = Nat.log (thm1D n) l) →
    { C : MonotoneCircuit (thm1StageN n (thm1Q n) (thm1D n) i *
        thm1StageN n (thm1Q n) (thm1D n) i) //
      C.WellFormed ∧
      RealizesReachPromise (thm1StageN n (thm1Q n) (thm1D n) i)
        (thm1_stage_inv hn hK hl hln (by omega)).2.2.2
        (thm1StageL l (thm1D n) i) C.eval ∧
      circuitDepth C ≤ thm1RemDepth n l i rem }
  | i, 0, hsum => by
      have hi_le : i ≤ Nat.log (thm1D n) l := by omega
      have inv_i := thm1_stage_inv hn hK hl hln hi_le
      have hspec := reachLeCircuit_spec (thm1StageN n (thm1Q n) (thm1D n) i) inv_i.2.2.2
        (thm1StageL l (thm1D n) i)
      exact ⟨reachLeCircuit (thm1StageN n (thm1Q n) (thm1D n) i) inv_i.2.2.2
        (thm1StageL l (thm1D n) i), hspec.1, hspec.2.2.1, hspec.2.2.2.1⟩
  | i, rem' + 1, hsum => by
      have hi_lt : i < Nat.log (thm1D n) l := by omega
      have inv_i := thm1_stage_inv hn hK hl hln (le_of_lt hi_lt)
      have inv_next := thm1_stage_inv hn hK hl hln (Nat.succ_le_of_lt hi_lt)
      have hstep := thm1_step_params hn hK hl hln hi_lt
      have hfam_ne : Nonempty (BlockHittingFamily (thm1StageN n (thm1Q n) (thm1D n) i)
          (thm1StageN n (thm1Q n) (thm1D n) i)
          (thm1StageN n (thm1Q n) (thm1D n) (i + 1) - 2)
          (thm1StageL l (thm1D n) i) (thm1D n)) :=
        statement4_corollary inv_i.2.1 inv_i.2.2.1
          (by obtain ⟨_, hd, _⟩ := thm1_params_bounds hK; omega) hstep.2.1 hstep.2.2.2
      let M := Classical.choice hfam_ne
      obtain ⟨C', hWF', hprom', hdep'⟩ :=
        volkovChainCircuit n l hn hK hl hln (i + 1) rem' (by omega)
      have hl_div : thm1StageL l (thm1D n) i / thm1D n = thm1StageL l (thm1D n) (i + 1) := by
        dsimp only [thm1StageL]
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hprom'_div :
          RealizesReachPromise (thm1StageN n (thm1Q n) (thm1D n) (i + 1))
            inv_next.2.2.2 (thm1StageL l (thm1D n) i / thm1D n) C'.eval := by
        rw [hl_div]
        exact hprom'
      have hs_eq : thm1StageN n (thm1Q n) (thm1D n) (i + 1) =
          (thm1StageN n (thm1Q n) (thm1D n) (i + 1) - 2) + 2 := by
        have := hstep.2.2.1; omega
      obtain ⟨C'_cast, hWF'_cast, hprom'_cast, hdep'_eq⟩ :=
        reachPromiseCircuitCast hs_eq inv_next.2.2.2 (by omega) C' hWF' hprom'_div
      have hstmt3 := blockHittingFamily_statement3 inv_i.2.2.2
        (by omega : 0 < thm1StageN n (thm1Q n) (thm1D n) i)
        (by obtain ⟨_, hd, _⟩ := thm1_params_bounds hK; omega) hstep.1 M C'_cast hWF'_cast hprom'_cast
      refine ⟨volkovStepCircuit inv_i.2.2.2 M C'_cast hWF'_cast,
        hstmt3.1, hstmt3.2.1, ?_⟩
      dsimp only [thm1RemDepth]
      have hdepth_step := hstmt3.2.2.1
      omega

/-- Stage-`0` equality `thm1StageN n q d 0 = n` and `thm1StageL l d 0 = l`. -/
@[simp] theorem thm1Stage_zero (n q d l : Nat) :
    thm1StageN n q d 0 = n ∧ thm1StageL l d 0 = l := by
  simp [thm1StageN, thm1StageL]

/-- Wrapper around `volkovChainCircuit` starting at stage `0`, transported cleanly to `n * n` wires. -/
noncomputable def volkovChainCircuitZero (n l : Nat) (hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) :
    { C : MonotoneCircuit (n * n) //
      C.WellFormed ∧
      RealizesReachPromise n hn l C.eval ∧
      circuitDepth C ≤ thm1RemDepth n l 0 (Nat.log (thm1D n) l) } :=
  let hc := volkovChainCircuit n l hn hK hl hln 0 (Nat.log (thm1D n) l) (Nat.zero_add _)
  let inv0 := thm1_stage_inv hn hK hl hln (Nat.zero_le _)
  let h0 := thm1Stage_zero n (thm1Q n) (thm1D n) l
  let res := reachPromiseCircuitCast h0.1 inv0.2.2.2 hn hc.1 hc.2.1
    (by simpa only [h0.2] using hc.2.2.1)
  ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2]; exact hc.2.2.2⟩

/-- Primary `Theorem 1` monotone circuit for any graph size `n ≥ 2` and promise length `l`.
Uses the `Theorem 1` recursive chain whenever `64 ≤ Nat.log 2 n` and `1 ≤ min l (n - 1)`,
and falls back to `reachLeCircuit` for small parameters. -/
noncomputable def volkovThm1Circuit (n : Nat) (hn : 2 ≤ n) (l : Nat) : MonotoneCircuit (n * n) :=
  let l' := min l (n - 1)
  if h : 64 ≤ thm1K n ∧ 1 ≤ l' then
    (volkovChainCircuitZero n l' hn h.1 h.2 (by dsimp only [l']; omega)).1
  else
    reachLeCircuit n hn l'

/-- Transport `RealizesReachPromise` across equality of path-length bounds. -/
theorem realizesReachPromise_congr_l {n l₁ l₂ : Nat} (hn : 2 ≤ n) (hl : l₁ = l₂)
    {f : Assignment (n * n) → Bool} (hf : RealizesReachPromise n hn l₁ f) :
    RealizesReachPromise n hn l₂ f := by
  subst hl
  exact hf

/-- Whenever `n - 1 ≤ l`, `RealizesReachPromise n hn (n - 1) f` implies `RealizesReachPromise n hn l f`. -/
theorem realizesReachPromise_of_ge_pred {n l : Nat} (hn : 2 ≤ n) (_hl : n - 1 ≤ l)
    {f : Assignment (n * n) → Bool} (hf : RealizesReachPromise n hn (n - 1) f) :
    RealizesReachPromise n hn l f := by
  refine ⟨fun z hz => hf.1 z ?_, hf.2⟩
  obtain ⟨len, A, _, _, hAinj, hA0, hAl, hAe⟩ := reachLeFn_exists_simple_path hn l z hz
  have hcard := Fintype.card_le_of_injective A hAinj
  have hlen_lt : len ≤ n - 1 := by
    have : len + 1 ≤ n := by simpa [Fintype.card_fin] using hcard
    omega
  have hr := PNP.STConnMonotoneKWGameCore.stConnBP_reachWithin_of_walk hn z len A hAe
  rw [hA0, hAl] at hr
  exact PNP.STConnMonotoneKWGameCore.monoBP_reachWithin_step_mono _ z hlen_lt _ _ hr

/-- Wait-free `RealizesReachPromise` wrapper around `volkovThm1Circuit`: valid for ALL `n ≥ 2`
and ALL `l`, and equal to `ComputesMonoFn` whenever `n - 1 ≤ l`. -/
theorem volkovThm1Circuit_correct (n : Nat) (hn : 2 ≤ n) (l : Nat) :
    (volkovThm1Circuit n hn l).WellFormed ∧
    RealizesReachPromise n hn l (volkovThm1Circuit n hn l).eval ∧
    (n - 1 ≤ l → ComputesMonoFn (volkovThm1Circuit n hn l) (stConnFn n hn)) := by
  let l' := min l (n - 1)
  have hprom_l' :
      (volkovThm1Circuit n hn l).WellFormed ∧
      RealizesReachPromise n hn l' (volkovThm1Circuit n hn l).eval := by
    dsimp only [volkovThm1Circuit]
    split
    · next h =>
        have hc := (volkovChainCircuitZero n l' hn h.1 h.2 (by dsimp only [l']; omega)).2
        exact ⟨hc.1, hc.2.1⟩
    · have hs := reachLeCircuit_spec n hn l'
      exact ⟨hs.1, hs.2.2.1⟩
  have hprom_l : RealizesReachPromise n hn l (volkovThm1Circuit n hn l).eval := by
    by_cases hle : l ≤ n - 1
    · have heq : l' = l := min_eq_left hle
      exact realizesReachPromise_congr_l hn heq hprom_l'.2
    · have hge : n - 1 ≤ l := by omega
      have heq : l' = n - 1 := min_eq_right hge
      exact realizesReachPromise_of_ge_pred hn hge
        (realizesReachPromise_congr_l hn heq hprom_l'.2)
  refine ⟨hprom_l'.1, hprom_l, fun hge => realizesReachPromise_to_computes hn hge _ hprom_l'.1 hprom_l⟩

/-! ## Section 3: Pure-`Nat` Depth Bounds, `(1/2 + ε)(log₂ n)²` Asymptotics, & Savitch Beat -/

/-- Exact `Nat.clog 2` bound for stage `j ≤ Nat.log (thm1D n) l`:
`Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) j) ≤ thm1K n + 1 + j * Nat.clog 2 (thm1Q n) - j * thm1R n`. -/
theorem thm1StageN_clog2_le {n l j : Nat} (_hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) (hj : j ≤ Nat.log (thm1D n) l) :
    Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) j) ≤
      thm1K n + 1 + j * Nat.clog 2 (thm1Q n) - j * thm1R n := by
  obtain ⟨hr8, _, _, _⟩ := thm1_params_bounds hK
  have hdi_le_l : thm1D n ^ j ≤ l := by
    calc thm1D n ^ j ≤ thm1D n ^ Nat.log (thm1D n) l := Nat.pow_le_pow_right (by omega) hj
      _ ≤ l := Nat.pow_log_le_self (thm1D n) (by omega)
  have hn_lt : n < 2 ^ (thm1K n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hjr_le_K : j * thm1R n ≤ thm1K n := by
    have hpow_lt : 2 ^ (j * thm1R n) < 2 ^ (thm1K n + 1) := by
      calc 2 ^ (j * thm1R n) = 2 ^ (thm1R n * j) := by rw [Nat.mul_comm]
        _ = (2 ^ thm1R n) ^ j := Nat.pow_mul 2 (thm1R n) j
        _ = thm1D n ^ j := rfl
        _ ≤ l := hdi_le_l
        _ < n := hln
        _ < 2 ^ (thm1K n + 1) := hn_lt
    have : j * thm1R n < thm1K n + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  have hq_le : thm1Q n ≤ 2 ^ Nat.clog 2 (thm1Q n) := Nat.le_pow_clog (by decide) _
  have hmul_lt :
      n * thm1Q n ^ j < 2 ^ (thm1K n + 1 + j * Nat.clog 2 (thm1Q n) - j * thm1R n) *
        thm1D n ^ j := by
    have hpow_eq :
        2 ^ (thm1K n + 1 + j * Nat.clog 2 (thm1Q n) - j * thm1R n) * thm1D n ^ j =
          2 ^ (thm1K n + 1) * (2 ^ Nat.clog 2 (thm1Q n)) ^ j := by
      dsimp only [thm1D]
      rw [← Nat.pow_mul 2 (thm1R n) j, Nat.mul_comm (thm1R n) j, ← Nat.pow_add,
        Nat.sub_add_cancel (by omega : j * thm1R n ≤ thm1K n + 1 + j * Nat.clog 2 (thm1Q n)),
        Nat.pow_add, Nat.mul_comm j (Nat.clog 2 (thm1Q n)), Nat.pow_mul]
    rw [hpow_eq]
    calc n * thm1Q n ^ j
        < 2 ^ (thm1K n + 1) * thm1Q n ^ j :=
          Nat.mul_lt_mul_of_pos_right hn_lt (Nat.pow_pos (by omega : 0 < thm1Q n))
      _ ≤ 2 ^ (thm1K n + 1) * (2 ^ Nat.clog 2 (thm1Q n)) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_le j)
  have hdiv_lt :
      thm1StageN n (thm1Q n) (thm1D n) j <
        2 ^ (thm1K n + 1 + j * Nat.clog 2 (thm1Q n) - j * thm1R n) := by
    dsimp only [thm1StageN]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (thm1D n ^ j)]; exact hmul_lt)
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hdiv_lt)

/-- Additive evaluation of the recursive stage sum `thm1RemDepth`:
defines `thm1SumSlack n k = ∑ j ∈ range k, (thm1K n + 2 + j * Nat.clog 2 (thm1Q n) - j * thm1R n)`
and proves both the exact algebraic identity `thm1SumSlack n k + thm1R n * (k * (k - 1) / 2) = ...`
and `thm1RemDepth n l 0 k ≤ (thm1R n + 2) * thm1SumSlack n k + thm1R n * (thm1K n + 2)`. -/
def thm1SumSlack (n k : Nat) : Nat :=
  (Finset.range k).sum fun j => thm1K n + 2 + j * Nat.clog 2 (thm1Q n) - j * thm1R n

/-- Closed-form additive identity for `thm1SumSlack n k` when `k * thm1R n ≤ thm1K n + thm1R n`. -/
theorem thm1SumSlack_identity {n k : Nat} (hk_bound : ∀ j < k, j * thm1R n ≤ thm1K n) :
    thm1SumSlack n k + thm1R n * (k * (k - 1) / 2) =
      k * (thm1K n + 2) + Nat.clog 2 (thm1Q n) * (k * (k - 1) / 2) := by
  induction k with
  | zero => simp [thm1SumSlack]
  | succ k ih =>
      have hk' := ih (fun j hj => hk_bound j (Nat.lt_succ_of_lt hj))
      have hk_term : k * thm1R n ≤ thm1K n := hk_bound k (Nat.lt_succ_self k)
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ k' =>
            have heven : 2 ∣ k' * (k' + 1) := by
              rcases Nat.even_or_odd k' with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact ⟨m * (k' + 1), by rw [hm]; ring⟩
              · exact ⟨k' * (m + 1), by rw [hm]; ring⟩
            have hdiv : (k' + 2) * (k' + 1) = k' * (k' + 1) + 2 * (k' + 1) := by ring
            have hmul_comm : (k' + 1) * k' = k' * (k' + 1) := Nat.mul_comm _ _
            rw [Nat.add_sub_cancel, hdiv, Nat.add_mul_div_left _ _ (by decide), hmul_comm]
      have hsub :
          thm1K n + 2 + k * Nat.clog 2 (thm1Q n) - k * thm1R n + k * thm1R n =
            thm1K n + 2 + k * Nat.clog 2 (thm1Q n) :=
        Nat.sub_add_cancel (by omega)
      dsimp only [thm1SumSlack] at hk' ⊢
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, htri, Nat.mul_add, Nat.mul_add]
      have h_assoc :
          (Finset.range k).sum (fun j => thm1K n + 2 + j * Nat.clog 2 (thm1Q n) - j * thm1R n) +
            (thm1K n + 2 + k * Nat.clog 2 (thm1Q n) - k * thm1R n) +
            (thm1R n * (k * (k - 1) / 2) + thm1R n * k) =
          ((Finset.range k).sum (fun j => thm1K n + 2 + j * Nat.clog 2 (thm1Q n) - j * thm1R n) +
            thm1R n * (k * (k - 1) / 2)) +
            ((thm1K n + 2 + k * Nat.clog 2 (thm1Q n) - k * thm1R n) + k * thm1R n) := by
        ring
      rw [h_assoc, hk', hsub]
      ring

/-- Upper bound on `thm1RemDepth n l i rem` in terms of the suffix sum of `(K + 2 + j * c_q - j * r)`. -/
theorem thm1RemDepth_le_suffix {n l : Nat} (hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) :
    ∀ (rem i : Nat), i + rem = Nat.log (thm1D n) l →
      thm1RemDepth n l i rem ≤
        (thm1R n + 2) *
          ((Finset.range rem).sum fun t =>
            thm1K n + 2 + (i + t) * Nat.clog 2 (thm1Q n) - (i + t) * thm1R n) +
          thm1R n * (thm1K n + 2)
  | 0, i, hi => by
      have hi_eq : i = Nat.log (thm1D n) l := by omega
      subst hi_eq
      dsimp only [thm1RemDepth]
      simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.zero_add]
      obtain ⟨hr8, _, _, _⟩ := thm1_params_bounds hK
      have hbase_lt : thm1StageL l (thm1D n) (Nat.log (thm1D n) l) < thm1D n := by
        dsimp only [thm1StageL]
        have hpos : 0 < thm1D n ^ Nat.log (thm1D n) l := Nat.pow_pos (by omega)
        have hlt : l < thm1D n ^ (Nat.log (thm1D n) l + 1) :=
          Nat.lt_pow_succ_log_self (by omega) l
        rw [Nat.pow_succ] at hlt
        exact Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hlt)
      have hcl_l : Nat.clog 2 (thm1StageL l (thm1D n) (Nat.log (thm1D n) l)) ≤ thm1R n := by
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hbase_lt)
      have inv_k := thm1_stage_inv hn hK hl hln (le_refl _)
      have hcl_n : Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) (Nat.log (thm1D n) l)) ≤
          thm1K n + 1 := by
        calc Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) (Nat.log (thm1D n) l))
            ≤ Nat.clog 2 n := Nat.clog_mono_right 2 inv_k.1
          _ ≤ thm1K n + 1 :=
              (Nat.clog_le_iff_le_pow (by decide)).mpr
                (le_of_lt (Nat.lt_pow_succ_log_self (by decide) n))
      exact Nat.mul_le_mul hcl_l (by omega)
  | rem + 1, i, hi => by
      have ih := thm1RemDepth_le_suffix hn hK hl hln rem (i + 1) (by omega)
      have hi_le : i ≤ Nat.log (thm1D n) l := by omega
      have hclog_nj := thm1StageN_clog2_le hn hK hl hln hi_le
      have hir_le_K : i * thm1R n ≤ thm1K n := by
        obtain ⟨_, _, _⟩ := thm1_params_bounds hK
        have hpow_lt : 2 ^ (i * thm1R n) < 2 ^ (thm1K n + 1) := by
          calc 2 ^ (i * thm1R n) = 2 ^ (thm1R n * i) := by rw [Nat.mul_comm]
            _ = (2 ^ thm1R n) ^ i := Nat.pow_mul 2 (thm1R n) i
            _ = thm1D n ^ i := rfl
            _ ≤ thm1D n ^ Nat.log (thm1D n) l :=
                Nat.pow_le_pow_right (by obtain ⟨_, hd, _⟩ := thm1_params_bounds hK; omega) hi_le
            _ ≤ l := Nat.pow_log_le_self _ (by obtain ⟨_, hd, _⟩ := thm1_params_bounds hK; omega)
            _ < n := hln
            _ < 2 ^ (thm1K n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        have : i * thm1R n < thm1K n + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
        omega
      have hclog_2d : Nat.clog 2 (2 * thm1D n) = thm1R n + 1 := by
        have hpow : 2 * thm1D n = 2 ^ (thm1R n + 1) := by
          dsimp only [thm1D]; rw [Nat.pow_succ]; ring
        rw [hpow, Nat.clog_pow _ _ (by decide)]
      dsimp only [thm1RemDepth]
      rw [hclog_2d]
      have hstep_le :
          Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) +
              (thm1R n + 1) * (Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1) ≤
            (thm1R n + 2) * (thm1K n + 2 + i * Nat.clog 2 (thm1Q n) - i * thm1R n) := by
        have h1 :
            Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) +
                (thm1R n + 1) * (Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1) ≤
              (thm1R n + 2) * (Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1) := by
          set x := Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i)
          have hid : (thm1R n + 2) * (x + 1) = (thm1R n + 1) * (x + 1) + (x + 1) := by ring
          omega
        have h2 :
            Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1 ≤
              thm1K n + 2 + i * Nat.clog 2 (thm1Q n) - i * thm1R n := by
          omega
        exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
      have hsum_succ :
          (Finset.range (rem + 1)).sum (fun t =>
            thm1K n + 2 + (i + t) * Nat.clog 2 (thm1Q n) - (i + t) * thm1R n) =
          (thm1K n + 2 + i * Nat.clog 2 (thm1Q n) - i * thm1R n) +
            (Finset.range rem).sum (fun t =>
              thm1K n + 2 + ((i + 1) + t) * Nat.clog 2 (thm1Q n) - ((i + 1) + t) * thm1R n) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [Nat.add_comm _ (thm1K n + 2 + i * Nat.clog 2 (thm1Q n) - i * thm1R n)]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show i + (t + 1) = i + 1 + t by omega]
      set term_i := thm1K n + 2 + i * Nat.clog 2 (thm1Q n) - i * thm1R n
      set S_rem := (Finset.range rem).sum fun t =>
        thm1K n + 2 + ((i + 1) + t) * Nat.clog 2 (thm1Q n) - ((i + 1) + t) * thm1R n
      calc Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) +
              (thm1R n + 1) * (Nat.clog 2 (thm1StageN n (thm1Q n) (thm1D n) i) + 1) +
              thm1RemDepth n l (i + 1) rem
          ≤ (thm1R n + 2) * term_i + ((thm1R n + 2) * S_rem + thm1R n * (thm1K n + 2)) :=
            Nat.add_le_add hstep_le ih
        _ = (thm1R n + 2) * (term_i + S_rem) + thm1R n * (thm1K n + 2) := by ring
        _ = (thm1R n + 2) *
              ((Finset.range (rem + 1)).sum fun t =>
                thm1K n + 2 + (i + t) * Nat.clog 2 (thm1Q n) - (i + t) * thm1R n) +
              thm1R n * (thm1K n + 2) := by
            rw [hsum_succ]

/-- Master pure-`Nat` depth upper bound for `volkovThm1Circuit n hn l` whenever
`64 ≤ thm1K n` and `1 ≤ l < n`. -/
theorem volkovThm1Circuit_nat_depth_le {n l : Nat} (hn : 2 ≤ n) (hK : 64 ≤ thm1K n)
    (hl : 1 ≤ l) (hln : l < n) :
    let k := Nat.log (thm1D n) l
    circuitDepth (volkovThm1Circuit n hn l) ≤
      (thm1R n + 2) * thm1SumSlack n k + thm1R n * (thm1K n + 2) ∧
    thm1SumSlack n k + thm1R n * (k * (k - 1) / 2) =
      k * (thm1K n + 2) + Nat.clog 2 (thm1Q n) * (k * (k - 1) / 2) := by
  let l' := min l (n - 1)
  have hl'eq : l' = l := min_eq_left (by omega)
  have hcond : 64 ≤ thm1K n ∧ 1 ≤ l' := ⟨hK, by rw [hl'eq]; exact hl⟩
  have hchain := (volkovChainCircuitZero n l' hn hcond.1 hcond.2 (by rw [hl'eq]; exact hln)).2.2.2
  have hcirc : volkovThm1Circuit n hn l =
      (volkovChainCircuitZero n l' hn hcond.1 hcond.2 (by rw [hl'eq]; exact hln)).1 := by
    dsimp only [volkovThm1Circuit]
    split
    · rfl
    · next hnot => exact False.elim (hnot hcond)
  have hsuf := thm1RemDepth_le_suffix hn hK hl hln (Nat.log (thm1D n) l) 0 (Nat.zero_add _)
  have hid :
      (Finset.range (Nat.log (thm1D n) l)).sum (fun t =>
          thm1K n + 2 + (0 + t) * Nat.clog 2 (thm1Q n) - (0 + t) * thm1R n) =
        thm1SumSlack n (Nat.log (thm1D n) l) := by
    dsimp only [thm1SumSlack]
    refine Finset.sum_congr rfl fun t _ => by simp only [Nat.zero_add]
  have hle_k : ∀ j < Nat.log (thm1D n) l, j * thm1R n ≤ thm1K n := by
    intro j hj
    have hpow_lt : 2 ^ (j * thm1R n) < 2 ^ (thm1K n + 1) := by
      calc 2 ^ (j * thm1R n) = 2 ^ (thm1R n * j) := by rw [Nat.mul_comm]
        _ = (2 ^ thm1R n) ^ j := Nat.pow_mul 2 (thm1R n) j
        _ = thm1D n ^ j := rfl
        _ ≤ thm1D n ^ Nat.log (thm1D n) l := by
            obtain ⟨_, hd256, _⟩ := thm1_params_bounds hK
            exact Nat.pow_le_pow_right (by omega) (le_of_lt hj)
        _ ≤ l := Nat.pow_log_le_self _ (by omega)
        _ < n := hln
        _ < 2 ^ (thm1K n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have : j * thm1R n < thm1K n + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  refine ⟨?_, thm1SumSlack_identity hle_k⟩
  have hstep : thm1RemDepth n l' 0 (Nat.log (thm1D n) l') ≤
      (thm1R n + 2) * thm1SumSlack n (Nat.log (thm1D n) l) + thm1R n * (thm1K n + 2) := by
    rw [hl'eq]
    rw [hid] at hsuf
    exact hsuf
  rw [hcirc]
  exact Nat.le_trans hchain hstep

/-- Pure algebraic quadratic inequality backing `volkov_beats_savitch_concrete` for all
`r ≥ 16`, `r * r ≤ K`, and `k * r ≤ K`. -/
theorem savitch_beat_quad_nat {r K k : Nat} (hr16 : 16 ≤ r) (hr_sq : r * r ≤ K)
    (hkr : k * r ≤ K) :
    4 * ((r + 2) * k * (K + 2) + r * (K + 2)) <
      4 * K * (K + 1) + (r + 2) * (r - 4) * (k * (k - 1)) := by
  by_cases hk1 : k + 3 ≤ r
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hk1
    have hA_le_K : (r + 2) * k + r + 6 ≤ K := by
      have hid : (r + 2) * k + r + 6 + s * (k + s + 5) = r * r := by
        rw [hs]
        ring
      omega
    set A := (r + 2) * k + r
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hA_le_K
    have hid2 :
        4 * K * (K + 1) =
          4 * ((r + 2) * k * (K + 2) + r * (K + 2)) +
            (20 * A + 4 * e * A + 4 * (e + 6) * (e + 7)) := by
      have hK_eq : K = e + (A + 6) := he
      rw [hK_eq]
      dsimp only [A]
      ring
    have hpos : 0 < 20 * A + 4 * e * A + 4 * (e + 6) * (e + 7) := by
      have : 168 ≤ 4 * (e + 6) * (e + 7) := by
        calc 168 = 4 * 6 * 7 := by decide
          _ ≤ 4 * (e + 6) * (e + 7) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
      omega
    omega
  · by_cases hk2 : k = r - 2
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr16
      have hk_eq : k = t + 14 := by omega
      have hkm1 : k - 1 = t + 13 := by omega
      have hr4 : t + 16 - 4 = t + 12 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hr_sq
      have hK_eq : K = e + (t + 16) * (t + 16) := he
      rw [hkm1, hk_eq, hr4, hK_eq]
      have hid :
          4 * (e + (t + 16) * (t + 16)) * (e + (t + 16) * (t + 16) + 1) +
              (t + 16 + 2) * (t + 12) * ((t + 14) * (t + 13)) =
            4 * ((t + 16 + 2) * (t + 14) * (e + (t + 16) * (t + 16) + 2) +
                (t + 16) * (e + (t + 16) * (t + 16) + 2)) +
              (25904 + 980 * e + 4 * e ^ 2 + 8596 * t + 124 * t * e +
                1028 * t ^ 2 + 4 * t ^ 2 * e + 53 * t ^ 3 + t ^ 4) := by
        ring
      omega
    · by_cases hk3 : k = r - 1
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr16
        have hk_eq : k = t + 15 := by omega
        have hkm1 : k - 1 = t + 14 := by omega
        have hr4 : t + 16 - 4 = t + 12 := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hr_sq
        have hK_eq : K = e + (t + 16) * (t + 16) := he
        rw [hkm1, hk_eq, hr4, hK_eq]
        have hid :
            4 * (e + (t + 16) * (t + 16)) * (e + (t + 16) * (t + 16) + 1) +
                (t + 16 + 2) * (t + 12) * ((t + 15) * (t + 14)) =
              4 * ((t + 16 + 2) * (t + 15) * (e + (t + 16) * (t + 16) + 2) +
                  (t + 16) * (e + (t + 16) * (t + 16) + 2)) +
                (13376 + 908 * e + 4 * e ^ 2 + 6532 * t + 120 * t * e +
                  916 * t ^ 2 + 4 * t ^ 2 * e + 51 * t ^ 3 + t ^ 4) := by
          ring
        omega
      · have hrk : r ≤ k := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr16
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : t + 16 ≤ k)
        have hkm1 : k - 1 = m + (t + 15) := by omega
        have hr4 : t + 16 - 4 = t + 12 := by omega
        have hk_mul : k * (t + 16) ≤ K := hkr
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hk_mul
        have hK_eq : K = d + (m + (t + 16)) * (t + 16) := by rw [hm] at hd; exact hd
        rw [hkm1, hm, hr4, hK_eq]
        have hid :
            4 * (d + (m + (t + 16)) * (t + 16)) * (d + (m + (t + 16)) * (t + 16) + 1) +
                (t + 16 + 2) * (t + 12) * ((m + (t + 16)) * (m + (t + 15))) =
              4 * ((t + 16 + 2) * (m + (t + 16)) * (d + (m + (t + 16)) * (t + 16) + 2) +
                  (t + 16) * (d + (m + (t + 16)) * (t + 16) + 2)) +
                (1280 + 836 * d + 4 * d ^ 2 + 1496 * m + 56 * m * d + 88 * m ^ 2 +
                  4528 * t + 116 * t * d + 718 * t * m + 4 * t * m * d + 22 * t * m ^ 2 +
                  806 * t ^ 2 + 4 * t ^ 2 * d + 71 * t ^ 2 * m + t ^ 2 * m ^ 2 +
                  49 * t ^ 3 + 2 * t ^ 3 * m + t ^ 4) := by
          ring
        omega

/-- Concrete `Nat` improvement over Savitch: for EVERY `n ≥ 2 ^ 256` and EVERY `l ≥ 1` (including
`l = n - 1` for full `stConnFn`), `volkovThm1Circuit n hn l` achieves strictly smaller monotone
circuit depth than Savitch's `Nat.clog 2 n * (Nat.clog 2 n + 1)` formula depth bound. -/
theorem volkov_beats_savitch_concrete {n : Nat} (hn : 2 ^ 256 ≤ n) (l : Nat) :
    (volkovThm1Circuit n (le_trans (by decide : 2 ≤ 2 ^ 256) hn) l).WellFormed ∧
    RealizesReachPromise n (le_trans (by decide : 2 ≤ 2 ^ 256) hn) l
      (volkovThm1Circuit n (le_trans (by decide : 2 ≤ 2 ^ 256) hn) l).eval ∧
    circuitDepth (volkovThm1Circuit n (le_trans (by decide : 2 ≤ 2 ^ 256) hn) l) <
      Nat.clog 2 n * (Nat.clog 2 n + 1) := by
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 256) hn
  have hK256 : 256 ≤ thm1K n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have hK64 : 64 ≤ thm1K n := by omega
  have hcorr := volkovThm1Circuit_correct n hn2 l
  refine ⟨hcorr.1, hcorr.2.1, ?_⟩
  let l' := min l (n - 1)
  by_cases hl0 : l' = 0
  · have hcirc_eq : volkovThm1Circuit n hn2 l = reachLeCircuit n hn2 l' := by
      dsimp only [volkovThm1Circuit]
      split
      · next h => exfalso; omega
      · rfl
    rw [hcirc_eq]
    have hdep := (reachLeCircuit_spec n hn2 l').2.2.2.1
    rw [hl0] at hdep ⊢
    have hcl0 : Nat.clog 2 0 = 0 := by decide
    rw [hcl0, Nat.zero_mul] at hdep
    have hcln : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hc0 : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [hc0] at hle
      omega
    have hmul1 : 1 ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) :=
      Nat.mul_pos hcln (Nat.succ_pos _)
    exact Nat.lt_of_le_of_lt hdep hmul1
  · have hl1 : 1 ≤ l' := by omega
    have hln : l' < n := by dsimp only [l']; omega
    have hvolk := volkovThm1Circuit_nat_depth_le hn2 hK64 hl1 hln
    have heq_circ : volkovThm1Circuit n hn2 l = volkovThm1Circuit n hn2 l' := by
      have hmin : min l (n - 1) = min l' (n - 1) := (min_eq_left (min_le_right _ _)).symm
      have hfn : ∀ a b : Nat, a = b → ∀ (ha : a < n) (hb : b < n),
          (if h : 64 ≤ thm1K n ∧ 1 ≤ a then (volkovChainCircuitZero n a hn2 h.1 h.2 ha).1
            else reachLeCircuit n hn2 a) =
          (if h : 64 ≤ thm1K n ∧ 1 ≤ b then (volkovChainCircuitZero n b hn2 h.1 h.2 hb).1
            else reachLeCircuit n hn2 b) := by
        intro a b hab _ _; subst hab; rfl
      exact hfn (min l (n - 1)) (min l' (n - 1)) hmin (by omega) (by dsimp only [l']; omega)
    rw [heq_circ]
    set K := thm1K n
    set r := thm1R n
    set k := Nat.log (thm1D n) l'
    set cq := Nat.clog 2 (thm1Q n)
    have hr16 : 16 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr_sq : r * r ≤ K := Nat.sqrt_le K
    have hK_le_clog : K ≤ Nat.clog 2 n := by
      by_contra hlt
      have hcl_lt : Nat.clog 2 n < K := by omega
      have hle_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      have hpow_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : 2 ^ Nat.clog 2 n < 2 ^ K :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hcl_lt
      omega
    have hcq_bound : 2 * cq ≤ r + 4 := by
      have hc8 : 8 ≤ r / 2 := by omega
      have hpow8 := two_mul_sq_add_three_le_pow hc8
      have hstep1 : r + 1 ≤ 2 * (r / 2 + 1) := by omega
      have hsq1 : (r + 1) ^ 2 ≤ 4 * (r / 2 + 1) ^ 2 := by
        calc (r + 1) ^ 2 ≤ (2 * (r / 2 + 1)) ^ 2 := Nat.pow_le_pow_left hstep1 2
          _ = 4 * (r / 2 + 1) ^ 2 := by ring
      have hK_sq : K ≤ (r + 1) ^ 2 - 1 := by
        have hlt : K < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (thm1K n)
        rw [Nat.pow_two]
        omega
      have hq_le_pow : thm1Q n ≤ 2 ^ (r / 2 + 2) := by
        dsimp only [thm1Q]
        calc 2 * K + 5 ≤ 2 * ((r + 1) ^ 2 - 1) + 5 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hK_sq) 5
          _ ≤ 2 * (r + 1) ^ 2 + 3 := by
              have hsq_pos : 1 ≤ (r + 1) ^ 2 := Nat.pow_pos (by omega)
              omega
          _ ≤ 2 * (4 * (r / 2 + 1) ^ 2) + 3 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsq1) 3
          _ ≤ 4 * (2 * (r / 2 + 1) ^ 2 + 3) := by omega
          _ ≤ 4 * 2 ^ (r / 2) := Nat.mul_le_mul_left 4 hpow8
          _ = 2 ^ (r / 2 + 2) := by rw [Nat.pow_add]; ring
      have hcq_le : cq ≤ r / 2 + 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr hq_le_pow
      omega
    have hkr_le_K : k * r ≤ K := by
      have hpow_lt : 2 ^ (k * r) < 2 ^ (K + 1) := by
        calc 2 ^ (k * r) = 2 ^ (r * k) := by rw [Nat.mul_comm]
          _ = (2 ^ r) ^ k := Nat.pow_mul 2 r k
          _ = thm1D n ^ k := rfl
          _ ≤ l' := Nat.pow_log_le_self _ (by omega)
          _ < n := hln
          _ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have : k * r < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      omega
    have hslack := hvolk.2
    have hdep_le := hvolk.1
    change thm1SumSlack n k + r * (k * (k - 1) / 2) =
      k * (K + 2) + cq * (k * (k - 1) / 2) at hslack
    have htri_2 : k * (k - 1) = 2 * (k * (k - 1) / 2) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv : 2 ∣ k * (k - 1) := ⟨m * (k - 1), by rw [hm]; ring⟩
        exact (Nat.mul_div_cancel' hdiv).symm
      · have hdiv : 2 ∣ k * (k - 1) := ⟨k * m, by rw [hm, Nat.add_sub_cancel]; ring⟩
        exact (Nat.mul_div_cancel' hdiv).symm
    have h_S_bound :
        4 * thm1SumSlack n k + (r - 4) * (k * (k - 1)) ≤ 4 * k * (K + 2) := by
      have h1 :
          4 * thm1SumSlack n k + 4 * r * (k * (k - 1) / 2) =
            4 * k * (K + 2) + 4 * cq * (k * (k - 1) / 2) := by
        calc 4 * thm1SumSlack n k + 4 * r * (k * (k - 1) / 2)
            = 4 * (thm1SumSlack n k + r * (k * (k - 1) / 2)) := by ring
          _ = 4 * (k * (K + 2) + cq * (k * (k - 1) / 2)) := by rw [hslack]
          _ = 4 * k * (K + 2) + 4 * cq * (k * (k - 1) / 2) := by ring
      have h2 :
          4 * r * (k * (k - 1) / 2) = (2 * r) * (k * (k - 1)) := by
        calc 4 * r * (k * (k - 1) / 2) = r * (2 * (k * (k - 1) / 2)) * 2 := by ring
          _ = r * (k * (k - 1)) * 2 := by rw [← htri_2]
          _ = (2 * r) * (k * (k - 1)) := by ring
      have h3 :
          4 * cq * (k * (k - 1) / 2) = (2 * cq) * (k * (k - 1)) := by
        calc 4 * cq * (k * (k - 1) / 2) = cq * (2 * (k * (k - 1) / 2)) * 2 := by ring
          _ = cq * (k * (k - 1)) * 2 := by rw [← htri_2]
          _ = (2 * cq) * (k * (k - 1)) := by ring
      rw [h2, h3] at h1
      have h4 : (r - 4) * (k * (k - 1)) + (2 * cq) * (k * (k - 1)) ≤ (2 * r) * (k * (k - 1)) := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h_mul_bound :
        4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) + (r + 2) * (r - 4) * (k * (k - 1)) ≤
          4 * ((r + 2) * k * (K + 2) + r * (K + 2)) := by
      have hstep1 := Nat.mul_le_mul_left (r + 2) h_S_bound
      have h_id1 :
          (r + 2) * (4 * thm1SumSlack n k + (r - 4) * (k * (k - 1))) + 4 * (r * (K + 2)) =
            4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) +
              (r + 2) * (r - 4) * (k * (k - 1)) := by
        ring
      have h_id2 :
          (r + 2) * (4 * k * (K + 2)) + 4 * (r * (K + 2)) =
            4 * ((r + 2) * k * (K + 2) + r * (K + 2)) := by
        ring
      calc 4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) + (r + 2) * (r - 4) * (k * (k - 1))
          = (r + 2) * (4 * thm1SumSlack n k + (r - 4) * (k * (k - 1))) + 4 * (r * (K + 2)) :=
            h_id1.symm
        _ ≤ (r + 2) * (4 * k * (K + 2)) + 4 * (r * (K + 2)) :=
            Nat.add_le_add_right hstep1 _
        _ = 4 * ((r + 2) * k * (K + 2) + r * (K + 2)) := h_id2
    have h_quad := savitch_beat_quad_nat hr16 hr_sq hkr_le_K
    have h_K_lt : 4 * circuitDepth (volkovThm1Circuit n hn2 l') < 4 * (K * (K + 1)) := by
      have h4d : 4 * circuitDepth (volkovThm1Circuit n hn2 l') ≤
          4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) := Nat.mul_le_mul_left 4 hdep_le
      have h_quad' :
          4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) + (r + 2) * (r - 4) * (k * (k - 1)) <
            4 * (K * (K + 1)) + (r + 2) * (r - 4) * (k * (k - 1)) := by
        calc 4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) + (r + 2) * (r - 4) * (k * (k - 1))
            ≤ 4 * ((r + 2) * k * (K + 2) + r * (K + 2)) := h_mul_bound
          _ < 4 * K * (K + 1) + (r + 2) * (r - 4) * (k * (k - 1)) := h_quad
          _ = 4 * (K * (K + 1)) + (r + 2) * (r - 4) * (k * (k - 1)) := by rw [Nat.mul_assoc]
      have h_lt_rhs : 4 * ((r + 2) * thm1SumSlack n k + r * (K + 2)) < 4 * (K * (K + 1)) :=
        Nat.lt_of_add_lt_add_right h_quad'
      exact Nat.lt_of_le_of_lt h4d h_lt_rhs
    have hK_le : K * (K + 1) ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) :=
      Nat.mul_le_mul hK_le_clog (Nat.add_le_add_right hK_le_clog 1)
    exact (Nat.lt_of_mul_lt_mul_left h_K_lt).trans_le hK_le

/-- Elementary polynomial-over-exponential domination from `Real.sum_le_exp_of_nonneg`:
for any integer degree `p` and multiplier `C ≥ 1`, there exists `R₀` such that for all `r ≥ R₀`,
`C * (r : ℝ) ^ p ≤ (2 : ℝ) ^ r`. -/
theorem pow_le_two_pow_of_ge (C p : Nat) (_hC : 1 ≤ C) :
    ∃ R₀ : Nat, 8 ≤ R₀ ∧ ∀ r ≥ R₀, (C : ℝ) * (r : ℝ) ^ p ≤ (2 : ℝ) ^ r := by
  let B : Nat := C * 2 ^ (p + 1) * (p + 1).factorial
  refine ⟨max 8 B, le_max_left _ _, fun r hr => ?_⟩
  have hrB : B ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have : 8 ≤ r := le_trans (le_max_left _ _) hr
    exact_mod_cast (by omega : 0 < r)
  have hx_nn : 0 ≤ (r : ℝ) * Real.log 2 := mul_nonneg hrpos.le (le_of_lt (lt_trans (by norm_num) half_lt_real_log_two))
  have hsum := Real.sum_le_exp_of_nonneg hx_nn (p + 2)
  have hmem : p + 1 ∈ Finset.range (p + 2) := Finset.mem_range.mpr (Nat.lt_succ_self (p + 1))
  have hsingle :
      ((r : ℝ) * Real.log 2) ^ (p + 1) / ((p + 1).factorial : ℝ) ≤
        ∑ i ∈ Finset.range (p + 2), ((r : ℝ) * Real.log 2) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => ((r : ℝ) * Real.log 2) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
  have hexp_eq : Real.exp ((r : ℝ) * Real.log 2) = (2 : ℝ) ^ r := by
    calc Real.exp ((r : ℝ) * Real.log 2) = ((2 : ℝ) ^ (r : ℝ)) := by
          rw [mul_comm]; exact (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (r : ℝ)).symm
      _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
  have hterm : ((r : ℝ) * Real.log 2) ^ (p + 1) / ((p + 1).factorial : ℝ) ≤ (2 : ℝ) ^ r :=
    hsingle.trans (hsum.trans_eq hexp_eq)
  have hhalf : ((1 : ℝ) / 2) ^ (p + 1) * (r : ℝ) ^ (p + 1) ≤ ((r : ℝ) * Real.log 2) ^ (p + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [half_lt_real_log_two]) (p + 1)
  have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hB_le : (C : ℝ) * (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hrB
  have hstep :
      (C : ℝ) * (r : ℝ) ^ p ≤ ((1 : ℝ) / 2) ^ (p + 1) * (r : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, pow_succ (r : ℝ) p]
    have hpow2 : (2 : ℝ) ^ (p + 1) * ((1 : ℝ) / 2) ^ (p + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (C : ℝ) * (r : ℝ) ^ p * ((p + 1).factorial : ℝ)
        = ((C : ℝ) * (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ)) *
            (((1 : ℝ) / 2) ^ (p + 1) * (r : ℝ) ^ p) := by
          calc (C : ℝ) * (r : ℝ) ^ p * ((p + 1).factorial : ℝ)
              = ((C : ℝ) * ((p + 1).factorial : ℝ) * (r : ℝ) ^ p) * 1 := by ring
            _ = ((C : ℝ) * ((p + 1).factorial : ℝ) * (r : ℝ) ^ p) *
                  ((2 : ℝ) ^ (p + 1) * ((1 : ℝ) / 2) ^ (p + 1)) := by rw [hpow2]
            _ = _ := by ring
      _ ≤ (r : ℝ) * (((1 : ℝ) / 2) ^ (p + 1) * (r : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_right hB_le (by positivity)
      _ = ((1 : ℝ) / 2) ^ (p + 1) * ((r : ℝ) ^ p * (r : ℝ)) := by ring
  exact hstep.trans (div_le_div_of_nonneg_right hhalf hfac_pos.le |>.trans hterm)

/-- Asymptotic small-o control: for every integer multiplier `C ≥ 1`, there exists `R₀ ≥ 8` such
that for every `n` with `R₀ ≤ thm1R n`, `C * Nat.clog 2 (thm1Q n) ≤ thm1R n + C`. -/
theorem exists_root_cq_ratio_lt (C : Nat) (hC : 1 ≤ C) :
    ∃ R₀ : Nat, 8 ≤ R₀ ∧ ∀ {n : Nat}, R₀ ≤ thm1R n →
      C * Nat.clog 2 (thm1Q n) ≤ thm1R n + C := by
  obtain ⟨R₀, hR8, hdom⟩ := pow_le_two_pow_of_ge (4 ^ C) (2 * C) (Nat.one_le_pow C 4 (by decide))
  refine ⟨R₀, hR8, fun {n} hr => ?_⟩
  have hr8 : 8 ≤ thm1R n := le_trans hR8 hr
  have hK_lt : thm1K n < (thm1R n + 1) ^ 2 := by
    dsimp only [thm1R]
    rw [Nat.pow_two]
    exact Nat.lt_succ_sqrt (thm1K n)
  have hq_le : thm1Q n ≤ 4 * (thm1R n) ^ 2 := by
    dsimp only [thm1Q]
    have h1 : 2 * thm1K n + 5 ≤ 2 * (thm1R n + 1) ^ 2 + 3 := by omega
    have h2 : 2 * (thm1R n + 1) ^ 2 + 3 ≤ 4 * (thm1R n) ^ 2 := by nlinarith
    exact le_trans h1 h2
  have hqC_le : (thm1Q n) ^ C ≤ 2 ^ (thm1R n) := by
    have hR : ((thm1Q n : ℝ)) ^ C ≤ (4 : ℝ) ^ C * ((thm1R n : ℝ)) ^ (2 * C) := by
      calc ((thm1Q n : ℝ)) ^ C
          ≤ (4 * ((thm1R n : ℝ)) ^ 2) ^ C :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq_le) C
        _ = (4 : ℝ) ^ C * ((thm1R n : ℝ)) ^ (2 * C) := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm 2 C]
    have hR2 := hdom (thm1R n) hr
    have hfinR : ((thm1Q n : ℝ)) ^ C ≤ (2 : ℝ) ^ (thm1R n) := by
      have : ((4 ^ C : Nat) : ℝ) = (4 : ℝ) ^ C := by push_cast; rfl
      rw [this] at hR2
      exact hR.trans hR2
    exact_mod_cast hfinR
  set cq := Nat.clog 2 (thm1Q n)
  cases hcq : cq with
  | zero => omega
  | succ cq' =>
      have hpow_lt : 2 ^ cq' < thm1Q n := by
        by_contra hle
        have hge : thm1Q n ≤ 2 ^ cq' := Nat.le_of_not_lt hle
        have hcq_le : cq ≤ cq' := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
        omega
      have hlt_tot : 2 ^ (C * cq') < 2 ^ (thm1R n) := by
        calc 2 ^ (C * cq') = 2 ^ (cq' * C) := by rw [Nat.mul_comm]
          _ = (2 ^ cq') ^ C := Nat.pow_mul 2 cq' C
          _ < (thm1Q n) ^ C := Nat.pow_lt_pow_left hpow_lt (by omega)
          _ ≤ 2 ^ (thm1R n) := hqC_le
      have hlt_exp : C * cq' < thm1R n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_tot
      have : C * (cq' + 1) = C * cq' + C := by ring
      omega

/-- **`Theorem 1` (Volkov08):** For every `ε > 0`, there exists `N₀ ≥ 2 ^ 64` such that for every
`n ≥ N₀` and every `1 ≤ l < n`, `volkovThm1Circuit n hn l` realizes `Reach^p_{n, l}` in monotone
circuit depth `≤ Real.logb 2 n * Real.logb 2 l - (1 / 2) * (Real.logb 2 l) ^ 2 + ε * (Real.logb 2 n) ^ 2`. -/
theorem volkov_theorem1_depth_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : Nat, 2 ^ 64 ≤ N₀ ∧ ∀ (n l : Nat) (hn : 2 ≤ n), N₀ ≤ n → 1 ≤ l → l < n →
      (volkovThm1Circuit n hn l).WellFormed ∧
      RealizesReachPromise n hn l (volkovThm1Circuit n hn l).eval ∧
      (circuitDepth (volkovThm1Circuit n hn l) : ℝ) ≤
        Real.logb 2 (n : ℝ) * Real.logb 2 (l : ℝ) -
          (1 / 2 : ℝ) * (Real.logb 2 (l : ℝ)) ^ 2 +
          ε * (Real.logb 2 (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC1, hCε⟩ : ∃ C : Nat, 1 ≤ C ∧ (20 : ℝ) / (C : ℝ) < ε := by
    obtain ⟨C, hC⟩ := exists_nat_gt ((20 : ℝ) / ε)
    refine ⟨max C 1, le_max_right _ _, ?_⟩
    have hCR : (20 : ℝ) / ε < (max C 1 : Nat) := lt_of_lt_of_le hC (by exact_mod_cast le_max_left C 1)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hCR
    linarith
  obtain ⟨R₀, hR8, hcq_bound⟩ := exists_root_cq_ratio_lt C hC1
  let R₁ := max R₀ (max 8 (20 * C))
  let N₀ := 2 ^ (R₁ ^ 2)
  have hR₁8 : 8 ≤ R₁ := le_trans (le_max_left _ _) (le_max_right R₀ _)
  have h64_R₁ : 64 ≤ R₁ ^ 2 := by
    calc 64 = 8 ^ 2 := by decide
      _ ≤ R₁ ^ 2 := Nat.pow_le_pow_left hR₁8 2
  have hN0_ge64 : 2 ^ 64 ≤ N₀ := Nat.pow_le_pow_right (by decide) h64_R₁
  refine ⟨N₀, hN0_ge64, fun n l hn hnN0 hl hln => ?_⟩
  have hcorr := volkovThm1Circuit_correct n hn l
  refine ⟨hcorr.1, hcorr.2.1, ?_⟩
  have hK_ge : R₁ ^ 2 ≤ thm1K n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hnN0
  have hr_ge : R₁ ≤ thm1R n :=
    Nat.le_sqrt.mpr (by rwa [← Nat.pow_two])
  have hr_ge0 : R₀ ≤ thm1R n := le_trans (le_max_left _ _) hr_ge
  have hK64 : 64 ≤ thm1K n := le_trans h64_R₁ hK_ge
  have hvolk := volkovThm1Circuit_nat_depth_le hn hK64 hl hln
  set K := thm1K n
  set r := thm1R n
  set k := Nat.log (thm1D n) l
  set cq := Nat.clog 2 (thm1Q n)
  have hcq_C := hcq_bound hr_ge0
  have htri_div : ((k * (k - 1) / 2 : Nat) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    cases k with
    | zero => simp
    | succ k' =>
        have hdiv : 2 ∣ (k' + 1) * k' := by
          rcases Nat.even_or_odd k' with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact ⟨(k' + 1) * m, by rw [hm]; ring⟩
          · exact ⟨(m + 1) * k', by rw [hm]; ring⟩
        have hcast : ((2 * ((k' + 1) * k' / 2) : Nat) : ℝ) = (((k' + 1) * k' : Nat) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdiv
        push_cast at hcast ⊢
        linarith
  have hslack_R :
      (thm1SumSlack n k : ℝ) =
        (k : ℝ) * ((K : ℝ) + 2) + ((cq : ℝ) - (r : ℝ)) * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
    have hnat : (thm1SumSlack n k : ℝ) + (r : ℝ) * ((k * (k - 1) / 2 : Nat) : ℝ) =
        (k : ℝ) * ((K : ℝ) + 2) + (cq : ℝ) * ((k * (k - 1) / 2 : Nat) : ℝ) := by
      exact_mod_cast hvolk.2
    rw [htri_div] at hnat
    linarith
  have hdep_R :
      (circuitDepth (volkovThm1Circuit n hn l) : ℝ) ≤
        ((r : ℝ) + 2) * (thm1SumSlack n k : ℝ) + (r : ℝ) * ((K : ℝ) + 2) := by
    exact_mod_cast hvolk.1
  have hr20C : (20 : ℝ) * (C : ℝ) ≤ (r : ℝ) := by
    have h1 : 20 * C ≤ R₁ := le_trans (le_max_right _ _) (le_max_right R₀ _)
    exact_mod_cast le_trans h1 hr_ge
  have hr8 : (8 : ℝ) ≤ (r : ℝ) := by
    have h1 : 8 ≤ R₁ := le_trans (le_max_left _ _) (le_max_right R₀ _)
    exact_mod_cast le_trans h1 hr_ge
  have hr_sq : (r : ℝ) ^ 2 ≤ (K : ℝ) := by
    dsimp only [r, thm1R]
    rw [sq]
    exact_mod_cast Nat.sqrt_le K
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := by omega
    exact Nat.cast_pos.mpr this
  have hL0_le_logb_l : (k : ℝ) * (r : ℝ) ≤ Real.logb 2 (l : ℝ) := by
    have hpow : (2 : ℝ) ^ ((k * r : Nat) : ℝ) ≤ (l : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ (k * r) ≤ l := by
        calc 2 ^ (k * r) = 2 ^ (r * k) := by rw [Nat.mul_comm]
          _ = (2 ^ r) ^ k := Nat.pow_mul 2 r k
          _ = thm1D n ^ k := rfl
          _ ≤ l := Nat.pow_log_le_self _ (by omega)
      exact_mod_cast hnat
    have h2pos : (1 : ℝ) < 2 := by norm_num
    have hlog := (Real.le_logb_iff_rpow_le h2pos (by exact_mod_cast hl)).mpr hpow
    push_cast at hlog
    exact hlog
  have hlogb_l_le_n : Real.logb 2 (l : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hl) (by exact_mod_cast (le_of_lt hln))
  have hK_le_logb_n : (K : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (K : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr hpow
  have hlead_mono :
      (k : ℝ) * (r : ℝ) * (K : ℝ) - (1 / 2 : ℝ) * ((k : ℝ) * (r : ℝ)) ^ 2 ≤
        Real.logb 2 (n : ℝ) * Real.logb 2 (l : ℝ) - (1 / 2 : ℝ) * (Real.logb 2 (l : ℝ)) ^ 2 := by
    set L0 := (k : ℝ) * (r : ℝ)
    set A := Real.logb 2 (n : ℝ)
    set B := Real.logb 2 (l : ℝ)
    have h1 : L0 * (K : ℝ) ≤ L0 * A := mul_le_mul_of_nonneg_left hK_le_logb_n (by positivity)
    have h2 : L0 * A - (1 / 2 : ℝ) * L0 ^ 2 ≤ A * B - (1 / 2 : ℝ) * B ^ 2 := by
      have hdiff : (A * B - (1 / 2 : ℝ) * B ^ 2) - (L0 * A - (1 / 2 : ℝ) * L0 ^ 2) =
          (B - L0) * ((A - B) + (A - L0)) / 2 := by ring
      have hnn : 0 ≤ (B - L0) * ((A - B) + (A - L0)) / 2 := by
        have hBL : 0 ≤ B - L0 := sub_nonneg.mpr hL0_le_logb_l
        have hAB : 0 ≤ A - B := sub_nonneg.mpr hlogb_l_le_n
        have hAL : 0 ≤ A - L0 := sub_nonneg.mpr (hL0_le_logb_l.trans hlogb_l_le_n)
        positivity
      linarith
    linarith
  have hkr_le_K : (k : ℝ) * (r : ℝ) ≤ (K : ℝ) := by
    have hpow_lt : 2 ^ (k * r) < 2 ^ (K + 1) := by
      calc 2 ^ (k * r) = 2 ^ (r * k) := by rw [Nat.mul_comm]
        _ = (2 ^ r) ^ k := Nat.pow_mul 2 r k
        _ = thm1D n ^ k := rfl
        _ ≤ l := Nat.pow_log_le_self _ (by omega)
        _ < n := hln
        _ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have : k * r < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    exact_mod_cast (by omega : k * r ≤ K)
  have herr_bound :
      ((r : ℝ) + 2) * (thm1SumSlack n k : ℝ) + (r : ℝ) * ((K : ℝ) + 2) -
        ((k : ℝ) * (r : ℝ) * (K : ℝ) - (1 / 2 : ℝ) * ((k : ℝ) * (r : ℝ)) ^ 2) ≤
      ε * (Real.logb 2 (n : ℝ)) ^ 2 := by
    have hc_cq : (C : ℝ) * (cq : ℝ) ≤ (r : ℝ) + (C : ℝ) := by exact_mod_cast hcq_C
    have hCR_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
    have hCε' : (20 : ℝ) < ε * (C : ℝ) := (div_lt_iff₀ hCR_pos).mp hCε
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hcq_nn : 0 ≤ (cq : ℝ) := Nat.cast_nonneg cq
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := hKR_pos.le
    have h64_K : (64 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK64
    have h_rk_le : (r : ℝ) * (K : ℝ) ≤ (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
      calc (r : ℝ) * (K : ℝ)
          = (1 / (r : ℝ)) * ((r : ℝ) ^ 2 * (K : ℝ)) := by field_simp [hr_pos.ne']
        _ ≤ (1 / (r : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_sq hK_nn) (by positivity)
        _ = (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by ring
    have hsimp_id :
        ((r : ℝ) + 2) * (thm1SumSlack n k : ℝ) + (r : ℝ) * ((K : ℝ) + 2) -
          ((k : ℝ) * (r : ℝ) * (K : ℝ) - (1 / 2 : ℝ) * ((k : ℝ) * (r : ℝ)) ^ 2) =
        2 * ((k : ℝ) * (K : ℝ)) + 2 * ((k : ℝ) * (r : ℝ)) + 4 * (k : ℝ) +
        (r : ℝ) * (K : ℝ) + 2 * (r : ℝ) +
        ((r : ℝ) + 2) * (cq : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / 2 +
        (r : ℝ) * (k : ℝ) * ((r : ℝ) / 2) -
        ((r : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) := by
      rw [hslack_R]
      ring
    have h_kk1_le : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
      have heq : (k : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) = (k : ℝ) := by ring
      linarith
    have h_cq_term :
        ((r : ℝ) + 2) * (cq : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / 2 ≤
          (1 / (C : ℝ) + 1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
      have hc_div : (cq : ℝ) ≤ (r : ℝ) / (C : ℝ) + 1 := by
        have h1 : (cq : ℝ) ≤ ((r : ℝ) + (C : ℝ)) / (C : ℝ) :=
          (le_div_iff₀ hCR_pos).mpr (by linarith [hc_cq, mul_comm (cq : ℝ) (C : ℝ)])
        have h2 : ((r : ℝ) + (C : ℝ)) / (C : ℝ) = (r : ℝ) / (C : ℝ) + 1 := by
          field_simp [hCR_pos.ne']
        linarith
      have hr2_le : (r : ℝ) + 2 ≤ (5 / 4 : ℝ) * (r : ℝ) := by linarith
      have hk2_r2 : (r : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
        calc (r : ℝ) ^ 2 * (k : ℝ) ^ 2 = ((k : ℝ) * (r : ℝ)) ^ 2 := by ring
          _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hkr_le_K 2
      have hc_bound :
          ((r : ℝ) + 2) * (cq : ℝ) * (k : ℝ) ^ 2 / 2 ≤
            (1 / (C : ℝ) + 1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        have hstep1 :
            ((r : ℝ) + 2) * (cq : ℝ) ≤ ((5 / 4 : ℝ) * (r : ℝ)) * ((r : ℝ) / (C : ℝ) + 1) :=
          mul_le_mul hr2_le hc_div hcq_nn (by positivity)
        have hstep2 :
            ((5 / 4 : ℝ) * (r : ℝ)) * ((r : ℝ) / (C : ℝ) + 1) / 2 ≤
              (r : ℝ) ^ 2 * (1 / (C : ℝ) + 1 / (r : ℝ)) := by
          have heq1 : ((5 / 4 : ℝ) * (r : ℝ)) * ((r : ℝ) / (C : ℝ) + 1) / 2 =
              (r : ℝ) ^ 2 * ((5 / 8 : ℝ) / (C : ℝ) + (5 / 8 : ℝ) / (r : ℝ)) := by
            field_simp [hr_pos.ne', hCR_pos.ne']
            ring
          rw [heq1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h58C : (5 / 8 : ℝ) / (C : ℝ) ≤ 1 / (C : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hCR_pos.le
          have h58r : (5 / 8 : ℝ) / (r : ℝ) ≤ 1 / (r : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hr_pos.le
          linarith
        have hkk_nn : 0 ≤ (k : ℝ) ^ 2 := by positivity
        calc ((r : ℝ) + 2) * (cq : ℝ) * (k : ℝ) ^ 2 / 2
            = (((r : ℝ) + 2) * (cq : ℝ) / 2) * (k : ℝ) ^ 2 := by ring
          _ ≤ (((5 / 4 : ℝ) * (r : ℝ)) * ((r : ℝ) / (C : ℝ) + 1) / 2) * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hstep1 (by norm_num)) hkk_nn
          _ ≤ ((r : ℝ) ^ 2 * (1 / (C : ℝ) + 1 / (r : ℝ))) * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hstep2 hkk_nn
          _ = (1 / (C : ℝ) + 1 / (r : ℝ)) * ((r : ℝ) ^ 2 * (k : ℝ) ^ 2) := by ring
          _ ≤ (1 / (C : ℝ) + 1 / (r : ℝ)) * (K : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hk2_r2 (by positivity)
      have hsub_le :
          ((r : ℝ) + 2) * (cq : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / 2 ≤
            ((r : ℝ) + 2) * (cq : ℝ) * (k : ℝ) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_kk1_le (by positivity)) (by norm_num)
      exact hsub_le.trans hc_bound
    have h_other :
        2 * ((k : ℝ) * (K : ℝ)) + 2 * ((k : ℝ) * (r : ℝ)) + 4 * (k : ℝ) +
          (r : ℝ) * (K : ℝ) + 2 * (r : ℝ) + (r : ℝ) * (k : ℝ) * ((r : ℝ) / 2) ≤
        (10 / (r : ℝ)) * (K : ℝ) ^ 2 := by
      have h1 : 2 * ((k : ℝ) * (K : ℝ)) ≤ (2 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        calc 2 * ((k : ℝ) * (K : ℝ))
            = (2 / (r : ℝ)) * (((k : ℝ) * (r : ℝ)) * (K : ℝ)) := by field_simp [hr_pos.ne']
          _ ≤ (2 / (r : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkr_le_K hK_nn) (by positivity)
          _ = (2 / (r : ℝ)) * (K : ℝ) ^ 2 := by ring
      have h2r_le_K : 2 * (r : ℝ) ≤ (K : ℝ) := by
        have : 2 * (r : ℝ) ≤ (r : ℝ) ^ 2 := by
          have : (r : ℝ) ^ 2 - 2 * (r : ℝ) = (r : ℝ) * ((r : ℝ) - 2) := by ring
          have hnn : 0 ≤ (r : ℝ) * ((r : ℝ) - 2) := mul_nonneg hr_pos.le (by linarith)
          linarith
        exact this.trans hr_sq
      have h2 : 2 * ((k : ℝ) * (r : ℝ)) ≤ (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        calc 2 * ((k : ℝ) * (r : ℝ))
            = (1 / (r : ℝ)) * (((k : ℝ) * (r : ℝ)) * (2 * (r : ℝ))) := by
              field_simp [hr_pos.ne']
          _ ≤ (1 / (r : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hkr_le_K h2r_le_K (by positivity) hK_nn)
                (by positivity)
          _ = (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by ring
      have h3 : 4 * (k : ℝ) ≤ (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        calc 4 * (k : ℝ)
            = (1 / (r : ℝ)) * (((k : ℝ) * (r : ℝ)) * 4) := by field_simp [hr_pos.ne']
          _ ≤ (1 / (r : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hkr_le_K (by linarith) (by norm_num) hK_nn)
                (by positivity)
          _ = (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by ring
      have h4 : (r : ℝ) * (K : ℝ) ≤ (1 / (r : ℝ)) * (K : ℝ) ^ 2 := h_rk_le
      have h5 : 2 * (r : ℝ) ≤ (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        calc 2 * (r : ℝ)
            = (1 / (r : ℝ)) * ((r : ℝ) ^ 2 * 2) := by field_simp [hr_pos.ne']
          _ ≤ (1 / (r : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hr_sq (by linarith) (by norm_num) hK_nn)
                (by positivity)
          _ = (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by ring
      have h6 : (r : ℝ) * (k : ℝ) * ((r : ℝ) / 2) ≤ (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        calc (r : ℝ) * (k : ℝ) * ((r : ℝ) / 2)
            = (1 / (r : ℝ)) * (((k : ℝ) * (r : ℝ)) * ((r : ℝ) ^ 2 / 2)) := by
              field_simp [hr_pos.ne']
          _ ≤ (1 / (r : ℝ)) * ((K : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hkr_le_K (by linarith) (by positivity) hK_nn) (by positivity)
          _ = (1 / (r : ℝ)) * (K : ℝ) ^ 2 := by ring
      have h7_eq :
          (2 / (r : ℝ)) * (K : ℝ) ^ 2 + (1 / (r : ℝ)) * (K : ℝ) ^ 2 +
            (1 / (r : ℝ)) * (K : ℝ) ^ 2 + (1 / (r : ℝ)) * (K : ℝ) ^ 2 +
            (1 / (r : ℝ)) * (K : ℝ) ^ 2 + (1 / (r : ℝ)) * (K : ℝ) ^ 2 =
          (7 / (r : ℝ)) * (K : ℝ) ^ 2 := by
        ring
      have h7_le : (7 / (r : ℝ)) * (K : ℝ) ^ 2 ≤ (10 / (r : ℝ)) * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) hr_pos.le) (by positivity)
      linarith
    have h_drop_neg : 0 ≤ (r : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ k' =>
          have : (0 : ℝ) ≤ ((k' + 1 : Nat) : ℝ) - 1 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) k']
          positivity
    have h_tot_K :
        1 / (C : ℝ) + 1 / (r : ℝ) + 10 / (r : ℝ) ≤ ε := by
      have h11 : 11 / (r : ℝ) ≤ 11 / (20 * (C : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hr20C
      have h11_eq : 1 / (r : ℝ) + 10 / (r : ℝ) = 11 / (r : ℝ) := by ring
      have hcomb : 1 / (C : ℝ) + 11 / (20 * (C : ℝ)) < (20 : ℝ) / (C : ℝ) := by
        rw [show (1 : ℝ) / (C : ℝ) + 11 / (20 * (C : ℝ)) = (31 / 20 : ℝ) / (C : ℝ) by ring]
        exact div_lt_div_of_pos_right (by norm_num) hCR_pos
      linarith [h11_eq, h11, hcomb, hCε]
    have h_split :
        (1 / (C : ℝ) + 1 / (r : ℝ)) * (K : ℝ) ^ 2 + (10 / (r : ℝ)) * (K : ℝ) ^ 2 =
          (1 / (C : ℝ) + 1 / (r : ℝ) + 10 / (r : ℝ)) * (K : ℝ) ^ 2 := by
      ring
    have h_sum_K :
        ((r : ℝ) + 2) * (thm1SumSlack n k : ℝ) + (r : ℝ) * ((K : ℝ) + 2) -
          ((k : ℝ) * (r : ℝ) * (K : ℝ) - (1 / 2 : ℝ) * ((k : ℝ) * (r : ℝ)) ^ 2) ≤
        (1 / (C : ℝ) + 1 / (r : ℝ) + 10 / (r : ℝ)) * (K : ℝ) ^ 2 := by
      linarith [hsimp_id, h_cq_term, h_other, h_drop_neg, h_split]
    have h_K2_le : (K : ℝ) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le_logb_n 2
    have h_prod := mul_le_mul h_tot_K h_K2_le (by positivity) hε.le
    exact h_sum_K.trans h_prod
  linarith

/-- **`Theorem 1` Corollary (Full Directed `s-t` Connectivity in `(1/2 + ε)(log₂ n)²` Depth):**
For every `ε > 0`, there exists `N₀` such that for every `n ≥ N₀`, the explicit `Theorem 1` circuit
`volkovThm1Circuit n hn (n - 1)` computes `stConnFn n hn` in monotone circuit depth AND unfolded
monotone formula depth at most `(1 / 2 + ε) * (Real.logb 2 n) ^ 2`. -/
theorem volkov_theorem1_stConn_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : Nat, 2 ^ 64 ≤ N₀ ∧ ∀ (n : Nat) (hn : 2 ≤ n), N₀ ≤ n →
      ComputesMonoFn (volkovThm1Circuit n hn (n - 1)) (stConnFn n hn) ∧
      ((circuitDepth (volkovThm1Circuit n hn (n - 1)) : ℝ) ≤
        ((1 / 2 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2) ∧
      ∃ φ : MonoFormula (n * n),
        (∀ z : Assignment (n * n), φ.eval z = stConnFn n hn z) ∧
        (φ.depth : ℝ) ≤ ((1 / 2 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2 := by
  obtain ⟨N₀, hN0, hthm1⟩ := volkov_theorem1_depth_ub hε
  refine ⟨N₀, hN0, fun n hn hnN0 => ?_⟩
  have hn1 : 1 ≤ n - 1 := by
    have : 2 ≤ n := hn
    omega
  have hn_lt : n - 1 < n := by omega
  obtain ⟨hWF, hprom, hdep⟩ := hthm1 n (n - 1) hn hnN0 hn1 hn_lt
  have hcomp : ComputesMonoFn (volkovThm1Circuit n hn (n - 1)) (stConnFn n hn) :=
    realizesReachPromise_to_computes hn (le_refl _) _ hWF hprom
  have hdep_half :
      (circuitDepth (volkovThm1Circuit n hn (n - 1)) : ℝ) ≤
        ((1 / 2 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2 := by
    set A := Real.logb 2 (n : ℝ)
    set B := Real.logb 2 ((n - 1 : Nat) : ℝ)
    have hdiff_id : (1 / 2 : ℝ) * A ^ 2 - (A * B - (1 / 2 : ℝ) * B ^ 2) =
        (1 / 2 : ℝ) * (A - B) ^ 2 := by
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (A - B) ^ 2 := by positivity
    linarith
  let φ := circuitToMonoFormula (volkovThm1Circuit n hn (n - 1)) hWF
  refine ⟨hcomp, hdep_half, φ, fun z => by
      rw [circuitToMonoFormula_eval, hcomp.2 z], ?_⟩
  have hφ_dep : (φ.depth : ℝ) ≤ (circuitDepth (volkovThm1Circuit n hn (n - 1)) : ℝ) := by
    exact_mod_cast circuitToMonoFormula_depth_le (volkovThm1Circuit n hn (n - 1)) hWF
  exact hφ_dep.trans hdep_half

end PNP.Volkov08MonotoneReachDepthTheorem
