/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.JVV86SelfReducibleTreeCore
import PNP.GraphOrderingPrincipleCore
import PNP.GraphKColoringCNFCore

/-!
# Barvinok–Patel–Regts Zero-Free Taylor-Log `FPTAS` Core (`BarvinokTaylorLogZeroFreeCore`)

This module formalizes the core complex-analytic, algebraic, and bounded-degree combinatorial
engine of Barvinok's polynomial-interpolation method and the Patel–Regts coefficient-extraction
theorem for deterministic `FPTAS` approximation of graph partition functions:

1. **Zero-Free Complex Disks, Root Factorization, & Newton Identities (`Section 1`):**
   - Formalizes `IsZeroFreeOnDisk P R` (`∀ z, ‖z‖ < R → P.eval z ≠ 0`), proving via the
     Fundamental Theorem of Algebra (`Complex.isAlgClosed`) that every normalized complex
     polynomial `P(0) = 1` splits as `P(z) = ∏_{ζ ∈ P.roots} (1 - z / ζ)` with every root
     satisfying `R ≤ ‖ζ‖`.
   - Defines the computable Newton–Girard power-sum recurrence `newtonPowerSums` and coefficient
     reconstruction `newtonCoeffsFromPowerSums`, proving the exact Newton identity for all
     product polynomials `∏_{r ∈ m} (1 - r X)`, exact agreement with complex inverse-root power
     sums `∑_{ζ ∈ P.roots} ζ^{-k}`, exact round-trip reconstruction, and exact additivity
     `newtonPowerSums (coeffs (P * Q)) = newtonPowerSums (coeffs P) + newtonPowerSums (coeffs Q)`
     (explaining disconnected-component cancellation in `log P`).
   - Provides choice-free `decide` witnesses for degree-`3` Newton identities and `S_3`
     permutation invariance of power sums.
2. **Truncated Taylor Logarithm, `O(log(n / ε))` Error Bounds, & Pullback Maps (`Section 2`):**
   - Defines `barvinokTaylorLog` and its rational form `barvinokTaylorLogQ`.
   - Proves the exact branch identity `Complex.exp (rootBranchLog P z) = P.eval z` on any
     zero-free disk `D(0, R)`, the quantitative Barvinok truncation bound
     `‖rootBranchLog P z - barvinokTaylorLog ... m z‖ ≤ n · θ^(m + 1) / ((m + 1) · (1 - θ))`
     (`θ = ‖z‖ / R < 1`), multiplicative `(1 ± ε)` exponential approximation
     (`barvinok_exp_taylor_mult_close`, `barvinok_real_exp_taylor_mult_close`), and explicit
     `O(log(n / ε))` truncation degree sufficiency (`barvinok_log_degree_threshold`).
   - Proves Barvinok's polynomial-pullback strip reduction (`barvinok_poly_pullback_zeroFree`)
     with an explicit quadratic pullback witness (`barvinok_strip_pullback_witness`).
3. **Patel–Regts Bounded-Degree Connected Induced Subgraphs & `FPTAS` (`Section 3`):**
   - Defines `IsConnectedSubset` on `SimpleGraphSpec n` and proves unconditionally that in any
     graph with `HasMaxDeg G Δ`, the number of connected vertex subsets of size `k ≥ 1`
     containing a root `r` is bounded by `(Δ + 1) ^ (2 * k)` via an explicit injective DFS walk
     encoding (`bounded_degree_connected_subsets_le`), yielding polynomial-in-`M` subgraph count at
     logarithmic cutoff `k ≤ c · log₂ M` (`patel_regts_log_cutoff_poly_bound`).
   - Formalizes deterministic `FPTAS` certificates `DetFPTAS` and proves they strictly upgrade
     randomized `FPRAS` (`ApproxCounter` in `PNP.JVV86SelfReducibleTreeCore` with `δ = 0`).

## References & Prior Art

- Alexander Barvinok (2016), *Combinatorics and Complexity of Partition Functions*, Algorithms and
  Combinatorics Vol. 30, Springer (`doi:10.1007/978-3-319-51829-9`); also *Found. Comput. Math.*
  15(2):329–363 (2015, `doi:10.1007/s10208-014-9243-7`) and *Discrete Anal.* 2016:12
  (`doi:10.19086/da.1244`, `arXiv:1601.07518`).
- Viresh Patel and Guus Regts (2017), *"Deterministic Polynomial-Time Approximation Algorithms for
  Partition Functions and Graph Polynomials"*, *SIAM J. Comput.* 46(6):1893–1919
  (`doi:10.1137/16M1101003`, `arXiv:1607.01167`).
- Prior Lean 4 bounded-degree partition-function formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`ContractionPartitionFunction.lean`).
-/

set_option autoImplicit false

namespace PNP.BarvinokTaylorLogZeroFreeCore

open scoped BigOperators
open Polynomial
open PNP.JVV86SelfReducibleTreeCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg nbrs mem_nbrs_iff nodup_nbrs)

/-! ## Section 1: Zero-Free Complex Disks, Root Factorization, & Newton Identities -/

section ZeroFreeAndNewton

/-- Univariate polynomial over a commutative ring built from coefficient stream `c : Nat → R`
up to degree `d`. -/
noncomputable def polyFromCoeffs {R : Type*} [CommRing R] (c : Nat → R) (d : Nat) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i

/-- Coefficient extraction of `polyFromCoeffs c d` agrees with `c k` for `k ≤ d` and vanishes
for `k > d`. -/
theorem coeff_polyFromCoeffs {R : Type*} [CommRing R] (c : Nat → R) (d k : Nat) :
    (polyFromCoeffs c d).coeff k = if k ≤ d then c k else 0 := by
  unfold polyFromCoeffs
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ d
  · have hmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq]
    simp [hmem, hk]
  · have hnot : k ∉ Finset.range (d + 1) := by
      simp only [Finset.mem_range]; omega
    rw [Finset.sum_ite_eq]
    simp [hnot, hk]

/-- Degree bound `natDegree (polyFromCoeffs c d) ≤ d`. -/
theorem natDegree_polyFromCoeffs_le {R : Type*} [CommRing R] (c : Nat → R) (d : Nat) :
    (polyFromCoeffs c d).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyFromCoeffs]
  have hnot : ¬(k ≤ d) := by omega
  simp [hnot]

/-- A complex polynomial `P` is zero-free on the open disk `{z : ℂ | ‖z‖ < R}`. -/
def IsZeroFreeOnDisk (P : Polynomial ℂ) (R : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ < R → P.eval z ≠ 0

/-- A complex polynomial `P` is zero-free on the closed disk `{z : ℂ | ‖z‖ ≤ R}`. -/
def IsZeroFreeOnClosedDisk (P : Polynomial ℂ) (R : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ R → P.eval z ≠ 0

/-- Zero-freeness on a closed disk of radius `R` implies zero-freeness on the open disk of radius `R`. -/
theorem IsZeroFreeOnClosedDisk.toOpen {P : Polynomial ℂ} {R : ℝ}
    (h : IsZeroFreeOnClosedDisk P R) : IsZeroFreeOnDisk P R :=
  fun z hz => h z (le_of_lt hz)

/-- Monotonicity of disk zero-freeness under shrinking the radius. -/
theorem IsZeroFreeOnDisk.mono {P : Polynomial ℂ} {R₁ R₂ : ℝ} (hle : R₁ ≤ R₂)
    (h : IsZeroFreeOnDisk P R₂) : IsZeroFreeOnDisk P R₁ :=
  fun z hz => h z (lt_of_lt_of_le hz hle)

/-- Every root of a polynomial zero-free on `{z | ‖z‖ < R}` has modulus at least `R`. -/
theorem zeroFree_roots_norm_ge {P : Polynomial ℂ} {R : ℝ} (hP : P ≠ 0)
    (hzf : IsZeroFreeOnDisk P R) {ζ : ℂ} (hζ : ζ ∈ P.roots) : R ≤ ‖ζ‖ := by
  by_contra hlt
  have hnorm : ‖ζ‖ < R := lt_of_not_ge hlt
  exact hzf ζ hnorm ((Polynomial.mem_roots hP).mp hζ)

/-- If `P.eval 0 ≠ 0`, then `P ≠ 0` and every root of `P` is nonzero. -/
theorem roots_ne_zero_of_eval_zero_ne {P : Polynomial ℂ} (h0 : P.eval 0 ≠ 0) :
    P ≠ 0 ∧ ∀ ζ ∈ P.roots, ζ ≠ 0 := by
  have hne : P ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨hne, fun ζ hζ hζ0 => ?_⟩
  subst hζ0
  exact h0 ((Polynomial.mem_roots hne).mp hζ)

/-- **Normalized Root Factorization over `ℂ` (`poly_eval_eq_eval_zero_mul_prod_one_sub_div`):**
Every complex polynomial `P` with `P.eval 0 ≠ 0` factors globally as
`P.eval z = P.eval 0 * ∏_{ζ ∈ P.roots} (1 - z / ζ)`. -/
theorem poly_eval_eq_eval_zero_mul_prod_one_sub_div {P : Polynomial ℂ}
    (h0 : P.eval 0 ≠ 0) (z : ℂ) :
    P.eval z = P.eval 0 * (P.roots.map fun ζ : ℂ => 1 - z / ζ).prod := by
  have hsplits : P.Splits := IsAlgClosed.splits P
  have ⟨_, hroots⟩ := roots_ne_zero_of_eval_zero_ne h0
  have hfac := hsplits.eval_eq_prod_roots
  have hfac_z := hfac z
  have hfac_0 := hfac 0
  have hprod_id :
      (P.roots.map fun ζ : ℂ => z - ζ).prod =
        (P.roots.map fun ζ : ℂ => -ζ).prod * (P.roots.map fun ζ : ℂ => 1 - z / ζ).prod := by
    have hmap : P.roots.map (fun ζ : ℂ => z - ζ) =
        P.roots.map (fun ζ : ℂ => (-ζ) * (1 - z / ζ)) := by
      refine Multiset.map_congr rfl fun ζ hζ => ?_
      have hζ0 : ζ ≠ 0 := hroots ζ hζ
      field_simp [hζ0]
      ring
    rw [hmap]
    clear hmap
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [ih]
        ring
  calc
    P.eval z = P.leadingCoeff * (P.roots.map fun ζ : ℂ => z - ζ).prod := hfac_z
    _ = P.leadingCoeff *
          ((P.roots.map fun ζ : ℂ => -ζ).prod * (P.roots.map fun ζ : ℂ => 1 - z / ζ).prod) := by
          rw [hprod_id]
    _ = (P.leadingCoeff * (P.roots.map fun ζ : ℂ => 0 - ζ).prod) *
          (P.roots.map fun ζ : ℂ => 1 - z / ζ).prod := by
          have h0eq : (P.roots.map fun ζ : ℂ => (0 : ℂ) - ζ) = P.roots.map (fun ζ : ℂ => -ζ) := by
            refine Multiset.map_congr rfl fun _ _ => by ring
          rw [h0eq]
          ring
    _ = P.eval 0 * (P.roots.map fun ζ : ℂ => 1 - z / ζ).prod := by
          rw [← hfac_0]

/-- Product-of-linear-factors expansion of `P` normalized at `0` (`P(0) = 1`) with inverse roots `r`. -/
noncomputable def polyOfInvRoots {R : Type*} [CommRing R] (m : Multiset R) : Polynomial R :=
  (m.map fun r => 1 - Polynomial.C r * Polynomial.X).prod

/-- Constant coefficient of `polyOfInvRoots m` is `1`. -/
@[simp] theorem coeff_zero_polyOfInvRoots {R : Type*} [CommRing R] (m : Multiset R) :
    (polyOfInvRoots m).coeff 0 = 1 := by
  unfold polyOfInvRoots
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero, ih, mul_one]
      simp

/-- Evaluation at `0` of `polyOfInvRoots m` is `1`. -/
@[simp] theorem eval_zero_polyOfInvRoots {R : Type*} [CommRing R] (m : Multiset R) :
    (polyOfInvRoots m).eval 0 = 1 := by
  unfold polyOfInvRoots
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, ih, mul_one]
      simp

/-- If `P : Polynomial ℂ` has `P.eval 0 = 1`, then `P` equals `polyOfInvRoots (P.roots.map (·⁻¹))`. -/
theorem poly_eq_polyOfInvRoots_of_eval_zero_eq_one {P : Polynomial ℂ} (h0 : P.eval 0 = 1) :
    P = polyOfInvRoots (P.roots.map fun ζ : ℂ => ζ⁻¹) := by
  have h0ne : P.eval 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  obtain ⟨_, hroots⟩ := roots_ne_zero_of_eval_zero_ne h0ne
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hfac := hsplits.eq_prod_roots
  have h0eq := congrArg (Polynomial.eval 0) hfac
  simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
    eval_X, zero_sub] at h0eq
  rw [h0] at h0eq
  have hprod : (P.roots.map fun ζ : ℂ => 1 - Polynomial.C ζ⁻¹ * Polynomial.X).prod =
      (P.roots.map fun ζ : ℂ => Polynomial.C (-ζ)⁻¹).prod *
      (P.roots.map fun ζ : ℂ => Polynomial.X - Polynomial.C ζ).prod := by
    have hcongr : P.roots.map (fun ζ : ℂ => 1 - Polynomial.C ζ⁻¹ * Polynomial.X) =
        P.roots.map (fun ζ : ℂ => Polynomial.C (-ζ)⁻¹ * (Polynomial.X - Polynomial.C ζ)) := by
      refine Multiset.map_congr rfl fun ζ hζ => ?_
      have hζ0 : ζ ≠ 0 := hroots ζ hζ
      have hid : (-ζ)⁻¹ * ζ = -1 := by field_simp [hζ0]
      symm
      calc
        Polynomial.C (-ζ)⁻¹ * (Polynomial.X - Polynomial.C ζ)
            = Polynomial.C (-ζ)⁻¹ * Polynomial.X - Polynomial.C ((-ζ)⁻¹ * ζ) := by
                rw [mul_sub, ← map_mul]
        _ = Polynomial.C (-ζ⁻¹) * Polynomial.X - Polynomial.C (-1) := by
                rw [hid, inv_neg]
        _ = -Polynomial.C ζ⁻¹ * Polynomial.X - (-1) := by
                rw [map_neg, map_neg, map_one]
        _ = 1 - Polynomial.C ζ⁻¹ * Polynomial.X := by ring
    rw [hcongr]
    clear hcongr
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [ih]
        ring
  have hneg_prod : P.leadingCoeff * (P.roots.map fun ζ : ℂ => -ζ).prod = 1 := h0eq.symm
  have hneg_ne : (P.roots.map fun ζ : ℂ => -ζ).prod ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hneg_prod
    exact zero_ne_one hneg_prod
  have hinv_prod : (P.roots.map fun ζ : ℂ => Polynomial.C (-ζ)⁻¹).prod =
      Polynomial.C ((P.roots.map fun ζ : ℂ => -ζ).prod)⁻¹ := by
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv, map_mul]
        rw [ih]
  unfold polyOfInvRoots
  rw [Multiset.map_map]
  simp only [Function.comp_def]
  rw [hprod, hinv_prod]
  have hlc : P.leadingCoeff = ((P.roots.map fun ζ : ℂ => -ζ).prod)⁻¹ := by
    calc
      P.leadingCoeff = P.leadingCoeff *
          ((P.roots.map fun ζ : ℂ => -ζ).prod * ((P.roots.map fun ζ : ℂ => -ζ).prod)⁻¹) := by
          rw [mul_inv_cancel₀ hneg_ne, mul_one]
      _ = (P.leadingCoeff * (P.roots.map fun ζ : ℂ => -ζ).prod) *
            ((P.roots.map fun ζ : ℂ => -ζ).prod)⁻¹ := by ring
      _ = ((P.roots.map fun ζ : ℂ => -ζ).prod)⁻¹ := by rw [hneg_prod, one_mul]
  conv_lhs => rw [hfac, hlc]

private def sumIco1 {R : Type*} [CommRing R] (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumIco1 f n + f (n + 1)

private theorem sumIco1_eq_sum {R : Type*} [CommRing R] (f : Nat → R) :
    ∀ k : Nat, sumIco1 f k = ∑ j ∈ Finset.Ico 1 (k + 1), f j
  | 0 => by simp [sumIco1]
  | n + 1 => by
      have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [sumIco1, hIco, Finset.sum_insert (by simp), sumIco1_eq_sum f n, add_comm]

private def newtonPowerSumsAux {R : Type*} [CommRing R] (c : Nat → R) : Nat → Nat → R
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, k + 1 =>
      -((k + 1 : Nat) : R) * c (k + 1) -
        sumIco1 (fun j => c j * newtonPowerSumsAux c fuel (k + 1 - j)) k

private theorem newtonPowerSumsAux_eq_of_lt {R : Type*} [CommRing R] (c : Nat → R) :
    ∀ (fuel₁ fuel₂ k : Nat), k < fuel₁ → k < fuel₂ →
      newtonPowerSumsAux c fuel₁ k = newtonPowerSumsAux c fuel₂ k
  | 0, _, _, hk₁, _ => absurd hk₁ (Nat.not_lt_zero _)
  | _, 0, _, _, hk₂ => absurd hk₂ (Nat.not_lt_zero _)
  | _ + 1, _ + 1, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, k + 1, hk₁, hk₂ => by
      simp only [newtonPowerSumsAux]
      congr 1
      rw [sumIco1_eq_sum, sumIco1_eq_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      congr 1
      exact newtonPowerSumsAux_eq_of_lt c fuel₁ fuel₂ (k + 1 - j) (by omega) (by omega)

/-- **Computable Newton–Girard Power Sums (`newtonPowerSums`):**
Given Taylor coefficients `c : Nat → R` with `c 0 = 1`, recursively computes the `k`-th
power sum `p_k = ∑ r_i^k` (`k ≥ 1`, returning `0` at `k = 0`) via
`p_k = -k · c_k - ∑_{j=1}^{k-1} c_j · p_{k - j}`. -/
def newtonPowerSums {R : Type*} [CommRing R] (c : Nat → R) (k : Nat) : R :=
  newtonPowerSumsAux c (k + 1) k

/-- Value of `newtonPowerSums c` at `0` is `0`. -/
@[simp] theorem newtonPowerSums_zero {R : Type*} [CommRing R] (c : Nat → R) :
    newtonPowerSums c 0 = 0 := rfl

/-- Exact defining recurrence equation of `newtonPowerSums` for `k ≥ 1` in `Finset.Ico 1 (k + 1)` form. -/
theorem newtonPowerSums_succ {R : Type*} [CommRing R] (c : Nat → R) (k : Nat) :
    newtonPowerSums c (k + 1) =
      -((k + 1 : Nat) : R) * c (k + 1) -
        ∑ j ∈ Finset.Ico 1 (k + 1), c j * newtonPowerSums c (k + 1 - j) := by
  simp only [newtonPowerSums, newtonPowerSumsAux]
  congr 1
  rw [sumIco1_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  congr 1
  exact newtonPowerSumsAux_eq_of_lt c (k + 1) (k + 1 - j + 1) (k + 1 - j)
    (by omega) (by omega)

private def newtonCoeffsAux {R : Type*} [Field R] (p : Nat → R) : Nat → Nat → R
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, k + 1 =>
      -((k + 1 : Nat) : R)⁻¹ *
        sumIco1 (fun j => newtonCoeffsAux p fuel (k + 1 - j) * p j) (k + 1)

private theorem newtonCoeffsAux_eq_of_lt {R : Type*} [Field R] (p : Nat → R) :
    ∀ (fuel₁ fuel₂ k : Nat), k < fuel₁ → k < fuel₂ →
      newtonCoeffsAux p fuel₁ k = newtonCoeffsAux p fuel₂ k
  | 0, _, _, hk₁, _ => absurd hk₁ (Nat.not_lt_zero _)
  | _, 0, _, _, hk₂ => absurd hk₂ (Nat.not_lt_zero _)
  | _ + 1, _ + 1, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, k + 1, hk₁, hk₂ => by
      simp only [newtonCoeffsAux]
      congr 1
      rw [sumIco1_eq_sum, sumIco1_eq_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      congr 1
      exact newtonCoeffsAux_eq_of_lt p fuel₁ fuel₂ (k + 1 - j) (by omega) (by omega)

/-- Inverse Newton–Girard coefficient reconstruction `newtonCoeffsFromPowerSums` recovering `c_k`
from power sums `p_1, …, p_k` over any field. -/
def newtonCoeffsFromPowerSums {R : Type*} [Field R] (p : Nat → R) (k : Nat) : R :=
  newtonCoeffsAux p (k + 1) k

/-- Value of `newtonCoeffsFromPowerSums p` at `0` is `1`. -/
@[simp] theorem newtonCoeffsFromPowerSums_zero {R : Type*} [Field R] (p : Nat → R) :
    newtonCoeffsFromPowerSums p 0 = 1 := rfl

/-- Exact defining recurrence equation of `newtonCoeffsFromPowerSums` in `Finset.Ico 1 (k + 2)` form. -/
theorem newtonCoeffsFromPowerSums_succ {R : Type*} [Field R] (p : Nat → R) (k : Nat) :
    newtonCoeffsFromPowerSums p (k + 1) =
      -((k + 1 : Nat) : R)⁻¹ *
        ∑ j ∈ Finset.Ico 1 (k + 2),
          newtonCoeffsFromPowerSums p (k + 1 - j) * p j := by
  simp only [newtonCoeffsFromPowerSums, newtonCoeffsAux]
  congr 1
  rw [sumIco1_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  congr 1
  exact newtonCoeffsAux_eq_of_lt p (k + 1) (k + 1 - j + 1) (k + 1 - j)
    (by omega) (by omega)

/-- **Newton's Identity for Product Polynomials (`newton_identity_prod_one_sub`):**
Over ANY commutative ring `R` and any finite multiset of inverse roots `m : Multiset R`,
letting `P = polyOfInvRoots m` and `p k = (m.map (· ^ k)).sum`, for every `k ≥ 1`:
`(k : R) * P.coeff k + ∑ j ∈ Finset.Ico 1 k, P.coeff j * p (k - j) + p k = 0`. -/
theorem newton_identity_prod_one_sub {R : Type*} [CommRing R] (m : Multiset R) :
    ∀ k : Nat, 1 ≤ k →
      (k : R) * (polyOfInvRoots m).coeff k +
        ∑ j ∈ Finset.Ico 1 k, (polyOfInvRoots m).coeff j * (m.map (· ^ (k - j))).sum +
        (m.map (· ^ k)).sum = 0 := by
  induction m using Multiset.induction with
  | empty =>
      intro k hk
      have hk0 : k ≠ 0 := by omega
      simp [polyOfInvRoots, Polynomial.coeff_one, hk0]
  | cons r s ih =>
      intro k hk
      have hP : polyOfInvRoots (r ::ₘ s) =
          (1 - Polynomial.C r * Polynomial.X) * polyOfInvRoots s := by
        simp [polyOfInvRoots]
      have hcoeff : ∀ j : Nat,
          (polyOfInvRoots (r ::ₘ s)).coeff j =
            (polyOfInvRoots s).coeff j - (if j = 0 then 0 else r * (polyOfInvRoots s).coeff (j - 1)) :=
        fun j => by
          rw [hP, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
          cases j with
          | zero => simp
          | succ j' => simp [Polynomial.coeff_X_mul]
      have hp : ∀ t : Nat,
          ((r ::ₘ s).map (· ^ t)).sum = r ^ t + (s.map (· ^ t)).sum := fun t => by
        simp
      have hQ0 : (polyOfInvRoots s).coeff 0 = 1 := coeff_zero_polyOfInvRoots s
      by_cases hk1 : k = 1
      · subst hk1
        have hih1 := ih 1 (by omega)
        simp only [Nat.cast_one, one_mul, Finset.Ico_self, Finset.sum_empty, add_zero] at hih1 ⊢
        rw [hcoeff 1, hp 1]
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hQ0, mul_one, pow_one]
        change (polyOfInvRoots s).coeff 1 + (s.map fun x => x ^ 1).sum = 0 at hih1
        simp only [pow_one] at hih1
        linear_combination hih1
      · obtain ⟨m', rfl⟩ : ∃ m', k = m' + 2 := ⟨k - 2, by omega⟩
        have hsum_split :
            ∑ j ∈ Finset.Ico 1 (m' + 2),
              (polyOfInvRoots (r ::ₘ s)).coeff j * ((r ::ₘ s).map (· ^ (m' + 2 - j))).sum =
            (∑ j ∈ Finset.Ico 1 (m' + 2),
                (polyOfInvRoots s).coeff j * (s.map (· ^ (m' + 2 - j))).sum) +
            (∑ j ∈ Finset.Ico 1 (m' + 2), (polyOfInvRoots s).coeff j * r ^ (m' + 2 - j)) -
            (∑ j ∈ Finset.Ico 1 (m' + 2),
                (r * (polyOfInvRoots s).coeff (j - 1)) * (s.map (· ^ (m' + 2 - j))).sum) -
            (∑ j ∈ Finset.Ico 1 (m' + 2),
                (r * (polyOfInvRoots s).coeff (j - 1)) * r ^ (m' + 2 - j)) := by
          have hterm : ∀ j ∈ Finset.Ico 1 (m' + 2),
              (polyOfInvRoots (r ::ₘ s)).coeff j * ((r ::ₘ s).map (· ^ (m' + 2 - j))).sum =
                (polyOfInvRoots s).coeff j * (s.map (· ^ (m' + 2 - j))).sum +
                (polyOfInvRoots s).coeff j * r ^ (m' + 2 - j) -
                (r * (polyOfInvRoots s).coeff (j - 1)) * (s.map (· ^ (m' + 2 - j))).sum -
                (r * (polyOfInvRoots s).coeff (j - 1)) * r ^ (m' + 2 - j) := fun j hj => by
            have hj1 : j ≠ 0 := by
              have := (Finset.mem_Ico.mp hj).1; omega
            rw [hcoeff j, hp (m' + 2 - j)]
            simp only [hj1, ↓reduceIte]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_add_distrib]
        have hreindex_s :
            ∑ j ∈ Finset.Ico 1 (m' + 2),
              (r * (polyOfInvRoots s).coeff (j - 1)) * (s.map (· ^ (m' + 2 - j))).sum =
            r * (s.map (· ^ (m' + 1))).sum +
              r * ∑ i ∈ Finset.Ico 1 (m' + 1),
                (polyOfInvRoots s).coeff i * (s.map (· ^ (m' + 1 - i))).sum := by
          have hshift :
              ∑ j ∈ Finset.Ico 1 (m' + 2),
                (r * (polyOfInvRoots s).coeff (j - 1)) * (s.map (· ^ (m' + 2 - j))).sum =
              ∑ i ∈ Finset.Ico 0 (m' + 1),
                r * ((polyOfInvRoots s).coeff i * (s.map (· ^ (m' + 1 - i))).sum) := by
            refine Finset.sum_bij (fun j _ => j - 1)
              (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
              (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
              (fun i hi => ⟨i + 1, by simp only [Finset.mem_Ico] at hi ⊢; omega, by simp⟩)
              (fun j hj => by
                have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
                have hsub : m' + 2 - j = m' + 1 - (j - 1) := by omega
                rw [hsub]; ring)
          rw [hshift, ← Finset.mul_sum]
          have hsplit0 : Finset.Ico 0 (m' + 1) = insert 0 (Finset.Ico 1 (m' + 1)) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit0, Finset.sum_insert (by simp), hQ0, one_mul, Nat.sub_zero, mul_add]
        have hreindex_r :
            ∑ j ∈ Finset.Ico 1 (m' + 2),
              (r * (polyOfInvRoots s).coeff (j - 1)) * r ^ (m' + 2 - j) =
            r ^ (m' + 2) + ∑ i ∈ Finset.Ico 1 (m' + 1),
              (polyOfInvRoots s).coeff i * r ^ (m' + 2 - i) := by
          have hshift :
              ∑ j ∈ Finset.Ico 1 (m' + 2),
                (r * (polyOfInvRoots s).coeff (j - 1)) * r ^ (m' + 2 - j) =
              ∑ i ∈ Finset.Ico 0 (m' + 1), (polyOfInvRoots s).coeff i * r ^ (m' + 2 - i) := by
            refine Finset.sum_bij (fun j _ => j - 1)
              (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
              (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
              (fun i hi => ⟨i + 1, by simp only [Finset.mem_Ico] at hi ⊢; omega, by simp⟩)
              (fun j hj => by
                have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
                have hjk : j ≤ m' + 1 := by
                  have := (Finset.mem_Ico.mp hj).2; omega
                have hexp : m' + 2 - (j - 1) = (m' + 2 - j) + 1 := by omega
                rw [hexp, pow_succ']
                ring)
          rw [hshift]
          have hsplit0 : Finset.Ico 0 (m' + 1) = insert 0 (Finset.Ico 1 (m' + 1)) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit0, Finset.sum_insert (by simp), Nat.sub_zero, hQ0, one_mul]
        have hsplit_r :
            ∑ j ∈ Finset.Ico 1 (m' + 2), (polyOfInvRoots s).coeff j * r ^ (m' + 2 - j) =
            (∑ i ∈ Finset.Ico 1 (m' + 1), (polyOfInvRoots s).coeff i * r ^ (m' + 2 - i)) +
              (polyOfInvRoots s).coeff (m' + 1) * r := by
          have hIco : Finset.Ico 1 (m' + 2) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), show m' + 2 - (m' + 1) = 1 by omega, pow_one]
          ring
        have hcoeff_k := hcoeff (m' + 2)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show m' + 2 - 1 = m' + 1 by omega] at hcoeff_k
        have hih_k := ih (m' + 2) (by omega)
        have hih_km1 := ih (m' + 1) (by omega)
        have hcast2 : ((m' + 2 : Nat) : R) = ((m' + 1 : Nat) : R) + 1 := by
          push_cast; ring
        rw [hcoeff_k, hsum_split, hreindex_s, hreindex_r, hsplit_r, hp (m' + 2)]
        rw [hcast2] at hih_k
        rw [hcast2]
        linear_combination hih_k - r * hih_km1

/-- `newtonPowerSums` computed solely from the coefficients of `polyOfInvRoots m` equals the
exact power sum `(m.map (· ^ k)).sum` for every `k ≥ 1`. -/
theorem newtonPowerSums_polyOfInvRoots {R : Type*} [CommRing R] (m : Multiset R) :
    ∀ k : Nat, 1 ≤ k → newtonPowerSums (fun j => (polyOfInvRoots m).coeff j) k = (m.map (· ^ k)).sum
  | 0, hk => by omega
  | k + 1, _ => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          rw [newtonPowerSums_succ]
          have hsum :
              ∑ j ∈ Finset.Ico 1 (k + 1),
                (polyOfInvRoots m).coeff j *
                  newtonPowerSums (fun t => (polyOfInvRoots m).coeff t) (k + 1 - j) =
              ∑ j ∈ Finset.Ico 1 (k + 1),
                (polyOfInvRoots m).coeff j * (m.map (· ^ (k + 1 - j))).sum := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hjk : j < k + 1 := (Finset.mem_Ico.mp hj).2
            have hkmj : k + 1 - j = (k - j) + 1 := by omega
            rw [hkmj, ih (k - j) (by omega) (by omega)]
          rw [hsum]
          have hid := newton_identity_prod_one_sub m (k + 1) (by omega)
          linear_combination -hid

/-- **Exact Complex Root Power-Sum Identity (`newtonPowerSums_eq_root_inv_pow_sum`):**
For every `P : Polynomial ℂ` with `P.eval 0 = 1` and every `k ≥ 1`,
`newtonPowerSums (fun j => P.coeff j) k = (P.roots.map fun ζ => ζ⁻¹ ^ k).sum`. -/
theorem newtonPowerSums_eq_root_inv_pow_sum {P : Polynomial ℂ} (h0 : P.eval 0 = 1)
    {k : Nat} (hk : 1 ≤ k) :
    newtonPowerSums (fun j => P.coeff j) k = (P.roots.map fun ζ : ℂ => ζ⁻¹ ^ k).sum := by
  have hP := poly_eq_polyOfInvRoots_of_eval_zero_eq_one h0
  conv_lhs =>
    arg 1; ext j; rw [hP]
  rw [newtonPowerSums_polyOfInvRoots (P.roots.map fun ζ : ℂ => ζ⁻¹) k hk, Multiset.map_map]
  rfl

/-- **Exact Newton–Girard Round-Trip Reconstruction (`newtonCoeffsFromPowerSums_newtonPowerSums`):**
Over any characteristic-zero field `R`, if `c 0 = 1`, then reconstructing coefficients via
`newtonCoeffsFromPowerSums` from `newtonPowerSums c` recovers `c k` identically for every `k`. -/
theorem newtonCoeffsFromPowerSums_newtonPowerSums {R : Type*} [Field R] [CharZero R]
    (c : Nat → R) (hc0 : c 0 = 1) :
    ∀ k : Nat, newtonCoeffsFromPowerSums (newtonPowerSums c) k = c k
  | 0 => by rw [newtonCoeffsFromPowerSums_zero, hc0]
  | k + 1 => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          rw [newtonCoeffsFromPowerSums_succ]
          have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), Nat.sub_self, newtonCoeffsFromPowerSums_zero]
          have hrest :
              ∑ j ∈ Finset.Ico 1 (k + 1),
                newtonCoeffsFromPowerSums (newtonPowerSums c) (k + 1 - j) *
                  newtonPowerSums c j =
              ∑ j ∈ Finset.Ico 1 (k + 1),
                c (k + 1 - j) * newtonPowerSums c j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hjk : j < k + 1 := (Finset.mem_Ico.mp hj).2
            have hkmj : k + 1 - j = (k - j) + 1 := by omega
            rw [hkmj, ih (k - j) (by omega)]
          have hrev :
              ∑ j ∈ Finset.Ico 1 (k + 1), c (k + 1 - j) * newtonPowerSums c j =
              ∑ j ∈ Finset.Ico 1 (k + 1), c j * newtonPowerSums c (k + 1 - j) := by
            refine Finset.sum_bij (fun j _ => k + 1 - j)
              (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
              (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
              (fun i hi => ⟨k + 1 - i, by simp only [Finset.mem_Ico] at hi ⊢; omega, by
                simp only [Finset.mem_Ico] at hi; omega⟩)
              (fun j hj => by
                have hjk : j < k + 1 := (Finset.mem_Ico.mp hj).2
                rw [show k + 1 - (k + 1 - j) = j by omega])
          rw [hrest, hrev, one_mul, newtonPowerSums_succ]
          have hne : ((k + 1 : Nat) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hne]
          ring

/-- **Product Additivity of Power Sums (`newtonPowerSums_mul`):**
For complex polynomials `P, Q : Polynomial ℂ` with `P.eval 0 = 1` and `Q.eval 0 = 1`,
`newtonPowerSums` is strictly additive: `p_k(P * Q) = p_k(P) + p_k(Q)`. -/
theorem newtonPowerSums_mul {P Q : Polynomial ℂ} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    {k : Nat} (hk : 1 ≤ k) :
    newtonPowerSums (fun j => (P * Q).coeff j) k =
      newtonPowerSums (fun j => P.coeff j) k + newtonPowerSums (fun j => Q.coeff j) k := by
  have hPQ0 : (P * Q).eval 0 = 1 := by simp [hP0, hQ0]
  have hPne : P ≠ 0 := fun h => by simp [h] at hP0
  have hQne : Q ≠ 0 := fun h => by simp [h] at hQ0
  rw [newtonPowerSums_eq_root_inv_pow_sum hPQ0 hk,
    newtonPowerSums_eq_root_inv_pow_sum hP0 hk,
    newtonPowerSums_eq_root_inv_pow_sum hQ0 hk,
    Polynomial.roots_mul (mul_ne_zero hPne hQne), Multiset.map_add, Multiset.sum_add]

/-- Concrete `decide` witness checking exact Newton–Girard identities and integer
coefficient reconstruction on `(1 - X) * (1 - 2 X) * (1 - 3 X) = 1 - 6 X + 11 X^2 - 6 X^3`
over `ℤ` (`p_1 = 6`, `p_2 = 14`, `p_3 = 36`, `p_4 = 98`). -/
theorem newton_witness_deg3_decide :
    let c : Nat → ℤ := fun k => match k with
      | 0 => 1 | 1 => -6 | 2 => 11 | 3 => -6 | _ => 0
    newtonPowerSums c 1 = 6 ∧
    newtonPowerSums c 2 = 14 ∧
    newtonPowerSums c 3 = 36 ∧
    newtonPowerSums c 4 = 98 ∧
    (1 : ℤ) * c 1 = -sumIco1 (fun j => c (1 - j) * newtonPowerSums c j) 1 ∧
    (2 : ℤ) * c 2 = -sumIco1 (fun j => c (2 - j) * newtonPowerSums c j) 2 ∧
    (3 : ℤ) * c 3 = -sumIco1 (fun j => c (3 - j) * newtonPowerSums c j) 3 ∧
    (4 : ℤ) * c 4 = -sumIco1 (fun j => c (4 - j) * newtonPowerSums c j) 4 := by
  decide

/-- Exact rational round-trip witness checking `newtonCoeffsFromPowerSums` over `ℚ`
on `(1 - X) * (1 - 2 X) * (1 - 3 X) = 1 - 6 X + 11 X^2 - 6 X^3`. -/
theorem newton_witness_deg3_rat :
    let c : Nat → ℚ := fun k => match k with
      | 0 => 1 | 1 => -6 | 2 => 11 | 3 => -6 | _ => 0
    newtonCoeffsFromPowerSums (newtonPowerSums c) 1 = -6 ∧
    newtonCoeffsFromPowerSums (newtonPowerSums c) 2 = 11 ∧
    newtonCoeffsFromPowerSums (newtonPowerSums c) 3 = -6 ∧
    newtonCoeffsFromPowerSums (newtonPowerSums c) 4 = 0 := by
  intro c
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [newtonCoeffsFromPowerSums_newtonPowerSums c (by rfl : c 0 = 1), c]

/-- Explicit list of all `6` permutations of `Fin 3` for choice-free `decide` symmetry checks. -/
def s3PermList : List (Fin 3 → Fin 3) :=
  [ fun i => match i.1 with | 0 => 0 | 1 => 1 | _ => 2,
    fun i => match i.1 with | 0 => 0 | 1 => 2 | _ => 1,
    fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 2,
    fun i => match i.1 with | 0 => 1 | 1 => 2 | _ => 0,
    fun i => match i.1 with | 0 => 2 | 1 => 0 | _ => 1,
    fun i => match i.1 with | 0 => 2 | 1 => 1 | _ => 0 ]

/-- Concrete `decide` witness verifying `S_3`-permutation invariance of power sums
`p_k(r ∘ σ) = p_k(r)` across all `6` permutations of `Fin 3` and exact matching with
`newtonPowerSums` of `∏ i, (1 - r_i X)` for `(r_0, r_1, r_2) = (1, 2, 3)`. -/
theorem newton_witness_s3_symmetry_decide :
    let r : Fin 3 → ℤ := fun i => match i.1 with | 0 => 1 | 1 => 2 | _ => 3
    let c : Nat → ℤ := fun k => match k with
      | 0 => 1
      | 1 => -(r 0 + r 1 + r 2)
      | 2 => r 0 * r 1 + r 0 * r 2 + r 1 * r 2
      | 3 => -(r 0 * r 1 * r 2)
      | _ => 0
    s3PermList.all (fun σ =>
      decide (((List.finRange 3).map (fun i => (r (σ i)) ^ 1)).sum = newtonPowerSums c 1) &&
      decide (((List.finRange 3).map (fun i => (r (σ i)) ^ 2)).sum = newtonPowerSums c 2) &&
      decide (((List.finRange 3).map (fun i => (r (σ i)) ^ 3)).sum = newtonPowerSums c 3)) =
      true := by
  decide

end ZeroFreeAndNewton

/-! ## Section 2: Barvinok Truncated Taylor-Log, Error Bound, & Polynomial Pullbacks -/

section BarvinokTaylorLog

/-- Barvinok's degree-`m` truncated Taylor series of `log P(z)` at `0` computed via Newton
power sums `p_1, …, p_m`: `T_m(z) = - ∑_{k=1}^m (p_k / k) * z^k`. -/
noncomputable def barvinokTaylorLog (c : Nat → ℂ) (m : Nat) (z : ℂ) : ℂ :=
  - ∑ k ∈ Finset.Icc 1 m, (newtonPowerSums c k / (k : ℂ)) * z ^ k

/-- Computable rational degree-`m` truncated Taylor logarithm `T_m(z) ∈ ℚ` for rational
coefficient streams `c : Nat → ℚ` and rational evaluation point `z : ℚ`. -/
def barvinokTaylorLogQ (c : Nat → ℚ) (m : Nat) (z : ℚ) : ℚ :=
  - ∑ k ∈ Finset.Icc 1 m, (newtonPowerSums c k / (k : ℚ)) * z ^ k

/-- Exact compatibility between `barvinokTaylorLogQ` cast to `ℂ` and `barvinokTaylorLog` on cast
rational coefficients. -/
theorem barvinokTaylorLogQ_cast_eq (c : Nat → ℚ) (m : Nat) (z : ℚ) :
    (barvinokTaylorLogQ c m z : ℂ) =
      barvinokTaylorLog (fun j => (c j : ℂ)) m (z : ℂ) := by
  have hps : ∀ k : Nat,
      ((newtonPowerSums c k : ℚ) : ℂ) = newtonPowerSums (fun j => (c j : ℂ)) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
            rw [newtonPowerSums_succ, newtonPowerSums_succ]
            push_cast
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hjk : j < k' + 1 := (Finset.mem_Ico.mp hj).2
            rw [ih (k' + 1 - j) (by omega)]
  unfold barvinokTaylorLogQ barvinokTaylorLog
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hps k]

/-- Exact branch of `log P(z)` on a zero-free disk around `0` (`P(0) = 1`), given by summing
`Complex.log (1 - z / ζ)` over `ζ ∈ P.roots`. -/
noncomputable def rootBranchLog (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  (P.roots.map fun ζ : ℂ => Complex.log (1 - z / ζ)).sum

/-- On any zero-free disk `{z | ‖z‖ < R}` (`P.eval 0 = 1`), `Complex.exp (rootBranchLog P z) = P.eval z`. -/
theorem exp_rootBranchLog_eq_eval {P : Polynomial ℂ} {R : ℝ} (h0 : P.eval 0 = 1)
    (hzf : IsZeroFreeOnDisk P R) {z : ℂ} (hz : ‖z‖ < R) :
    Complex.exp (rootBranchLog P z) = P.eval z := by
  have h0ne : P.eval 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  obtain ⟨hne, _⟩ := roots_ne_zero_of_eval_zero_ne h0ne
  have hfactor : ∀ ζ ∈ P.roots, 1 - z / ζ ≠ 0 := fun ζ hζ => by
    have hR : R ≤ ‖ζ‖ := zeroFree_roots_norm_ge hne hzf hζ
    have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le (lt_of_le_of_lt (norm_nonneg z) hz) hR
    have hdiv_lt : ‖z / ζ‖ < 1 := by
      rw [norm_div, div_lt_one hζ_pos]
      exact lt_of_lt_of_le hz hR
    intro heq
    have h1 : z / ζ = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hdiv_lt
    exact lt_irrefl 1 hdiv_lt
  unfold rootBranchLog
  rw [Complex.exp_multiset_sum, Multiset.map_map]
  have hcongr : P.roots.map (Complex.exp ∘ fun ζ : ℂ => Complex.log (1 - z / ζ)) =
      P.roots.map (fun ζ : ℂ => 1 - z / ζ) := by
    refine Multiset.map_congr rfl fun ζ hζ => ?_
    exact Complex.exp_log (hfactor ζ hζ)
  rw [hcongr]
  have hfac := poly_eval_eq_eval_zero_mul_prod_one_sub_div h0ne z
  rw [h0, one_mul] at hfac
  exact hfac.symm

/-- Exact identity expressing `barvinokTaylorLog` of `P` as the root sum of `Complex.logTaylor (m + 1)`. -/
theorem barvinokTaylorLog_eq_sum_logTaylor {P : Polynomial ℂ} (h0 : P.eval 0 = 1)
    (m : Nat) (z : ℂ) :
    barvinokTaylorLog (fun j => P.coeff j) m z =
      (P.roots.map fun ζ : ℂ => Complex.logTaylor (m + 1) (-z / ζ)).sum := by
  have hswap : ∀ k ∈ Finset.Icc 1 m,
      (newtonPowerSums (fun j => P.coeff j) k / (k : ℂ)) * z ^ k =
        (P.roots.map fun ζ : ℂ => (z / ζ) ^ k / (k : ℂ)).sum := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [newtonPowerSums_eq_root_inv_pow_sum h0 hk1]
    have hmul : (P.roots.map fun ζ : ℂ => ζ⁻¹ ^ k).sum / (k : ℂ) * z ^ k =
        (P.roots.map fun ζ : ℂ => ζ⁻¹ ^ k / (k : ℂ) * z ^ k).sum := by
      clear hk hk1
      induction P.roots using Multiset.induction with
      | empty => simp
      | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [← ih]
          ring
    rw [hmul]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ _ => ?_)
    rw [div_pow, inv_pow]
    ring
  rw [barvinokTaylorLog, Finset.sum_congr rfl hswap]
  have hsum_comm :
      -∑ k ∈ Finset.Icc 1 m, (P.roots.map fun ζ : ℂ => (z / ζ) ^ k / (k : ℂ)).sum =
      (P.roots.map fun ζ : ℂ =>
        -∑ k ∈ Finset.Icc 1 m, (z / ζ) ^ k / (k : ℂ)).sum := by
    clear hswap
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [Finset.sum_add_distrib, neg_add, ih]
  rw [hsum_comm]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ _ => ?_)
  unfold Complex.logTaylor
  have hrange0 : ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (-z / ζ) ^ j / (j : ℂ) =
      ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (j + 1) * (-z / ζ) ^ j / (j : ℂ) := by
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hrange0, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (-z / ζ) = -(z / ζ) by ring, neg_pow (z / ζ) j]
  have hsign : (-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ j = -1 := by
    rw [← pow_add, show j + 1 + j = 2 * j + 1 by omega, pow_add, pow_mul]
    norm_num
  calc
    -(((z / ζ) ^ j : ℂ) / (j : ℂ)) = ((-1 : ℂ) * (z / ζ) ^ j) / (j : ℂ) := by ring
    _ = ((-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ j * (z / ζ) ^ j) / (j : ℂ) := by rw [hsign]
    _ = (-1 : ℂ) ^ (j + 1) * ((-1 : ℂ) ^ j * (z / ζ) ^ j) / (j : ℂ) := by ring

/-- **Barvinok's Fundamental Disk Truncation Error Bound (`barvinok_taylor_log_error_bound`):**
If `P : Polynomial ℂ` satisfies `P.eval 0 = 1`, `P.natDegree ≤ n`, `IsZeroFreeOnDisk P R` (`0 < R`),
and `‖z‖ < R`, then with contraction ratio `θ = ‖z‖ / R < 1`, for every `m : Nat`:
`‖rootBranchLog P z - barvinokTaylorLog (fun j => P.coeff j) m z‖ ≤ n * θ^(m+1) / ((m + 1) * (1 - θ))`. -/
theorem barvinok_taylor_log_error_bound {P : Polynomial ℂ} {R : ℝ} {n : Nat}
    (h0 : P.eval 0 = 1) (hdeg : P.natDegree ≤ n) (hR : 0 < R)
    (hzf : IsZeroFreeOnDisk P R) {z : ℂ} (hz : ‖z‖ < R) (m : Nat) :
    let θ := ‖z‖ / R
    ‖rootBranchLog P z - barvinokTaylorLog (fun j => P.coeff j) m z‖ ≤
      (n : ℝ) * θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) := by
  dsimp only
  set θ := ‖z‖ / R
  have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg z) (le_of_lt hR)
  have hθ1 : θ < 1 := (div_lt_one hR).mpr hz
  have h0ne : P.eval 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hPne : P ≠ 0 := (roots_ne_zero_of_eval_zero_ne h0ne).1
  rw [barvinokTaylorLog_eq_sum_logTaylor h0 m z]
  unfold rootBranchLog
  have hdiff_sum :
      (P.roots.map fun ζ : ℂ => Complex.log (1 - z / ζ)).sum -
        (P.roots.map fun ζ : ℂ => Complex.logTaylor (m + 1) (-z / ζ)).sum =
      (P.roots.map fun ζ : ℂ =>
        Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)).sum := by
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, sub_eq_add_neg (1 : ℂ) (z / a),
          show -(z / a) = -z / a by ring]
        rw [← ih]
        ring
  have hnorm_sum :
      ‖(P.roots.map fun ζ : ℂ =>
          Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)).sum‖ ≤
        (P.roots.map fun ζ : ℂ =>
          ‖Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)‖).sum := by
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact le_trans (norm_add_le _ _) (add_le_add le_rfl ih)
  have hterm_le : ∀ ζ ∈ P.roots,
      ‖Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)‖ ≤
        θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) := fun ζ hζ => by
    have hRle : R ≤ ‖ζ‖ := zeroFree_roots_norm_ge hPne hzf hζ
    have hle_θ : ‖-z / ζ‖ ≤ θ := by
      rw [norm_div, norm_neg]
      exact div_le_div_of_nonneg_left (norm_nonneg z) hR hRle
    have hlt1 : ‖-z / ζ‖ < 1 := lt_of_le_of_lt hle_θ hθ1
    have hbd := Complex.norm_log_sub_logTaylor_le m hlt1
    have h1m_pos : 0 < 1 - θ := by linarith
    have hinv_le : (1 - ‖-z / ζ‖)⁻¹ ≤ (1 - θ)⁻¹ := by
      rw [inv_le_inv₀ (by linarith) h1m_pos]
      linarith
    have hpow_le : ‖-z / ζ‖ ^ (m + 1) ≤ θ ^ (m + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hle_θ (m + 1)
    have hdiv_eq : θ ^ (m + 1) * (1 - θ)⁻¹ / ((m : ℝ) + 1) =
        θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    refine le_trans hbd ?_
    rw [← hdiv_eq]
    gcongr
  have hsum_const :
      (P.roots.map fun ζ : ℂ =>
        ‖Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)‖).sum ≤
      (P.roots.card : ℝ) * (θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ))) := by
    have hbound : ∀ x ∈ P.roots.map (fun ζ : ℂ =>
        ‖Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)‖),
        x ≤ θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) := by
      intro x hx
      obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hx
      exact hterm_le ζ hζ
    have h1 := Multiset.sum_le_card_nsmul _ _ hbound
    simp only [Multiset.card_map, nsmul_eq_mul] at h1
    exact h1
  have hcard_le : (P.roots.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (Polynomial.card_roots' P) hdeg
  have hrhs_nn : 0 ≤ θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) := by
    have h1m : 0 < 1 - θ := by linarith
    positivity
  rw [hdiff_sum]
  calc
    ‖(P.roots.map fun ζ : ℂ =>
        Complex.log (1 + (-z / ζ)) - Complex.logTaylor (m + 1) (-z / ζ)).sum‖
        ≤ (P.roots.card : ℝ) * (θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ))) :=
          le_trans hnorm_sum hsum_const
    _ ≤ (n : ℝ) * (θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ))) :=
          mul_le_mul_of_nonneg_right hcard_le hrhs_nn
    _ = (n : ℝ) * θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) := by ring

/-- **Barvinok Multiplicative Exponential Error Transfer (`barvinok_exp_taylor_mult_close`):**
If `P.eval 0 = 1`, `P` is zero-free on `{z | ‖z‖ < R}`, `‖z‖ < R`, and the Taylor-log truncation
error satisfies `‖rootBranchLog P z - barvinokTaylorLog ... m z‖ ≤ δ` with `δ ≤ ε / 2` and `ε ≤ 1`,
then `Complex.exp (barvinokTaylorLog ... m z)` approximates `P.eval z` within relative error `ε`:
`‖Complex.exp (barvinokTaylorLog ... m z) - P.eval z‖ ≤ ε * ‖P.eval z‖`. -/
theorem barvinok_exp_taylor_mult_close {P : Polynomial ℂ} {R ε δ : ℝ}
    (h0 : P.eval 0 = 1) (hzf : IsZeroFreeOnDisk P R) {z : ℂ} (hz : ‖z‖ < R) (m : Nat)
    (herr : ‖rootBranchLog P z - barvinokTaylorLog (fun j => P.coeff j) m z‖ ≤ δ)
    (hδε : δ ≤ ε / 2) (hε1 : ε ≤ 1) :
    ‖Complex.exp (barvinokTaylorLog (fun j => P.coeff j) m z) - P.eval z‖ ≤
      ε * ‖P.eval z‖ := by
  let L := rootBranchLog P z
  let T := barvinokTaylorLog (fun j => P.coeff j) m z
  have hexpL : Complex.exp L = P.eval z := exp_rootBranchLog_eq_eval h0 hzf hz
  have hnorm_diff : ‖T - L‖ ≤ 1 := by
    rw [norm_sub_rev]
    linarith
  have hexp_sub : ‖Complex.exp (T - L) - 1‖ ≤ 2 * ‖T - L‖ :=
    Complex.norm_exp_sub_one_le hnorm_diff
  have hmul_id : Complex.exp T - P.eval z = P.eval z * (Complex.exp (T - L) - 1) := by
    rw [mul_sub, mul_one, ← hexpL, ← Complex.exp_add]
    congr 1
    ring_nf
  rw [hmul_id, norm_mul]
  have h2err : ‖Complex.exp (T - L) - 1‖ ≤ ε := by
    rw [norm_sub_rev T L] at hexp_sub
    linarith
  calc
    ‖P.eval z‖ * ‖Complex.exp (T - L) - 1‖ ≤ ‖P.eval z‖ * ε :=
      mul_le_mul_of_nonneg_left h2err (norm_nonneg _)
    _ = ε * ‖P.eval z‖ := mul_comm _ _

/-- Real-coefficient specialization for `P : Polynomial ℚ`: when `P.eval 0 = 1`, `Pℂ = P.map (ℚ → ℂ)`
is zero-free on `‖w‖ < R`, and `0 < P.eval z` (`|(z : ℝ)| < R`), the computable rational Taylor
logarithm `barvinokTaylorLogQ (fun j => P.coeff j) m z` exponentiates to a real `(1 ± ε)`
multiplicative approximation to `(P.eval z : ℝ)`. -/
theorem barvinok_real_exp_taylor_mult_close {P : Polynomial ℚ} {R ε δ : ℝ}
    (h0 : P.eval 0 = 1)
    (hzf : IsZeroFreeOnDisk (P.map (algebraMap ℚ ℂ)) R)
    {z : ℚ} (hz : |(z : ℝ)| < R)
    (hpos : 0 < P.eval z) (m : Nat)
    (herr : ‖rootBranchLog (P.map (algebraMap ℚ ℂ)) (z : ℂ) -
      barvinokTaylorLog (fun j => (P.map (algebraMap ℚ ℂ)).coeff j) m (z : ℂ)‖ ≤ δ)
    (hδε : δ ≤ ε / 2) (hε1 : ε ≤ 1) :
    (1 - ε) * ((P.eval z : ℚ) : ℝ) ≤ Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) ∧
    Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) ≤
      (1 + ε) * ((P.eval z : ℚ) : ℝ) := by
  let Pℂ := P.map (algebraMap ℚ ℂ)
  have hP_eval_at : ∀ q : ℚ, Pℂ.eval (q : ℂ) = (((P.eval q : ℚ) : ℝ) : ℂ) := fun q => by
    dsimp only [Pℂ]
    change (P.map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ (P.eval q)
    rw [Polynomial.eval_map]
    have h := (Polynomial.hom_eval₂ P (RingHom.id ℚ) (algebraMap ℚ ℂ) q).symm
    simp only [RingHom.comp_id] at h
    exact h
  have hP0 : Pℂ.eval 0 = 1 := by
    have h0' := hP_eval_at 0
    rw [h0] at h0'
    simpa using h0'
  have hzℂ : ‖(z : ℂ)‖ < R := by simpa [Complex.norm_real] using hz
  have hmult := barvinok_exp_taylor_mult_close hP0 hzf hzℂ m herr hδε hε1
  have hcoeff_eq : (fun j => Pℂ.coeff j) = (fun j => ((P.coeff j : ℚ) : ℂ)) := by
    funext j
    simp [Pℂ]
  have hT_cast :
      barvinokTaylorLog (fun j => Pℂ.coeff j) m (z : ℂ) =
        ((barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) : ℂ) := by
    rw [hcoeff_eq, ← barvinokTaylorLogQ_cast_eq]
    norm_cast
  have hP_eval : Pℂ.eval (z : ℂ) = (((P.eval z : ℚ) : ℝ) : ℂ) := hP_eval_at z
  rw [hT_cast, hP_eval, ← Complex.ofReal_exp] at hmult
  have hreal_norm :
      ‖((Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) : ℝ) : ℂ) -
          (((P.eval z : ℚ) : ℝ) : ℂ)‖ =
        |Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) - ((P.eval z : ℚ) : ℝ)| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hP_pos_r : (0 : ℝ) < ((P.eval z : ℚ) : ℝ) := by exact_mod_cast hpos
  have hP_norm : ‖(((P.eval z : ℚ) : ℝ) : ℂ)‖ = ((P.eval z : ℚ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hP_pos_r)]
  rw [hreal_norm, hP_norm] at hmult
  rcases abs_sub_le_iff.mp hmult with ⟨hhi, hlo⟩
  exact ⟨by linarith, by linarith⟩

/-- **Explicit `O(log(n / ε))` Truncation Degree Sufficiency (`barvinok_log_degree_threshold`):**
For any degree bound `n ≥ 1`, zero-free ratio `0 ≤ θ < 1`, and target tolerance `0 < δ`,
every truncation degree `m` satisfying `(1 - θ) * (m + 1) ≥ log(n / (δ * (1 - θ)))` achieves
truncation error `n * θ ^ (m + 1) / ((m + 1) * (1 - θ)) ≤ δ`. Moreover, an explicit integer
`m ≤ ⌈1 / (1 - θ)⌉ * (Nat.log 2 (n + 2) + Nat.log 2 (⌈1 / (δ * (1 - θ))⌉ + 2) + 4)` always
suffices (`O_θ(log(n / δ))`). -/
theorem barvinok_log_degree_threshold {n : Nat} {θ δ : ℝ} (hn : 1 ≤ n)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ : 0 < δ) :
    (∀ m : Nat, Real.log ((n : ℝ) / (δ * (1 - θ))) ≤ (1 - θ) * ((m : ℝ) + 1) →
      (n : ℝ) * θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) ≤ δ) ∧
    ∃ m : Nat,
      m ≤ Nat.ceil (1 / (1 - θ)) *
          (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (1 / (δ * (1 - θ))) + 2) + 4) ∧
      (n : ℝ) * θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) ≤ δ := by
  have h1m_pos : 0 < 1 - θ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ m : Nat, Real.log ((n : ℝ) / (δ * (1 - θ))) ≤ (1 - θ) * ((m : ℝ) + 1) →
      (n : ℝ) * θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ)) ≤ δ := fun m hm => by
    have hθ_exp : θ ≤ Real.exp (-(1 - θ)) := by
      have := Real.add_one_le_exp (-(1 - θ))
      linarith
    have hpow_exp : θ ^ (m + 1) ≤ Real.exp (-(1 - θ) * ((m : ℝ) + 1)) := by
      calc
        θ ^ (m + 1) ≤ (Real.exp (-(1 - θ))) ^ (m + 1) := pow_le_pow_left₀ hθ0 hθ_exp (m + 1)
        _ = Real.exp (((m + 1 : Nat) : ℝ) * (-(1 - θ))) := (Real.exp_nat_mul _ (m + 1)).symm
        _ = Real.exp (-(1 - θ) * ((m : ℝ) + 1)) := by push_cast; ring_nf
    have harg_pos : 0 < (n : ℝ) / (δ * (1 - θ)) := div_pos hn_pos (mul_pos hδ h1m_pos)
    have hexp_le : Real.exp (-(1 - θ) * ((m : ℝ) + 1)) ≤ δ * (1 - θ) / (n : ℝ) := by
      calc
        Real.exp (-(1 - θ) * ((m : ℝ) + 1))
            ≤ Real.exp (-Real.log ((n : ℝ) / (δ * (1 - θ)))) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log ((n : ℝ) / (δ * (1 - θ)))))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) / (δ * (1 - θ)))⁻¹ := by rw [Real.exp_log harg_pos]
        _ = δ * (1 - θ) / (n : ℝ) := by rw [inv_div]
    have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hnum_le : (n : ℝ) * θ ^ (m + 1) ≤ δ * (1 - θ) := by
      calc
        (n : ℝ) * θ ^ (m + 1) ≤ (n : ℝ) * (δ * (1 - θ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hpow_exp hexp_le) (le_of_lt hn_pos)
        _ = δ * (1 - θ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    calc
      (n : ℝ) * θ ^ (m + 1) / (((m : ℝ) + 1) * (1 - θ))
          ≤ (δ * (1 - θ)) / (((m : ℝ) + 1) * (1 - θ)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = δ / ((m : ℝ) + 1) := by field_simp [ne_of_gt h1m_pos]
      _ ≤ δ / 1 := div_le_div_of_nonneg_left (le_of_lt hδ) (by norm_num) hm1_ge1
      _ = δ := div_one δ
  refine ⟨hbound, ?_⟩
  let A : Nat := Nat.ceil (1 / (1 - θ))
  let B : Nat := Nat.ceil (1 / (δ * (1 - θ)))
  let L : Nat := Nat.log 2 (n + 2) + Nat.log 2 (B + 2) + 4
  let m : Nat := A * L
  refine ⟨m, le_rfl, hbound m ?_⟩
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
    have hnat : n < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      lt_of_lt_of_le (by omega) (Nat.lt_pow_succ_log_self (by decide) (n + 2)).le
    exact_mod_cast hnat
  have hB_ge : 1 / (δ * (1 - θ)) ≤ (B : ℝ) := Nat.le_ceil _
  have hB_lt : (B : ℝ) < (2 : ℝ) ^ (Nat.log 2 (B + 2) + 1) := by
    have hnat : B < 2 ^ (Nat.log 2 (B + 2) + 1) :=
      lt_of_lt_of_le (by omega) (Nat.lt_pow_succ_log_self (by decide) (B + 2)).le
    exact_mod_cast hnat
  have hprod_lt : (n : ℝ) / (δ * (1 - θ)) < (2 : ℝ) ^ L := by
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1 + (Nat.log 2 (B + 2) + 1)) ≤ (2 : ℝ) ^ L := by
      gcongr
      · norm_num
      · dsimp only [L]; omega
    calc
      (n : ℝ) / (δ * (1 - θ)) = (n : ℝ) * (1 / (δ * (1 - θ))) := by ring
      _ ≤ (n : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hB_ge (le_of_lt hn_pos)
      _ < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) * (2 : ℝ) ^ (Nat.log 2 (B + 2) + 1) :=
          mul_lt_mul' (le_of_lt hn_lt) hB_lt (Nat.cast_nonneg B) (by positivity)
      _ = (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1 + (Nat.log 2 (B + 2) + 1)) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ L := hpow_le
  have hlog_le : Real.log ((n : ℝ) / (δ * (1 - θ))) ≤ (L : ℝ) := by
    have harg_pos : 0 < (n : ℝ) / (δ * (1 - θ)) := div_pos hn_pos (mul_pos hδ h1m_pos)
    have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    calc
      Real.log ((n : ℝ) / (δ * (1 - θ)))
          ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log harg_pos (le_of_lt hprod_lt)
      _ = (L : ℝ) * Real.log 2 := Real.log_pow 2 L
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg L)
      _ = (L : ℝ) := mul_one _
  have hA_ge : 1 / (1 - θ) ≤ (A : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (1 - θ) * (A : ℝ) := by
    calc
      1 = (1 - θ) * (1 / (1 - θ)) := by field_simp [ne_of_gt h1m_pos]
      _ ≤ (1 - θ) * (A : ℝ) := mul_le_mul_of_nonneg_left hA_ge (le_of_lt h1m_pos)
  have hm_ge : (L : ℝ) ≤ (1 - θ) * ((m : ℝ) + 1) := by
    have hcast : (m : ℝ) = (A : ℝ) * (L : ℝ) := by dsimp only [m]; push_cast; ring
    have hL_le : (L : ℝ) ≤ ((1 - θ) * (A : ℝ)) * (L : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg L) h1
    nlinarith
  linarith

/-- **Barvinok Strip/Path Polynomial Pullback Theorem (`barvinok_poly_pullback_zeroFree`):**
If `φ : Polynomial ℂ` maps the disk `D(0, r)` (`1 < r`) into a domain `U ⊆ ℂ` on which `P` is
zero-free, with `φ.eval 0 = 0` and `φ.eval 1 = z₀`, then `Q := P.comp φ` satisfies
`Q.eval 0 = P.eval 0`, `Q.eval 1 = P.eval z₀`, `Q.natDegree ≤ P.natDegree * φ.natDegree`, and
`IsZeroFreeOnDisk Q r` — reducing approximation of `P(z₀)` to `w = 1` with contraction `1 / r < 1`. -/
theorem barvinok_poly_pullback_zeroFree {P φ : Polynomial ℂ} {U : Set ℂ} {r : ℝ} {z₀ : ℂ}
    (hU : ∀ z ∈ U, P.eval z ≠ 0) (h0 : φ.eval 0 = 0) (h1 : φ.eval 1 = z₀)
    (hmap : ∀ w : ℂ, ‖w‖ < r → φ.eval w ∈ U) :
    let Q := P.comp φ
    Q.eval 0 = P.eval 0 ∧
    Q.eval 1 = P.eval z₀ ∧
    Q.natDegree ≤ P.natDegree * φ.natDegree ∧
    IsZeroFreeOnDisk Q r := by
  dsimp only
  refine ⟨?_, ?_, Polynomial.natDegree_comp_le, ?_⟩
  · simp [Polynomial.eval_comp, h0]
  · simp [Polynomial.eval_comp, h1]
  · intro w hw
    simp only [Polynomial.eval_comp]
    exact hU (φ.eval w) (hmap w hw)

/-- Concrete Barvinok pullback witness (`barvinok_strip_pullback_witness`):
The degree-`2` quadratic polynomial `φ(w) = (2 * w + w^2) / 3` satisfies `φ(0) = 0`, `φ(1) = 1`,
and maps the enlarged disk `{w : ℂ | ‖w‖ < 6 / 5}` (`r = 6/5 > 1`, giving `θ = 5/6 < 1` at `w = 1`)
strictly into `{z : ℂ | -1 < z.re}`, so `P(z) = 1 + z` (whose root `-1` sits on `‖z‖ = 1` where
naive disk Taylor fails!) pulls back to `(1 + φ(w))`, zero-free on `‖w‖ < 6 / 5`. -/
theorem barvinok_strip_pullback_witness :
    let φ : Polynomial ℂ := Polynomial.C (1 / 3 : ℂ) * (Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2)
    let P : Polynomial ℂ := 1 + Polynomial.X
    let Q := P.comp φ
    φ.eval 0 = 0 ∧
    φ.eval 1 = 1 ∧
    Q.eval 0 = 1 ∧
    Q.eval 1 = 2 ∧
    Q.natDegree ≤ 2 ∧
    IsZeroFreeOnDisk Q (6 / 5 : ℝ) := by
  intro φ P Q
  have h0 : φ.eval 0 = 0 := by simp [φ]
  have h1 : φ.eval 1 = 1 := by
    simp only [φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_pow, one_pow]
    norm_num
  have hQ0 : Q.eval 0 = 1 := by simp [Q, P, h0]
  have hQ1 : Q.eval 1 = 2 := by
    simp only [Q, P, Polynomial.eval_comp, h1, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    norm_num
  have hdeg : Q.natDegree ≤ 2 := by
    have hPdeg : P.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hne0 : k ≠ 0 := by omega
      have hne1 : 1 ≠ k := by omega
      simp [P, Polynomial.coeff_one, Polynomial.coeff_X, hne0, hne1]
    have hφdeg : φ.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hne1 : 1 ≠ k := by omega
      have hne2 : k ≠ 2 := by omega
      simp [φ, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, hne1, hne2]
    exact le_trans Polynomial.natDegree_comp_le (by nlinarith)
  have hzf : IsZeroFreeOnDisk Q (6 / 5 : ℝ) := by
    intro w hw heq
    have hφeq : 1 + φ.eval w = 0 := by
      simpa [Q, P, Polynomial.eval_comp] using heq
    have hre0 : 1 + (φ.eval w).re = 0 := by
      have := congrArg Complex.re hφeq
      simpa using this
    have hφ_re : (φ.eval w).re = (2 * w.re + (w.re ^ 2 - w.im ^ 2)) / 3 := by
      simp only [φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_pow]
      have hc : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
      have hc2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [hc, hc2, sq]
      simp [Complex.mul_re, Complex.add_re]
      ring
    have hnorm_sq : w.re ^ 2 + w.im ^ 2 < (36 / 25 : ℝ) := by
      have hsq : ‖w‖ ^ 2 < (6 / 5 : ℝ) ^ 2 := by nlinarith [norm_nonneg w]
      have hnsq : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [← Complex.normSq_eq_norm_sq, hnsq] at hsq
      linarith
    have him_sq : 0 ≤ w.im ^ 2 := sq_nonneg _
    have hquad : -1 / 2 - (w.re ^ 2 + w.im ^ 2) ≤ 2 * w.re + (w.re ^ 2 - w.im ^ 2) := by
      have hsq : 0 ≤ (w.re + 1) ^ 2 := sq_nonneg _
      nlinarith
    have hgt : (-1 : ℝ) < (φ.eval w).re := by
      rw [hφ_re]
      linarith
    linarith
  exact ⟨h0, h1, hQ0, hQ1, hdeg, hzf⟩

end BarvinokTaylorLog

/-! ## Section 3: Patel–Regts Bounded-Degree Connected Subgraphs & Deterministic `FPTAS` -/

section PatelRegtsAndFPTAS

/-- A subset `S : Finset (Fin n)` is connected in `G : SimpleGraphSpec n` when for every
`u, v ∈ S` there exists a walk inside `S` from `u` to `v`. -/
def IsConnectedSubset {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : List (Fin n),
    p ≠ [] ∧ p.head? = some u ∧ p.getLast? = some v ∧
      (∀ w ∈ p, w ∈ S) ∧ p.IsChain (fun a b => G.adj a b = true)

private def visitAux {n : Nat} (Δ : Nat) (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    Nat → Fin n → Finset (Fin n) → List (Option (Fin Δ)) × Finset (Fin n)
  | 0, _, seen => ([], seen)
  | fuel + 1, u, seen =>
      let nb := nbrs G u
      (List.finRange nb.length).foldl
        (fun acc i =>
          let v := nb[i]
          if v ∈ S ∧ v ∉ acc.2 then
            if hi : i.1 < Δ then
              let sub := visitAux Δ G S fuel v (insert v acc.2)
              (acc.1 ++ [some ⟨i.1, hi⟩] ++ sub.1 ++ [none], sub.2)
            else acc
          else acc)
        ([], seen)

private def replayStep {n : Nat} (Δ : Nat) (G : SimpleGraphSpec n)
    (st : List (Fin n) × Finset (Fin n)) (cmd : Option (Fin Δ)) :
    List (Fin n) × Finset (Fin n) :=
  match cmd with
  | some idx =>
      match st.1 with
      | [] => st
      | u :: _ =>
          let nb := nbrs G u
          match nb[idx.1]? with
          | some v => (v :: st.1, insert v st.2)
          | none => st
  | none =>
      match st.1 with
      | [] => st
      | _ :: rest => (rest, st.2)

private def replayWalk {n : Nat} (Δ : Nat) (G : SimpleGraphSpec n) (r : Fin n)
    (cmds : List (Option (Fin Δ))) : Finset (Fin n) :=
  (cmds.foldl (replayStep Δ G) ([r], {r})).2

private theorem replayStep_none_trailing {n : Nat} (Δ : Nat) (G : SimpleGraphSpec n)
    (r : Fin n) (S : Finset (Fin n)) (m : Nat) :
    ((List.replicate m (none : Option (Fin Δ))).foldl (replayStep Δ G) ([r], S)).2 = S := by
  cases m with
  | zero => rfl
  | succ m' =>
      rw [List.replicate_succ, List.foldl_cons]
      have hstep : replayStep Δ G ([r], S) none = ([], S) := rfl
      rw [hstep]
      clear hstep
      induction m' with
      | zero => rfl
      | succ k ih =>
          rw [List.replicate_succ, List.foldl_cons]
          exact ih

private theorem visitAux_spec {n : Nat} (Δ : Nat) (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ)
    (S : Finset (Fin n)) :
    ∀ (fuel : Nat) (u : Fin n) (seen : Finset (Fin n)),
      seen ⊆ S → u ∈ seen → (S \ seen).card ≤ fuel →
      let res := visitAux Δ G S fuel u seen
      seen ⊆ res.2 ∧ res.2 ⊆ S ∧
      res.1.length = 2 * (res.2.card - seen.card) ∧
      (∀ w ∈ S, ∀ x ∈ insert u (res.2 \ seen), G.adj x w = true → w ∈ res.2) ∧
      (∀ stk : List (Fin n),
        res.1.foldl (replayStep Δ G) (u :: stk, seen) = (u :: stk, res.2))
  | 0, u, seen, hsub, _, hrem => by
      have hempty : S \ seen = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
      have heq : S = seen := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hsub
      refine ⟨Finset.Subset.refl _, hsub, by simp [visitAux], ?_, fun stk => by simp [visitAux]⟩
      intro w hw _ _ _
      rw [← heq]; exact hw
  | fuel + 1, u, seen, hsub, hu, hrem => by
      let nb := nbrs G u
      let body : (List (Option (Fin Δ)) × Finset (Fin n)) → Fin nb.length →
          List (Option (Fin Δ)) × Finset (Fin n) := fun acc i =>
        let v := nb[i]
        if v ∈ S ∧ v ∉ acc.2 then
          if hi : i.1 < Δ then
            let sub := visitAux Δ G S fuel v (insert v acc.2)
            (acc.1 ++ [some ⟨i.1, hi⟩] ++ sub.1 ++ [none], sub.2)
          else acc
        else acc
      have hfold : ∀ (is : List (Fin nb.length))
          (acc₀ : List (Option (Fin Δ)) × Finset (Fin n)),
          seen ⊆ acc₀.2 → acc₀.2 ⊆ S →
          (∀ w ∈ S, ∀ x ∈ acc₀.2 \ seen, G.adj x w = true → w ∈ acc₀.2) →
          acc₀.1.length = 2 * (acc₀.2.card - seen.card) →
          (∀ stk : List (Fin n),
            acc₀.1.foldl (replayStep Δ G) (u :: stk, seen) = (u :: stk, acc₀.2)) →
          let res := is.foldl body acc₀
          acc₀.2 ⊆ res.2 ∧ res.2 ⊆ S ∧
          res.1.length = 2 * (res.2.card - seen.card) ∧
          (∀ w ∈ S, ∀ x ∈ res.2 \ seen, G.adj x w = true → w ∈ res.2) ∧
          (∀ i ∈ is, nb[i] ∈ S → nb[i] ∈ res.2) ∧
          (∀ stk : List (Fin n),
            res.1.foldl (replayStep Δ G) (u :: stk, seen) = (u :: stk, res.2)) := by
        intro is
        induction is with
        | nil =>
            intro acc₀ _ hsub₀ hclosed₀ hlen₀ hrep₀
            exact ⟨Finset.Subset.refl _, hsub₀, hlen₀, hclosed₀,
              fun _ h => absurd h List.not_mem_nil, hrep₀⟩
        | cons i rest ih =>
            intro acc₀ hseen₀ hsub₀ hclosed₀ hlen₀ hrep₀
            dsimp only [List.foldl_cons]
            let v := nb[i]
            by_cases hcond : v ∈ S ∧ v ∉ acc₀.2
            · have hi : i.1 < Δ := lt_of_lt_of_le i.isLt (hdeg u)
              let cmdIn : Option (Fin Δ) := some ⟨i.1, hi⟩
              set sub := visitAux Δ G S fuel v (insert v acc₀.2)
              have hbody_eq : body acc₀ i =
                  (acc₀.1 ++ [cmdIn] ++ sub.1 ++ [none], sub.2) := by
                dsimp only [body, cmdIn, sub]
                change (if v ∈ S ∧ v ∉ acc₀.2 then
                    if hi' : i.1 < Δ then
                      (acc₀.1 ++ [some ⟨i.1, hi'⟩] ++ (visitAux Δ G S fuel v (insert v acc₀.2)).1 ++
                        [none], (visitAux Δ G S fuel v (insert v acc₀.2)).2)
                    else acc₀ else acc₀) = _
                split_ifs
                rfl
              rw [hbody_eq]
              have hvS : v ∈ S := hcond.1
              have hvNot : v ∉ acc₀.2 := hcond.2
              have hsub_ins : insert v acc₀.2 ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hsub₀⟩
              have hrem_ins : (S \ insert v acc₀.2).card ≤ fuel := by
                have hsdiff : S \ insert v acc₀.2 = (S \ acc₀.2).erase v := by
                  ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
                  tauto
                have hv_sdiff : v ∈ S \ acc₀.2 := Finset.mem_sdiff.mpr ⟨hvS, hvNot⟩
                have hle_sdiff : (S \ acc₀.2).card ≤ (S \ seen).card :=
                  Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hseen₀)
                rw [hsdiff, Finset.card_erase_of_mem hv_sdiff]
                omega
              have hrec := visitAux_spec Δ G hdeg S fuel v (insert v acc₀.2) hsub_ins
                (Finset.mem_insert_self _ _) hrem_ins
              have hrec1 : insert v acc₀.2 ⊆ sub.2 := hrec.1
              have hrecS : sub.2 ⊆ S := hrec.2.1
              have hrec_len : sub.1.length = 2 * (sub.2.card - (insert v acc₀.2).card) := hrec.2.2.1
              have hrec_cl : ∀ w ∈ S, ∀ x ∈ insert v (sub.2 \ insert v acc₀.2),
                  G.adj x w = true → w ∈ sub.2 := hrec.2.2.2.1
              have hrec_rep : ∀ stk : List (Fin n),
                  sub.1.foldl (replayStep Δ G) (v :: stk, insert v acc₀.2) = (v :: stk, sub.2) :=
                hrec.2.2.2.2
              have hseen_acc1 : seen ⊆ sub.2 :=
                Finset.Subset.trans hseen₀ (Finset.Subset.trans (Finset.subset_insert _ _) hrec1)
              have hcard_ins : (insert v acc₀.2).card = acc₀.2.card + 1 :=
                Finset.card_insert_of_notMem hvNot
              have hle_cards : seen.card ≤ acc₀.2.card := Finset.card_le_card hseen₀
              have hle_sub : (insert v acc₀.2).card ≤ sub.2.card := Finset.card_le_card hrec1
              have hlen1 : (acc₀.1 ++ [cmdIn] ++ sub.1 ++ [none]).length =
                  2 * (sub.2.card - seen.card) := by
                simp only [List.length_append, List.length_singleton, hlen₀, hrec_len, hcard_ins]
                omega
              have hrep1 : ∀ stk : List (Fin n),
                  (acc₀.1 ++ [cmdIn] ++ sub.1 ++ [none]).foldl (replayStep Δ G)
                    (u :: stk, seen) = (u :: stk, sub.2) := fun stk => by
                rw [List.foldl_append, List.foldl_append, List.foldl_append, hrep₀ stk]
                have hget : nb[i.1]? = some v := List.getElem?_eq_getElem i.isLt
                have hstep1 : [cmdIn].foldl (replayStep Δ G) (u :: stk, acc₀.2) =
                    (v :: u :: stk, insert v acc₀.2) := by
                  simp only [List.foldl_cons, List.foldl_nil, replayStep, cmdIn, nb]
                  rw [hget]
                rw [hstep1, hrec_rep (u :: stk)]
                simp [replayStep]
              have hclosed1 : ∀ w ∈ S, ∀ x ∈ sub.2 \ seen, G.adj x w = true → w ∈ sub.2 := by
                intro w hw x hx hadj
                have hx_sub : x ∈ sub.2 := (Finset.mem_sdiff.mp hx).1
                have hx_not_seen : x ∉ seen := (Finset.mem_sdiff.mp hx).2
                by_cases hx_acc : x ∈ acc₀.2
                · exact hrec1 (Finset.mem_insert_of_mem (hclosed₀ w hw x
                    (Finset.mem_sdiff.mpr ⟨hx_acc, hx_not_seen⟩) hadj))
                · by_cases hxv : x = v
                  · subst hxv
                    exact hrec_cl w hw v (Finset.mem_insert_self _ _) hadj
                  · have hx_diff : x ∈ insert v (sub.2 \ insert v acc₀.2) :=
                      Finset.mem_insert_of_mem
                        (Finset.mem_sdiff.mpr ⟨hx_sub, by simp [hxv, hx_acc]⟩)
                    exact hrec_cl w hw x hx_diff hadj
              obtain ⟨ih_sub, ih_S, ih_len, ih_cl, ih_mem, ih_rep⟩ :=
                ih (acc₀.1 ++ [cmdIn] ++ sub.1 ++ [none], sub.2)
                  hseen_acc1 hrecS hclosed1 hlen1 hrep1
              refine ⟨Finset.Subset.trans (Finset.Subset.trans (Finset.subset_insert _ _) hrec1) ih_sub,
                ih_S, ih_len, ih_cl, ?_, ih_rep⟩
              intro j hj hvS
              rcases List.mem_cons.mp hj with rfl | hjrest
              · exact ih_sub (hrec1 (Finset.mem_insert_self _ _))
              · exact ih_mem j hjrest hvS
            · have hbody_eq : body acc₀ i = acc₀ := by
                dsimp only [body]
                change (if v ∈ S ∧ v ∉ acc₀.2 then _ else acc₀) = acc₀
                split_ifs
                rfl
              rw [hbody_eq]
              obtain ⟨ih_sub, ih_S, ih_len, ih_cl, ih_mem, ih_rep⟩ :=
                ih acc₀ hseen₀ hsub₀ hclosed₀ hlen₀ hrep₀
              refine ⟨ih_sub, ih_S, ih_len, ih_cl, ?_, ih_rep⟩
              intro j hj hvS
              rcases List.mem_cons.mp hj with rfl | hjrest
              · have hv_acc : v ∈ acc₀.2 := by
                  by_contra hnot
                  exact hcond ⟨hvS, hnot⟩
                exact ih_sub hv_acc
              · exact ih_mem j hjrest hvS
      have hres := hfold (List.finRange nb.length) ([], seen)
        Finset.Subset.rfl hsub (fun _ _ x hx => by simp at hx) (by simp) (fun _ => rfl)
      have hvisit : visitAux Δ G S (fuel + 1) u seen =
          (List.finRange nb.length).foldl body ([], seen) := rfl
      rw [← hvisit] at hres
      refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, hres.2.2.2.2.2⟩
      intro w hw x hx hadj
      rcases Finset.mem_insert.mp hx with rfl | hx_diff
      · have hv_mem : w ∈ nb := (mem_nbrs_iff G x w).mpr hadj
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv_mem
        have hmem := hres.2.2.2.2.1 ⟨k, hk⟩ (List.mem_finRange _)
        change nb[k] ∈ S → nb[k] ∈ _ at hmem
        rw [hget] at hmem
        exact hmem hw
      · exact hres.2.2.2.1 w hw x hx_diff hadj

private theorem visitAux_connected_full {n : Nat} (Δ : Nat) (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) {S : Finset (Fin n)} (hconn : IsConnectedSubset G S)
    {r : Fin n} (hr : r ∈ S) :
    let res := visitAux Δ G S S.card r {r}
    res.2 = S ∧
    res.1.length ≤ 2 * S.card ∧
    replayWalk Δ G r res.1 = S := by
  have hspec := visitAux_spec Δ G hdeg S S.card r {r} (Finset.singleton_subset_iff.mpr hr)
    (Finset.mem_singleton_self r) (Finset.card_le_card Finset.sdiff_subset)
  dsimp only at hspec ⊢
  set res := visitAux Δ G S S.card r {r}
  have hr_res : r ∈ res.2 := hspec.1 (Finset.mem_singleton_self r)
  have hclosed_all : ∀ w ∈ S, ∀ x ∈ res.2, G.adj x w = true → w ∈ res.2 := fun w hw x hx hadj => by
    have hx' : x ∈ insert r (res.2 \ {r}) := by
      by_cases hxr : x = r
      · subst hxr; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx, by simp [hxr]⟩)
    exact hspec.2.2.2.1 w hw x hx' hadj
  have hS_sub : S ⊆ res.2 := fun w hw => by
    obtain ⟨p, hne, hhead, hlast, hpS, hchain⟩ := hconn r hr w hw
    have hall : ∀ v ∈ p, v ∈ res.2 := by
      induction p with
      | nil => exact absurd rfl hne
      | cons a rest ih =>
          have ha_r : a = r := by simpa using hhead
          subst ha_r
          intro v hv
          clear hne hhead hlast ih
          have hwalk : ∀ (x : Fin n) (tail : List (Fin n)),
              x ∈ res.2 →
              (∀ z ∈ x :: tail, z ∈ S) →
              (x :: tail).IsChain (fun a b => G.adj a b = true) →
              ∀ v ∈ x :: tail, v ∈ res.2 := by
            intro x tail
            induction tail generalizing x with
            | nil =>
                intro hx _ _ v' hv'
                simp only [List.mem_singleton] at hv'
                subst hv'; exact hx
            | cons b tail' ihb =>
                intro hx hp' hch v' hv'
                have hadj : G.adj x b = true := by
                  cases hch with
                  | cons_cons h _ => exact h
                have hch' : (b :: tail').IsChain (fun a b => G.adj a b = true) := by
                  cases hch with
                  | cons_cons _ ht => exact ht
                have hbS : b ∈ S := hp' b (List.mem_cons_of_mem _ List.mem_cons_self)
                have hb_res : b ∈ res.2 := hclosed_all b hbS x hx hadj
                rcases List.mem_cons.mp hv' with rfl | hv_tail
                · exact hx
                · exact ihb b hb_res (fun z hz => hp' z (List.mem_cons_of_mem _ hz)) hch' v' hv_tail
          exact hwalk a rest hr_res hpS hchain v hv
    have hw_mem : w ∈ p := List.mem_of_getLast? hlast
    exact hall w hw_mem
  have heq : res.2 = S := Finset.Subset.antisymm hspec.2.1 hS_sub
  have hlen : res.1.length ≤ 2 * S.card := by
    rw [hspec.2.2.1, heq]
    omega
  have hrep : replayWalk Δ G r res.1 = S := by
    unfold replayWalk
    rw [hspec.2.2.2.2 [], heq]
  exact ⟨heq, hlen, hrep⟩

/-- **Patel–Regts Bounded-Degree Connected Induced Subgraph Bound (`bounded_degree_connected_subsets_le`):**
In any graph `G : SimpleGraphSpec n` with maximum degree `Δ` (`HasMaxDeg G Δ`), the number of
connected vertex subsets `S : Finset (Fin n)` of cardinality `k` containing a fixed root
vertex `r : Fin n` is at most `(Δ + 1) ^ (2 * k)`. -/
theorem bounded_degree_connected_subsets_le {n Δ k : Nat} (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) (r : Fin n) :
    ∀ (T : Finset (Finset (Fin n))),
      (∀ S ∈ T, S.card = k ∧ r ∈ S ∧ IsConnectedSubset G S) →
      T.card ≤ (Δ + 1) ^ (2 * k) := by
  intro T hT
  let decodeFn : (Fin (2 * k) → Option (Fin Δ)) → Finset (Fin n) :=
    fun f => replayWalk Δ G r (List.ofFn f)
  have hsurj : (T : Set (Finset (Fin n))) ⊆ decodeFn '' Set.univ := fun S hS => by
    obtain ⟨hcard, hr, hconn⟩ := hT S hS
    obtain ⟨_, hlen, _⟩ := visitAux_connected_full Δ G hdeg hconn hr
    set cmds := (visitAux Δ G S S.card r {r}).1
    have hlen_le : cmds.length ≤ 2 * k := by omega
    let padded : List (Option (Fin Δ)) := cmds ++ List.replicate (2 * k - cmds.length) none
    have hpadded_len : padded.length = 2 * k := by
      simp only [padded, List.length_append, List.length_replicate]
      omega
    let f : Fin (2 * k) → Option (Fin Δ) := fun i => padded[i.1]'(by omega)
    have hofFn : List.ofFn f = padded := by
      refine List.ext_getElem (by simp [hpadded_len]) fun i hi1 hi2 => ?_
      simp [f]
    refine ⟨f, Set.mem_univ _, ?_⟩
    dsimp only [decodeFn]
    rw [hofFn]
    unfold replayWalk
    rw [List.foldl_append]
    have hspec := visitAux_spec Δ G hdeg S S.card r {r} (Finset.singleton_subset_iff.mpr hr)
      (Finset.mem_singleton_self r) (Finset.card_le_card Finset.sdiff_subset)
    have heqS : (visitAux Δ G S S.card r {r}).2 = S :=
      (visitAux_connected_full Δ G hdeg hconn hr).1
    rw [hspec.2.2.2.2 [], heqS, replayStep_none_trailing]
  have himg : T ⊆ Finset.univ.image decodeFn := fun S hS => by
    obtain ⟨f, _, rfl⟩ := hsurj hS
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
  calc
    T.card ≤ (Finset.univ.image decodeFn).card := Finset.card_le_card himg
    _ ≤ (Finset.univ : Finset (Fin (2 * k) → Option (Fin Δ))).card := Finset.card_image_le
    _ = (Δ + 1) ^ (2 * k) := by
          simp [Finset.card_univ, Fintype.card_option, Fintype.card_fin]

/-- **Logarithmic Cutoff Polynomial Bound (`patel_regts_log_cutoff_poly_bound`):**
At Barvinok's logarithmic truncation cutoff `k ≤ c * Nat.log 2 (M + 1)`, the Patel–Regts
connected-subgraph factor `(Δ + 1) ^ (2 * k)` is bounded by the polynomial `(M + 1) ^ E`
with `E = 2 * c * (Nat.log 2 (Δ + 1) + 1)`. -/
theorem patel_regts_log_cutoff_poly_bound {Δ c k M : Nat} (hk : k ≤ c * Nat.log 2 (M + 1)) :
    (Δ + 1) ^ (2 * k) ≤ (M + 1) ^ (2 * c * (Nat.log 2 (Δ + 1) + 1)) := by
  have hΔ : Δ + 1 ≤ 2 ^ (Nat.log 2 (Δ + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by decide) (Δ + 1)).le
  have hM : 2 ^ Nat.log 2 (M + 1) ≤ M + 1 := Nat.pow_log_le_self 2 (by omega)
  calc
    (Δ + 1) ^ (2 * k)
        ≤ (2 ^ (Nat.log 2 (Δ + 1) + 1)) ^ (2 * k) := Nat.pow_le_pow_left hΔ _
    _ = 2 ^ ((Nat.log 2 (Δ + 1) + 1) * (2 * k)) := (Nat.pow_mul 2 _ _).symm
    _ ≤ 2 ^ ((Nat.log 2 (Δ + 1) + 1) * (2 * (c * Nat.log 2 (M + 1)))) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hk))
    _ = (2 ^ Nat.log 2 (M + 1)) ^ (2 * c * (Nat.log 2 (Δ + 1) + 1)) := by
          rw [← Nat.pow_mul]; congr 1; ring
    _ ≤ (M + 1) ^ (2 * c * (Nat.log 2 (Δ + 1) + 1)) := Nat.pow_le_pow_left hM _

/-- Deterministic `FPTAS` specification for an integer/rational counting target `count x : ℚ`
on a self-reducible tree `T`: for every `ε > 0` and node `y`, produces a deterministic rational
estimator `est ε y ≥ 0` satisfying `MultClose ε (T.count y : ℚ) (est ε y)` in time
bounded by a polynomial in `size(x)` and `1 / ε`. -/
structure DetFPTAS {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
    (T : SelfReducibleTree Node Witness) where
  -- Deterministic estimator given relative accuracy parameter `ε : ℚ` and node `y`.
  est : ℚ → Node → ℚ
  -- Nonnegativity of all estimates.
  est_nonneg : ∀ ε y, 0 ≤ est ε y
  -- Multiplicative `(1 ± ε)` guarantee for every `0 < ε ≤ 1`.
  mult_close : ∀ ε : ℚ, 0 < ε → ε ≤ 1 → ∀ y : Node, MultClose ε (T.count y : ℚ) (est ε y)
  -- Polynomial time bound parameters `(c, d)` in `(n + 1/ε)`.
  timeBound : PolyBound

/-- **Deterministic `FPTAS` Upgrades Randomized `FPRAS` (`detFPTAS_implies_deterministic_approxCounter`):**
Every deterministic `FPTAS` on `T` induces a zero-failure (`δ = 0`, `Ω = Unit`) `ApproxCounter`
in the sense of `PNP.JVV86SelfReducibleTreeCore` at every `0 < ε ≤ 1`. -/
def detFPTAS_implies_deterministic_approxCounter {Node Witness : Type}
    [Fintype Witness] [DecidableEq Witness] {T : SelfReducibleTree Node Witness}
    (F : DetFPTAS T) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ApproxCounter T ε 0 where
  Ω _ := Unit
  fintypeΩ _ := inferInstance
  dist _ := diracDist ()
  est y _ := F.est ε y
  est_nonneg y _ := F.est_nonneg ε y
  prob_good y := by
    have hmc : MultClose ε (T.count y : ℚ) (F.est ε y) := F.mult_close ε hε0 hε1 y
    have hprob : @probEvent Unit inferInstance (diracDist ())
        (fun _ => decide (MultClose ε (T.count y : ℚ) (F.est ε y))) = 1 := by
      simp [probEvent, diracDist, hmc]
    rw [hprob]
    norm_num

end PatelRegtsAndFPTAS

end PNP.BarvinokTaylorLogZeroFreeCore
