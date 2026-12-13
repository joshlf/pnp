/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.NonnegRankWeakRankMeasuresCore

/-!
# HY13 Non-Commutative Disjointness-Squared Polynomial, Formula Upper Bound, & Monotone Pruning

This module develops the foundational definitions and upper-bound / structural components for
Pavel Hrubeš and Amir Yehudayoff, *Formulas are Exponentially Stronger than Monotone Circuits in
Non-commutative Setting* (ECCC `TR12-061`, `https://eccc.weizmann.ac.il/report/2012/061/`;
*CCC '13*, pp. 10–14, `https://doi.org/10.1109/CCC.2013.11`):

1. **The Disjointness-Squared Polynomial `disjSqPoly R n` (`D_n`):**
   - Formalizes `interCount u v = |u ∧ v|` on `{0, 1}^n`, `disjSqNat k = (k - 1)^2` as a `Nat`,
     and `disjSqPoly R n : NCPoly R 2 = ∑_{u, v} (|u ∧ v| - 1)^2 x_{u v}` over any `[Semiring R]`.
   - Proves homogeneity `IsHomogNCPoly (2 * n) (disjSqPoly R n)` and exact word coefficients.

2. **`O(n^3)` General Non-Commutative Formula Construction (`Theorem 1`, `[HY13-E1]`):**
   - Exhibits and refutes the published `g_{ij}` `j > i` typo in `Theorem 1`
     (`hy13_e1_typo_counterexample`): dropping `i > j` makes `f_1^{literal} - 2 f_2 + f_3`
     vanish on words with `|u ∧ v| = 2` (where `D_n` has coefficient `1`).
   - Proves **both** the repaired `f_1 - 2 f_2 + f_3` formula (`disjSqFormulaRepaired`) and the
     sharper half-size identity `D_n = (x_0 + x_1)^{2n} - ∑ g_i^2 + 2 ∑_{i < j} g_{ij}^2`
     (`disjSqFormulaHalfSize`, including its characteristic-`2` collapse
     `D_n = (x_0 + x_1)^{2n} + ∑ g_i^2` over `ZMod 2`).

3. **Monotone Non-Commutative Circuits, Zero-Gate Pruning, & `Lemma 4` (`[HY13-E3]`):**
   - Defines `IsMonotoneNCCircuit`, `IsMonotoneNCFormula`, size-preserving formula-to-circuit
     compilation (`NCFormula.toNCCircuit`), and ABP-to-circuit compilation (`NCABP.toNCCircuit`).
   - Refutes unpruned homogeneity via an explicit monotone circuit (`deadGateNonHomogCircuit`)
     computing homogeneous `x_0^2 + x_1^2` that contains a non-homogeneous gate multiplied by `0`.
   - Implements zero-gate pruning (`pruneHomogCircuit`) preserving `size` and connects directly to
     `HWYNCStructureAndTensorDecompCore.hwy11_balanced_structure_decomp` over `IsPosZeroCancel F`
     (covering `NNRat`, `ℚ`, `ℝ`, `Nat`), proving `Lemma 4` (`terms.length ≤ (d + 1) * C.size`).
-/

set_option autoImplicit false

namespace PNP.HY13NoncommMonotoneCircuitCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.NonnegRankWeakRankMeasuresCore

/-! ## Section 1: The Disjointness-Squared Polynomial `disjSqPoly R n` (`D_n`) -/

/-- Number of indices `i : Fin n` where both binary words `u` and `v` have bit `1`. -/
def interCount {n : Nat} (u v : Fin n → Fin 2) : Nat :=
  (Finset.univ.filter fun i : Fin n => u i = 1 ∧ v i = 1).card

/-- Natural-number value of `(|u ∧ v| - 1)^2`, equal to `1` at `k = 0` and `(k - 1)^2` for `k ≥ 1`. -/
def disjSqNat (k : Nat) : Nat :=
  if k = 0 then 1 else (k - 1) ^ 2

/-- Over any ring `R`, `(disjSqNat k : R) = ((k : R) - 1) ^ 2`. -/
theorem disjSqNat_cast_eq (R : Type*) [Ring R] (k : Nat) :
    ((disjSqNat k : Nat) : R) = ((k : R) - 1) ^ 2 := by
  cases k with
  | zero => simp [disjSqNat]
  | succ m =>
      have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [disjSqNat, hm, ↓reduceIte, Nat.add_sub_cancel]
      push_cast
      rw [add_sub_cancel_right]

/-- At `interCount u v = 0`, `disjSqNat 0 = 1`. -/
@[simp] theorem disjSqNat_zero : disjSqNat 0 = 1 := rfl

/-- At `interCount u v = 1`, `disjSqNat 1 = 0`. -/
@[simp] theorem disjSqNat_one : disjSqNat 1 = 0 := rfl

/-- The explicit degree-`2n` bivariate non-commutative polynomial
`D_n(x_0, x_1) = ∑_{u, v ∈ {0, 1}^n} (|u ∧ v| - 1)^2 x_{u v}` over any semiring `R`. -/
noncomputable def disjSqPoly (R : Type*) [Semiring R] (n : Nat) : NCPoly R 2 :=
  ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2,
    ncMonomial (List.ofFn u ++ List.ofFn v) ((disjSqNat (interCount u v) : Nat) : R)

/-- `disjSqPoly R n` is homogeneous of degree `2 * n`. -/
theorem disjSqPoly_isHomog (R : Type*) [Semiring R] (n : Nat) :
    IsHomogNCPoly (2 * n) (disjSqPoly R n) := by
  refine isHomogNCPoly_sum Finset.univ _ fun u _ =>
    isHomogNCPoly_sum Finset.univ _ fun v _ => ?_
  have hlen : (List.ofFn u ++ List.ofFn v).length = 2 * n := by simp; omega
  simpa [hlen] using isHomogNCPoly_ncMonomial (List.ofFn u ++ List.ofFn v)
    ((disjSqNat (interCount u v) : Nat) : R)

/-- Helper: `List.ofFn u₁ ++ List.ofFn v₁ = List.ofFn u₂ ++ List.ofFn v₂` implies `u₁ = u₂ ∧ v₁ = v₂`. -/
theorem list_ofFn_append_inj {α : Type*} {n : Nat} {u₁ v₁ u₂ v₂ : Fin n → α}
    (h : List.ofFn u₁ ++ List.ofFn v₁ = List.ofFn u₂ ++ List.ofFn v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hl1 : (List.ofFn u₁).length = (List.ofFn u₂).length := by simp
  have hu : List.ofFn u₁ = List.ofFn u₂ := List.append_inj_left h hl1
  have hv : List.ofFn v₁ = List.ofFn v₂ := List.append_inj_right h hl1
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have hg := congrArg (fun l : List α => l[i.val]?) hu
    simpa using hg
  · have hg := congrArg (fun l : List α => l[i.val]?) hv
    simpa using hg

/-- Exact word coefficient of `List.ofFn u ++ List.ofFn v` in `disjSqPoly R n`. -/
theorem ncCoeff_disjSqPoly (R : Type*) [Semiring R] {n : Nat} (u v : Fin n → Fin 2) :
    ncCoeff (List.ofFn u ++ List.ofFn v) (disjSqPoly R n) =
      ((disjSqNat (interCount u v) : Nat) : R) := by
  classical
  unfold disjSqPoly
  rw [ncCoeff_sum, Finset.sum_eq_single u]
  · rw [ncCoeff_sum, Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'
      rw [ncCoeff_ncMonomial]
      split_ifs with h
      · exact absurd (list_ofFn_append_inj h).2 hv'
      · rfl
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · intro u' _ hu'
    rw [ncCoeff_sum]
    apply Finset.sum_eq_zero
    intro v' _
    rw [ncCoeff_ncMonomial]
    split_ifs with h
    · exact absurd (list_ofFn_append_inj h).1 hu'
    · rfl
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Split a length-`2 * n` word into prefix and suffix `Fin n → Fin 2` tuples. -/
def splitWord2n {n : Nat} (w : List (Fin 2)) (hw : w.length = 2 * n) :
    (Fin n → Fin 2) × (Fin n → Fin 2) :=
  (fun i => w[i.val]'(by omega), fun i => w[n + i.val]'(by omega))

/-- Splitting and re-concatenating a length-`2 * n` word recovers the original word. -/
theorem list_ofFn_splitWord2n {n : Nat} (w : List (Fin 2)) (hw : w.length = 2 * n) :
    List.ofFn (splitWord2n w hw).1 ++ List.ofFn (splitWord2n w hw).2 = w := by
  apply List.ext_getElem
  · simp [hw]; omega
  · intro i hi1 hi2
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp; omega)]
      simp [splitWord2n]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [splitWord2n]
      congr 1
      omega

/-- Over any nontrivial semiring `R`, `disjSqPoly R n` is nonzero. -/
theorem disjSqPoly_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (n : Nat) :
    disjSqPoly R n ≠ 0 := by
  intro h0
  let z : Fin n → Fin 2 := fun _ => 0
  have hinter : interCount z z = 0 := by
    simp [interCount, z]
  have h1 := ncCoeff_disjSqPoly R z z
  rw [hinter, disjSqNat_zero, Nat.cast_one, h0, ncCoeff_zero] at h1
  exact zero_ne_one h1

/-! ## Section 2: `O(n^3)` General Formula Construction (`Theorem 1` & `[HY13-E1]`) -/

/-- Sum formula `x_0 + x_1` of size `3`. -/
def sumBitF (R : Type*) : NCFormula R 2 :=
  .add (.var 0) (.var 1)

/-- `sumBitF R` has size `3`. -/
@[simp] theorem sumBitF_size (R : Type*) : (sumBitF R).size = 3 := rfl

/-- `sumBitF R` evaluates to `ncVar R 0 + ncVar R 1`, which is homogeneous of degree `1`. -/
theorem sumBitF_isHomog (R : Type*) [Semiring R] :
    IsHomogNCPoly 1 (sumBitF R).eval := by
  have h0 : IsHomogNCPoly 1 (ncVar R 0 : NCPoly R 2) := by
    simpa [ncVar] using isHomogNCPoly_ncMonomial [0] (1 : R)
  have h1 : IsHomogNCPoly 1 (ncVar R 1 : NCPoly R 2) := by
    simpa [ncVar] using isHomogNCPoly_ncMonomial [1] (1 : R)
  exact isHomogNCPoly_add h0 h1

/-- Coefficient of any length-`1` binary word in `(sumBitF R).eval` is `1`. -/
theorem ncCoeff_sumBitF (R : Type*) [Semiring R] (b : Fin 2) :
    ncCoeff [b] (sumBitF R).eval = 1 := by
  simp only [sumBitF, NCFormula.eval, ncCoeff_add, ncCoeff_ncVar]
  fin_cases b <;> simp

/-- Formula `(x_0 + x_1)^m` built recursively by multiplying `sumBitF`. -/
def powSumBitF (R : Type*) [One R] : Nat → NCFormula R 2
  | 0 => .const 1
  | m + 1 => .mul (sumBitF R) (powSumBitF R m)

/-- Size bound `(powSumBitF R m).size ≤ 4 * m + 1`. -/
theorem powSumBitF_size_le (R : Type*) [One R] (m : Nat) :
    (powSumBitF R m).size ≤ 4 * m + 1 := by
  induction m with
  | zero => simp [powSumBitF, NCFormula.size]
  | succ m ih =>
      simp only [powSumBitF, NCFormula.size, sumBitF_size]
      omega

/-- `powSumBitF R m` evaluates to a homogeneous degree-`m` polynomial. -/
theorem powSumBitF_isHomog (R : Type*) [Semiring R] (m : Nat) :
    IsHomogNCPoly m (powSumBitF R m).eval := by
  induction m with
  | zero =>
      have h0 : IsHomogNCPoly 0 (ncConst (1 : R) : NCPoly R 2) := by
        simpa [ncConst] using isHomogNCPoly_ncMonomial ([] : List (Fin 2)) (1 : R)
      exact h0
  | succ m ih =>
      rw [powSumBitF, NCFormula.eval, Nat.add_comm m 1]
      exact isHomogNCPoly_mul (sumBitF_isHomog R) ih

/-- Every length-`m` binary word `List.ofFn u` has coefficient `1` in `(powSumBitF R m).eval`. -/
theorem ncCoeff_powSumBitF (R : Type*) [Semiring R] :
    ∀ (m : Nat) (u : Fin m → Fin 2),
      ncCoeff (List.ofFn u) (powSumBitF R m).eval = 1
  | 0, u => by
      have hu : List.ofFn u = [] := by simp
      rw [hu]
      simp [powSumBitF, NCFormula.eval]
  | m + 1, u => by
      rw [powSumBitF, NCFormula.eval]
      have hlen : (List.ofFn u).length = 1 + m := by simp; omega
      rw [ncCoeff_mul_of_isHomog (sumBitF_isHomog R) (powSumBitF_isHomog R m) hlen]
      have htake : (List.ofFn u).take 1 = [u 0] := by
        rw [List.ofFn_succ]
        simp
      have hdrop : (List.ofFn u).drop 1 = List.ofFn (fun i : Fin m => u i.succ) := by
        rw [List.ofFn_succ]
        simp
      rw [htake, hdrop, ncCoeff_sumBitF, ncCoeff_powSumBitF R m _, one_mul]

/-- Formula `g_i = (x_0 + x_1)^i * x_1 * (x_0 + x_1)^{n - 1 - i}` of degree `n` recognizing `u i = 1`. -/
def singleBitF (R : Type*) [One R] (n : Nat) (i : Fin n) : NCFormula R 2 :=
  .mul (powSumBitF R i.val) (.mul (.var 1) (powSumBitF R (n - 1 - i.val)))

/-- Size bound `(singleBitF R n i).size ≤ 4 * n + 1`. -/
theorem singleBitF_size_le (R : Type*) [One R] {n : Nat} (i : Fin n) :
    (singleBitF R n i).size ≤ 4 * n + 1 := by
  have h1 := powSumBitF_size_le R i.val
  have h2 := powSumBitF_size_le R (n - 1 - i.val)
  have hi := i.isLt
  simp only [singleBitF, NCFormula.size]
  omega

/-- `singleBitF R n i` evaluates to a homogeneous degree-`n` polynomial. -/
theorem singleBitF_isHomog (R : Type*) [Semiring R] {n : Nat} (i : Fin n) :
    IsHomogNCPoly n (singleBitF R n i).eval := by
  have hi := i.isLt
  have hdeg : i.val + (1 + (n - 1 - i.val)) = n := by omega
  have hvar : IsHomogNCPoly 1 (ncVar R 1 : NCPoly R 2) := by
    simpa [ncVar] using isHomogNCPoly_ncMonomial [1] (1 : R)
  have h := isHomogNCPoly_mul (powSumBitF_isHomog R i.val)
    (isHomogNCPoly_mul hvar (powSumBitF_isHomog R (n - 1 - i.val)))
  rw [hdeg] at h
  exact h

/-- Helper: `ncCoeff` of `powSumBitF R m` on any list `l` of length `m` equals `1`. -/
private theorem ncCoeff_powSumBitF_list (R : Type*) [Semiring R] {m : Nat}
    {l : List (Fin 2)} (hl : l.length = m) :
    ncCoeff l (powSumBitF R m).eval = 1 := by
  subst hl
  simpa using ncCoeff_powSumBitF R l.length (fun i : Fin l.length => l[i])

/-- Coefficient of `List.ofFn u` in `(singleBitF R n i).eval` is `1` iff `u i = 1`, else `0`. -/
theorem ncCoeff_singleBitF (R : Type*) [Semiring R] {n : Nat} (i : Fin n) (u : Fin n → Fin 2) :
    ncCoeff (List.ofFn u) (singleBitF R n i).eval = if u i = 1 then 1 else 0 := by
  have hi := i.isLt
  have hvar_hom : IsHomogNCPoly 1 (ncVar R 1 : NCPoly R 2) := by
    simpa [ncVar] using isHomogNCPoly_ncMonomial [1] (1 : R)
  have hvev : (NCFormula.var (1 : Fin 2) : NCFormula R 2).eval = ncVar R 1 := rfl
  have hr_hom := isHomogNCPoly_mul hvar_hom (powSumBitF_isHomog R (n - 1 - i.val))
  rw [singleBitF, NCFormula.eval, NCFormula.eval, hvev]
  have hlen1 : (List.ofFn u).length = i.val + (1 + (n - 1 - i.val)) := by simp; omega
  rw [ncCoeff_mul_of_isHomog (powSumBitF_isHomog R i.val) hr_hom hlen1]
  have hlen2 : ((List.ofFn u).drop i.val).length = 1 + (n - 1 - i.val) := by
    rw [List.length_drop, List.length_ofFn]; omega
  rw [ncCoeff_mul_of_isHomog hvar_hom (powSumBitF_isHomog R (n - 1 - i.val)) hlen2]
  have ht1 : ncCoeff ((List.ofFn u).take i.val) (powSumBitF R i.val).eval = 1 :=
    ncCoeff_powSumBitF_list R (by rw [List.length_take, List.length_ofFn]; omega)
  have hd2 : ncCoeff (((List.ofFn u).drop i.val).drop 1) (powSumBitF R (n - 1 - i.val)).eval = 1 :=
    ncCoeff_powSumBitF_list R (by rw [List.length_drop, List.length_drop, List.length_ofFn]; omega)
  have hmid : ((List.ofFn u).drop i.val).take 1 = [u i] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 _
      have hk0 : k = 0 := by simp at hk1; omega
      subst hk0
      simp
  rw [ht1, hd2, hmid, ncCoeff_ncVar, one_mul, mul_one]
  by_cases hu : u i = 1 <;> simp [hu]

/-- Formula `g_{ij}` (`i < j`): `(x_0+x_1)^i * x_1 * (x_0+x_1)^{j-i-1} * x_1 * (x_0+x_1)^{n-1-j}`. -/
def pairBitLtF (R : Type*) [One R] (n : Nat) (i j : Fin n) : NCFormula R 2 :=
  .mul (powSumBitF R i.val)
    (.mul (.var 1)
      (.mul (powSumBitF R (j.val - i.val - 1))
        (.mul (.var 1) (powSumBitF R (n - 1 - j.val)))))

/-- Size bound `(pairBitLtF R n i j).size ≤ 4 * n + 1` whenever `i < j`. -/
theorem pairBitLtF_size_le (R : Type*) [One R] {n : Nat} {i j : Fin n} (hij : i < j) :
    (pairBitLtF R n i j).size ≤ 4 * n + 1 := by
  have h1 := powSumBitF_size_le R i.val
  have h2 := powSumBitF_size_le R (j.val - i.val - 1)
  have h3 := powSumBitF_size_le R (n - 1 - j.val)
  have hijv : i.val < j.val := hij
  have hj := j.isLt
  simp only [pairBitLtF, NCFormula.size]
  omega

/-- `pairBitLtF R n i j` evaluates to a homogeneous degree-`n` polynomial when `i < j`. -/
theorem pairBitLtF_isHomog (R : Type*) [Semiring R] {n : Nat} {i j : Fin n} (hij : i < j) :
    IsHomogNCPoly n (pairBitLtF R n i j).eval := by
  have hijv : i.val < j.val := hij
  have hj := j.isLt
  have hdeg : i.val + (1 + ((j.val - i.val - 1) + (1 + (n - 1 - j.val)))) = n := by omega
  have hvar : IsHomogNCPoly 1 (ncVar R 1 : NCPoly R 2) := by
    simpa [ncVar] using isHomogNCPoly_ncMonomial [1] (1 : R)
  have h := isHomogNCPoly_mul (powSumBitF_isHomog R i.val)
    (isHomogNCPoly_mul hvar
      (isHomogNCPoly_mul (powSumBitF_isHomog R (j.val - i.val - 1))
        (isHomogNCPoly_mul hvar (powSumBitF_isHomog R (n - 1 - j.val)))))
  rw [hdeg] at h
  exact h

/-- Coefficient of `List.ofFn u` in `(pairBitLtF R n i j).eval` (`i < j`) is `1` iff `u i = 1 ∧ u j = 1`. -/
theorem ncCoeff_pairBitLtF (R : Type*) [Semiring R] {n : Nat} {i j : Fin n} (hij : i < j)
    (u : Fin n → Fin 2) :
    ncCoeff (List.ofFn u) (pairBitLtF R n i j).eval =
      if u i = 1 ∧ u j = 1 then 1 else 0 := by
  have hijv : i.val < j.val := hij
  have hj := j.isLt
  have hvar : IsHomogNCPoly 1 (ncVar R 1 : NCPoly R 2) := by
    simpa [ncVar] using isHomogNCPoly_ncMonomial [1] (1 : R)
  have h4 := isHomogNCPoly_mul hvar (powSumBitF_isHomog R (n - 1 - j.val))
  have h3 := isHomogNCPoly_mul (powSumBitF_isHomog R (j.val - i.val - 1)) h4
  have h2 := isHomogNCPoly_mul hvar h3
  rw [pairBitLtF]
  simp only [NCFormula.eval]
  have hvev : ncVar R (1 : Fin 2) = ncVar R 1 := rfl
  rw [ncCoeff_mul_of_isHomog (powSumBitF_isHomog R i.val) h2 (by simp; omega)]
  rw [ncCoeff_mul_of_isHomog hvar h3 (by rw [List.length_drop, List.length_ofFn]; omega)]
  rw [ncCoeff_mul_of_isHomog (powSumBitF_isHomog R (j.val - i.val - 1)) h4
    (by rw [List.length_drop, List.length_drop, List.length_ofFn]; omega)]
  rw [ncCoeff_mul_of_isHomog hvar (powSumBitF_isHomog R (n - 1 - j.val))
    (by rw [List.length_drop, List.length_drop, List.length_drop, List.length_ofFn]; omega)]
  have hp1 : ncCoeff ((List.ofFn u).take i.val) (powSumBitF R i.val).eval = 1 :=
    ncCoeff_powSumBitF_list R (by rw [List.length_take, List.length_ofFn]; omega)
  have hp3 : ncCoeff (((List.ofFn u).drop i.val).drop 1 |>.take (j.val - i.val - 1))
      (powSumBitF R (j.val - i.val - 1)).eval = 1 :=
    ncCoeff_powSumBitF_list R
      (by rw [List.length_take, List.length_drop, List.length_drop, List.length_ofFn]; omega)
  have hp5 : ncCoeff (((((List.ofFn u).drop i.val).drop 1).drop (j.val - i.val - 1)).drop 1)
      (powSumBitF R (n - 1 - j.val)).eval = 1 :=
    ncCoeff_powSumBitF_list R (by
      rw [List.length_drop, List.length_drop, List.length_drop, List.length_drop,
        List.length_ofFn]; omega)
  have hm1 : ((List.ofFn u).drop i.val).take 1 = [u i] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 _
      have hk0 : k = 0 := by simp at hk1; omega
      subst hk0; simp
  have hm2 : ((((List.ofFn u).drop i.val).drop 1).drop (j.val - i.val - 1)).take 1 = [u j] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 _
      have hk0 : k = 0 := by simp at hk1; omega
      subst hk0
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_singleton]
      congr 1; apply Fin.ext; dsimp; omega
  rw [hp1, hp3, hp5, hm1, hm2, ncCoeff_ncVar, ncCoeff_ncVar, one_mul, one_mul, mul_one]
  by_cases hui : u i = 1 <;> by_cases huj : u j = 1 <;> simp [hui, huj]

/-- Repaired general pair formula `g_{ij}` fixing the published `j > i` typo to handle `i < j`,
`i > j`, and `i = j` symmetrically. -/
def pairBitRepairedF (R : Type*) [One R] (n : Nat) (i j : Fin n) : NCFormula R 2 :=
  if i < j then pairBitLtF R n i j
  else if j < i then pairBitLtF R n j i
  else singleBitF R n i

/-- Size bound `(pairBitRepairedF R n i j).size ≤ 4 * n + 1`. -/
theorem pairBitRepairedF_size_le (R : Type*) [One R] {n : Nat} (i j : Fin n) :
    (pairBitRepairedF R n i j).size ≤ 4 * n + 1 := by
  by_cases h1 : i < j
  · simp only [pairBitRepairedF, h1, ↓reduceIte]; exact pairBitLtF_size_le R h1
  · by_cases h2 : j < i
    · simp only [pairBitRepairedF, h1, h2, ↓reduceIte]; exact pairBitLtF_size_le R h2
    · simp only [pairBitRepairedF, h1, h2, ↓reduceIte]; exact singleBitF_size_le R i

/-- `pairBitRepairedF R n i j` evaluates to a homogeneous degree-`n` polynomial. -/
theorem pairBitRepairedF_isHomog (R : Type*) [Semiring R] {n : Nat} (i j : Fin n) :
    IsHomogNCPoly n (pairBitRepairedF R n i j).eval := by
  by_cases h1 : i < j
  · simp only [pairBitRepairedF, h1, ↓reduceIte]; exact pairBitLtF_isHomog R h1
  · by_cases h2 : j < i
    · simp only [pairBitRepairedF, h1, h2, ↓reduceIte]; exact pairBitLtF_isHomog R h2
    · simp only [pairBitRepairedF, h1, h2, ↓reduceIte]; exact singleBitF_isHomog R i

/-- Coefficient of `List.ofFn u` in `(pairBitRepairedF R n i j).eval` is `1` iff `u i = 1 ∧ u j = 1`. -/
theorem ncCoeff_pairBitRepairedF (R : Type*) [Semiring R] {n : Nat} (i j : Fin n)
    (u : Fin n → Fin 2) :
    ncCoeff (List.ofFn u) (pairBitRepairedF R n i j).eval =
      if u i = 1 ∧ u j = 1 then 1 else 0 := by
  by_cases h1 : i < j
  · conv_lhs => simp only [pairBitRepairedF, h1, ↓reduceIte]
    exact ncCoeff_pairBitLtF R h1 u
  · by_cases h2 : j < i
    · conv_lhs => simp only [pairBitRepairedF, h1, h2, ↓reduceIte]
      rw [ncCoeff_pairBitLtF R h2 u]
      simp only [and_comm]
    · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst heq
      conv_lhs => simp only [pairBitRepairedF, h1, h2, ↓reduceIte]
      simp [ncCoeff_singleBitF]

/-- Literal printed `Theorem 1` `g_{ij}` definition where the second branch mistakenly repeats `j > i`
(identical to `i < j`), leaving `i > j` equal to `0` (`[HY13-E1]`). -/
def pairBitLiteralTypoF (R : Type*) [Zero R] [One R] (n : Nat) (i j : Fin n) : NCFormula R 2 :=
  if i < j then pairBitLtF R n i j
  else if i < j then pairBitLtF R n j i
  else if i = j then singleBitF R n i
  else .const 0

/-- Sum a list of formulas into a single `NCFormula R n`. -/
def sumFormulas (R : Type*) [Zero R] {n : Nat} : List (NCFormula R n) → NCFormula R n
  | [] => .const 0
  | φ :: ψ => .add φ (sumFormulas R ψ)

/-- Evaluation of `sumFormulas` is the list sum of evaluations. -/
@[simp] theorem sumFormulas_eval (R : Type*) [Semiring R] {n : Nat} (L : List (NCFormula R n)) :
    (sumFormulas R L).eval = (L.map NCFormula.eval).sum := by
  induction L with
  | nil =>
      apply ncCoeff_ext; intro w; simp [sumFormulas, NCFormula.eval]
  | cons φ ψ ih =>
      simp [sumFormulas, NCFormula.eval, ih]

/-- Helper: word coefficient of `ncConst c * p`. -/
private theorem ncCoeff_ncConst_mul {R : Type*} [Semiring R] {n : Nat}
    (c : R) (p : NCPoly R n) (w : List (Fin n)) :
    ncCoeff w (ncConst c * p) = c * ncCoeff w p := by
  rw [ncCoeff_mul, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ w.length⟩]
  · simp
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have htake : w.take k.val ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_take, List.length_nil] at this
      have hklt : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
      omega
    simp [htake]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: word coefficient of a list sum of `NCPoly`s. -/
private theorem ncCoeff_sumList {R : Type*} [Semiring R] {n : Nat}
    (w : List (Fin n)) (L : List (NCPoly R n)) :
    ncCoeff w L.sum = (L.map (ncCoeff w)).sum := by
  induction L with | nil => simp | cons a t ih => simp [ih]

/-- Word coefficient of `(sumFormulas R L).eval`. -/
private theorem ncCoeff_sumFormulas {R : Type*} [Semiring R] {n : Nat}
    (w : List (Fin n)) (L : List (NCFormula R n)) :
    ncCoeff w (sumFormulas R L).eval = (L.map fun φ => ncCoeff w φ.eval).sum := by
  rw [sumFormulas_eval, ncCoeff_sumList, List.map_map]
  rfl

/-- Helper: sum of a flattened list of lists in any additive commutative monoid. -/
private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M]
    (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: map-sum identity over conditional `filterMap`. -/
private theorem list_map_filterMap_ite_sum {α β M : Type*} [AddCommMonoid M]
    (L : List α) (p : α → Prop) [DecidablePred p] (f : α → β) (g : β → M) :
    ((L.filterMap fun x => if p x then some (f x) else none).map g).sum =
      (L.map fun x => if p x then g (f x) else 0).sum := by
  induction L with
  | nil => simp
  | cons a t ih => by_cases ha : p a <;> simp [ha, ih]

/-- Size bound for `sumFormulas`: `size ≤ ∑ φ ∈ L, (φ.size + 1) + 1`. -/
theorem sumFormulas_size_le (R : Type*) [Zero R] {n : Nat} (L : List (NCFormula R n)) :
    (sumFormulas R L).size ≤ (L.map NCFormula.size).sum + L.length + 1 := by
  induction L with
  | nil => simp [sumFormulas, NCFormula.size]
  | cons φ ψ ih =>
      simp only [sumFormulas, NCFormula.size, List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Helper: `L.map f |>.sum` bounded by `L.length * B` when every element is bounded by `B`. -/
private theorem list_sum_map_le_mul {α : Type*} (L : List α) (f : α → Nat) (B : Nat)
    (hB : ∀ x ∈ L, f x ≤ B) : (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hB a (by simp)
      have ht := ih fun x hx => hB x (by simp [hx])
      omega

/-- Negated formula `(-1) * φ` over a ring `R`. -/
def negFormula {R : Type*} [Ring R] {n : Nat} (φ : NCFormula R n) : NCFormula R n :=
  .mul (.const (-1)) φ

/-- `negFormula φ` evaluates to `-φ.eval`. -/
@[simp] theorem negFormula_eval {R : Type*} [Ring R] {n : Nat} (φ : NCFormula R n) :
    (negFormula φ).eval = -φ.eval := by
  apply ncCoeff_ext; intro w
  have hconst : (NCFormula.const (-1 : R) : NCFormula R n).eval = ncConst (-1 : R) := rfl
  rw [negFormula, NCFormula.eval, hconst, ncCoeff_ncConst_mul, neg_one_mul, ncCoeff_neg]

/-- List of all `g_i^2` formulas (`i : Fin n`). -/
def sqSingleListF (R : Type*) [One R] (n : Nat) : List (NCFormula R 2) :=
  (List.finRange n).map fun i => .mul (singleBitF R n i) (singleBitF R n i)

/-- List of all repaired `g_{ij}^2` formulas (`i, j : Fin n`). -/
def sqPairRepairedListF (R : Type*) [One R] (n : Nat) : List (NCFormula R 2) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => .mul (pairBitRepairedF R n i j) (pairBitRepairedF R n i j)

/-- List of all `g_{ij}^2` formulas for `i < j` (used in the half-size identity). -/
def sqPairLtListF (R : Type*) [One R] (n : Nat) : List (NCFormula R 2) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if i < j then some (.mul (pairBitLtF R n i j) (pairBitLtF R n i j)) else none

/-- List of all literal-typo `g_{ij}^2` formulas (`[HY13-E1]`). -/
def sqPairLiteralTypoListF (R : Type*) [Zero R] [One R] (n : Nat) : List (NCFormula R 2) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => .mul (pairBitLiteralTypoF R n i j) (pairBitLiteralTypoF R n i j)

/-- Repaired `HY13 Theorem 1` formula `f_1 - 2 f_2 + f_3` computing `D_n` in size `O(n^3)`. -/
def disjSqFormulaRepaired (R : Type*) [Ring R] (n : Nat) : NCFormula R 2 :=
  let f1 := sumFormulas R (sqPairRepairedListF R n)
  let f2 := sumFormulas R (sqSingleListF R n)
  let f3 := powSumBitF R (2 * n)
  .add f1 (.add (negFormula (.mul (.const 2) f2)) f3)

/-- Sharper half-size `HY13` formula `(x_0 + x_1)^{2n} - ∑ g_i^2 + 2 ∑_{i < j} g_{ij}^2`
computing `D_n` in roughly half the size (`[HY13-E1]`). -/
def disjSqFormulaHalfSize (R : Type*) [Ring R] (n : Nat) : NCFormula R 2 :=
  let f2 := sumFormulas R (sqSingleListF R n)
  let f3 := powSumBitF R (2 * n)
  let hlt := sumFormulas R (sqPairLtListF R n)
  .add f3 (.add (negFormula f2) (.mul (.const 2) hlt))

/-- Literal printed `Theorem 1` formula using `pairBitLiteralTypoF` (`[HY13-E1]`). -/
def disjSqFormulaLiteralTypo (R : Type*) [Ring R] (n : Nat) : NCFormula R 2 :=
  let f1 := sumFormulas R (sqPairLiteralTypoListF R n)
  let f2 := sumFormulas R (sqSingleListF R n)
  let f3 := powSumBitF R (2 * n)
  .add f1 (.add (negFormula (.mul (.const 2) f2)) f3)

/-- Coefficient of `List.ofFn u ++ List.ofFn v` in `f2.eval`. -/
private theorem ncCoeff_sqSingleList (R : Type*) [CommRing R] {n : Nat}
    (u v : Fin n → Fin 2) :
    ncCoeff (List.ofFn u ++ List.ofFn v) (sumFormulas R (sqSingleListF R n)).eval =
      ((interCount u v : Nat) : R) := by
  rw [ncCoeff_sumFormulas, sqSingleListF, List.map_map]
  have hfin : (List.finRange n).map (fun i =>
      ncCoeff (List.ofFn u ++ List.ofFn v)
        ((NCFormula.mul (singleBitF R n i) (singleBitF R n i)).eval)) =
      (List.finRange n).map (fun i => if u i = 1 ∧ v i = 1 then (1 : R) else 0) := by
    refine List.map_congr_left fun i _ => ?_
    rw [NCFormula.eval]
    have hlen : (List.ofFn u ++ List.ofFn v).length = n + n := by simp
    rw [ncCoeff_mul_of_isHomog (singleBitF_isHomog R i) (singleBitF_isHomog R i) hlen]
    have ht : (List.ofFn u ++ List.ofFn v).take n = List.ofFn u := by
      rw [List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have hd : (List.ofFn u ++ List.ofFn v).drop n = List.ofFn v := by
      rw [List.drop_append_of_le_length (by simp)]; simp
    rw [ht, hd, ncCoeff_singleBitF, ncCoeff_singleBitF]
    by_cases hu : u i = 1 <;> by_cases hv : v i = 1 <;> simp [hu, hv]
  have hcomp : ((List.finRange n).map (fun x => ncCoeff (List.ofFn u ++ List.ofFn v)
      (NCFormula.eval (NCFormula.mul (singleBitF R n x) (singleBitF R n x))))) =
      ((List.finRange n).map ((fun φ => ncCoeff (List.ofFn u ++ List.ofFn v) φ.eval) ∘
        fun i => NCFormula.mul (singleBitF R n i) (singleBitF R n i))) := rfl
  rw [← hcomp, hfin, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rfl

/-- Helper: word coefficient on `List.ofFn u ++ List.ofFn v` for `sqPairRepairedListF`. -/
private theorem ncCoeff_sqPairRepairedList (R : Type*) [CommRing R] {n : Nat}
    (u v : Fin n → Fin 2) :
    ncCoeff (List.ofFn u ++ List.ofFn v) (sumFormulas R (sqPairRepairedListF R n)).eval =
      ((interCount u v : Nat) : R) ^ 2 := by
  rw [ncCoeff_sumFormulas, sqPairRepairedListF, List.map_flatMap, list_sum_flatMap]
  have hterm : ∀ i j : Fin n,
      ncCoeff (List.ofFn u ++ List.ofFn v)
        ((pairBitRepairedF R n i j).eval * (pairBitRepairedF R n i j).eval) =
      (if u i = 1 ∧ v i = 1 then (1 : R) else 0) *
        (if u j = 1 ∧ v j = 1 then (1 : R) else 0) := by
    intro i j
    have hlen : (List.ofFn u ++ List.ofFn v).length = n + n := by simp
    rw [ncCoeff_mul_of_isHomog (pairBitRepairedF_isHomog R i j) (pairBitRepairedF_isHomog R i j) hlen]
    have ht : (List.ofFn u ++ List.ofFn v).take n = List.ofFn u := by
      rw [List.take_append_of_le_length (by simp)]; exact List.take_of_length_le (by simp)
    have hd : (List.ofFn u ++ List.ofFn v).drop n = List.ofFn v := by
      rw [List.drop_append_of_le_length (by simp)]; simp
    rw [ht, hd, ncCoeff_pairBitRepairedF, ncCoeff_pairBitRepairedF]
    by_cases hui : u i = 1 <;> by_cases hvi : v i = 1 <;>
      by_cases huj : u j = 1 <;> by_cases hvj : v j = 1 <;>
      simp [hui, hvi, huj, hvj]
  have hin : ∀ i : Fin n,
      (List.map (fun φ : NCFormula R 2 => ncCoeff (List.ofFn u ++ List.ofFn v) φ.eval)
        ((List.finRange n).map fun j =>
          NCFormula.mul (pairBitRepairedF R n i j) (pairBitRepairedF R n i j))).sum =
      ∑ j : Fin n, (if u i = 1 ∧ v i = 1 then (1 : R) else 0) *
        (if u j = 1 ∧ v j = 1 then (1 : R) else 0) := by
    intro i
    rw [List.map_map, ← Fin.sum_univ_def]
    congr 1; funext j
    exact hterm i j
  rw [← Fin.sum_univ_def]
  change (∑ i : Fin n,
      (List.map (fun φ : NCFormula R 2 => ncCoeff (List.ofFn u ++ List.ofFn v) φ.eval)
        ((List.finRange n).map fun j =>
          NCFormula.mul (pairBitRepairedF R n i j) (pairBitRepairedF R n i j))).sum) = _
  simp_rw [hin]
  rw [← Finset.sum_mul_sum]
  have hcnt : (∑ i : Fin n, if u i = 1 ∧ v i = 1 then (1 : R) else 0) =
      ((interCount u v : Nat) : R) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  rw [hcnt, sq]

/-- Helper: word coefficient on `List.ofFn u ++ List.ofFn v` for `sqPairLtListF`. -/
private theorem ncCoeff_sqPairLtList (R : Type*) [CommRing R] {n : Nat}
    (u v : Fin n → Fin 2) :
    ((interCount u v : Nat) : R) +
        2 * ncCoeff (List.ofFn u ++ List.ofFn v) (sumFormulas R (sqPairLtListF R n)).eval =
      ((interCount u v : Nat) : R) ^ 2 := by
  rw [ncCoeff_sumFormulas, sqPairLtListF, List.map_flatMap, list_sum_flatMap]
  have hin : ∀ i : Fin n,
      (List.map (fun φ : NCFormula R 2 => ncCoeff (List.ofFn u ++ List.ofFn v) φ.eval)
        ((List.finRange n).filterMap fun j =>
          if i < j then some (NCFormula.mul (pairBitLtF R n i j) (pairBitLtF R n i j))
          else none)).sum =
      ∑ j : Fin n, if i < j then
        (if u i = 1 ∧ v i = 1 then (1 : R) else 0) *
          (if u j = 1 ∧ v j = 1 then (1 : R) else 0)
      else 0 := by
    intro i
    rw [list_map_filterMap_ite_sum (List.finRange n) (fun j => i < j)
      (fun j => NCFormula.mul (pairBitLtF R n i j) (pairBitLtF R n i j))
      (fun φ => ncCoeff (List.ofFn u ++ List.ofFn v) φ.eval)]
    rw [← Fin.sum_univ_def]
    congr 1; funext j
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, NCFormula.eval]
      have hlen : (List.ofFn u ++ List.ofFn v).length = n + n := by simp
      rw [ncCoeff_mul_of_isHomog (pairBitLtF_isHomog R hij) (pairBitLtF_isHomog R hij) hlen]
      have ht : (List.ofFn u ++ List.ofFn v).take n = List.ofFn u := by
        rw [List.take_append_of_le_length (by simp)]; exact List.take_of_length_le (by simp)
      have hd : (List.ofFn u ++ List.ofFn v).drop n = List.ofFn v := by
        rw [List.drop_append_of_le_length (by simp)]; simp
      rw [ht, hd, ncCoeff_pairBitLtF R hij, ncCoeff_pairBitLtF R hij]
      by_cases hui : u i = 1 <;> by_cases hvi : v i = 1 <;>
        by_cases huj : u j = 1 <;> by_cases hvj : v j = 1 <;>
        simp [hui, hvi, huj, hvj]
    · simp [hij]
  rw [← Fin.sum_univ_def]
  simp_rw [hin]
  let a : Fin n → R := fun i => if u i = 1 ∧ v i = 1 then 1 else 0
  have hcnt : (∑ i : Fin n, a i) = ((interCount u v : Nat) : R) := by
    dsimp only [a]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hsq : ((interCount u v : Nat) : R) ^ 2 = (∑ i : Fin n, a i) ^ 2 := by
    rw [hcnt]
  have hdiag : (∑ i : Fin n, a i) = ∑ i : Fin n, a i * a i := by
    congr 1; funext i; dsimp only [a]; split_ifs <;> simp
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then a i * a j else 0) =
        ∑ j : Fin n, ∑ i : Fin n, if j < i then a j * a i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  have hdiag_sum :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then a i * a j else 0) = ∑ i : Fin n, a i * a i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have hsplit : (∑ i : Fin n, a i) ^ 2 =
      (∑ i : Fin n, a i * a i) + 2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0 := by
    rw [sq, Finset.sum_mul_sum]
    have htri : ∀ i j : Fin n, a i * a j =
        (if i = j then a i * a j else 0) +
        (if i < j then a i * a j else 0) +
        (if j < i then a i * a j else 0) := by
      intro i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hne : i ≠ j := ne_of_lt hlt
        have hnlt : ¬ j < i := not_lt_of_gt hlt
        simp [hlt, hne, hnlt]
      · simp
      · have hne : i ≠ j := ne_of_gt hgt
        have hnlt : ¬ i < j := not_lt_of_gt hgt
        simp [hgt, hne, hnlt]
    calc
      ∑ i : Fin n, ∑ j : Fin n, a i * a j
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then a i * a j else 0) +
             (if i < j then a i * a j else 0) +
             (if j < i then a i * a j else 0)) := by
          congr 1; funext i; congr 1; funext j; exact htri i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then a i * a j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then a i * a j else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ i : Fin n, a i * a i) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0) +
          (∑ j : Fin n, ∑ i : Fin n, if j < i then a j * a i else 0) := by
          rw [hdiag_sum, hswap]
      _ = (∑ i : Fin n, a i * a i) + 2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0 := by
          ring
  rw [hsq, hsplit, ← hdiag, hcnt]

/-- Helper: `powSumBitF R (2 * n)` is homogeneous of degree `2 * n` and has coefficient `1` on
every `List.ofFn u ++ List.ofFn v`. -/
private theorem ncCoeff_f3_eq_one (R : Type*) [Semiring R] {n : Nat} (u v : Fin n → Fin 2) :
    ncCoeff (List.ofFn u ++ List.ofFn v) (powSumBitF R (2 * n)).eval = 1 := by
  exact ncCoeff_powSumBitF_list R (by simp; omega)

/-- **`[HY13-E1]` Typo Counterexample:**
Over every nontrivial ring `R`, the literal printed `Theorem 1` `g_{ij}` definition (which duplicates
`j > i` and drops `i > j`) fails to compute `D_2` on word `1111` (`|u ∧ v| = 2`): it evaluates
to `0` instead of `1`. -/
theorem hy13_e1_typo_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let u : Fin 2 → Fin 2 := ![1, 1]
    ncCoeff (List.ofFn u ++ List.ofFn u) (disjSqFormulaLiteralTypo R 2).eval = 0 ∧
    ncCoeff (List.ofFn u ++ List.ofFn u) (disjSqPoly R 2) = 1 := by
  intro u
  have hinter : interCount u u = 2 := by
    dsimp only [u, interCount]
    decide
  refine ⟨?_, ?_⟩
  · unfold disjSqFormulaLiteralTypo
    have h2 : (NCFormula.const (2 : R) : NCFormula R 2).eval = ncConst (2 : R) := rfl
    rw [NCFormula.eval, NCFormula.eval, negFormula_eval, NCFormula.eval,
      ncCoeff_add, ncCoeff_add, ncCoeff_neg, h2, ncCoeff_ncConst_mul,
      ncCoeff_sqSingleList, ncCoeff_f3_eq_one]
    have hf1 : ncCoeff (List.ofFn u ++ List.ofFn u)
        (sumFormulas R (sqPairLiteralTypoListF R 2)).eval = 3 := by
      rw [ncCoeff_sumFormulas, sqPairLiteralTypoListF]
      have hfr2 : List.finRange 2 = [0, 1] := by decide
      rw [hfr2]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, NCFormula.eval]
      have h01 : (0 : Fin 2) < 1 := by decide
      have h10 : ¬ ((1 : Fin 2) < 0) := by decide
      have h00 : ¬ ((0 : Fin 2) < 0) := by decide
      have h11 : ¬ ((1 : Fin 2) < 1) := by decide
      have h10ne : (1 : Fin 2) ≠ 0 := by decide
      have hp00 : pairBitLiteralTypoF R 2 0 0 = singleBitF R 2 0 := by
        simp [pairBitLiteralTypoF]
      have hp01 : pairBitLiteralTypoF R 2 0 1 = pairBitLtF R 2 0 1 := by
        simp [pairBitLiteralTypoF, h01]
      have hp10 : pairBitLiteralTypoF R 2 1 0 = .const 0 := by
        simp [pairBitLiteralTypoF, h10, h10ne]
      have hp11 : pairBitLiteralTypoF R 2 1 1 = singleBitF R 2 1 := by
        simp [pairBitLiteralTypoF]
      rw [hp00, hp01, hp10, hp11]
      have hlen : (List.ofFn u ++ List.ofFn u).length = 2 + 2 := by simp
      have ht : (List.ofFn u ++ List.ofFn u).take 2 = List.ofFn u := by
        rw [List.take_append_of_le_length (by simp)]; exact List.take_of_length_le (by simp)
      have hd : (List.ofFn u ++ List.ofFn u).drop 2 = List.ofFn u := by
        rw [List.drop_append_of_le_length (by simp)]; simp
      have h01c : ncCoeff (List.ofFn u ++ List.ofFn u)
          ((pairBitLtF R 2 0 1).eval * (pairBitLtF R 2 0 1).eval) = 1 := by
        rw [ncCoeff_mul_of_isHomog (pairBitLtF_isHomog R h01) (pairBitLtF_isHomog R h01) hlen,
          ht, hd, ncCoeff_pairBitLtF R h01]
        simp [u]
      have h00c : ncCoeff (List.ofFn u ++ List.ofFn u)
          ((singleBitF R 2 0).eval * (singleBitF R 2 0).eval) = 1 := by
        rw [ncCoeff_mul_of_isHomog (singleBitF_isHomog R 0) (singleBitF_isHomog R 0) hlen,
          ht, hd, ncCoeff_singleBitF]
        simp [u]
      have h11c : ncCoeff (List.ofFn u ++ List.ofFn u)
          ((singleBitF R 2 1).eval * (singleBitF R 2 1).eval) = 1 := by
        rw [ncCoeff_mul_of_isHomog (singleBitF_isHomog R 1) (singleBitF_isHomog R 1) hlen,
          ht, hd, ncCoeff_singleBitF]
        simp [u]
      have hc0 : ncCoeff (List.ofFn u ++ List.ofFn u)
          ((NCFormula.const (0 : R)).eval * (NCFormula.const (0 : R)).eval) = 0 := by
        have hc : (NCFormula.const (0 : R) : NCFormula R 2).eval = ncConst (0 : R) := rfl
        rw [hc, ncCoeff_ncConst_mul, zero_mul]
      rw [h00c, h01c, hc0, h11c]
      ring
    rw [hf1, hinter]
    norm_num
  · rw [ncCoeff_disjSqPoly, hinter]
    simp [disjSqNat]

/-- Helper: homogeneity of `sumFormulas R L` when every element of `L` is homogeneous of degree `d`. -/
private theorem sumFormulas_isHomog {R : Type*} [CommRing R] {n d : Nat}
    (L : List (NCFormula R n)) (hL : ∀ φ ∈ L, IsHomogNCPoly d φ.eval) :
    IsHomogNCPoly d (sumFormulas R L).eval := by
  induction L with
  | nil =>
      rw [sumFormulas_eval]
      simpa using isHomogNCPoly_zero d
  | cons a t ih =>
      rw [sumFormulas, NCFormula.eval]
      exact isHomogNCPoly_add (hL a (by simp)) (ih fun φ hφ => hL φ (by simp [hφ]))

/-- **`HY13 Theorem 1` (Repaired Full Formula & Sharper Half-Size Formula, `[HY13-E1]`):**
Over every commutative ring `R` and every `n : Nat`:
1. Both `disjSqFormulaRepaired R n` and `disjSqFormulaHalfSize R n` evaluate identically to
   `disjSqPoly R n` (`D_n`).
2. `disjSqFormulaHalfSize R n` has size at most `4 * n ^ 3 + 12 * n ^ 2 + 12 * n + 10` (`O(n^3)`),
   and `disjSqFormulaRepaired R n` has size at most `8 * n ^ 3 + 12 * n ^ 2 + 12 * n + 15`. -/
theorem hy13_theorem1_repaired_and_halfsize (R : Type*) [CommRing R] (n : Nat) :
    (disjSqFormulaRepaired R n).eval = disjSqPoly R n ∧
    (disjSqFormulaHalfSize R n).eval = disjSqPoly R n ∧
    (disjSqFormulaRepaired R n).size ≤ 8 * n ^ 3 + 12 * n ^ 2 + 12 * n + 15 ∧
    (disjSqFormulaHalfSize R n).size ≤ 4 * n ^ 3 + 12 * n ^ 2 + 12 * n + 10 := by
  have hf2_hom : IsHomogNCPoly (2 * n) (sumFormulas R (sqSingleListF R n)).eval := by
    apply sumFormulas_isHomog
    intro φ hφ
    rw [sqSingleListF, List.mem_map] at hφ
    rcases hφ with ⟨i, _, rfl⟩
    rw [NCFormula.eval, show 2 * n = n + n by omega]
    exact isHomogNCPoly_mul (singleBitF_isHomog R i) (singleBitF_isHomog R i)
  have hf1_hom : IsHomogNCPoly (2 * n) (sumFormulas R (sqPairRepairedListF R n)).eval := by
    apply sumFormulas_isHomog
    intro φ hφ
    rw [sqPairRepairedListF, List.mem_flatMap] at hφ
    rcases hφ with ⟨i, _, hφ'⟩
    rw [List.mem_map] at hφ'
    rcases hφ' with ⟨j, _, rfl⟩
    rw [NCFormula.eval, show 2 * n = n + n by omega]
    exact isHomogNCPoly_mul (pairBitRepairedF_isHomog R i j) (pairBitRepairedF_isHomog R i j)
  have hlt_hom : IsHomogNCPoly (2 * n) (sumFormulas R (sqPairLtListF R n)).eval := by
    apply sumFormulas_isHomog
    intro φ hφ
    rw [sqPairLtListF, List.mem_flatMap] at hφ
    rcases hφ with ⟨i, _, hφ'⟩
    rw [List.mem_filterMap] at hφ'
    rcases hφ' with ⟨j, _, hfj⟩
    split_ifs at hfj with hij
    cases hfj
    rw [NCFormula.eval, show 2 * n = n + n by omega]
    exact isHomogNCPoly_mul (pairBitLtF_isHomog R hij) (pairBitLtF_isHomog R hij)
  have hneg_hom : ∀ p : NCPoly R 2, IsHomogNCPoly (2 * n) p → IsHomogNCPoly (2 * n) (-p) := by
    intro p hp w hw
    rw [ncCoeff_neg] at hw
    exact hp w (neg_ne_zero.mp hw)
  have hconst_mul_hom : ∀ (c : R) (p : NCPoly R 2),
      IsHomogNCPoly (2 * n) p → IsHomogNCPoly (2 * n) ((NCFormula.const c).eval * p) := by
    intro c p hp
    have hconst : (NCFormula.const c : NCFormula R 2).eval = ncConst c := rfl
    rw [hconst, show 2 * n = 0 + 2 * n by omega]
    exact isHomogNCPoly_mul (by simpa [ncConst] using isHomogNCPoly_ncMonomial ([] : List (Fin 2)) c) hp
  have hrep_hom : IsHomogNCPoly (2 * n) (disjSqFormulaRepaired R n).eval := by
    unfold disjSqFormulaRepaired
    rw [NCFormula.eval, NCFormula.eval, negFormula_eval]
    exact isHomogNCPoly_add hf1_hom
      (isHomogNCPoly_add (hneg_hom _ (hconst_mul_hom 2 _ hf2_hom)) (powSumBitF_isHomog R (2 * n)))
  have hhalf_hom : IsHomogNCPoly (2 * n) (disjSqFormulaHalfSize R n).eval := by
    unfold disjSqFormulaHalfSize
    rw [NCFormula.eval, NCFormula.eval, negFormula_eval]
    exact isHomogNCPoly_add (powSumBitF_isHomog R (2 * n))
      (isHomogNCPoly_add (hneg_hom _ hf2_hom) (hconst_mul_hom 2 _ hlt_hom))
  have hconst_ncCoeff : ∀ (c : R) (p : NCPoly R 2) (w : List (Fin 2)),
      ncCoeff w ((NCFormula.const c).eval * p) = c * ncCoeff w p := by
    intro c p w
    exact ncCoeff_ncConst_mul c p w
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply eq_of_isHomog_of_ncCoeff_ofFn hrep_hom (disjSqPoly_isHomog R n)
    intro wf
    set w := List.ofFn wf
    have hw : w.length = 2 * n := by simp [w]
    let uv := splitWord2n w hw
    have hw_eq : w = List.ofFn uv.1 ++ List.ofFn uv.2 := (list_ofFn_splitWord2n w hw).symm
    rw [hw_eq, ncCoeff_disjSqPoly, disjSqNat_cast_eq]
    unfold disjSqFormulaRepaired
    rw [NCFormula.eval, NCFormula.eval, negFormula_eval, NCFormula.eval, ncCoeff_add, ncCoeff_add,
      ncCoeff_neg, hconst_ncCoeff, ncCoeff_sqPairRepairedList, ncCoeff_sqSingleList,
      ncCoeff_f3_eq_one]
    ring
  · apply eq_of_isHomog_of_ncCoeff_ofFn hhalf_hom (disjSqPoly_isHomog R n)
    intro wf
    set w := List.ofFn wf
    have hw : w.length = 2 * n := by simp [w]
    let uv := splitWord2n w hw
    have hw_eq : w = List.ofFn uv.1 ++ List.ofFn uv.2 := (list_ofFn_splitWord2n w hw).symm
    rw [hw_eq, ncCoeff_disjSqPoly, disjSqNat_cast_eq]
    unfold disjSqFormulaHalfSize
    rw [NCFormula.eval, NCFormula.eval, negFormula_eval, NCFormula.eval, ncCoeff_add, ncCoeff_add,
      ncCoeff_neg, hconst_ncCoeff, ncCoeff_f3_eq_one, ncCoeff_sqSingleList]
    have hlt := ncCoeff_sqPairLtList R uv.1 uv.2
    rw [sub_sq, one_pow, mul_one, ← hlt]
    ring
  · unfold disjSqFormulaRepaired
    have hsz_f3 := powSumBitF_size_le R (2 * n)
    have hsz_f2 : (sumFormulas R (sqSingleListF R n)).size ≤ n * (8 * n + 4) + 1 := by
      have hs := sumFormulas_size_le R (sqSingleListF R n)
      have hm := list_sum_map_le_mul (sqSingleListF R n) NCFormula.size (8 * n + 3) (by
        intro φ hφ
        rw [sqSingleListF, List.mem_map] at hφ
        rcases hφ with ⟨i, _, rfl⟩
        have hi := singleBitF_size_le R i
        simp only [NCFormula.size]; omega)
      have hlen : (sqSingleListF R n).length = n := by simp [sqSingleListF]
      rw [hlen] at hm hs
      nlinarith
    have hsz_f1 : (sumFormulas R (sqPairRepairedListF R n)).size ≤
        n * n * (8 * n + 4) + 1 := by
      have hs := sumFormulas_size_le R (sqPairRepairedListF R n)
      have hm := list_sum_map_le_mul (sqPairRepairedListF R n) NCFormula.size (8 * n + 3) (by
        intro φ hφ
        rw [sqPairRepairedListF, List.mem_flatMap] at hφ
        rcases hφ with ⟨i, _, hφ'⟩
        rw [List.mem_map] at hφ'
        rcases hφ' with ⟨j, _, rfl⟩
        have hij := pairBitRepairedF_size_le R i j
        simp only [NCFormula.size]; omega)
      have hlen : (sqPairRepairedListF R n).length = n * n := by
        rw [sqPairRepairedListF, List.length_flatMap]
        have hmap : ((List.finRange n).map fun i =>
            ((List.finRange n).map fun j =>
              NCFormula.mul (pairBitRepairedF R n i j) (pairBitRepairedF R n i j)).length) =
            (List.finRange n).map fun _ => n := by
          refine List.map_congr_left fun i _ => by simp
        change ((List.finRange n).map fun i =>
            ((List.finRange n).map fun j =>
              NCFormula.mul (pairBitRepairedF R n i j) (pairBitRepairedF R n i j)).length).sum = n * n
        rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
      rw [hlen] at hm hs
      nlinarith
    simp only [NCFormula.size, negFormula]
    have hn3 : n * n * (8 * n + 4) = 8 * n ^ 3 + 4 * n ^ 2 := by ring
    have hn2 : n * (8 * n + 4) = 8 * n ^ 2 + 4 * n := by ring
    omega
  · unfold disjSqFormulaHalfSize
    have hsz_f3 := powSumBitF_size_le R (2 * n)
    have hsz_f2 : (sumFormulas R (sqSingleListF R n)).size ≤ n * (8 * n + 4) + 1 := by
      have hs := sumFormulas_size_le R (sqSingleListF R n)
      have hm := list_sum_map_le_mul (sqSingleListF R n) NCFormula.size (8 * n + 3) (by
        intro φ hφ
        rw [sqSingleListF, List.mem_map] at hφ
        rcases hφ with ⟨i, _, rfl⟩
        have hi := singleBitF_size_le R i
        simp only [NCFormula.size]; omega)
      have hlen : (sqSingleListF R n).length = n := by simp [sqSingleListF]
      rw [hlen] at hm hs
      nlinarith
    have hlt_sq : (sqPairLtListF R n).length * 2 ≤ n * n := by
      have hcard : (sqPairLtListF R n).length =
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card := by
        have hlen_eq : ∀ (L : List (Fin n)),
            (L.flatMap fun i => (List.finRange n).filterMap fun j =>
              if i < j then some (NCFormula.mul (pairBitLtF R n i j) (pairBitLtF R n i j))
              else none).length =
            (L.map fun i => ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card).sum := by
          intro L
          induction L with
          | nil => simp
          | cons a t ih =>
              simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
              congr 1
              have hfm : ∀ (M : List (Fin n)) (p : Fin n → Bool) (f : Fin n → NCFormula R 2),
                  (M.filterMap fun j => if p j = true then some (f j) else none).length =
                    (M.filter p).length := by
                intro M p f
                induction M with
                | nil => simp
                | cons b r ihr => by_cases hb : p b = true <;> simp [hb, ihr]
              have hfm' := hfm (List.finRange n) (fun j => decide (a < j))
                (fun j => NCFormula.mul (pairBitLtF R n a j) (pairBitLtF R n a j))
              simp only [decide_eq_true_eq] at hfm'
              rw [hfm']
              have hnodup : ((List.finRange n).filter fun j => decide (a < j)).Nodup :=
                (List.nodup_finRange n).filter _
              rw [← List.toFinset_card_of_nodup hnodup]
              congr 1; ext j; simp
        have hsig : (∑ i : Fin n, ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card) =
            (Finset.univ.sigma fun i : Fin n =>
              (Finset.univ : Finset (Fin n)).filter fun j => i < j).card :=
          (Finset.card_sigma _ _).symm
        rw [sqPairLtListF, hlen_eq, ← Fin.sum_univ_def, hsig]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          cases heq
          rfl
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩, rfl⟩
      have h2le : 2 * ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card ≤ n * n := by
        have hlt_card : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card =
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro q hq; exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hq).2⟩, rfl⟩
        have hdisj : Disjoint ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2)
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
        have hunion : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2) ∪
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsub := Finset.card_le_card hunion
        rw [Finset.card_union_of_disjoint hdisj, ← hlt_card, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] at hsub
        omega
      rw [hcard]; omega
    have hsz_hlt : (sumFormulas R (sqPairLtListF R n)).size ≤ 4 * n ^ 3 + 2 * n ^ 2 + n * n + 1 := by
      have hs := sumFormulas_size_le R (sqPairLtListF R n)
      have hm := list_sum_map_le_mul (sqPairLtListF R n) NCFormula.size (8 * n + 3) (by
        intro φ hφ
        rw [sqPairLtListF, List.mem_flatMap] at hφ
        rcases hφ with ⟨i, _, hφ'⟩
        rw [List.mem_filterMap] at hφ'
        rcases hφ' with ⟨j, _, hfj⟩
        split_ifs at hfj with hij
        cases hfj
        have hij := pairBitLtF_size_le R hij
        simp only [NCFormula.size]; omega)
      have hmul : (sqPairLtListF R n).length * (8 * n + 3) ≤ 4 * n ^ 3 + 2 * n ^ 2 := by
        calc
          (sqPairLtListF R n).length * (8 * n + 3)
            ≤ (sqPairLtListF R n).length * (8 * n + 4) := Nat.mul_le_mul_left _ (by omega)
          _ = ((sqPairLtListF R n).length * 2) * (4 * n + 2) := by ring
          _ ≤ (n * n) * (4 * n + 2) := Nat.mul_le_mul_right _ hlt_sq
          _ = 4 * n ^ 3 + 2 * n ^ 2 := by ring
      have hlen1 : (sqPairLtListF R n).length ≤ n * n := by omega
      omega
    simp only [NCFormula.size, negFormula]
    have hn2 : n * (8 * n + 4) = 8 * n ^ 2 + 4 * n := by ring
    have hnn : n * n = n ^ 2 := by ring
    omega

/-- **`[HY13-E1]` Characteristic-`2` Collapse:**
Over `ZMod 2`, the half-size identity collapses further to `D_n = (x_0 + x_1)^{2n} + ∑ g_i^2`. -/
theorem hy13_theorem1_char2_collapse (n : Nat) :
    disjSqPoly (ZMod 2) n =
      (powSumBitF (ZMod 2) (2 * n)).eval + (sumFormulas (ZMod 2) (sqSingleListF (ZMod 2) n)).eval := by
  have hhalf := (hy13_theorem1_repaired_and_halfsize (ZMod 2) n).2.1
  rw [← hhalf]
  unfold disjSqFormulaHalfSize
  rw [NCFormula.eval, NCFormula.eval, negFormula_eval, NCFormula.eval]
  have h2z : ((NCFormula.const (2 : ZMod 2)).eval : NCPoly (ZMod 2) 2) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    apply ncCoeff_ext; intro w; simp [NCFormula.eval, h2]
  have hneg : ∀ p : NCPoly (ZMod 2) 2, -p = p := by
    intro p; apply ncCoeff_ext; intro w; simp only [ncCoeff_neg]
    exact CharTwo.neg_eq _
  simp only [h2z, zero_mul, add_zero, hneg]

/-! ## Section 3: Monotone Circuits, Zero-Gate Pruning, & `Lemma 4` (`[HY13-E3]`) -/

/-- A non-commutative circuit `C : NCCircuit F n` is monotone if every `.const c` gate has `0 ≤ c`. -/
def IsMonotoneNCCircuit {F : Type*} [Semiring F] [LE F] {n : Nat} (C : NCCircuit F n) : Prop :=
  ∀ v : Fin C.size, ∀ c : F, C.gate v = .const c → 0 ≤ c

/-- Every `NCCircuit NNRat n` is automatically monotone since all `NNRat` scalars are nonnegative. -/
theorem isMonotoneNCCircuit_nnrat {n : Nat} (C : NCCircuit NNRat n) : IsMonotoneNCCircuit C :=
  fun _ _ _ => _root_.zero_le

/-- A non-commutative formula `φ : NCFormula F n` is monotone if every `.const c` leaf has `0 ≤ c`. -/
def IsMonotoneNCFormula {F : Type*} [Semiring F] [LE F] {n : Nat} : NCFormula F n → Prop
  | .const c => 0 ≤ c
  | .var _ => True
  | .add φ ψ => IsMonotoneNCFormula φ ∧ IsMonotoneNCFormula ψ
  | .mul φ ψ => IsMonotoneNCFormula φ ∧ IsMonotoneNCFormula ψ

/-- Shift internal wires of `NCGate F n k` into `NCGate F n v` for `k ≤ v`. -/
private def shiftGateLeft {F : Type*} {n : Nat} (v k : Nat) (h : k ≤ v) :
    NCGate F n k → NCGate F n v
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add ⟨a.val, Nat.lt_of_lt_of_le a.isLt h⟩ ⟨b.val, Nat.lt_of_lt_of_le b.isLt h⟩
  | .mul a b => .mul ⟨a.val, Nat.lt_of_lt_of_le a.isLt h⟩ ⟨b.val, Nat.lt_of_lt_of_le b.isLt h⟩

/-- Shift internal wires of `NCGate F n k` by `off` into `NCGate F n v` for `off + k ≤ v`. -/
private def shiftGateRight {F : Type*} {n : Nat} (v off k : Nat) (h : off + k ≤ v) :
    NCGate F n k → NCGate F n v
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add ⟨off + a.val, by have := a.isLt; omega⟩ ⟨off + b.val, by have := b.isLt; omega⟩
  | .mul a b => .mul ⟨off + a.val, by have := a.isLt; omega⟩ ⟨off + b.val, by have := b.isLt; omega⟩

private theorem shiftGateLeft_eq_const {F : Type*} {n v k : Nat} (h : k ≤ v)
    (g : NCGate F n k) (c : F) :
    shiftGateLeft v k h g = .const c ↔ g = .const c := by
  cases g <;> simp [shiftGateLeft]

private theorem shiftGateRight_eq_const {F : Type*} {n v off k : Nat} (h : off + k ≤ v)
    (g : NCGate F n k) (c : F) :
    shiftGateRight v off k h g = .const c ↔ g = .const c := by
  cases g <;> simp [shiftGateRight]

/-- Combine two subcircuits `C₁, C₂` via an `.add` or `.mul` root gate of total size `C₁.size + C₂.size + 1`. -/
def combineNCCircuits {F : Type*} {n : Nat} (isMul : Bool) (C₁ C₂ : NCCircuit F n) :
    NCCircuit F n where
  size := C₁.size + C₂.size + 1
  gate v :=
    if h1 : v.val < C₁.size then
      shiftGateLeft v.val v.val (le_refl _) (C₁.gate ⟨v.val, h1⟩)
    else if h2 : v.val < C₁.size + C₂.size then
      shiftGateRight v.val C₁.size (v.val - C₁.size) (by omega)
        (C₂.gate ⟨v.val - C₁.size, by omega⟩)
    else
      if isMul then
        .mul ⟨C₁.out.val, by omega⟩ ⟨C₁.size + C₂.out.val, by omega⟩
      else
        .add ⟨C₁.out.val, by omega⟩ ⟨C₁.size + C₂.out.val, by omega⟩
  out := ⟨C₁.size + C₂.size, by omega⟩

private theorem combineNCCircuits_evalGate_left {F : Type*} [Semiring F] {n : Nat}
    (isMul : Bool) (C₁ C₂ : NCCircuit F n) (k : Nat) (hk : k < C₁.size) :
    (combineNCCircuits isMul C₁ C₂).evalGate ⟨k, by dsimp [combineNCCircuits]; omega⟩ =
      C₁.evalGate ⟨k, hk⟩ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hk' : k < (combineNCCircuits isMul C₁ C₂).size := by dsimp [combineNCCircuits]; omega
      cases hg : C₁.gate ⟨k, hk⟩ with
      | const c =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨k, hk'⟩ = .const c := by
            simp [combineNCCircuits, hk, hg, shiftGateLeft]
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_const _ _ hg', C₁.evalGate_const _ _ hg]
      | var i =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨k, hk'⟩ = .var i := by
            simp [combineNCCircuits, hk, hg, shiftGateLeft]
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_var _ _ hg', C₁.evalGate_var _ _ hg]
      | add a b =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨k, hk'⟩ =
              .add ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ := by
            simp [combineNCCircuits, hk, hg, shiftGateLeft]
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_add _ _ _ hg', C₁.evalGate_add _ _ _ hg,
            ih a.val a.isLt (Nat.lt_trans a.isLt hk), ih b.val b.isLt (Nat.lt_trans b.isLt hk)]
      | mul a b =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨k, hk'⟩ =
              .mul ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ := by
            simp [combineNCCircuits, hk, hg, shiftGateLeft]
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_mul _ _ _ hg', C₁.evalGate_mul _ _ _ hg,
            ih a.val a.isLt (Nat.lt_trans a.isLt hk), ih b.val b.isLt (Nat.lt_trans b.isLt hk)]

private theorem combineNCCircuits_evalGate_right {F : Type*} [Semiring F] {n : Nat}
    (isMul : Bool) (C₁ C₂ : NCCircuit F n) (j : Nat) (hj : j < C₂.size) :
    (combineNCCircuits isMul C₁ C₂).evalGate ⟨C₁.size + j, by dsimp [combineNCCircuits]; omega⟩ =
      C₂.evalGate ⟨j, hj⟩ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      have hk' : C₁.size + j < (combineNCCircuits isMul C₁ C₂).size := by
        dsimp [combineNCCircuits]; omega
      have hnot1 : ¬ (C₁.size + j < C₁.size) := by omega
      have h2 : C₁.size + j < C₁.size + C₂.size := by omega
      have hgate_r : (combineNCCircuits isMul C₁ C₂).gate ⟨C₁.size + j, hk'⟩ =
          shiftGateRight (C₁.size + j) C₁.size j (le_refl _) (C₂.gate ⟨j, hj⟩) := by
        simp only [combineNCCircuits, hnot1, h2, ↓reduceDIte]
        have hcong : ∀ (m : Nat) (hm : m < C₂.size) (hfit : C₁.size + m ≤ C₁.size + j)
            (heq : m = j),
            shiftGateRight (C₁.size + j) C₁.size m hfit (C₂.gate ⟨m, hm⟩) =
              shiftGateRight (C₁.size + j) C₁.size j (le_refl _) (C₂.gate ⟨j, hj⟩) := by
          intro m hm hfit heq
          subst heq
          rfl
        exact hcong (C₁.size + j - C₁.size) (by omega) (by omega) (by omega)
      cases hg : C₂.gate ⟨j, hj⟩ with
      | const c =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨C₁.size + j, hk'⟩ = .const c := by
            rw [hgate_r, hg]; rfl
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_const _ _ hg', C₂.evalGate_const _ _ hg]
      | var i =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨C₁.size + j, hk'⟩ = .var i := by
            rw [hgate_r, hg]; rfl
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_var _ _ hg', C₂.evalGate_var _ _ hg]
      | add a b =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨C₁.size + j, hk'⟩ =
              .add ⟨C₁.size + a.val, Nat.add_lt_add_left a.isLt C₁.size⟩
                   ⟨C₁.size + b.val, Nat.add_lt_add_left b.isLt C₁.size⟩ := by
            rw [hgate_r, hg]; rfl
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_add _ _ _ hg', C₂.evalGate_add _ _ _ hg,
            ih a.val a.isLt (Nat.lt_trans a.isLt hj), ih b.val b.isLt (Nat.lt_trans b.isLt hj)]
      | mul a b =>
          have hg' : (combineNCCircuits isMul C₁ C₂).gate ⟨C₁.size + j, hk'⟩ =
              .mul ⟨C₁.size + a.val, Nat.add_lt_add_left a.isLt C₁.size⟩
                   ⟨C₁.size + b.val, Nat.add_lt_add_left b.isLt C₁.size⟩ := by
            rw [hgate_r, hg]; rfl
          rw [(combineNCCircuits isMul C₁ C₂).evalGate_mul _ _ _ hg', C₂.evalGate_mul _ _ _ hg,
            ih a.val a.isLt (Nat.lt_trans a.isLt hj), ih b.val b.isLt (Nat.lt_trans b.isLt hj)]

/-- Compile any `NCFormula F n` into an `NCCircuit F n` of the exact same size `φ.size`. -/
def ncFormulaToNCCircuit {F : Type*} {n : Nat} : NCFormula F n → NCCircuit F n
  | .const c => ⟨1, fun _ => .const c, ⟨0, by omega⟩⟩
  | .var i => ⟨1, fun _ => .var i, ⟨0, by omega⟩⟩
  | .add φ ψ => combineNCCircuits false (ncFormulaToNCCircuit φ) (ncFormulaToNCCircuit ψ)
  | .mul φ ψ => combineNCCircuits true (ncFormulaToNCCircuit φ) (ncFormulaToNCCircuit ψ)

/-- `ncFormulaToNCCircuit φ` has size literally equal to `φ.size`. -/
theorem ncFormulaToNCCircuit_size {F : Type*} {n : Nat} (φ : NCFormula F n) :
    (ncFormulaToNCCircuit φ).size = φ.size := by
  induction φ with
  | const _ | var _ => rfl
  | add φ ψ ih1 ih2 => simp [ncFormulaToNCCircuit, combineNCCircuits, NCFormula.size, ih1, ih2]
  | mul φ ψ ih1 ih2 => simp [ncFormulaToNCCircuit, combineNCCircuits, NCFormula.size, ih1, ih2]

/-- `ncFormulaToNCCircuit φ` evaluates identically to `φ.eval`. -/
theorem ncFormulaToNCCircuit_evalOut {F : Type*} [Semiring F] {n : Nat} (φ : NCFormula F n) :
    (ncFormulaToNCCircuit φ).evalOut = φ.eval := by
  induction φ with
  | const c =>
      rw [NCCircuit.evalOut, (ncFormulaToNCCircuit (.const c)).evalGate_const _ c rfl]; rfl
  | var i =>
      rw [NCCircuit.evalOut, (ncFormulaToNCCircuit (.var i)).evalGate_var _ i rfl]; rfl
  | add φ ψ ih1 ih2 =>
      let C₁ := ncFormulaToNCCircuit φ
      let C₂ := ncFormulaToNCCircuit ψ
      have hg : (combineNCCircuits false C₁ C₂).gate (combineNCCircuits false C₁ C₂).out =
          .add ⟨C₁.out.val, by dsimp [combineNCCircuits]; omega⟩
               ⟨C₁.size + C₂.out.val, by dsimp [combineNCCircuits]; omega⟩ := by
        simp [combineNCCircuits]
      rw [ncFormulaToNCCircuit, NCCircuit.evalOut, (combineNCCircuits false C₁ C₂).evalGate_add _ _ _ hg]
      rw [combineNCCircuits_evalGate_left false C₁ C₂ C₁.out.val C₁.out.isLt,
          combineNCCircuits_evalGate_right false C₁ C₂ C₂.out.val C₂.out.isLt]
      exact congrArg₂ (· + ·) ih1 ih2
  | mul φ ψ ih1 ih2 =>
      let C₁ := ncFormulaToNCCircuit φ
      let C₂ := ncFormulaToNCCircuit ψ
      have hg : (combineNCCircuits true C₁ C₂).gate (combineNCCircuits true C₁ C₂).out =
          .mul ⟨C₁.out.val, by dsimp [combineNCCircuits]; omega⟩
               ⟨C₁.size + C₂.out.val, by dsimp [combineNCCircuits]; omega⟩ := by
        simp [combineNCCircuits]
      rw [ncFormulaToNCCircuit, NCCircuit.evalOut, (combineNCCircuits true C₁ C₂).evalGate_mul _ _ _ hg]
      rw [combineNCCircuits_evalGate_left true C₁ C₂ C₁.out.val C₁.out.isLt,
          combineNCCircuits_evalGate_right true C₁ C₂ C₂.out.val C₂.out.isLt]
      exact congrArg₂ (· * ·) ih1 ih2

/-- `ncFormulaToNCCircuit` preserves monotonicity. -/
theorem ncFormulaToNCCircuit_isMonotone {F : Type*} [Semiring F] [LE F] {n : Nat}
    {φ : NCFormula F n} (hφ : IsMonotoneNCFormula φ) :
    IsMonotoneNCCircuit (ncFormulaToNCCircuit φ) := by
  induction φ with
  | const c =>
      intro v c' hc
      simp only [ncFormulaToNCCircuit, NCGate.const.injEq] at hc
      subst hc; exact hφ
  | var i =>
      intro v c' hc
      simp [ncFormulaToNCCircuit] at hc
  | add φ ψ ih1 ih2 =>
      intro v c' hc
      simp only [ncFormulaToNCCircuit, combineNCCircuits] at hc
      split_ifs at hc with h1 h2
      · rw [shiftGateLeft_eq_const] at hc; exact ih1 hφ.1 _ _ hc
      · rw [shiftGateRight_eq_const] at hc; exact ih2 hφ.2 _ _ hc
  | mul φ ψ ih1 ih2 =>
      intro v c' hc
      simp only [ncFormulaToNCCircuit, combineNCCircuits] at hc
      split_ifs at hc with h1 h2
      · rw [shiftGateLeft_eq_const] at hc; exact ih1 hφ.1 _ _ hc
      · rw [shiftGateRight_eq_const] at hc; exact ih2 hφ.2 _ _ hc

/-- Minimal algebraic positivity and zero-cancellation axioms satisfied simultaneously by `NNRat`,
`Nat`, and every linearly ordered commutative ring (`ℚ`, `ℝ`, etc.). -/
class IsPosZeroCancel (F : Type*) [CommSemiring F] [Preorder F] : Prop where
  zero_le_one : (0 : F) ≤ 1
  one_ne_zero : (1 : F) ≠ 0
  add_nonneg : ∀ a b : F, 0 ≤ a → 0 ≤ b → 0 ≤ a + b
  mul_nonneg : ∀ a b : F, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  add_eq_zero : ∀ a b : F, 0 ≤ a → 0 ≤ b → a + b = 0 → a = 0 ∧ b = 0
  mul_eq_zero : ∀ a b : F, 0 ≤ a → 0 ≤ b → a * b = 0 → a = 0 ∨ b = 0

instance : IsPosZeroCancel NNRat where
  zero_le_one := _root_.zero_le
  one_ne_zero := _root_.one_ne_zero
  add_nonneg _ _ _ _ := _root_.zero_le
  mul_nonneg _ _ _ _ := _root_.zero_le
  add_eq_zero _ _ _ _ h := _root_.add_eq_zero.mp h
  mul_eq_zero _ _ _ _ h := _root_.mul_eq_zero.mp h

instance : IsPosZeroCancel Nat where
  zero_le_one := Nat.zero_le 1
  one_ne_zero := Nat.one_ne_zero
  add_nonneg _ _ _ _ := Nat.zero_le _
  mul_nonneg _ _ _ _ := Nat.zero_le _
  add_eq_zero _ _ _ _ h := Nat.add_eq_zero_iff.mp h
  mul_eq_zero _ _ _ _ h := Nat.mul_eq_zero.mp h

instance (F : Type*) [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsPosZeroCancel F where
  zero_le_one := _root_.zero_le_one
  one_ne_zero := _root_.one_ne_zero
  add_nonneg a b ha hb := _root_.add_nonneg ha hb
  mul_nonneg a b ha hb := _root_.mul_nonneg ha hb
  add_eq_zero a b ha hb h := by
    have ha0 : a = 0 := le_antisymm (by linarith) ha
    subst ha0
    exact ⟨rfl, by simpa using h⟩
  mul_eq_zero a b _ _ h := _root_.mul_eq_zero.mp h

/-- Nonnegative `Finset` sums are nonnegative under `IsPosZeroCancel`. -/
theorem finset_sum_nonneg_of_posZeroCancel {F ι : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact IsPosZeroCancel.add_nonneg _ _ (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- If a sum of nonnegative elements equals `0`, every summand equals `0`. -/
theorem finset_sum_eq_zero_of_posZeroCancel {F ι : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hsum : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i hi; simp at hi
  | insert a s ha ih =>
      rw [Finset.sum_insert ha] at hsum
      have h0a := hf a (Finset.mem_insert_self a s)
      have h0s := finset_sum_nonneg_of_posZeroCancel s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      obtain ⟨ha0, hs0⟩ := IsPosZeroCancel.add_eq_zero _ _ h0a h0s hsum
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha0
      · exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hs0 i his

/-- Natural numbers embed injectively into any `IsPosZeroCancel F`. -/
theorem nat_cast_ne_zero_of_posZeroCancel {F : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] {k : Nat} (hk : k ≠ 0) : ((k : Nat) : F) ≠ 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m =>
      intro h0
      rw [Nat.cast_succ] at h0
      have hm : 0 ≤ (m : F) := by
        clear hk h0
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [Nat.cast_succ]
          exact IsPosZeroCancel.add_nonneg (r : F) 1 ihr (IsPosZeroCancel.zero_le_one (F := F))
      have h1 := (IsPosZeroCancel.add_eq_zero (m : F) 1 hm (IsPosZeroCancel.zero_le_one (F := F)) h0).2
      exact IsPosZeroCancel.one_ne_zero h1

/-- **`[HY13-E3]` Dead-Gate Non-Homogeneity Counterexample:**
A monotone `NCCircuit NNRat 2` computing the homogeneous degree-`2` polynomial `x_0^2 + x_1^2`
can contain an internal non-homogeneous gate (`x_0 + x_0^2` at gate `4`) whose result is killed
by multiplying with constant `0` (gate `5`). -/
def deadGateNonHomogCircuit : NCCircuit NNRat 2 where
  size := 9
  gate v :=
    match v.val with
    | 0 => .var 0
    | 1 => .var 1
    | 2 => .mul ⟨0, by omega⟩ ⟨0, by omega⟩
    | 3 => .mul ⟨1, by omega⟩ ⟨1, by omega⟩
    | 4 => .add ⟨0, by omega⟩ ⟨2, by omega⟩
    | 5 => .const 0
    | 6 => .mul ⟨5, by omega⟩ ⟨4, by omega⟩
    | 7 => .add ⟨2, by omega⟩ ⟨3, by omega⟩
    | 8 => .add ⟨7, by omega⟩ ⟨6, by omega⟩
    | _ => .const 0
  out := ⟨8, by omega⟩

/-- Verification of `deadGateNonHomogCircuit`: its output is homogeneous `x_0^2 + x_1^2`,
while gate `4` computes non-homogeneous `x_0 + x_0^2` (`[HY13-E3]`). -/
theorem hy13_e3_dead_gate_non_homog_witness :
    IsMonotoneNCCircuit deadGateNonHomogCircuit ∧
    deadGateNonHomogCircuit.evalOut = ncVar NNRat 0 * ncVar NNRat 0 + ncVar NNRat 1 * ncVar NNRat 1 ∧
    IsHomogNCPoly 2 deadGateNonHomogCircuit.evalOut ∧
    ¬ ∃ d : Nat, IsHomogNCPoly d
      (deadGateNonHomogCircuit.evalGate ⟨4, by dsimp [deadGateNonHomogCircuit]; omega⟩) := by
  have h0 : deadGateNonHomogCircuit.evalGate ⟨0, by dsimp [deadGateNonHomogCircuit]; omega⟩ =
      ncVar NNRat 0 :=
    deadGateNonHomogCircuit.evalGate_var _ 0 rfl
  have h1 : deadGateNonHomogCircuit.evalGate ⟨1, by dsimp [deadGateNonHomogCircuit]; omega⟩ =
      ncVar NNRat 1 :=
    deadGateNonHomogCircuit.evalGate_var _ 1 rfl
  have h2 : deadGateNonHomogCircuit.evalGate ⟨2, by dsimp [deadGateNonHomogCircuit]; omega⟩ =
      ncVar NNRat 0 * ncVar NNRat 0 := by
    rw [deadGateNonHomogCircuit.evalGate_mul _
      ⟨0, by dsimp [deadGateNonHomogCircuit]; omega⟩
      ⟨0, by dsimp [deadGateNonHomogCircuit]; omega⟩ rfl, h0]
  have h3 : deadGateNonHomogCircuit.evalGate ⟨3, by dsimp [deadGateNonHomogCircuit]; omega⟩ =
      ncVar NNRat 1 * ncVar NNRat 1 := by
    rw [deadGateNonHomogCircuit.evalGate_mul _
      ⟨1, by dsimp [deadGateNonHomogCircuit]; omega⟩
      ⟨1, by dsimp [deadGateNonHomogCircuit]; omega⟩ rfl, h1]
  have h4 : deadGateNonHomogCircuit.evalGate ⟨4, by dsimp [deadGateNonHomogCircuit]; omega⟩ =
      ncVar NNRat 0 + ncVar NNRat 0 * ncVar NNRat 0 := by
    rw [deadGateNonHomogCircuit.evalGate_add _
      ⟨0, by dsimp [deadGateNonHomogCircuit]; omega⟩
      ⟨2, by dsimp [deadGateNonHomogCircuit]; omega⟩ rfl, h0, h2]
  have h5 : deadGateNonHomogCircuit.evalGate ⟨5, by dsimp [deadGateNonHomogCircuit]; omega⟩ = 0 := by
    rw [deadGateNonHomogCircuit.evalGate_const _ 0 rfl]
    apply ncCoeff_ext; intro w; simp
  have h6 : deadGateNonHomogCircuit.evalGate ⟨6, by dsimp [deadGateNonHomogCircuit]; omega⟩ = 0 := by
    rw [deadGateNonHomogCircuit.evalGate_mul _
      ⟨5, by dsimp [deadGateNonHomogCircuit]; omega⟩
      ⟨4, by dsimp [deadGateNonHomogCircuit]; omega⟩ rfl, h5, zero_mul]
  have h7 : deadGateNonHomogCircuit.evalGate ⟨7, by dsimp [deadGateNonHomogCircuit]; omega⟩ =
      ncVar NNRat 0 * ncVar NNRat 0 + ncVar NNRat 1 * ncVar NNRat 1 := by
    rw [deadGateNonHomogCircuit.evalGate_add _
      ⟨2, by dsimp [deadGateNonHomogCircuit]; omega⟩
      ⟨3, by dsimp [deadGateNonHomogCircuit]; omega⟩ rfl, h2, h3]
  have h8 : deadGateNonHomogCircuit.evalOut =
      ncVar NNRat 0 * ncVar NNRat 0 + ncVar NNRat 1 * ncVar NNRat 1 := by
    rw [NCCircuit.evalOut, deadGateNonHomogCircuit.evalGate_add _
      ⟨7, by dsimp [deadGateNonHomogCircuit]; omega⟩
      ⟨6, by dsimp [deadGateNonHomogCircuit]; omega⟩ rfl,
      h7, h6, add_zero]
  refine ⟨isMonotoneNCCircuit_nnrat _, h8, ?_, ?_⟩
  · rw [h8]
    have hx0 : IsHomogNCPoly 1 (ncVar NNRat 0 : NCPoly NNRat 2) := by
      simpa [ncVar] using isHomogNCPoly_ncMonomial [0] (1 : NNRat)
    have hx1 : IsHomogNCPoly 1 (ncVar NNRat 1 : NCPoly NNRat 2) := by
      simpa [ncVar] using isHomogNCPoly_ncMonomial [1] (1 : NNRat)
    exact isHomogNCPoly_add (isHomogNCPoly_mul hx0 hx0) (isHomogNCPoly_mul hx1 hx1)
  · rintro ⟨d, hd⟩
    rw [h4] at hd
    have hc1 : ncCoeff [0] (ncVar NNRat 0 + ncVar NNRat 0 * ncVar NNRat 0 : NCPoly NNRat 2) ≠ 0 := by
      rw [ncCoeff_add, ncCoeff_ncVar, ncCoeff_mul]; simp [ncCoeff_ncVar]
    have hc2 : ncCoeff [0, 0] (ncVar NNRat 0 + ncVar NNRat 0 * ncVar NNRat 0 : NCPoly NNRat 2) ≠ 0 := by
      rw [ncCoeff_add, ncCoeff_ncVar, ncVar, ncMonomial_mul_ncMonomial, ncCoeff_ncMonomial]; simp
    have hd1 := hd [0] hc1
    have hd2 := hd [0, 0] hc2
    simp at hd1 hd2
    omega

/-- Every gate in a monotone circuit computes a polynomial with entrywise nonnegative coefficients. -/
theorem evalGate_ncCoeff_nonneg {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {n : Nat} (C : NCCircuit F n) (hmono : IsMonotoneNCCircuit C) :
    ∀ (v : Fin C.size) (w : List (Fin n)), 0 ≤ ncCoeff w (C.evalGate v) := by
  suffices h : ∀ (k : Nat) (hk : k < C.size) (w : List (Fin n)),
      0 ≤ ncCoeff w (C.evalGate ⟨k, hk⟩) by
    intro v w; exact h v.val v.isLt w
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk w
      cases hgate : C.gate ⟨k, hk⟩ with
      | const c =>
          rw [C.evalGate_const ⟨k, hk⟩ c hgate, ncCoeff_ncConst]
          split_ifs
          · exact hmono ⟨k, hk⟩ c hgate
          · exact le_rfl
      | var i =>
          rw [C.evalGate_var ⟨k, hk⟩ i hgate, ncCoeff_ncVar]
          split_ifs
          · exact IsPosZeroCancel.zero_le_one
          · exact le_rfl
      | add a b =>
          rw [C.evalGate_add ⟨k, hk⟩ a b hgate, ncCoeff_add]
          exact IsPosZeroCancel.add_nonneg _ _
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk) w)
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk) w)
      | mul a b =>
          rw [C.evalGate_mul ⟨k, hk⟩ a b hgate, ncCoeff_mul]
          refine finset_sum_nonneg_of_posZeroCancel _ _ fun j _ => ?_
          exact IsPosZeroCancel.mul_nonneg _ _
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk) (w.take j.val))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk) (w.drop j.val))

/-- If `p + q` is homogeneous of degree `k` and both `p, q` have nonnegative coefficients,
then both `p` and `q` are homogeneous of degree `k`. -/
private theorem isHomog_add_posZeroCancel {F : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] {n k : Nat} {p q : NCPoly F n}
    (hp : ∀ w, 0 ≤ ncCoeff w p) (hq : ∀ w, 0 ≤ ncCoeff w q)
    (hpq : IsHomogNCPoly k (p + q)) :
    IsHomogNCPoly k p ∧ IsHomogNCPoly k q := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · by_contra hne
    have hz : ncCoeff w (p + q) = 0 := by
      by_contra hnz; exact hne (hpq w hnz)
    rw [ncCoeff_add] at hz
    exact hw (IsPosZeroCancel.add_eq_zero _ _ (hp w) (hq w) hz).1
  · by_contra hne
    have hz : ncCoeff w (p + q) = 0 := by
      by_contra hnz; exact hne (hpq w hnz)
    rw [ncCoeff_add] at hz
    exact hw (IsPosZeroCancel.add_eq_zero _ _ (hp w) (hq w) hz).2

/-- If `p * q` is homogeneous of degree `k`, `p ≠ 0`, `q ≠ 0`, and both have nonnegative
coefficients, then there exist `d₁, d₂` with `d₁ + d₂ = k`, `IsHomogNCPoly d₁ p`, and
`IsHomogNCPoly d₂ q`. -/
private theorem isHomog_mul_posZeroCancel {F : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] {n k : Nat} {p q : NCPoly F n}
    (hp : ∀ w, 0 ≤ ncCoeff w p) (hq : ∀ w, 0 ≤ ncCoeff w q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : IsHomogNCPoly k (p * q)) :
    ∃ d₁ d₂ : Nat, d₁ + d₂ = k ∧ IsHomogNCPoly d₁ p ∧ IsHomogNCPoly d₂ q := by
  have hex_p : ∃ u₀ : List (Fin n), ncCoeff u₀ p ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp0 (ncCoeff_ext fun w => by simp [hall w])
  have hex_q : ∃ v₀ : List (Fin n), ncCoeff v₀ q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq0 (ncCoeff_ext fun w => by simp [hall w])
  obtain ⟨u₀, hu₀⟩ := hex_p
  obtain ⟨v₀, hv₀⟩ := hex_q
  have hsum_len : ∀ u v : List (Fin n), ncCoeff u p ≠ 0 → ncCoeff v q ≠ 0 →
      u.length + v.length = k := by
    intro u v hu hv
    have hmul_ne : ncCoeff (u ++ v) (p * q) ≠ 0 := by
      intro h0
      rw [ncCoeff_mul] at h0
      have hterm0 := finset_sum_eq_zero_of_posZeroCancel
        (fun j _ => IsPosZeroCancel.mul_nonneg _ _ (hp _) (hq _)) h0
        ⟨u.length, by simp⟩ (Finset.mem_univ _)
      simp only [List.take_left, List.drop_left] at hterm0
      rcases IsPosZeroCancel.mul_eq_zero _ _ (hp u) (hq v) hterm0 with hpu | hqv
      · exact hu hpu
      · exact hv hqv
    simpa [List.length_append] using hpq (u ++ v) hmul_ne
  refine ⟨u₀.length, v₀.length, hsum_len u₀ v₀ hu₀ hv₀, ?_, ?_⟩
  · intro u hu
    have h1 := hsum_len u v₀ hu hv₀
    have h2 := hsum_len u₀ v₀ hu₀ hv₀
    omega
  · intro v hv
    have h1 := hsum_len u₀ v hu₀ hv
    have h2 := hsum_len u₀ v₀ hu₀ hv₀
    omega

/-- Top-down reachability of nonzero gates from `C.out` (pruning zero-evaluating subcircuits). -/
inductive ActiveGate {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n) : Fin C.size → Prop
  | out : ActiveGate C C.out
  | addL {v : Fin C.size} {a b : Fin v.val} :
      ActiveGate C v → C.gate v = .add a b →
      C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ≠ 0 →
      ActiveGate C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩
  | addR {v : Fin C.size} {a b : Fin v.val} :
      ActiveGate C v → C.gate v = .add a b →
      C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ ≠ 0 →
      ActiveGate C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩
  | mulL {v : Fin C.size} {a b : Fin v.val} :
      ActiveGate C v → C.gate v = .mul a b →
      ActiveGate C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩
  | mulR {v : Fin C.size} {a b : Fin v.val} :
      ActiveGate C v → C.gate v = .mul a b →
      ActiveGate C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩

/-- Every active gate in a monotone circuit computing a nonzero homogeneous degree-`d` polynomial
evaluates to a nonzero homogeneous polynomial of degree `≤ d`. -/
private theorem activeGate_nonzero_and_homog {F : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] {n d : Nat} (C : NCCircuit F n) (hmono : IsMonotoneNCCircuit C)
    (hOut0 : C.evalOut ≠ 0) (hOutHom : IsHomogNCPoly d C.evalOut) :
    ∀ {v : Fin C.size}, ActiveGate C v →
      C.evalGate v ≠ 0 ∧ ∃ k ≤ d, IsHomogNCPoly k (C.evalGate v) := by
  intro v hv
  induction hv with
  | out => exact ⟨hOut0, d, le_rfl, hOutHom⟩
  | @addL v a b hv hgate ha0 ih =>
      obtain ⟨_, k, hkd, hvhom⟩ := ih
      rw [C.evalGate_add v a b hgate] at hvhom
      have ha_hom := (isHomog_add_posZeroCancel
        (evalGate_ncCoeff_nonneg C hmono _) (evalGate_ncCoeff_nonneg C hmono _) hvhom).1
      exact ⟨ha0, k, hkd, ha_hom⟩
  | @addR v a b hv hgate hb0 ih =>
      obtain ⟨_, k, hkd, hvhom⟩ := ih
      rw [C.evalGate_add v a b hgate] at hvhom
      have hb_hom := (isHomog_add_posZeroCancel
        (evalGate_ncCoeff_nonneg C hmono _) (evalGate_ncCoeff_nonneg C hmono _) hvhom).2
      exact ⟨hb0, k, hkd, hb_hom⟩
  | @mulL v a b hv hgate ih =>
      obtain ⟨hv0, k, hkd, hvhom⟩ := ih
      rw [C.evalGate_mul v a b hgate] at hv0 hvhom
      have ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ≠ 0 := fun h => by
        rw [h, zero_mul] at hv0; exact hv0 rfl
      have hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ ≠ 0 := fun h => by
        rw [h, mul_zero] at hv0; exact hv0 rfl
      obtain ⟨d₁, d₂, hsum, ha_hom, _⟩ := isHomog_mul_posZeroCancel
        (evalGate_ncCoeff_nonneg C hmono _) (evalGate_ncCoeff_nonneg C hmono _) ha0 hb0 hvhom
      exact ⟨ha0, d₁, by omega, ha_hom⟩
  | @mulR v a b hv hgate ih =>
      obtain ⟨hv0, k, hkd, hvhom⟩ := ih
      rw [C.evalGate_mul v a b hgate] at hv0 hvhom
      have ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ≠ 0 := fun h => by
        rw [h, zero_mul] at hv0; exact hv0 rfl
      have hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ ≠ 0 := fun h => by
        rw [h, mul_zero] at hv0; exact hv0 rfl
      obtain ⟨d₁, d₂, hsum, _, hb_hom⟩ := isHomog_mul_posZeroCancel
        (evalGate_ncCoeff_nonneg C hmono _) (evalGate_ncCoeff_nonneg C hmono _) ha0 hb0 hvhom
      exact ⟨hb0, d₂, by omega, hb_hom⟩

/- Unique degree of a nonzero homogeneous polynomial (and `0` otherwise). -/
private noncomputable def polyDeg {F : Type*} [Semiring F] {n : Nat} (p : NCPoly F n) : Nat := by
  classical
  exact if h : ∃ k, IsHomogNCPoly k p then Classical.choose h else 0

/-- For a nonzero polynomial `p` satisfying `IsHomogNCPoly k p`, `polyDeg p = k`. -/
private theorem polyDeg_eq {F : Type*} [Semiring F] {n k : Nat} {p : NCPoly F n}
    (hp0 : p ≠ 0) (hp : IsHomogNCPoly k p) : polyDeg p = k := by
  classical
  unfold polyDeg
  have hex : ∃ m, IsHomogNCPoly m p := ⟨k, hp⟩
  simp only [hex, ↓reduceDIte]
  have hm := Classical.choose_spec hex
  have hw : ∃ w : List (Fin n), ncCoeff w p ≠ 0 := by
    by_contra h; push Not at h; exact hp0 (ncCoeff_ext fun w => by simp [h w])
  obtain ⟨w, hw⟩ := hw
  exact (hm w hw).symm.trans (hp w hw)

/- Representative gate index obtained by short-circuiting `0 + g` and `g + 0` additions. -/
private noncomputable def repIdx {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    (v : Nat) (hv : v < C.size) : Nat :=
  open Classical in
  if ActiveGate C ⟨v, hv⟩ then
    match C.gate ⟨v, hv⟩ with
    | .add a b =>
        if C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩ = 0 then
          repIdx C b.val (Nat.lt_trans b.isLt hv)
        else if C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩ = 0 then
          repIdx C a.val (Nat.lt_trans a.isLt hv)
        else v
    | _ => v
  else v
termination_by v
decreasing_by
  · exact b.isLt
  · exact a.isLt

private theorem repIdx_le {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n) :
    ∀ (v : Nat) (hv : v < C.size), repIdx C v hv ≤ v := by
  classical
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      unfold repIdx
      split_ifs with hact
      · cases C.gate ⟨v, hv⟩ with
        | add a b =>
            dsimp only
            split_ifs
            · exact le_trans (ih b.val b.isLt (Nat.lt_trans b.isLt hv)) (Nat.le_of_lt b.isLt)
            · exact le_trans (ih a.val a.isLt (Nat.lt_trans a.isLt hv)) (Nat.le_of_lt a.isLt)
            · exact le_rfl
        | _ => exact le_rfl
      · exact le_rfl

private theorem repIdx_lt {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    (v : Nat) (hv : v < C.size) : repIdx C v hv < C.size :=
  lt_of_le_of_lt (repIdx_le C v hv) hv

/-- Predicate characterizing active gates that are NOT short-circuited additions. -/
private def UnforwardedGate {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    (v : Fin C.size) : Prop :=
  ActiveGate C v ∧
    ∀ a b, C.gate v = .add a b →
      C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ≠ 0 ∧
      C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ ≠ 0

private theorem repIdx_of_not_add_const {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    {v : Nat} (hv : v < C.size) (hact : ActiveGate C ⟨v, hv⟩) {c : F}
    (hg : C.gate ⟨v, hv⟩ = .const c) : repIdx C v hv = v := by
  classical
  unfold repIdx
  simp [hact, hg]

private theorem repIdx_of_not_add_var {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    {v : Nat} (hv : v < C.size) (hact : ActiveGate C ⟨v, hv⟩) {i : Fin n}
    (hg : C.gate ⟨v, hv⟩ = .var i) : repIdx C v hv = v := by
  classical
  unfold repIdx
  simp [hact, hg]

private theorem repIdx_of_not_add_mul {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    {v : Nat} (hv : v < C.size) (hact : ActiveGate C ⟨v, hv⟩) {a b : Fin v}
    (hg : C.gate ⟨v, hv⟩ = .mul a b) : repIdx C v hv = v := by
  classical
  unfold repIdx
  simp [hact, hg]

private theorem repIdx_add_left_zero {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    {v : Nat} (hv : v < C.size) (hact : ActiveGate C ⟨v, hv⟩) {a b : Fin v}
    (hg : C.gate ⟨v, hv⟩ = .add a b)
    (ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩ = 0) :
    repIdx C v hv = repIdx C b.val (Nat.lt_trans b.isLt hv) := by
  classical
  conv_lhs =>
    unfold repIdx
    simp only [hact, hg, eq_true ha0, ↓reduceIte]

private theorem repIdx_add_right_zero {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    {v : Nat} (hv : v < C.size) (hact : ActiveGate C ⟨v, hv⟩) {a b : Fin v}
    (hg : C.gate ⟨v, hv⟩ = .add a b)
    (ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩ ≠ 0)
    (hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩ = 0) :
    repIdx C v hv = repIdx C a.val (Nat.lt_trans a.isLt hv) := by
  classical
  conv_lhs =>
    unfold repIdx
    simp only [hact, hg, eq_false ha0, eq_true hb0, ↓reduceIte]

private theorem repIdx_add_both_nz {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n)
    {v : Nat} (hv : v < C.size) (hact : ActiveGate C ⟨v, hv⟩) {a b : Fin v}
    (hg : C.gate ⟨v, hv⟩ = .add a b)
    (ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩ ≠ 0)
    (hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩ ≠ 0) :
    repIdx C v hv = v := by
  classical
  conv_lhs =>
    unfold repIdx
    simp only [hact, hg, eq_false ha0, eq_false hb0, ↓reduceIte]

private theorem repIdx_spec {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n) :
    ∀ (v : Nat) (hv : v < C.size),
      ActiveGate C ⟨v, hv⟩ → C.evalGate ⟨v, hv⟩ ≠ 0 →
      UnforwardedGate C ⟨repIdx C v hv, repIdx_lt C v hv⟩ ∧
      C.evalGate ⟨repIdx C v hv, repIdx_lt C v hv⟩ = C.evalGate ⟨v, hv⟩ := by
  classical
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv hact hv0
      cases hg : C.gate ⟨v, hv⟩ with
      | const c =>
          have hfin : (⟨repIdx C v hv, repIdx_lt C v hv⟩ : Fin C.size) = ⟨v, hv⟩ :=
            Fin.ext (repIdx_of_not_add_const C hv hact hg)
          rw [hfin]
          exact ⟨⟨hact, fun _ _ h => by rw [hg] at h; cases h⟩, rfl⟩
      | var i =>
          have hfin : (⟨repIdx C v hv, repIdx_lt C v hv⟩ : Fin C.size) = ⟨v, hv⟩ :=
            Fin.ext (repIdx_of_not_add_var C hv hact hg)
          rw [hfin]
          exact ⟨⟨hact, fun _ _ h => by rw [hg] at h; cases h⟩, rfl⟩
      | mul a b =>
          have hfin : (⟨repIdx C v hv, repIdx_lt C v hv⟩ : Fin C.size) = ⟨v, hv⟩ :=
            Fin.ext (repIdx_of_not_add_mul C hv hact hg)
          rw [hfin]
          exact ⟨⟨hact, fun _ _ h => by rw [hg] at h; cases h⟩, rfl⟩
      | add a b =>
          by_cases ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩ = 0
          · have hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩ ≠ 0 := by
              intro hbz
              rw [C.evalGate_add _ _ _ hg, ha0, hbz, zero_add] at hv0
              exact hv0 rfl
            have ihB := ih b.val b.isLt (Nat.lt_trans b.isLt hv)
              (ActiveGate.addR hact hg hb0) hb0
            have hfin : (⟨repIdx C v hv, repIdx_lt C v hv⟩ : Fin C.size) =
                ⟨repIdx C b.val (Nat.lt_trans b.isLt hv),
                  repIdx_lt C b.val (Nat.lt_trans b.isLt hv)⟩ :=
              Fin.ext (repIdx_add_left_zero C hv hact hg ha0)
            rw [hfin]
            refine ⟨ihB.1, ihB.2.trans ?_⟩
            rw [C.evalGate_add _ _ _ hg, ha0, zero_add]
          · by_cases hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩ = 0
            · have ihA := ih a.val a.isLt (Nat.lt_trans a.isLt hv)
                (ActiveGate.addL hact hg ha0) ha0
              have hfin : (⟨repIdx C v hv, repIdx_lt C v hv⟩ : Fin C.size) =
                  ⟨repIdx C a.val (Nat.lt_trans a.isLt hv),
                    repIdx_lt C a.val (Nat.lt_trans a.isLt hv)⟩ :=
                Fin.ext (repIdx_add_right_zero C hv hact hg ha0 hb0)
              rw [hfin]
              refine ⟨ihA.1, ihA.2.trans ?_⟩
              rw [C.evalGate_add _ _ _ hg, hb0, add_zero]
            · have hfin : (⟨repIdx C v hv, repIdx_lt C v hv⟩ : Fin C.size) = ⟨v, hv⟩ :=
                Fin.ext (repIdx_add_both_nz C hv hact hg ha0 hb0)
              rw [hfin]
              refine ⟨⟨hact, fun a' b' hab => ?_⟩, rfl⟩
              rw [hg] at hab; cases hab
              exact ⟨ha0, hb0⟩

/-- Zero-gate-pruned homogeneous circuit `C'` of the exact same size `C.size` (`[HY13-E3]`). -/
noncomputable def pruneHomogCircuit {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {n d : Nat} (C : NCCircuit F n) (hmono : IsMonotoneNCCircuit C)
    (hOut0 : C.evalOut ≠ 0) (hOutHom : IsHomogNCPoly d C.evalOut) :
    HomogNCCircuit F n d := by
  classical
  refine {
    size := C.size
    gate := fun v =>
      if UnforwardedGate C v then
        match C.gate v with
        | .const c => .const c
        | .var i => .var i
        | .add a b =>
            .add ⟨repIdx C a.val (Nat.lt_trans a.isLt v.isLt),
                  lt_of_le_of_lt (repIdx_le C a.val _) a.isLt⟩
                 ⟨repIdx C b.val (Nat.lt_trans b.isLt v.isLt),
                  lt_of_le_of_lt (repIdx_le C b.val _) b.isLt⟩
        | .mul a b =>
            .mul ⟨repIdx C a.val (Nat.lt_trans a.isLt v.isLt),
                  lt_of_le_of_lt (repIdx_le C a.val _) a.isLt⟩
                 ⟨repIdx C b.val (Nat.lt_trans b.isLt v.isLt),
                  lt_of_le_of_lt (repIdx_le C b.val _) b.isLt⟩
      else .const 0
    out := ⟨repIdx C C.out.val C.out.isLt, repIdx_lt C C.out.val C.out.isLt⟩
    deg := fun v => if UnforwardedGate C v then polyDeg (C.evalGate v) else 0
    deg_le := fun v => by
      split_ifs with hu
      · obtain ⟨hv0, k, hkd, hvhom⟩ := activeGate_nonzero_and_homog C hmono hOut0 hOutHom hu.1
        rw [polyDeg_eq hv0 hvhom]
        exact hkd
      · exact Nat.zero_le d
    deg_out := by
      have hspec := repIdx_spec C C.out.val C.out.isLt ActiveGate.out hOut0
      simp only [hspec.1, ↓reduceIte]
      have hval : C.evalGate ⟨repIdx C C.out.val C.out.isLt, repIdx_lt C C.out.val C.out.isLt⟩ =
          C.evalOut := hspec.2
      rw [hval]
      exact polyDeg_eq hOut0 hOutHom
    deg_ok := fun v => by
      by_cases hu : UnforwardedGate C v
      · simp only [hu, ↓reduceIte]
        obtain ⟨hv0, k, _, hvhom⟩ := activeGate_nonzero_and_homog C hmono hOut0 hOutHom hu.1
        rw [polyDeg_eq hv0 hvhom]
        cases hg : C.gate v with
        | const c =>
            simp only
            have hc : IsHomogNCPoly 0 (C.evalGate v) := by
              rw [C.evalGate_const v c hg]
              simpa [ncConst] using isHomogNCPoly_ncMonomial ([] : List (Fin n)) c
            exact (polyDeg_eq hv0 hvhom).symm.trans (polyDeg_eq hv0 hc)
        | var i =>
            simp only
            have hi : IsHomogNCPoly 1 (C.evalGate v) := by
              rw [C.evalGate_var v i hg]
              simpa [ncVar] using isHomogNCPoly_ncMonomial [i] (1 : F)
            exact (polyDeg_eq hv0 hvhom).symm.trans (polyDeg_eq hv0 hi)
        | add a b =>
            simp only
            obtain ⟨ha0, hb0⟩ := hu.2 a b hg
            have hspecA := repIdx_spec C a.val (Nat.lt_trans a.isLt v.isLt)
              (ActiveGate.addL hu.1 hg ha0) ha0
            have hspecB := repIdx_spec C b.val (Nat.lt_trans b.isLt v.isLt)
              (ActiveGate.addR hu.1 hg hb0) hb0
            have hva := hvhom
            rw [C.evalGate_add v a b hg] at hva
            obtain ⟨ha_hom, hb_hom⟩ := isHomog_add_posZeroCancel
              (evalGate_ncCoeff_nonneg C hmono _) (evalGate_ncCoeff_nonneg C hmono _) hva
            simp only [hspecA.1, hspecB.1, ↓reduceIte]
            rw [hspecA.2, hspecB.2, polyDeg_eq ha0 ha_hom, polyDeg_eq hb0 hb_hom]
            exact ⟨rfl, rfl⟩
        | mul a b =>
            simp only
            have hva := hvhom
            have hv0' := hv0
            rw [C.evalGate_mul v a b hg] at hva hv0'
            have ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ≠ 0 := fun h => by
              rw [h, zero_mul] at hv0'; exact hv0' rfl
            have hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ ≠ 0 := fun h => by
              rw [h, mul_zero] at hv0'; exact hv0' rfl
            have hspecA := repIdx_spec C a.val (Nat.lt_trans a.isLt v.isLt)
              (ActiveGate.mulL hu.1 hg) ha0
            have hspecB := repIdx_spec C b.val (Nat.lt_trans b.isLt v.isLt)
              (ActiveGate.mulR hu.1 hg) hb0
            obtain ⟨d₁, d₂, hsum, ha_hom, hb_hom⟩ := isHomog_mul_posZeroCancel
              (evalGate_ncCoeff_nonneg C hmono _) (evalGate_ncCoeff_nonneg C hmono _) ha0 hb0 hva
            simp only [hspecA.1, hspecB.1, ↓reduceIte]
            rw [hspecA.2, hspecB.2, polyDeg_eq ha0 ha_hom, polyDeg_eq hb0 hb_hom]
            exact hsum
      · simp [hu] }

/-- `pruneHomogCircuit` preserves `size`, `IsMonotoneNCCircuit`, and output evaluation. -/
theorem pruneHomogCircuit_spec {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {n d : Nat} (C : NCCircuit F n) (hmono : IsMonotoneNCCircuit C)
    (hOut0 : C.evalOut ≠ 0) (hOutHom : IsHomogNCPoly d C.evalOut) :
    let C' := pruneHomogCircuit C hmono hOut0 hOutHom
    C'.size = C.size ∧
    IsMonotoneNCCircuit C'.toNCCircuit ∧
    C'.toNCCircuit.evalOut = C.evalOut := by
  classical
  intro C'
  have hmono' : IsMonotoneNCCircuit C'.toNCCircuit := by
    intro v c hc
    dsimp only [C', pruneHomogCircuit] at hc
    split_ifs at hc with hu
    · cases hg : C.gate v <;> simp [hg] at hc
      subst hc; exact hmono v _ hg
    · cases hc; exact le_rfl
  have heval : ∀ (k : Nat) (hk : k < C.size),
      UnforwardedGate C ⟨k, hk⟩ → C'.toNCCircuit.evalGate ⟨k, hk⟩ = C.evalGate ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk hu
        cases hg : C.gate ⟨k, hk⟩ with
        | const c =>
            have hg' : C'.toNCCircuit.gate ⟨k, hk⟩ = .const c := by
              simp [C', pruneHomogCircuit, hu, hg]
            rw [C'.toNCCircuit.evalGate_const _ _ hg', C.evalGate_const _ _ hg]
        | var i =>
            have hg' : C'.toNCCircuit.gate ⟨k, hk⟩ = .var i := by
              simp [C', pruneHomogCircuit, hu, hg]
            rw [C'.toNCCircuit.evalGate_var _ _ hg', C.evalGate_var _ _ hg]
        | add a b =>
            obtain ⟨ha0, hb0⟩ := hu.2 a b hg
            have hspecA := repIdx_spec C a.val (Nat.lt_trans a.isLt hk)
              (ActiveGate.addL hu.1 hg ha0) ha0
            have hspecB := repIdx_spec C b.val (Nat.lt_trans b.isLt hk)
              (ActiveGate.addR hu.1 hg hb0) hb0
            have hg' : C'.toNCCircuit.gate ⟨k, hk⟩ =
                .add ⟨repIdx C a.val (Nat.lt_trans a.isLt hk),
                      lt_of_le_of_lt (repIdx_le C a.val _) a.isLt⟩
                     ⟨repIdx C b.val (Nat.lt_trans b.isLt hk),
                      lt_of_le_of_lt (repIdx_le C b.val _) b.isLt⟩ := by
              simp [C', pruneHomogCircuit, hu, hg]
            rw [C'.toNCCircuit.evalGate_add _ _ _ hg', C.evalGate_add _ _ _ hg]
            have ihA := ih _ (lt_of_le_of_lt (repIdx_le C a.val _) a.isLt)
              (repIdx_lt C a.val _) hspecA.1
            have ihB := ih _ (lt_of_le_of_lt (repIdx_le C b.val _) b.isLt)
              (repIdx_lt C b.val _) hspecB.1
            rw [ihA, ihB, hspecA.2, hspecB.2]
        | mul a b =>
            have hv0 := (activeGate_nonzero_and_homog C hmono hOut0 hOutHom hu.1).1
            rw [C.evalGate_mul _ _ _ hg] at hv0
            have ha0 : C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ ≠ 0 := fun h => by
              rw [h, zero_mul] at hv0; exact hv0 rfl
            have hb0 : C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ ≠ 0 := fun h => by
              rw [h, mul_zero] at hv0; exact hv0 rfl
            have hspecA := repIdx_spec C a.val (Nat.lt_trans a.isLt hk)
              (ActiveGate.mulL hu.1 hg) ha0
            have hspecB := repIdx_spec C b.val (Nat.lt_trans b.isLt hk)
              (ActiveGate.mulR hu.1 hg) hb0
            have hg' : C'.toNCCircuit.gate ⟨k, hk⟩ =
                .mul ⟨repIdx C a.val (Nat.lt_trans a.isLt hk),
                      lt_of_le_of_lt (repIdx_le C a.val _) a.isLt⟩
                     ⟨repIdx C b.val (Nat.lt_trans b.isLt hk),
                      lt_of_le_of_lt (repIdx_le C b.val _) b.isLt⟩ := by
              simp [C', pruneHomogCircuit, hu, hg]
            rw [C'.toNCCircuit.evalGate_mul _ _ _ hg', C.evalGate_mul _ _ _ hg]
            have ihA := ih _ (lt_of_le_of_lt (repIdx_le C a.val _) a.isLt)
              (repIdx_lt C a.val _) hspecA.1
            have ihB := ih _ (lt_of_le_of_lt (repIdx_le C b.val _) b.isLt)
              (repIdx_lt C b.val _) hspecB.1
            rw [ihA, ihB, hspecA.2, hspecB.2]
  have hOutSpec := repIdx_spec C C.out.val C.out.isLt ActiveGate.out hOut0
  refine ⟨rfl, hmono', ?_⟩
  change C'.toNCCircuit.evalGate ⟨repIdx C C.out.val C.out.isLt, repIdx_lt C C.out.val C.out.isLt⟩ =
    C.evalOut
  rw [heval _ _ hOutSpec.1, hOutSpec.2]
  rfl

/-- Every `hwyCtxAux C k hk u wL wR` value is nonnegative when `IsMonotoneNCCircuit C.toNCCircuit`. -/
private theorem hwyCtxAux_nonneg {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {n d : Nat} (C : HomogNCCircuit F n d) (hmono : IsMonotoneNCCircuit C.toNCCircuit) :
    ∀ (k : Nat) (hk : k < C.size) (u : Fin C.size) (wL wR : List (Fin n)),
      0 ≤ hwyCtxAux C k hk u wL wR
  | k, hk, u, wL, wR => by
      rw [hwyCtxAux]
      cases C.gate ⟨k, hk⟩ with
      | const _ => exact le_rfl
      | var _ => exact le_rfl
      | add a b =>
          exact IsPosZeroCancel.add_nonneg _ _
            (hwyCtxAux_nonneg C hmono a.val (Nat.lt_trans a.isLt hk) u wL wR)
            (hwyCtxAux_nonneg C hmono b.val (Nat.lt_trans b.isLt hk) u wL wR)
      | mul a b =>
          dsimp only
          split_ifs
          · exact IsPosZeroCancel.mul_nonneg _ _
              (hwyCtxAux_nonneg C hmono a.val (Nat.lt_trans a.isLt hk) u wL _)
              (evalGate_ncCoeff_nonneg C.toNCCircuit hmono _ _)
          · exact le_rfl
          · exact IsPosZeroCancel.mul_nonneg _ _
              (evalGate_ncCoeff_nonneg C.toNCCircuit hmono _ _)
              (hwyCtxAux_nonneg C hmono b.val (Nat.lt_trans b.isLt hk) u _ wR)
          · exact le_rfl
          · exact evalGate_ncCoeff_nonneg C.toNCCircuit hmono _ _
          · exact le_rfl
          · exact evalGate_ncCoeff_nonneg C.toNCCircuit hmono _ _
          · exact le_rfl

/-- Nonnegativity of `WrapTerm` evaluation when `ctx` and `inner` are nonnegative. -/
def IsNonnegWrapTerm {F : Type*} [Semiring F] [LE F] {n d : Nat} (T : WrapTerm F n d) : Prop :=
  (∀ wL wR, 0 ≤ T.ctx wL wR) ∧ ∀ wM, 0 ≤ ncCoeff wM T.inner

/-- Coefficient of any word in a `IsNonnegWrapTerm` is nonnegative. -/
theorem IsNonnegWrapTerm.ncCoeff_nonneg {F : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] {n d : Nat} {T : WrapTerm F n d} (hT : IsNonnegWrapTerm T)
    (w : List (Fin n)) : 0 ≤ ncCoeff w T.eval := by
  by_cases hw : w.length = d
  · rw [T.ncCoeff_eval hw]
    exact IsPosZeroCancel.mul_nonneg _ _ (hT.1 _ _) (hT.2 _)
  · have hz : ncCoeff w T.eval = 0 := by
      by_contra hne; exact hw (T.eval_isHomog w hne)
    rw [hz]

/-- Helper: `hwyCtxAux` vanishes unless `d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d`. -/
private theorem hwyCtxAux_eq_zero_of_unbalanced {F : Type*} [Semiring F] {n d : Nat}
    (hd : 2 ≤ d) (C : HomogNCCircuit F n d) (v : Fin C.size)
    (hv : hwyThresh d < C.deg v) (u : Fin C.size)
    (hu : ¬ (d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d)) (wL wR : List (Fin n)) :
    hwyCtxAux C v.val v.isLt u wL wR = 0 := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on generalizing wL wR with
  | h k ih =>
      have hok := C.deg_ok ⟨k, hk⟩
      rw [hwyCtxAux]
      cases hgate : C.gate ⟨k, hk⟩ with
      | const _ => rfl
      | var _ => rfl
      | add a b =>
          simp only [hgate] at hok
          dsimp only
          have ha : hwyThresh d < C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩ := by omega
          have hb : hwyThresh d < C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by omega
          rw [ih a.val a.isLt wL wR (Nat.lt_trans a.isLt hk) ha,
              ih b.val b.isLt wL wR (Nat.lt_trans b.isLt hk) hb, add_zero]
      | mul a b =>
          simp only [hgate] at hok
          dsimp only
          by_cases ha : hwyThresh d < C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩
          · simp only [ha, ↓reduceIte]
            split_ifs
            · rw [ih a.val a.isLt wL _ (Nat.lt_trans a.isLt hk) ha, zero_mul]
            · rfl
          · simp only [ha, ↓reduceIte]
            by_cases hb : hwyThresh d < C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩
            · simp only [hb, ↓reduceIte]
              split_ifs
              · rw [ih b.val b.isLt _ wR (Nat.lt_trans b.isLt hk) hb, mul_zero]
              · rfl
            · simp only [hb, ↓reduceIte]
              have hbal := hwy_balanced_child hd (by omega : hwyThresh d <
                C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩ + C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩)
                (by omega) (by omega)
              by_cases hab : C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩ ≤
                  C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩
              · simp only [hab, ↓reduceIte]
                split_ifs with hcond
                · exfalso; apply hu
                  have hueq : u = ⟨a.val, Nat.lt_trans a.isLt hk⟩ := Fin.ext hcond.1
                  rw [hueq]; exact hbal.1 hab
                · rfl
              · simp only [hab, ↓reduceIte]
                split_ifs with hcond
                · exfalso; apply hu
                  have hueq : u = ⟨b.val, Nat.lt_trans b.isLt hk⟩ := Fin.ext hcond.1
                  rw [hueq]; exact hbal.2 (by omega)
                · rfl

/-- Direct evaluation of `hwyBalancedTerms C` via `hwyCtxAux_decomp` (`HWYNCStructureAndTensorDecompCore`). -/
private theorem hwyBalancedTerms_eval_eq {F : Type*} [CommSemiring F] {n d : Nat}
    (hd : 2 ≤ d) (C : HomogNCCircuit F n d) :
    ((hwyBalancedTerms C).map WrapTerm.eval).sum = C.toNCCircuit.evalOut := by
  have hhom_lhs : IsHomogNCPoly d ((hwyBalancedTerms C).map WrapTerm.eval).sum := by
    intro w hw
    have hcoeff : ∀ (L : List (WrapTerm F n d)),
        ncCoeff w (L.map WrapTerm.eval).sum = (L.map fun T => ncCoeff w T.eval).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hcoeff] at hw
    by_contra hne
    apply hw
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨T, _, rfl⟩
    by_contra hT
    exact hne (T.eval_isHomog w hT)
  have hhom_rhs : IsHomogNCPoly d C.toNCCircuit.evalOut := by
    have h := C.evalGate_isHomog C.out
    rwa [C.deg_out] at h
  apply eq_of_isHomog_of_ncCoeff_ofFn hhom_lhs hhom_rhs
  intro wf
  set w := List.ofFn wf
  have hw : w.length = d := by simp [w]
  have hout : hwyThresh d < C.deg C.out := by
    rw [C.deg_out]; unfold hwyThresh; omega
  unfold NCCircuit.evalOut
  rw [hwyCtxAux_decomp hd C C.out hout w (by rw [C.deg_out, hw])]
  simp only [C.deg_out]
  unfold hwyBalancedTerms
  have hflat : ∀ (l : List (Fin C.size)),
      ((l.flatMap (hwyTermsForGate C)).map WrapTerm.eval).sum =
        (l.map fun u => ((hwyTermsForGate C u).map WrapTerm.eval).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hsum_list : ∀ (L : List (NCPoly F n)), ncCoeff w L.sum = (L.map (ncCoeff w)).sum := by
    intro L; induction L with | nil => simp | cons a t ih => simp [ih]
  rw [hflat, hsum_list, List.map_map, ← Fin.sum_univ_def]
  congr 1; funext u
  dsimp only [Function.comp_apply]
  by_cases hbal : d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d
  · have hmap_eval : ∀ (L : List (WrapTerm F n d)),
        ((L.map WrapTerm.eval).map (ncCoeff w)) = L.map (fun T : WrapTerm F n d => ncCoeff w T.eval) := by
      intro L; induction L with | nil => rfl | cons a t ih => simp [ih]
    rw [hsum_list, hmap_eval]
    unfold hwyTermsForGate
    split_ifs
    have hfin : ∀ (l : List (Fin (d + 1))),
        ((l.filterMap fun k =>
          if hfit : k.val + C.deg u ≤ d then
            some ({
              offset := k.val
              midDeg := C.deg u
              hfit := hfit
              inner := C.toNCCircuit.evalGate u
              inner_homog := C.evalGate_isHomog u
              ctx := fun wL wR => hwyCtxAux C C.out.val C.out.isLt u wL wR
            } : WrapTerm F n d)
          else none).map (fun T : WrapTerm F n d => ncCoeff w T.eval)).sum =
        (l.map fun k =>
          if k.val + C.deg u ≤ d then
            hwyCtxAux C C.out.val C.out.isLt u (w.take k.val) (w.drop (k.val + C.deg u)) *
              ncCoeff ((w.drop k.val).take (C.deg u)) (C.toNCCircuit.evalGate u)
          else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons k t ih =>
          by_cases hfit : k.val + C.deg u ≤ d
          · simp only [List.filterMap_cons, hfit, ↓reduceDIte, ↓reduceIte,
              List.map_cons, List.sum_cons]
            rw [WrapTerm.ncCoeff_eval _ hw, ih]
          · simp only [List.filterMap_cons, hfit, ↓reduceDIte, ↓reduceIte,
              List.map_cons, List.sum_cons, zero_add]
            exact ih
    rw [hfin (List.finRange (d + 1)), ← Fin.sum_univ_def]
  · unfold hwyTermsForGate
    split_ifs
    · simp only [List.map_nil, List.sum_nil, ncCoeff_zero]
      symm
      apply Finset.sum_eq_zero
      intro k _
      split_ifs
      · rw [hwyCtxAux_eq_zero_of_unbalanced hd C C.out hout u hbal, zero_mul]
      · rfl

/-- **`HY13 Lemma 4` (Zero-Gate Pruned Balanced Structure Decomposition, `[HY13-0BB, E3]`):**
Every monotone non-commutative circuit `C : NCCircuit F n` computing a homogeneous degree-`d`
polynomial (`2 ≤ d`) decomposes `C.evalOut` as a sum of at most `(d + 1) * C.size` balanced,
nonnegative `WrapTerm F n d` polynomials (`t ≤ (2N + 1) * C.size` at `d = 2N`), wired directly
into `HWYNCStructureAndTensorDecompCore.hwy11_balanced_structure_decomp` with zero homogenization
size blowup. -/
theorem monotone_hwy_balanced_decomp {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {n d : Nat} (hd : 2 ≤ d) (C : NCCircuit F n) (hmono : IsMonotoneNCCircuit C)
    (hHom : IsHomogNCPoly d C.evalOut) :
    ∃ terms : List (WrapTerm F n d),
      terms.length ≤ (d + 1) * C.size ∧
      (∀ T ∈ terms, IsBalancedWrapTerm T ∧ IsNonnegWrapTerm T) ∧
      (terms.map WrapTerm.eval).sum = C.evalOut := by
  by_cases hOut0 : C.evalOut = 0
  · refine ⟨[], by simp, fun _ h => by simp at h, by simp [hOut0]⟩
  · let C' := pruneHomogCircuit C hmono hOut0 hHom
    obtain ⟨hsz, hmono', heval⟩ := pruneHomogCircuit_spec C hmono hOut0 hHom
    refine ⟨hwyBalancedTerms C', ?_, fun T hT => ⟨hwyBalancedTerms_all_balanced C' T hT, ?_⟩, ?_⟩
    · have hlen := hwyBalancedTerms_length_le C'
      rw [hsz, Nat.mul_comm] at hlen
      exact hlen
    · unfold hwyBalancedTerms at hT
      rw [List.mem_flatMap] at hT
      rcases hT with ⟨u, _, hTu⟩
      unfold hwyTermsForGate at hTu
      split_ifs at hTu with hbal
      · rw [List.mem_filterMap] at hTu
        rcases hTu with ⟨k, _, hTk⟩
        split_ifs at hTk with hfit
        cases hTk
        exact ⟨fun wL wR => hwyCtxAux_nonneg C' hmono' C'.out.val C'.out.isLt u wL wR,
               fun wM => evalGate_ncCoeff_nonneg C'.toNCCircuit hmono' u wM⟩
      · cases hTu
    · rw [hwyBalancedTerms_eval_eq hd C', heval]

/-- **`NNRat` Direct Specialization of `Lemma 4` via `hwy11_balanced_structure_decomp` (`[HY13-0BB, E3]`):**
Over `NNRat` (`ℚ≥0`), every `NCCircuit NNRat n` is automatically monotone and every `WrapTerm`
is automatically nonnegative, plugging directly into `hwy11_balanced_structure_decomp` after
zero-gate pruning. -/
theorem nnrat_hwy_balanced_decomp {n d : Nat} (hd : 2 ≤ d) (C : NCCircuit NNRat n)
    (hHom : IsHomogNCPoly d C.evalOut) :
    ∃ terms : List (WrapTerm NNRat n d),
      terms.length ≤ (d + 1) * C.size ∧
      (∀ T ∈ terms, IsBalancedWrapTerm T) ∧
      (terms.map WrapTerm.eval).sum = C.evalOut := by
  by_cases hOut0 : C.evalOut = 0
  · refine ⟨[], by simp, fun _ h => by simp at h, by simp [hOut0]⟩
  · let C' := pruneHomogCircuit C (isMonotoneNCCircuit_nnrat C) hOut0 hHom
    obtain ⟨hsz, _, heval⟩ := pruneHomogCircuit_spec C (isMonotoneNCCircuit_nnrat C) hOut0 hHom
    obtain ⟨terms, hlen, hbal, hsum⟩ := hwy11_balanced_structure_decomp hd C'
    rw [hsz, Nat.mul_comm] at hlen
    rw [heval] at hsum
    exact ⟨terms, hlen, hbal, hsum⟩

end PNP.HY13NoncommMonotoneCircuitCore
