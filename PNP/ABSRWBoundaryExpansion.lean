/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWGeneratorCore

/-!
# Explicit Constant-Degree Stretching `(r, c)`-Boundary Expanders, `PCGen` Families, & Iterated Expansion

Building on `PNP.ABSRWGeneratorCore`, this module proves by pure choice-free finite counting
(zero measure theory, zero probability libraries, zero custom axioms) the unconditional existence
and computable canonical extraction of constant-degree length-doubling `(r, c)`-boundary expanders
(`m = 2 * n`, row degree `D = 8`, vertex expansion `5`, unique-neighbor boundary expansion `2`
for all row subsets of size `≤ n / 604`), packages linear (`explicitABSRWGen`), degree-`2`
nonlinear (`nonlinearABSRWGen`), and `PHP`-gadget (`phpPCGen`) proof-complexity generators, and
proves telescoping `(r, 1)`-boundary expansion for iterated matrices `iterMat A k`.

Prior-art acknowledgement: formalizes the finite-counting expander-existence construction of
Alekhnovich–Ben-Sasson–Razborov–Wigderson (*FOCS 2000* / *SICOMP 2002*, Section 3) alongside
Krajíček (2004/2011) and Razborov (*FOCS 2015*); complements `cslib-frontier`
(`Logics/Propositional/Resolution/TseitinExpander.lean`, `Foundations/Combinatorics/Expander/*`),
which do not formalize bipartite `(r, c)`-unique-neighbor boundary expanders or stretching
`PCGen` constructions.

## Main Components

1. **Choice-Free Factorial & Binomial Bounds (`Section 1`):**
   - Falling-power identity `fallPow_eq_fact_mul_choose` (`n^{\underline{k}} = k! \binom{n}{k}`),
     monotonicity ratio `choose_mul_pow_le_choose` (`\binom{k}{D} n^D \le k^D \binom{n}{D}`),
     elementary binomial expansion `binom_expansion`, `succ_pow_le_three_mul_pow`
     (`(t + 1)^t \le 3 t^t`), `choose_mul_self_pow_le` (`\binom{M}{t} t^t \le (3 M)^t`),
     and the exact ABSRW counting step inequality `absrw_counting_step_bound`.

2. **Exact Finite Tuple & Subset Enumeration (`Section 2`):**
   - Duplicate-free enumerations `allTuples U k` (length `U.length ^ k`) and `subsetsOfLen k l`
     (length `Nat.choose l.length k`), exact restricted-position counting
     `count_tuples_restricted`, and the geometric union bound proving
     `exists_good_expander_rows`: for every `n ≥ 8`, there exists a sequence of `2 * n` subsets of
     `Fin n`, each of exact cardinality `8`, with vertex expansion `5` up to `r = n / 604`.

3. **Computable Canonical Expander Matrix & `PCGen` Families (`Section 3`):**
   - `explicitExpanderMat n : F2Matrix (2 * n) n` extracted computably via `List.find?`,
     proving `explicitExpanderMat_exactRowWeight`, `explicitExpanderMat_vertex_expander`, and
     `explicitExpanderMat_boundary_expander` (`IsBoundaryExpander (explicitExpanderMat n) (n / 604) 2`).
   - `explicitABSRWGen : PCGen` (length-doubling `dWPHPGen` with `inLen = n + 8`,
     `outputs.length = 2 * (n + 8)`, `WellFormed`, `IsPure`, `PolySize`, `tauSize n = 117 * (n + 8)`).
   - `nonlinearABSRWGen : PCGen` (degree-`2` `2`-`XOR-AND` stretching generator over
     `explicitExpanderMat (n + 64)` with `WellFormed`, `IsPure`, `PolySize`, and unconditional
     immunity against all `𝔽₂`-linear parity-sum witnesses `nonlinearABSRWGen_no_f2_linear_witness`).

4. **Stretching `PHP`-Gadget Generator (`Section 4`):**
   - `phpGenCircuit n`, `phpTargetWord n`, and `phpPCGen : PCGen` computing all `n + 1` pigeon
     totality disjunctions and `n * C(n + 1, 2)` hole injectivity constraints so
     `IsAvoidSolution (phpGenCircuit n) (phpTargetWord n)` holds unconditionally for `n ≥ 1`.

5. **Telescoping Iterated Boundary Expansion (`Section 5`):**
   - `iterMat A k : F2Matrix (k * (2 * s)) (k * s)` and `iterMat_boundary_expander`: any
     `(r, 2)`-boundary expander `A` induces an `(r, 1)`-boundary expander `iterMat A k` for every
     iteration depth `k`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWGenerator

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ConstructiveKarpLipton (emptyOracle)
open PNP.OracleCircuit (lookup evalGates)
open PNP.HardnessVsRandomnessNW (finVecToWord wordToFinVec nodup_length_le_of_subset)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier hiding Word

/-! ## Section 1: Elementary Choice-Free Factorial & Binomial Bounds -/

/-- Falling power `n * (n - 1) * ⋯ * (n - k + 1)`. -/
def fallPow (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallPow n k * (n - k)

/-- Step identity `fallPow (n + 1) (k + 1) = (n + 1) * fallPow n k`. -/
theorem fallPow_succ_succ (n k : Nat) :
    fallPow (n + 1) (k + 1) = (n + 1) * fallPow n k := by
  induction k with
  | zero => simp [fallPow]
  | succ k ih =>
      rw [fallPow, ih, fallPow, Nat.succ_sub_succ, Nat.mul_assoc]

/-- Falling-power absorption identity: `Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k`. -/
theorem choose_succ_mul_succ (n k : Nat) :
    Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [Nat.choose]
  | succ n ih =>
      cases k with
      | zero => simp [Nat.choose]; omega
      | succ k' =>
          have h1 := ih (k' + 1)
          have h2 := ih k'
          rw [Nat.choose_succ_succ (n + 1) (k' + 1), Nat.add_mul]
          have h3 : Nat.choose (n + 1) (k' + 1) * (k' + 2) =
              Nat.choose (n + 1) (k' + 1) * (k' + 1) + Nat.choose (n + 1) (k' + 1) := by
            rw [Nat.mul_succ]
          rw [h3, h2, Nat.choose_succ_succ n k']
          have h4 : Nat.choose (n + 1) (k' + 2) * (k' + 2) = (n + 1) * Nat.choose n (k' + 1) := h1
          rw [h4]
          ring

/-- Exact falling-power factorization: `fallPow n k = Nat.factorial k * Nat.choose n k`. -/
theorem fallPow_eq_fact_mul_choose (n k : Nat) :
    fallPow n k = Nat.factorial k * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [fallPow, Nat.choose]
  | succ n ih =>
      cases k with
      | zero => simp [fallPow, Nat.factorial, Nat.choose]
      | succ k' =>
          rw [fallPow_succ_succ, ih k', Nat.factorial_succ]
          have h := choose_succ_mul_succ n k'
          calc (n + 1) * (Nat.factorial k' * Nat.choose n k')
              = Nat.factorial k' * ((n + 1) * Nat.choose n k') := by ring
            _ = Nat.factorial k' * (Nat.choose (n + 1) (k' + 1) * (k' + 1)) := by rw [← h]
            _ = (k' + 1) * Nat.factorial k' * Nat.choose (n + 1) (k' + 1) := by ring

/-- Upper bound `fallPow n k ≤ n ^ k`. -/
theorem fallPow_le_pow (n k : Nat) : fallPow n k ≤ n ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
      rw [fallPow, Nat.pow_succ]
      exact Nat.mul_le_mul ih (Nat.sub_le n k)

/-- Exact factorial–binomial power bound `Nat.factorial t * Nat.choose M t ≤ M ^ t`. -/
theorem fact_mul_choose_le_pow (M t : Nat) :
    Nat.factorial t * Nat.choose M t ≤ M ^ t := by
  rw [← fallPow_eq_fact_mul_choose]
  exact fallPow_le_pow M t

/-- Monotonicity ratio for falling powers: when `k ≤ n`, `fallPow k D * n ^ D ≤ k ^ D * fallPow n D`. -/
theorem fallPow_mul_pow_le {k n : Nat} (hkn : k ≤ n) (D : Nat) :
    fallPow k D * n ^ D ≤ k ^ D * fallPow n D := by
  induction D with
  | zero => simp [fallPow]
  | succ D ih =>
      have hstep : (k - D) * n ≤ k * (n - D) := by
        by_cases hDk : D ≤ k
        · have hDn : D ≤ n := Nat.le_trans hDk hkn
          have h1 : (k - D) * n = k * n - D * n := Nat.sub_mul k D n
          have h2 : k * (n - D) = k * n - k * D := Nat.mul_sub_left_distrib k n D
          have h3 : k * D ≤ D * n := by
            rw [Nat.mul_comm D n]; exact Nat.mul_le_mul_right D hkn
          rw [h1, h2]; exact Nat.sub_le_sub_left h3 (k * n)
        · have h0 : k - D = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hDk)
          rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      rw [fallPow, fallPow, Nat.pow_succ n D, Nat.pow_succ k D]
      calc fallPow k D * (k - D) * (n ^ D * n)
          = (fallPow k D * n ^ D) * ((k - D) * n) := by ring
        _ ≤ (k ^ D * fallPow n D) * (k * (n - D)) := Nat.mul_le_mul ih hstep
        _ = k ^ D * k * (fallPow n D * (n - D)) := by ring

/-- **Binomial Ratio Power Bound (`choose_mul_pow_le_choose`):**
whenever `k ≤ n`, `Nat.choose k D * n ^ D ≤ k ^ D * Nat.choose n D`. -/
theorem choose_mul_pow_le_choose {k n : Nat} (hkn : k ≤ n) (D : Nat) :
    Nat.choose k D * n ^ D ≤ k ^ D * Nat.choose n D := by
  have hfp := fallPow_mul_pow_le hkn D
  rw [fallPow_eq_fact_mul_choose, fallPow_eq_fact_mul_choose] at hfp
  have hmul : Nat.factorial D * (Nat.choose k D * n ^ D) ≤
      Nat.factorial D * (k ^ D * Nat.choose n D) := by
    calc Nat.factorial D * (Nat.choose k D * n ^ D)
        = Nat.factorial D * Nat.choose k D * n ^ D := by ring
      _ ≤ k ^ D * (Nat.factorial D * Nat.choose n D) := hfp
      _ = Nat.factorial D * (k ^ D * Nat.choose n D) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos D)

/-- Exponential lower bound on factorials: `2 ^ (k - 1) ≤ Nat.factorial k` for all `k ≥ 1`. -/
theorem two_pow_pred_le_fact (k : Nat) (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ Nat.factorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => decide
      | succ k' =>
          have ih' := ih (Nat.succ_pos k')
          simp only [Nat.add_sub_cancel] at ih' ⊢
          rw [Nat.pow_succ, Nat.factorial_succ, Nat.mul_comm (2 ^ k') 2]
          exact Nat.mul_le_mul (by omega) ih'

private theorem list_sum_map_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

private theorem list_sum_map_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  rw [Nat.mul_comm, list_sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro x _; exact Nat.mul_comm c (f x)

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_range_succ_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  cases i <;> simp

/-- Elementary `Nat` binomial theorem over `List.range`. -/
theorem binom_expansion (a b n : Nat) :
    (a + b) ^ n = ((List.range (n + 1)).map fun k => Nat.choose n k * a ^ (n - k) * b ^ k).sum := by
  induction n with
  | zero => simp [List.range_succ]
  | succ n ih =>
      rw [Nat.pow_succ, ih, Nat.mul_add, list_sum_map_mul_right, list_sum_map_mul_right]
      let f : Nat → Nat := fun k => Nat.choose n k * a ^ (n - k) * b ^ k
      have hA : ((List.range (n + 1)).map fun k => f k * a).sum =
          a ^ (n + 1) + ((List.range n).map fun k =>
            Nat.choose n (k + 1) * a ^ (n - k) * b ^ (k + 1)).sum := by
        rw [list_range_succ_cons, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        · dsimp only [f]; simp [Nat.choose, Nat.pow_succ]
        · refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
          have hkn : k < n := List.mem_range.mp hk
          have hsub : n - (k + 1) + 1 = n - k := by omega
          dsimp only [f, Function.comp]
          calc Nat.choose n (k + 1) * a ^ (n - (k + 1)) * b ^ (k + 1) * a
              = Nat.choose n (k + 1) * (a ^ (n - (k + 1)) * a) * b ^ (k + 1) := by ring
            _ = Nat.choose n (k + 1) * a ^ (n - (k + 1) + 1) * b ^ (k + 1) := by
                rw [← Nat.pow_succ]
            _ = Nat.choose n (k + 1) * a ^ (n - k) * b ^ (k + 1) := by rw [hsub]
      have hB : ((List.range (n + 1)).map fun k => f k * b).sum =
          ((List.range n).map fun k =>
            Nat.choose n k * a ^ (n - k) * b ^ (k + 1)).sum + b ^ (n + 1) := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        congr 1
        · refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
          dsimp only [f]; rw [Nat.pow_succ b k]; ring
        · dsimp only [f]; simp [Nat.choose_self, Nat.pow_succ]
      have hR : ((List.range (n + 2)).map fun k =>
            Nat.choose (n + 1) k * a ^ (n + 1 - k) * b ^ k).sum =
          a ^ (n + 1) + ((List.range n).map fun k =>
            Nat.choose (n + 1) (k + 1) * a ^ (n - k) * b ^ (k + 1)).sum + b ^ (n + 1) := by
        rw [list_range_succ_cons, List.map_cons, List.sum_cons, List.map_map]
        have h0 : Nat.choose (n + 1) 0 * a ^ (n + 1 - 0) * b ^ 0 = a ^ (n + 1) := by simp
        rw [h0, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hlast : Nat.choose (n + 1) (n + 1) * a ^ (n + 1 - (n + 1)) * b ^ (n + 1) =
            b ^ (n + 1) := by simp [Nat.choose_self]
        simp only [Function.comp]
        rw [hlast]
        have hmid : (List.range n).map
              ((fun k => Nat.choose (n + 1) k * a ^ (n + 1 - k) * b ^ k) ∘ fun x => x + 1) =
            (List.range n).map (fun k =>
              Nat.choose (n + 1) (k + 1) * a ^ (n - k) * b ^ (k + 1)) := by
          refine List.map_congr_left fun k _ => ?_
          simp only [Function.comp, Nat.succ_sub_succ]
        rw [hmid, Nat.add_assoc]
      have hcomb : ((List.range n).map fun k =>
            Nat.choose n (k + 1) * a ^ (n - k) * b ^ (k + 1)).sum +
          ((List.range n).map fun k =>
            Nat.choose n k * a ^ (n - k) * b ^ (k + 1)).sum =
          ((List.range n).map fun k =>
            Nat.choose (n + 1) (k + 1) * a ^ (n - k) * b ^ (k + 1)).sum := by
        rw [← list_sum_map_add]
        refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
        rw [Nat.choose_succ_succ n k]; ring
      change ((List.range (n + 1)).map fun k => f k * a).sum +
        ((List.range (n + 1)).map fun k => f k * b).sum = _
      rw [hA, hB, hR, ← hcomb]
      omega

private theorem geom_sum_two_pow (t : Nat) :
    ((List.range t).map fun k => 2 ^ (t - k)).sum + 2 = 2 ^ (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [list_range_succ_cons, List.map_cons, List.sum_cons, List.map_map]
      have hmap : (List.range t).map ((fun k => 2 ^ (t + 1 - k)) ∘ (· + 1)) =
          (List.range t).map (fun k => 2 ^ (t - k)) := by
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp, Nat.succ_sub_succ]
      rw [hmap, Nat.sub_zero, Nat.pow_succ 2 (t + 1)]
      omega

/-- **Elementary Euler Upper Bound (`succ_pow_le_three_mul_pow`):**
`(t + 1) ^ t ≤ 3 * t ^ t` for all `t ≥ 1` (proved in pure `Nat` arithmetic). -/
theorem succ_pow_le_three_mul_pow (t : Nat) (_ht : 1 ≤ t) :
    (t + 1) ^ t ≤ 3 * t ^ t := by
  have hbin := binom_expansion t 1 t
  have h1 : 2 ^ t * (t + 1) ^ t =
      2 ^ t * t ^ t +
        ((List.range t).map fun k =>
          2 ^ t * (Nat.choose t (k + 1) * t ^ (t - (k + 1)))).sum := by
    rw [hbin, list_range_succ_cons, List.map_cons, List.sum_cons, List.map_map, Nat.mul_add]
    congr 1
    · simp [Nat.choose]
    · rw [list_sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
      simp only [Function.comp, Nat.one_pow, Nat.mul_one]
  have hterm : ∀ k ∈ List.range t,
      2 ^ t * (Nat.choose t (k + 1) * t ^ (t - (k + 1))) ≤ 2 ^ (t - k) * t ^ t := by
    intro k hk
    have hkt : k < t := List.mem_range.mp hk
    have h2f : 2 ^ k ≤ Nat.factorial (k + 1) := by
      simpa [Nat.add_sub_cancel] using two_pow_pred_le_fact (k + 1) (Nat.succ_pos k)
    have hfc : Nat.factorial (k + 1) * Nat.choose t (k + 1) ≤ t ^ (k + 1) :=
      fact_mul_choose_le_pow t (k + 1)
    have h2c : 2 ^ k * Nat.choose t (k + 1) ≤ t ^ (k + 1) :=
      Nat.le_trans (Nat.mul_le_mul_right _ h2f) hfc
    have hpow2 : 2 ^ t = 2 ^ (t - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkt)]
    have hpowt : t ^ (k + 1) * t ^ (t - (k + 1)) = t ^ t := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hkt)]
    calc 2 ^ t * (Nat.choose t (k + 1) * t ^ (t - (k + 1)))
        = 2 ^ (t - k) * ((2 ^ k * Nat.choose t (k + 1)) * t ^ (t - (k + 1))) := by
            rw [hpow2]; ring
      _ ≤ 2 ^ (t - k) * (t ^ (k + 1) * t ^ (t - (k + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2c)
      _ = 2 ^ (t - k) * t ^ t := by rw [hpowt]
  have hsum_le : ((List.range t).map fun k =>
        2 ^ t * (Nat.choose t (k + 1) * t ^ (t - (k + 1)))).sum ≤
      2 ^ (t + 1) * t ^ t := by
    have hle1 := list_sum_map_le (List.range t) _ (fun k => 2 ^ (t - k) * t ^ t) hterm
    rw [← list_sum_map_mul_right] at hle1
    have hg := geom_sum_two_pow t
    exact Nat.le_trans hle1 (Nat.mul_le_mul_right (t ^ t) (by omega))
  have htot : 2 ^ t * (t + 1) ^ t ≤ 2 ^ t * (3 * t ^ t) := by
    have h2t1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1]
    have := Nat.add_le_add_left hsum_le (2 ^ t * t ^ t)
    rw [h2t1] at this
    calc 2 ^ t * t ^ t + ((List.range t).map fun k =>
          2 ^ t * (Nat.choose t (k + 1) * t ^ (t - (k + 1)))).sum
        ≤ 2 ^ t * t ^ t + 2 * 2 ^ t * t ^ t := this
      _ = 2 ^ t * (3 * t ^ t) := by ring
  exact Nat.le_of_mul_le_mul_left htot (Nat.two_pow_pos t)

/-- Elementary Stirling lower bound: `t ^ t ≤ 3 ^ t * Nat.factorial t` for all `t : Nat`. -/
theorem pow_le_three_pow_mul_fact (t : Nat) : t ^ t ≤ 3 ^ t * Nat.factorial t := by
  induction t with
  | zero => decide
  | succ t ih =>
      cases t with
      | zero => decide
      | succ t' =>
          have h1 := succ_pow_le_three_mul_pow (t' + 1) (Nat.succ_pos t')
          rw [Nat.pow_succ (t' + 2) (t' + 1), Nat.pow_succ 3 (t' + 1), Nat.factorial_succ (t' + 1)]
          calc (t' + 2) ^ (t' + 1) * (t' + 2)
              ≤ (3 * (t' + 1) ^ (t' + 1)) * (t' + 2) := Nat.mul_le_mul_right _ h1
            _ ≤ (3 * (3 ^ (t' + 1) * Nat.factorial (t' + 1))) * (t' + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
            _ = 3 ^ (t' + 1) * 3 * ((t' + 2) * Nat.factorial (t' + 1)) := by ring

/-- **Pure-`Nat` Binomial Upper Bound (`choose_mul_self_pow_le`):**
`Nat.choose M t * t ^ t ≤ (3 * M) ^ t` for all `M, t : Nat`. -/
theorem choose_mul_self_pow_le (M t : Nat) :
    Nat.choose M t * t ^ t ≤ (3 * M) ^ t := by
  have h1 := pow_le_three_pow_mul_fact t
  have h2 := fact_mul_choose_le_pow M t
  calc Nat.choose M t * t ^ t
      ≤ Nat.choose M t * (3 ^ t * Nat.factorial t) := Nat.mul_le_mul_left _ h1
    _ = 3 ^ t * (Nat.factorial t * Nat.choose M t) := by ring
    _ ≤ 3 ^ t * M ^ t := Nat.mul_le_mul_left _ h2
    _ = (3 * M) ^ t := (Nat.mul_pow 3 M t).symm

/-- **ABSRW Single-Level Counting Inequality (`absrw_counting_step_bound`):**
for `1 ≤ s` and `604 * s ≤ n`,
`2 ^ s * C(2n, s) * C(n, 5s) * C(5s, 8)^s ≤ C(n, 8)^s`. -/
theorem absrw_counting_step_bound {n s : Nat} (hs : 1 ≤ s) (hr : 604 * s ≤ n) :
    2 ^ s * Nat.choose (2 * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s ≤
      (Nat.choose n 8) ^ s := by
  have hn : 1 ≤ n := by omega
  have h5s : 5 * s ≤ n := by omega
  have hpos : 0 < n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hs))
      (Nat.pow_pos (by omega))
  have hratio : (Nat.choose (5 * s) 8) ^ s * n ^ (8 * s) ≤
      (5 * s) ^ (8 * s) * (Nat.choose n 8) ^ s := by
    have hbase := choose_mul_pow_le_choose h5s 8
    have hp := Nat.pow_le_pow_left hbase s
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
    exact hp
  have hc1 : Nat.choose (2 * n) s * s ^ s ≤ (6 * n) ^ s := by
    have := choose_mul_self_pow_le (2 * n) s
    have heq : 3 * (2 * n) = 6 * n := by ring
    rwa [heq] at this
  have hc2 : Nat.choose n (5 * s) * (5 * s) ^ (5 * s) ≤ (3 * n) ^ (5 * s) :=
    choose_mul_self_pow_le n (5 * s)
  have hconst : 364500 * s ^ 2 ≤ n ^ 2 := by
    have h604 : 364500 ≤ 604 * 604 := by decide
    calc 364500 * s ^ 2 ≤ (604 * 604) * (s * s) := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h604
      _ = (604 * s) * (604 * s) := by ring
      _ ≤ n * n := Nat.mul_le_mul hr hr
      _ = n ^ 2 := (Nat.pow_two n).symm
  have hcore : 12 * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8 ≤ 5 ^ 5 * n ^ 8 * s ^ 6 := by
    have h1 : 12 * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8 = (364500 * s ^ 2) * (5 ^ 5 * n ^ 6 * s ^ 6) := by
      ring
    have h2 : 5 ^ 5 * n ^ 8 * s ^ 6 = n ^ 2 * (5 ^ 5 * n ^ 6 * s ^ 6) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ hconst
  have hcore_pow : (12 * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8) ^ s ≤ (5 ^ 5 * n ^ 8 * s ^ 6) ^ s :=
    Nat.pow_le_pow_left hcore s
  have hL_pow : 2 ^ s * (6 * n) ^ s * (3 * n) ^ (5 * s) * (5 * s) ^ (8 * s) =
      (12 * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8) ^ s := by
    have h3n : (3 * n) ^ (5 * s) = ((3 * n) ^ 5) ^ s := Nat.pow_mul (3 * n) 5 s
    have h5sp : (5 * s) ^ (8 * s) = ((5 * s) ^ 8) ^ s := Nat.pow_mul (5 * s) 8 s
    rw [h3n, h5sp, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; ring
  have hR_pow : (5 ^ 5 * n ^ 8 * s ^ 6) ^ s = n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s) := by
    have h5sp : (5 * s) ^ (5 * s) = ((5 * s) ^ 5) ^ s := Nat.pow_mul (5 * s) 5 s
    have hn8 : n ^ (8 * s) = (n ^ 8) ^ s := Nat.pow_mul n 8 s
    rw [h5sp, hn8, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; ring
  have hfull :
      (2 ^ s * Nat.choose (2 * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s) *
        (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s)) ≤
      (Nat.choose n 8) ^ s * (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s)) := by
    calc (2 ^ s * Nat.choose (2 * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s) *
            (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s))
        = 2 ^ s * (Nat.choose (2 * n) s * s ^ s) * (Nat.choose n (5 * s) * (5 * s) ^ (5 * s)) *
            ((Nat.choose (5 * s) 8) ^ s * n ^ (8 * s)) := by ring
      _ ≤ 2 ^ s * (6 * n) ^ s * (3 * n) ^ (5 * s) * ((5 * s) ^ (8 * s) * (Nat.choose n 8) ^ s) := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul
              · exact Nat.mul_le_mul_left _ hc1
              · exact hc2
            · exact hratio
      _ = (2 ^ s * (6 * n) ^ s * (3 * n) ^ (5 * s) * (5 * s) ^ (8 * s)) * (Nat.choose n 8) ^ s := by
            ring
      _ = (12 * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8) ^ s * (Nat.choose n 8) ^ s := by rw [hL_pow]
      _ ≤ (5 ^ 5 * n ^ 8 * s ^ 6) ^ s * (Nat.choose n 8) ^ s := Nat.mul_le_mul_right _ hcore_pow
      _ = (Nat.choose n 8) ^ s * (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s)) := by
            rw [hR_pow, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hfull hpos

/-! ## Section 2: Exact Finite Tuple & Subset Enumeration and Expander Existence -/

/-- All length-`k` lists with elements drawn from `U`. -/
def allTuples {α : Type} (U : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => U.flatMap fun x => (allTuples U k).map (x :: ·)

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.length_cons, Nat.succ_mul,
        Nat.add_comm]

/-- `allTuples U k` has exact length `U.length ^ k`. -/
theorem allTuples_length {α : Type} (U : List α) (k : Nat) :
    (allTuples U k).length = U.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [allTuples, length_flatMap_const U _ (U.length ^ k) (fun _ _ => by rw [List.length_map, ih]),
        Nat.pow_succ, Nat.mul_comm]

/-- Exact membership characterization of `allTuples U k`. -/
theorem mem_allTuples_iff {α : Type} (U : List α) (k : Nat) (xs : List α) :
    xs ∈ allTuples U k ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ U := by
  induction k generalizing xs with
  | zero =>
      simp only [allTuples, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ h => False.elim (by cases h)⟩
      · rintro ⟨hlen, _⟩; exact List.length_eq_zero_iff.mp hlen
  | succ k ih =>
      simp only [allTuples, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨x, hxU, ys, hys, rfl⟩
        obtain ⟨hyl, hyU⟩ := (ih ys).mp hys
        refine ⟨by simp [hyl], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxU
        · exact hyU z hzy
      · rintro ⟨hlen, hU⟩
        cases xs with
        | nil => cases hlen
        | cons x ys =>
            refine ⟨x, hU x List.mem_cons_self, ys, (ih ys).mpr ⟨Nat.succ.inj hlen,
              fun z hz => hU z (List.mem_cons_of_mem x hz)⟩, rfl⟩

/-- `allTuples U k` is duplicate-free whenever `U` is duplicate-free. -/
theorem allTuples_nodup {α : Type} {U : List α} (hnd : U.Nodup) (k : Nat) :
    (allTuples U k).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton []
  | succ k ih =>
      rw [allTuples]
      have hflat : ∀ (V : List α) (T : List (List α)), V.Nodup → T.Nodup →
          (V.flatMap (fun x => T.map (x :: ·))).Nodup := by
        intro V T hV hT
        induction V with
        | nil => exact List.nodup_nil
        | cons u us ihu =>
            obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hV
            rw [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨hT.map (fun _ _ h => (List.cons.inj h).2),
              ihu hus_nd, fun a ha b hb hab => ?_⟩
            obtain ⟨ys1, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨v, hv, hzv⟩ := List.mem_flatMap.mp hb
            obtain ⟨ys2, _, rfl⟩ := List.mem_map.mp hzv
            have huv : u = v := (List.cons.inj hab).1
            exact hu_nin (huv ▸ hv)
      exact hflat U (allTuples U k) hnd ih

/-- Check that at every position `idx < L` where `mask idx = true`, the `idx`-th element of `xs`
satisfies `p`. -/
def allPosOk {α : Type} (p : α → Bool) : Nat → (Nat → Bool) → List α → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | k + 1, mask, x :: xs =>
      (if mask 0 = true then p x else true) && allPosOk p k (fun i => mask (i + 1)) xs

/-- Count how many positions `idx < L` satisfy `mask idx = true`. -/
def countMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, mask => (if mask 0 = true then 1 else 0) + countMask k (fun i => mask (i + 1))

/-- `countMask L mask ≤ L`. -/
theorem countMask_le (L : Nat) (mask : Nat → Bool) : countMask L mask ≤ L := by
  induction L generalizing mask with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      dsimp only [countMask]
      have h := ih (fun i => mask (i + 1))
      cases mask 0 <;> simp <;> omega

private theorem filter_flatMap_eq {α β : Type} (l : List α) (f : α → List β) (q : β → Bool) :
    (l.flatMap f).filter q = l.flatMap (fun x => (f x).filter q) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.filter_append, ih, List.flatMap_cons]

/-- **Exact Restricted-Tuple Counting (`count_tuples_restricted`):**
the number of length-`L` tuples from `U` satisfying `p` at all `q = countMask L mask` masked
positions is exactly `(U.filter p).length ^ q * U.length ^ (L - q)`. -/
theorem count_tuples_restricted {α : Type} (U : List α) (p : α → Bool) :
    ∀ (L : Nat) (mask : Nat → Bool),
      ((allTuples U L).filter (allPosOk p L mask)).length =
        (U.filter p).length ^ (countMask L mask) * U.length ^ (L - countMask L mask)
  | 0, mask => by simp [allTuples, allPosOk, countMask]
  | k + 1, mask => by
      let mask' : Nat → Bool := fun i => mask (i + 1)
      let q' := countMask k mask'
      have hq'_le : q' ≤ k := countMask_le k mask'
      have ih := count_tuples_restricted U p k mask'
      rw [allTuples, filter_flatMap_eq]
      have hrow : ∀ x : α,
          (((allTuples U k).map (x :: ·)).filter (allPosOk p (k + 1) mask)).length =
            if mask 0 = true then
              if p x = true then ((allTuples U k).filter (allPosOk p k mask')).length else 0
            else ((allTuples U k).filter (allPosOk p k mask')).length := by
        intro x
        rw [List.filter_map, List.length_map]
        cases hm : mask 0 with
        | false =>
            have hpred : (allPosOk p (k + 1) mask ∘ (x :: ·)) = allPosOk p k mask' := by
              funext ys; simp [Function.comp, allPosOk, hm, mask']
            simp only [Bool.false_eq_true, ↓reduceIte, hpred]
        | true =>
            cases hp : p x with
            | true =>
                have hpred : (allPosOk p (k + 1) mask ∘ (x :: ·)) = allPosOk p k mask' := by
                  funext ys; simp [Function.comp, allPosOk, hm, hp, mask']
                simp only [↓reduceIte, hpred]
            | false =>
                have hpred : (allPosOk p (k + 1) mask ∘ (x :: ·)) = fun _ => false := by
                  funext ys; simp [Function.comp, allPosOk, hm, hp]
                simp only [Bool.false_eq_true, ↓reduceIte, hpred]
                have hnil : ∀ (l : List (List α)), (l.filter (fun _ => false)).length = 0 := by
                  intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
                exact hnil (allTuples U k)
      have hsum_flat : ∀ (l : List α) (f : α → List (List α)),
          (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
        intro l f
        induction l with
        | nil => rfl
        | cons x xs ihl => rw [List.flatMap_cons, List.length_append, ihl, List.map_cons, List.sum_cons]
      rw [hsum_flat]
      have hcongr : U.map (fun x =>
            (((allTuples U k).map (x :: ·)).filter (allPosOk p (k + 1) mask)).length) =
          U.map (fun x =>
            if mask 0 = true then
              if p x = true then ((allTuples U k).filter (allPosOk p k mask')).length else 0
            else ((allTuples U k).filter (allPosOk p k mask')).length) :=
        List.map_congr_left fun x _ => hrow x
      rw [hcongr]
      cases hm : mask 0 with
      | true =>
          have hcm : countMask (k + 1) mask = q' + 1 := by
            dsimp only [countMask, q', mask']; rw [hm]; simp [Nat.add_comm]
          have hsub : k + 1 - (q' + 1) = k - q' := by omega
          have hsum_p : ∀ (c : Nat), (U.map (fun x => if p x = true then c else 0)).sum =
              (U.filter p).length * c := by
            intro c; clear * -
            induction U with
            | nil => simp
            | cons x xs ihu =>
                rw [List.map_cons, List.sum_cons, List.filter_cons, ihu]
                cases p x <;> simp [Nat.succ_mul, Nat.add_comm]
          simp only [↓reduceIte, hsum_p, ih, hcm, hsub, Nat.pow_succ]
          ring
      | false =>
          have hcm : countMask (k + 1) mask = q' := by
            dsimp only [countMask, q', mask']; rw [hm]; simp
          have hsub : k + 1 - q' = (k - q') + 1 := by omega
          have hsum_c : ∀ (c : Nat), (U.map (fun _ => c)).sum = U.length * c := by
            intro c; clear * -
            induction U with
            | nil => simp
            | cons _ _ ihu => simp [ihu, Nat.succ_mul, Nat.add_comm]
          simp only [Bool.false_eq_true, ↓reduceIte, hsum_c, ih, hcm, hsub, Nat.pow_succ]
          ring

/-- All length-`k` sublists of `l` (canonical choice-free subset enumeration). -/
def subsetsOfLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (subsetsOfLen k as).map (a :: ·) ++ subsetsOfLen (k + 1) as

/-- `subsetsOfLen k l` has exact length `Nat.choose l.length k`. -/
theorem subsetsOfLen_length {α : Type} :
    ∀ (k : Nat) (l : List α), (subsetsOfLen k l).length = Nat.choose l.length k
  | 0, _ => by simp [subsetsOfLen]
  | k + 1, [] => by simp [subsetsOfLen]
  | k + 1, a :: as => by
      rw [subsetsOfLen, List.length_append, List.length_map, subsetsOfLen_length k as,
        subsetsOfLen_length (k + 1) as, List.length_cons, Nat.choose_succ_succ, Nat.add_comm]

/-- Exact membership characterization: `s ∈ subsetsOfLen k l ↔ s.length = k ∧ s.Sublist l`. -/
theorem mem_subsetsOfLen_iff {α : Type} :
    ∀ (k : Nat) (l s : List α), s ∈ subsetsOfLen k l ↔ s.length = k ∧ s.Sublist l
  | 0, l, s => by
      simp only [subsetsOfLen, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, List.nil_sublist l⟩
      · rintro ⟨hlen, _⟩; exact List.length_eq_zero_iff.mp hlen
  | k + 1, [], s => by
      simp only [subsetsOfLen, List.not_mem_nil, false_iff, not_and]
      intro hlen hsub
      have := List.eq_nil_of_sublist_nil hsub
      subst this; cases hlen
  | k + 1, a :: as, s => by
      simp only [subsetsOfLen, List.mem_append, List.mem_map, mem_subsetsOfLen_iff]
      constructor
      · rintro (⟨t, ⟨htl, htsub⟩, rfl⟩ | ⟨hsl, hssub⟩)
        · exact ⟨by simp [htl], List.Sublist.cons_cons a htsub⟩
        · exact ⟨hsl, List.Sublist.cons a hssub⟩
      · rintro ⟨hsl, hsub⟩
        cases hsub with
        | cons _ hsub' => exact Or.inr ⟨hsl, hsub'⟩
        | cons_cons _ hsub' =>
            exact Or.inl ⟨_, ⟨Nat.succ.inj hsl, hsub'⟩, rfl⟩

/-- `subsetsOfLen k l` is duplicate-free whenever `l` is duplicate-free. -/
theorem subsetsOfLen_nodup {α : Type} :
    ∀ (k : Nat) (l : List α), l.Nodup → (subsetsOfLen k l).Nodup
  | 0, _, _ => by simp [subsetsOfLen]
  | _ + 1, [], _ => List.nodup_nil
  | k + 1, a :: as, hnd => by
      obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
      rw [subsetsOfLen]
      refine List.nodup_append.mpr
        ⟨(subsetsOfLen_nodup k as has_nd).map (fun _ _ h => (List.cons.inj h).2),
          subsetsOfLen_nodup (k + 1) as has_nd, fun s hs t ht hst => ?_⟩
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
      obtain ⟨_, htsub⟩ := (mem_subsetsOfLen_iff (k + 1) as t).mp ht
      have ha_in : a ∈ t := by rw [← hst]; exact List.mem_cons_self
      exact ha_nin (htsub.subset ha_in)

/-- **Sublist Transitivity Under Inclusion:** if `l` is duplicate-free, `r` and `J` are both
sublists of `l`, and every element of `r` lies in `J`, then `r` is a sublist of `J`. -/
theorem sublist_of_sublist_subset {α : Type} {l r J : List α}
    (hnd : l.Nodup) (hr : r.Sublist l) (hJ : J.Sublist l) (hsub : ∀ x ∈ r, x ∈ J) :
    r.Sublist J := by
  induction hr generalizing J with
  | slnil => exact List.nil_sublist J
  | @cons l1 l2 a hr' ih =>
      obtain ⟨ha_nin, hl'_nd⟩ := List.nodup_cons.mp hnd
      cases hJ with
      | cons _ hJ' => exact ih hl'_nd hJ' hsub
      | cons_cons _ hJ' =>
          have hsub' : ∀ x ∈ l1, x ∈ _ := fun x hx => by
            rcases List.mem_cons.mp (hsub x hx) with rfl | hxJ
            · exact False.elim (ha_nin (hr'.subset hx))
            · exact hxJ
          exact List.Sublist.cons a (ih hl'_nd hJ' hsub')
  | @cons_cons l1 l2 a hr' ih =>
      obtain ⟨ha_nin, hl'_nd⟩ := List.nodup_cons.mp hnd
      cases hJ with
      | cons _ hJ' =>
          exact False.elim (ha_nin (hJ'.subset (hsub a List.mem_cons_self)))
      | cons_cons _ hJ' =>
          have hsub' : ∀ x ∈ l1, x ∈ _ := fun x hx => by
            rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hxJ
            · exact False.elim (ha_nin (hr'.subset hx))
            · exact hxJ
          exact List.Sublist.cons_cons a (ih hl'_nd hJ' hsub')

private theorem memBool_iff_mem_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · exact (of_decide_eq_true h1) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp h2)
      · intro h
        rcases List.mem_cons.mp h with rfl | h2
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr h2))

/-- For any `D`-subset universe `subsetsOfLen D (List.finRange n)` and sublist `J` of
`List.finRange n`, the number of `D`-subsets contained in `J` is at most `Nat.choose J.length D`. -/
theorem filter_subsets_in_J_le (n D : Nat) (J : List (Fin n)) (hJ : J.Sublist (List.finRange n)) :
    ((subsetsOfLen D (List.finRange n)).filter (fun r => r.all (fun x => memBool x J))).length ≤
      Nat.choose J.length D := by
  rw [← subsetsOfLen_length D J]
  refine nodup_length_le_of_subset
    ((subsetsOfLen_nodup D (List.finRange n) (List.nodup_finRange n)).filter _) fun r hr => ?_
  obtain ⟨hr_mem, hr_all⟩ := List.mem_filter.mp hr
  obtain ⟨hr_len, hr_sub⟩ := (mem_subsetsOfLen_iff D (List.finRange n) r).mp hr_mem
  have hsubJ : ∀ x ∈ r, x ∈ J := fun x hx =>
    memBool_iff_mem_local.mp (List.all_eq_true.mp hr_all x hx)
  exact (mem_subsetsOfLen_iff D J r).mpr
    ⟨hr_len, sublist_of_sublist_subset (List.nodup_finRange n) hr_sub hJ hsubJ⟩

private theorem filter_or_length_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases p x <;> cases q x <;> simp <;> omega

private theorem filter_any_length_le {α β : Type} (l : List α) (ps : List β) (f : β → α → Bool) :
    (l.filter (fun x => ps.any (fun p => f p x))).length ≤
      (ps.map (fun p => (l.filter (f p)).length)).sum := by
  induction ps with
  | nil =>
      simp only [List.any_nil, List.map_nil, List.sum_nil]
      have h0 : ∀ (xs : List α), (xs.filter (fun _ => false)).length = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
      rw [h0 l]
  | cons p ps ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (filter_or_length_le l (f p) (fun x => ps.any (fun q => f q x)))
        (Nat.add_le_add_left ih _)

private theorem allPosOk_eq_all_I {α : Type} (p : α → Bool) {m : Nat} (I : List (Fin m))
    (rows : List α) (hlen : rows.length = m) :
    allPosOk p m (fun idx => memBool idx (I.map Fin.val)) rows =
      I.all (fun i => match rows[i.val]? with | some r => p r | none => false) := by
  suffices hgen : ∀ (k : Nat) (xs : List α) (S : List Nat),
      xs.length = k →
      allPosOk p k (fun idx => memBool idx S) xs =
        (List.range k).all (fun idx =>
          if memBool idx S = true then
            match xs[idx]? with | some r => p r | none => false
          else true) by
    have h1 := hgen m rows (I.map Fin.val) hlen
    rw [h1]
    cases hL : (List.range m).all (fun idx =>
        if memBool idx (I.map Fin.val) = true then
          match rows[idx]? with | some r => p r | none => false
        else true) with
    | true =>
        symm
        rw [List.all_eq_true] at hL ⊢
        intro i hi
        have hmem : memBool i.val (I.map Fin.val) = true :=
          memBool_iff_mem_local.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
        have hri := hL i.val (List.mem_range.mpr i.isLt)
        rw [hmem] at hri; simpa using hri
    | false =>
        symm
        refine Bool.eq_false_iff.mpr fun hR => ?_
        have hT : (List.range m).all (fun idx =>
            if memBool idx (I.map Fin.val) = true then
              match rows[idx]? with | some r => p r | none => false
            else true) = true := by
          rw [List.all_eq_true]
          intro idx hidx
          have hlt : idx < m := List.mem_range.mp hidx
          cases hm : memBool idx (I.map Fin.val) with
          | false => rfl
          | true =>
              simp only [↓reduceIte]
              obtain ⟨i, hi, hival⟩ := List.mem_map.mp (memBool_iff_mem_local.mp hm)
              rw [← hival]
              exact List.all_eq_true.mp hR i hi
        rw [hT] at hL; cases hL
  intro k
  induction k with
  | zero => intro xs S _; simp [allPosOk]
  | succ k ih =>
      intro xs S hxs
      cases xs with
      | nil => cases hxs
      | cons x xs' =>
          have hxs' : xs'.length = k := Nat.succ.inj hxs
          let S' := S.filterMap (fun t => match t with | 0 => none | u + 1 => some u)
          have hshift : ∀ idx : Nat, memBool (idx + 1) S = memBool idx S' := by
            intro idx
            cases h1 : memBool (idx + 1) S with
            | true =>
                symm; apply memBool_iff_mem_local.mpr
                exact List.mem_filterMap.mpr ⟨idx + 1, memBool_iff_mem_local.mp h1, rfl⟩
            | false =>
                symm; refine Bool.eq_false_iff.mpr fun h2 => ?_
                obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp (memBool_iff_mem_local.mp h2)
                cases t with
                | zero => cases hteq
                | succ u =>
                    have hu : u = idx := Option.some.inj hteq
                    subst hu
                    have := memBool_iff_mem_local.mpr ht
                    rw [h1] at this; cases this
          have hfn : (fun idx => memBool (idx + 1) S) = (fun idx => memBool idx S') :=
            funext hshift
          rw [allPosOk, hfn, ih xs' S' hxs', list_range_succ_cons, List.all_cons, List.all_map]
          congr 1
          congr 1
          funext idx
          simp only [Function.comp, List.getElem?_cons_succ, hshift idx]

private theorem countMask_fin_nodup {m : Nat} (I : List (Fin m)) (hnd : I.Nodup) :
    countMask m (fun idx => memBool idx (I.map Fin.val)) = I.length := by
  suffices hgen : ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ t ∈ S, t < k) →
      countMask k (fun idx => memBool idx S) = S.length by
    have hnd_map : (I.map Fin.val).Nodup := hnd.map fun a b hab => Fin.ext hab
    have hlt_map : ∀ t ∈ I.map Fin.val, t < m := fun t ht => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact i.isLt
    rw [hgen m (I.map Fin.val) hnd_map hlt_map, List.length_map]
  intro k
  induction k with
  | zero =>
      intro S _ hlt
      cases S with
      | nil => rfl
      | cons t _ => exact False.elim (Nat.not_lt_zero t (hlt t List.mem_cons_self))
  | succ k ih =>
      intro S hndS hltS
      let S' := S.filterMap (fun t => match t with | 0 => none | u + 1 => some u)
      have hshift : (fun idx => memBool (idx + 1) S) = (fun idx => memBool idx S') := by
        funext idx
        cases h1 : memBool (idx + 1) S with
        | true =>
            symm; exact memBool_iff_mem_local.mpr
              (List.mem_filterMap.mpr ⟨idx + 1, memBool_iff_mem_local.mp h1, rfl⟩)
        | false =>
            symm; refine Bool.eq_false_iff.mpr fun h2 => ?_
            obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp (memBool_iff_mem_local.mp h2)
            cases t with
            | zero => cases hteq
            | succ u =>
                have hu : u = idx := Option.some.inj hteq
                subst hu
                have := memBool_iff_mem_local.mpr ht; rw [h1] at this; cases this
      have hndS' : S'.Nodup := by
        dsimp only [S']
        clear hshift hltS
        induction S with
        | nil => exact List.nodup_nil
        | cons x xs ihs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hndS
            cases x with
            | zero => exact ihs hxs_nd
            | succ u =>
                dsimp only [List.filterMap]
                refine List.nodup_cons.mpr ⟨fun hm => ?_, ihs hxs_nd⟩
                obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp hm
                cases t with
                | zero => cases hteq
                | succ v =>
                    have hv : v = u := Option.some.inj hteq
                    subst hv; exact hx_nin ht
      have hltS' : ∀ t ∈ S', t < k := by
        intro t ht
        obtain ⟨x, hx, hxeq⟩ := List.mem_filterMap.mp ht
        cases x with
        | zero => cases hxeq
        | succ u =>
            have hu : u = t := Option.some.inj hxeq
            subst hu
            have := hltS (u + 1) hx; omega
      have hlen_split : (if memBool 0 S = true then 1 else 0) + S'.length = S.length := by
        clear hshift hltS hndS' hltS'
        dsimp only [S']
        induction S with
        | nil => rfl
        | cons x xs ihs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hndS
            have ih' := ihs hxs_nd
            cases x with
            | zero =>
                have h0in : memBool 0 (0 :: xs) = true := memBool_iff_mem_local.mpr List.mem_cons_self
                have h0nin : memBool 0 xs = false :=
                  Bool.eq_false_iff.mpr fun hm => hx_nin (memBool_iff_mem_local.mp hm)
                rw [h0nin] at ih'
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ih'
                rw [h0in]
                dsimp only [List.filterMap]
                rw [List.length_cons, ih']
                simp only [↓reduceIte]
                omega
            | succ u =>
                have h0eq : memBool 0 ((u + 1) :: xs) = memBool 0 xs := by
                  dsimp only [memBool, List.any_cons]; simp
                rw [h0eq]
                dsimp only [List.filterMap]
                rw [List.length_cons, List.length_cons]
                omega
      rw [countMask, hshift, ih S' hndS' hltS', hlen_split]

/-- Boolean check that a list of `2 * n` rows (`rows : List (List (Fin n))`) fails vertex
expansion `5` on some canonical row subset `I` of size `1 ≤ s ≤ n / 604` and target `J` of
size `5 * s`. -/
def isBadExpanderRows (n : Nat) (rows : List (List (Fin n))) : Bool :=
  let r := n / 604
  (List.range r).any fun s0 =>
    let s := s0 + 1
    (subsetsOfLen s (List.finRange (2 * n))).any fun I =>
      (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
        I.all fun i => match rows[i.val]? with
          | some row => row.all fun j => memBool j J
          | none => false

private theorem sum_const_le {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

private theorem geom_pow2_sum_lt (r : Nat) :
    ((List.range r).map fun s0 => 2 ^ (r - (s0 + 1))).sum < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [list_range_succ_cons, List.map_cons, List.sum_cons, List.map_map, Nat.add_sub_cancel]
      have hmap : (List.range r).map ((fun s0 => 2 ^ (r + 1 - (s0 + 1))) ∘ (· + 1)) =
          (List.range r).map (fun s0 => 2 ^ (r - (s0 + 1))) := by
        refine List.map_congr_left fun s0 _ => ?_
        simp only [Function.comp]
        congr 1; omega
      rw [hmap, Nat.pow_succ 2 r]
      omega

/-- **Unconditional Finite-Counting Existence of Constant-Degree Stretching Expanders:**
for every `n ≥ 8`, among all `(C(n, 8))^(2n)` choices of `2 * n` subsets of `Fin n` of size `8`,
strictly fewer than all are bad; hence there exists a good `2 * n`-tuple of `8`-subsets with
`isBadExpanderRows n rows = false`. -/
theorem exists_good_expander_rows (n : Nat) (hn : 8 ≤ n) :
    ∃ rows ∈ allTuples (subsetsOfLen 8 (List.finRange n)) (2 * n),
      isBadExpanderRows n rows = false := by
  let U := subsetsOfLen 8 (List.finRange n)
  let allG := allTuples U (2 * n)
  let r := n / 604
  have hU_len : U.length = Nat.choose n 8 := by
    dsimp only [U]; rw [subsetsOfLen_length, List.length_finRange]
  have hU_pos : 0 < U.length := by
    rw [hU_len]; exact Nat.choose_pos hn
  have hall_len : allG.length = (Nat.choose n 8) ^ (2 * n) := by
    dsimp only [allG]; rw [allTuples_length, hU_len]
  have hbad_lt : (allG.filter (isBadExpanderRows n)).length < allG.length := by
    let levelPred : Nat → List (List (Fin n)) → Bool := fun s0 rows =>
      let s := s0 + 1
      (subsetsOfLen s (List.finRange (2 * n))).any fun I =>
        (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
          I.all fun i => match rows[i.val]? with
            | some row => row.all fun j => memBool j J
            | none => false
    have h1 : (allG.filter (isBadExpanderRows n)).length ≤
        ((List.range r).map fun s0 => (allG.filter (levelPred s0)).length).sum :=
      filter_any_length_le allG (List.range r) levelPred
    have hlevel : ∀ s0 ∈ List.range r,
        2 ^ (s0 + 1) * (allG.filter (levelPred s0)).length ≤ allG.length := by
      intro s0 hs0
      have hs0_lt : s0 < r := List.mem_range.mp hs0
      let s := s0 + 1
      have hs_pos : 1 ≤ s := Nat.succ_pos s0
      have h604 : 604 * s ≤ n := by
        have h1 : s ≤ n / 604 := hs0_lt
        have h2 : 604 * (n / 604) ≤ n := Nat.mul_div_le n 604
        exact Nat.le_trans (Nat.mul_le_mul_left 604 h1) h2
      have hsub1 := filter_any_length_le allG (subsetsOfLen s (List.finRange (2 * n)))
        (fun I rows => (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
          I.all fun i => match rows[i.val]? with
            | some row => row.all fun j => memBool j J
            | none => false)
      have hperI : ∀ I ∈ subsetsOfLen s (List.finRange (2 * n)),
          (allG.filter (fun rows =>
            (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
              I.all fun i => match rows[i.val]? with
                | some row => row.all fun j => memBool j J
                | none => false)).length ≤
          Nat.choose n (5 * s) * ((Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (2 * n - s)) := by
        intro I hI
        obtain ⟨hI_len, hI_sub⟩ := (mem_subsetsOfLen_iff s (List.finRange (2 * n)) I).mp hI
        have hI_nd : I.Nodup := (List.nodup_finRange (2 * n)).sublist hI_sub
        have hsub2 := filter_any_length_le allG (subsetsOfLen (5 * s) (List.finRange n))
          (fun J rows => I.all fun i => match rows[i.val]? with
            | some row => row.all fun j => memBool j J
            | none => false)
        have hperJ : ∀ J ∈ subsetsOfLen (5 * s) (List.finRange n),
            (allG.filter (fun rows => I.all fun i => match rows[i.val]? with
              | some row => row.all fun j => memBool j J
              | none => false)).length ≤
            (Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (2 * n - s) := by
          intro J hJ
          obtain ⟨hJ_len, hJ_sub⟩ := (mem_subsetsOfLen_iff (5 * s) (List.finRange n) J).mp hJ
          let pJ : List (Fin n) → Bool := fun row => row.all fun j => memBool j J
          have hfeq : allG.filter (fun rows => I.all fun i => match rows[i.val]? with
                | some row => pJ row | none => false) =
              allG.filter (allPosOk pJ (2 * n) (fun idx => memBool idx (I.map Fin.val))) := by
            refine List.filter_congr fun rows hrows => ?_
            have hrl := ((mem_allTuples_iff U (2 * n) rows).mp hrows).1
            rw [allPosOk_eq_all_I pJ I rows hrl]
            congr 1
            funext i
            cases rows[i.val]? <;> rfl
          rw [hfeq]
          have hcnt := count_tuples_restricted U pJ (2 * n) (fun idx => memBool idx (I.map Fin.val))
          rw [countMask_fin_nodup I hI_nd, hI_len, hU_len] at hcnt
          rw [hcnt]
          have hfp := filter_subsets_in_J_le n 8 J hJ_sub
          rw [hJ_len] at hfp
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfp s)
        have hsumJ := sum_const_le (subsetsOfLen (5 * s) (List.finRange n)) _ _ hperJ
        rw [subsetsOfLen_length, List.length_finRange] at hsumJ
        exact Nat.le_trans hsub2 hsumJ
      have hsumI := sum_const_le (subsetsOfLen s (List.finRange (2 * n))) _ _ hperI
      rw [subsetsOfLen_length, List.length_finRange] at hsumI
      have hlev_le : (allG.filter (levelPred s0)).length ≤
          Nat.choose (2 * n) s *
            (Nat.choose n (5 * s) * ((Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (2 * n - s))) :=
        Nat.le_trans hsub1 hsumI
      have hstep := absrw_counting_step_bound hs_pos h604
      have hs_le_2n : s ≤ 2 * n := by omega
      have hpow_split : (Nat.choose n 8) ^ s * (Nat.choose n 8) ^ (2 * n - s) =
          (Nat.choose n 8) ^ (2 * n) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hs_le_2n]
      rw [hall_len, ← hpow_split]
      calc 2 ^ s * (allG.filter (levelPred s0)).length
          ≤ 2 ^ s * (Nat.choose (2 * n) s *
              (Nat.choose n (5 * s) * ((Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (2 * n - s)))) :=
              Nat.mul_le_mul_left _ hlev_le
        _ = (2 ^ s * Nat.choose (2 * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s) *
              (Nat.choose n 8) ^ (2 * n - s) := by ring
        _ ≤ (Nat.choose n 8) ^ s * (Nat.choose n 8) ^ (2 * n - s) :=
              Nat.mul_le_mul_right _ hstep
    have hmul_sum : 2 ^ r * (allG.filter (isBadExpanderRows n)).length < 2 ^ r * allG.length := by
      have h2 := Nat.mul_le_mul_left (2 ^ r) h1
      rw [list_sum_map_mul_left] at h2
      have hterm : ∀ s0 ∈ List.range r,
          2 ^ r * (allG.filter (levelPred s0)).length ≤ 2 ^ (r - (s0 + 1)) * allG.length := by
        intro s0 hs0
        have hs0_lt : s0 < r := List.mem_range.mp hs0
        have hpow : 2 ^ r = 2 ^ (r - (s0 + 1)) * 2 ^ (s0 + 1) := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hs0_lt)]
        rw [hpow, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hlevel s0 hs0)
      have h3 := list_sum_map_le (List.range r) _ (fun s0 => 2 ^ (r - (s0 + 1)) * allG.length) hterm
      rw [← list_sum_map_mul_right] at h3
      have h4 := Nat.le_trans h2 h3
      have hall_pos : 0 < allG.length := by rw [hall_len]; exact Nat.pow_pos (Nat.choose_pos hn)
      exact Nat.lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_right (geom_pow2_sum_lt r) hall_pos)
    exact Nat.lt_of_mul_lt_mul_left hmul_sum
  have hneg : ∃ rows ∈ allG, isBadExpanderRows n rows = false := by
    by_contra hnone
    have hall_true : ∀ rows ∈ allG, isBadExpanderRows n rows = true := fun rows hr => by
      cases hb : isBadExpanderRows n rows with
      | true => rfl
      | false => exact False.elim (hnone ⟨rows, hr, hb⟩)
    have hfeq : allG.filter (isBadExpanderRows n) = allG :=
      List.filter_eq_self.mpr hall_true
    rw [hfeq] at hbad_lt
    exact Nat.lt_irrefl _ hbad_lt
  exact hneg

/-! ## Section 3: Canonical Expander Matrix & Stretching `PCGen` / `dWPHPGen` Families -/

/-- Default fallback `8`-subset of `Fin n` (the first `8` elements when `8 ≤ n`). -/
def defaultRow8 (n : Nat) : List (Fin n) :=
  (List.finRange n).take 8

/-- Computable canonical row list of `2 * n` subsets of `Fin n` (each of size `8`), chosen via
`List.find?` over `allTuples (subsetsOfLen 8 (List.finRange n)) (2 * n)`. -/
def canonicalExpanderRows (n : Nat) : List (List (Fin n)) :=
  match (allTuples (subsetsOfLen 8 (List.finRange n)) (2 * n)).find?
      (fun rows => !(isBadExpanderRows n rows)) with
  | some rows => rows
  | none => List.replicate (2 * n) (defaultRow8 n)

/-- Canonical `canonicalExpanderRows n` succeeds whenever `8 ≤ n` and lies in `allTuples` with
`isBadExpanderRows n = false`. -/
theorem canonicalExpanderRows_spec (n : Nat) (hn : 8 ≤ n) :
    canonicalExpanderRows n ∈ allTuples (subsetsOfLen 8 (List.finRange n)) (2 * n) ∧
    isBadExpanderRows n (canonicalExpanderRows n) = false := by
  dsimp only [canonicalExpanderRows]
  cases hf : (allTuples (subsetsOfLen 8 (List.finRange n)) (2 * n)).find?
      (fun rows => !(isBadExpanderRows n rows)) with
  | some rows =>
      have hmem := List.mem_of_find?_eq_some hf
      have hok := List.find?_some hf
      have hfalse : isBadExpanderRows n rows = false := by
        cases hb : isBadExpanderRows n rows with
        | false => rfl
        | true => rw [hb] at hok; cases hok
      exact ⟨hmem, hfalse⟩
  | none =>
      exfalso
      obtain ⟨rows, hmem, hfalse⟩ := exists_good_expander_rows n hn
      have h1 := List.find?_eq_none.mp hf rows hmem
      simp [hfalse] at h1

/-- **Explicit Computable Stretching Boundary-Expander Matrix (`explicitExpanderMat`):**
a `(2 * n) × n` binary matrix over `𝔽₂` with exact row weight `8` and `(n / 604, 2)`-boundary
expansion (for all `n ≥ 8`). -/
def explicitExpanderMat (n : Nat) : F2Matrix (2 * n) n :=
  let rows := canonicalExpanderRows n
  fun i j => memBool j (rows.getD i.val [])

/-- For `8 ≤ n`, every row `i` of `explicitExpanderMat n` has `rowSupport` equal to the
`i`-th row of `canonicalExpanderRows n`. -/
theorem rowSupport_explicitExpanderMat (n : Nat) (hn : 8 ≤ n) (i : Fin (2 * n)) :
    rowSupport (explicitExpanderMat n) i = (canonicalExpanderRows n).getD i.val [] := by
  obtain ⟨hmem, _⟩ := canonicalExpanderRows_spec n hn
  obtain ⟨hlen, hall⟩ := (mem_allTuples_iff _ _ _).mp hmem
  have hilt : i.val < (canonicalExpanderRows n).length := by rw [hlen]; exact i.isLt
  have hrow_in : (canonicalExpanderRows n).getD i.val [] ∈ subsetsOfLen 8 (List.finRange n) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
    exact hall _ (List.getElem_mem hilt)
  obtain ⟨_, hsub⟩ := (mem_subsetsOfLen_iff 8 (List.finRange n) _).mp hrow_in
  have hfilter_eq : ∀ {l r : List (Fin n)}, l.Nodup → r.Sublist l →
      l.filter (fun j => memBool j r) = r := by
    intro l r hnd hsr
    induction hsr with
    | slnil => rfl
    | cons a hsr' ih =>
        obtain ⟨ha_nin, hl'_nd⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        have hnin : memBool a _ = false :=
          Bool.eq_false_iff.mpr fun hm => ha_nin (hsr'.subset (memBool_iff_mem_local.mp hm))
        rw [hnin]; exact ih hl'_nd
    | @cons_cons l₁ l₂ a hsr' ih =>
        obtain ⟨ha_nin, hl'_nd⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        have hin : memBool a (a :: l₁) = true := memBool_iff_mem_local.mpr List.mem_cons_self
        rw [hin]
        simp only [↓reduceIte]
        congr 1
        have hcongr : ∀ x ∈ l₂, memBool x (a :: l₁) = memBool x l₁ := fun x hx => by
          have hne : x ≠ a := fun h => ha_nin (h ▸ hx)
          dsimp only [memBool, List.any_cons]
          rw [decide_eq_false hne, Bool.false_or]
        rw [List.filter_congr hcongr]
        exact ih hl'_nd
  exact hfilter_eq (List.nodup_finRange n) hsub

/-- Every row of `explicitExpanderMat n` (`8 ≤ n`) has exact Hamming weight `8`. -/
theorem explicitExpanderMat_exactRowWeight (n : Nat) (hn : 8 ≤ n) :
    HasExactRowWeight (explicitExpanderMat n) 8 := by
  intro i
  rw [rowSupport_explicitExpanderMat n hn i]
  obtain ⟨hmem, _⟩ := canonicalExpanderRows_spec n hn
  obtain ⟨hlen, hall⟩ := (mem_allTuples_iff _ _ _).mp hmem
  have hilt : i.val < (canonicalExpanderRows n).length := by rw [hlen]; exact i.isLt
  have hrow_in : (canonicalExpanderRows n).getD i.val [] ∈ subsetsOfLen 8 (List.finRange n) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
    exact hall _ (List.getElem_mem hilt)
  exact ((mem_subsetsOfLen_iff 8 (List.finRange n) _).mp hrow_in).1

/-- Every row of `explicitExpanderMat n` (`8 ≤ n`) has Hamming weight at most `8`. -/
theorem explicitExpanderMat_rowWeight_le_8 (n : Nat) (hn : 8 ≤ n) :
    HasBoundedRowWeight (explicitExpanderMat n) 8 :=
  fun i => Nat.le_of_eq (explicitExpanderMat_exactRowWeight n hn i)

/-- **Unconditional Vertex Expansion of `explicitExpanderMat n`:**
for every `n ≥ 8`, `explicitExpanderMat n` is an `(n / 604, 5)`-vertex expander. -/
theorem explicitExpanderMat_vertex_expander (n : Nat) (hn : 8 ≤ n) :
    IsVertexExpander (explicitExpanderMat n) (n / 604) 5 := by
  intro I hnd hlen
  by_cases h0 : I.length = 0
  · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  · have hpos : 1 ≤ I.length := Nat.pos_of_ne_zero h0
    let s := I.length
    have hs_lt : s - 1 < n / 604 := by omega
    by_contra hlt
    have hnb_le : (neighbors (explicitExpanderMat n) I).length ≤ 5 * s := by omega
    have h5s_le : 5 * s ≤ n := by
      have h604 : 604 * (n / 604) ≤ n := Nat.mul_div_le n 604
      have hsle : s ≤ n / 604 := hlen
      have := Nat.mul_le_mul_left 604 hsle
      omega
    let Ic := (List.finRange (2 * n)).filter (fun i => memBool i I)
    have hIc_mem : ∀ i : Fin (2 * n), i ∈ Ic ↔ i ∈ I := fun i => by
      simp only [Ic, List.mem_filter, List.mem_finRange, true_and, memBool_iff_mem_local]
    have hIc_nd : Ic.Nodup := (List.nodup_finRange (2 * n)).filter _
    have hIc_len : Ic.length = s :=
      Nat.le_antisymm
        (nodup_length_le_of_subset hIc_nd fun i hi => (hIc_mem i).mp hi)
        (nodup_length_le_of_subset hnd fun i hi => (hIc_mem i).mpr hi)
    have hIc_in : Ic ∈ subsetsOfLen s (List.finRange (2 * n)) :=
      (mem_subsetsOfLen_iff s (List.finRange (2 * n)) Ic).mpr ⟨hIc_len, List.filter_sublist⟩
    let nb := neighbors (explicitExpanderMat n) I
    have hnb_nd : nb.Nodup := neighbors_nodup (explicitExpanderMat n) I
    let comp := (List.finRange n).filter (fun j => !memBool j nb)
    have hcomp_nd : comp.Nodup := (List.nodup_finRange n).filter _
    have hcomp_len : comp.length = n - nb.length := by
      have hnb_f : ((List.finRange n).filter (fun j => memBool j nb)).length = nb.length :=
        Nat.le_antisymm
          (nodup_length_le_of_subset ((List.nodup_finRange n).filter _) fun j hj =>
            memBool_iff_mem_local.mp (List.mem_filter.mp hj).2)
          (nodup_length_le_of_subset hnb_nd fun j hj =>
            List.mem_filter.mpr ⟨List.mem_finRange j, memBool_iff_mem_local.mpr hj⟩)
      have htot : ∀ (l : List (Fin n)) (p : Fin n → Bool),
          (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
        intro l p
        induction l with
        | nil => rfl
        | cons x xs ih =>
            rw [List.filter_cons, List.filter_cons]
            cases p x <;> simp <;> omega
      have ht := htot (List.finRange n) (fun j => memBool j nb)
      rw [hnb_f, List.length_finRange] at ht
      dsimp only [comp]; omega
    let extra := comp.take (5 * s - nb.length)
    have hextra_len : extra.length = 5 * s - nb.length := by
      dsimp only [extra]; rw [List.length_take, hcomp_len]; omega
    have hraw_nd : (nb ++ extra).Nodup := by
      refine List.nodup_append.mpr ⟨hnb_nd, hcomp_nd.sublist (List.take_sublist _ _),
        fun a ha b hb hab => ?_⟩
      subst hab
      have hbc : a ∈ comp := (List.take_sublist _ _).subset hb
      have hnf := (List.mem_filter.mp hbc).2
      have htf := memBool_iff_mem_local.mpr ha
      rw [htf] at hnf; cases hnf
    let J := (List.finRange n).filter (fun j => memBool j (nb ++ extra))
    have hJ_mem : ∀ j : Fin n, j ∈ J ↔ j ∈ nb ++ extra := fun j => by
      simp only [J, List.mem_filter, List.mem_finRange, true_and, memBool_iff_mem_local]
    have hJ_nd : J.Nodup := (List.nodup_finRange n).filter _
    have hJ_len : J.length = 5 * s := by
      have heq : J.length = (nb ++ extra).length :=
        Nat.le_antisymm
          (nodup_length_le_of_subset hJ_nd fun j hj => (hJ_mem j).mp hj)
          (nodup_length_le_of_subset hraw_nd fun j hj => (hJ_mem j).mpr hj)
      have hnb_le' : nb.length ≤ 5 * s := hnb_le
      rw [heq, List.length_append, hextra_len]; omega
    have hJ_in : J ∈ subsetsOfLen (5 * s) (List.finRange n) :=
      (mem_subsetsOfLen_iff (5 * s) (List.finRange n) J).mpr ⟨hJ_len, List.filter_sublist⟩
    obtain ⟨hmem_rows, hbad_false⟩ := canonicalExpanderRows_spec n hn
    obtain ⟨hlen_rows, _⟩ := (mem_allTuples_iff _ _ _).mp hmem_rows
    have hbad_true : isBadExpanderRows n (canonicalExpanderRows n) = true := by
      dsimp only [isBadExpanderRows]
      rw [List.any_eq_true]
      refine ⟨s - 1, List.mem_range.mpr hs_lt, ?_⟩
      have hs_eq : s - 1 + 1 = s := by omega
      simp only [hs_eq]
      rw [List.any_eq_true]
      refine ⟨Ic, hIc_in, ?_⟩
      rw [List.any_eq_true]
      refine ⟨J, hJ_in, ?_⟩
      rw [List.all_eq_true]
      intro i hi
      have hiI : i ∈ I := (hIc_mem i).mp hi
      have hilt : i.val < (canonicalExpanderRows n).length := by rw [hlen_rows]; exact i.isLt
      rw [List.getElem?_eq_getElem hilt]
      rw [List.all_eq_true]
      intro j hj
      have hj_row : j ∈ (canonicalExpanderRows n).getD i.val [] := by
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
      have hAij : explicitExpanderMat n i j = true := by
        dsimp only [explicitExpanderMat]
        exact memBool_iff_mem_local.mpr hj_row
      have hj_nb : j ∈ nb := (mem_neighbors_iff (explicitExpanderMat n) I j).mpr ⟨i, hiI, hAij⟩
      exact memBool_iff_mem_local.mpr ((hJ_mem j).mpr (List.mem_append_left extra hj_nb))
    rw [hbad_false] at hbad_true
    cases hbad_true

/-- **Unconditional Boundary Expansion of `explicitExpanderMat n`:**
for every `n ≥ 8`, `explicitExpanderMat n` is an `(n / 604, 2)`-unique-neighbor boundary expander
(`|∂₁(I)| ≥ 2 * |I|` for every duplicate-free row subset `I` of size `≤ n / 604`). -/
theorem explicitExpanderMat_boundary_expander (n : Nat) (hn : 8 ≤ n) :
    IsBoundaryExpander (explicitExpanderMat n) (n / 604) 2 :=
  vertexExpander_to_boundaryExpander (explicitExpanderMat n)
    (explicitExpanderMat_rowWeight_le_8 n hn) (explicitExpanderMat_vertex_expander n hn)

/-! ### Flagship Concrete Stretching Generators (`explicitABSRWGen` & `nonlinearABSRWGen`) -/

/-- **Explicit Linear ABSRW Generator Family (`explicitABSRWGen : PCGen`):**
maps `n + 8` seed bits to `2 * (n + 8)` output bits via `nwXorCircuit 8 (explicitExpanderMat (n + 8))`.
Every instance is a pure, well-formed, length-doubling Nisan–Wigderson circuit over a
`( (n + 8) / 604, 2 )`-boundary expander of constant row weight `8`. -/
def explicitABSRWGen : PCGen :=
  dWPHPGen (fun n => nwXorCircuit 8 (explicitExpanderMat (n + 8)))
    (fun n => by show 0 < n + 8; omega)
    (fun n => by
      have hs := nwXorCircuit_size 8 (explicitExpanderMat (n + 8))
      rw [hs.1, hs.2.1])

/-- Input length of `explicitABSRWGen.circ n` is `n + 8`. -/
@[simp] theorem explicitABSRWGen_inLen (n : Nat) :
    (explicitABSRWGen.circ n).inLen = n + 8 := rfl

/-- Output length of `explicitABSRWGen.circ n` is `2 * (n + 8)`. -/
@[simp] theorem explicitABSRWGen_outLen (n : Nat) :
    (explicitABSRWGen.circ n).outputs.length = 2 * (n + 8) :=
  (nwXorCircuit_size 8 (explicitExpanderMat (n + 8))).2.1

/-- Gate count of `explicitABSRWGen.circ n` is `114 * (n + 8)`. -/
theorem explicitABSRWGen_gates_length (n : Nat) :
    (explicitABSRWGen.circ n).gates.length = 114 * (n + 8) := by
  have hs := (nwXorCircuit_size 8 (explicitExpanderMat (n + 8))).2.2
  have hg : (xorCircuit 8).gates.length = 57 := by decide
  change (nwXorCircuit 8 (explicitExpanderMat (n + 8))).gates.length = 114 * (n + 8)
  rw [hs, hg]; ring

/-- Exact `tauSize` of `explicitABSRWGen`: `explicitABSRWGen.tauSize n = 117 * (n + 8)`. -/
theorem explicitABSRWGen_tauSize (n : Nat) :
    explicitABSRWGen.tauSize n = 117 * (n + 8) := by
  unfold PCGen.tauSize
  rw [explicitABSRWGen_inLen, explicitABSRWGen_outLen, explicitABSRWGen_gates_length]
  omega

/-- Every member of `explicitABSRWGen` is well-formed (`WellFormed`). -/
theorem explicitABSRWGen_wf (n : Nat) : (explicitABSRWGen.circ n).WellFormed :=
  nwXorCircuit_wf 8 (explicitExpanderMat (n + 8))
    (explicitExpanderMat_exactRowWeight (n + 8) (by omega))

/-- Every member of `explicitABSRWGen` is oracle-free (`IsPure`). -/
theorem explicitABSRWGen_pure (n : Nat) : (explicitABSRWGen.circ n).IsPure :=
  nwXorCircuit_pure 8 (explicitExpanderMat (n + 8))

/-- `explicitABSRWGen` has linear (hence polynomial) circuit size (`PCGen.PolySize`). -/
theorem explicitABSRWGen_polySize : explicitABSRWGen.PolySize := by
  refine ⟨57, 1, fun n => ?_⟩
  rw [explicitABSRWGen_gates_length, explicitABSRWGen_outLen, Nat.pow_one]
  omega

/-- Auxiliary seed length `k(n) = 2 * (Nat.sqrt (n + 64) + 2) + 1` supplying enough distinct
quadratic monomial pairs `k * (k - 1) / 2 ≥ 2 * (n + 64)` while maintaining strict stretch
`(n + 64) + k < 2 * (n + 64)`. -/
def nonlinearAuxLen (n : Nat) : Nat :=
  2 * (Nat.sqrt (n + 64) + 2) + 1

/-- `nonlinearAuxLen n` supplies at least `2 * (n + 64)` distinct quadratic pairs. -/
theorem nonlinearAuxLen_pairs_ok (n : Nat) :
    2 * (2 * (n + 64)) ≤ nonlinearAuxLen n * (nonlinearAuxLen n - 1) := by
  let s := Nat.sqrt (n + 64)
  have hlt : n + 64 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (n + 64)
  dsimp only [nonlinearAuxLen]
  change 2 * (2 * (n + 64)) ≤ (2 * (s + 2) + 1) * (2 * (s + 2) + 1 - 1)
  have hsub : 2 * (s + 2) + 1 - 1 = 2 * (s + 2) := Nat.add_sub_cancel _ 1
  rw [hsub]
  nlinarith

/-- `nonlinearAuxLen n` is strictly smaller than `n + 64`, guaranteeing strict generator stretch. -/
theorem nonlinearAuxLen_lt (n : Nat) : nonlinearAuxLen n < n + 64 := by
  let s := Nat.sqrt (n + 64)
  have hle : s * s ≤ n + 64 := Nat.sqrt_le (n + 64)
  have hs8 : 8 ≤ s := by
    have h64 : 8 * 8 ≤ n + 64 := by omega
    exact Nat.le_sqrt.mpr h64
  dsimp only [nonlinearAuxLen]
  change 2 * (s + 2) + 1 < n + 64
  nlinarith

/-- **Explicit Nonlinear Degree-`2` ABSRW Generator Family (`nonlinearABSRWGen : PCGen`):**
maps `(n + 64) + nonlinearAuxLen n` seed bits to `2 * (n + 64)` output bits via
`nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)`, combining the
`((n + 64) / 604, 2)`-boundary expander with pairwise distinct quadratic `AND` monomials. -/
def nonlinearABSRWGen : PCGen where
  circ := fun n =>
    nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
      (nonlinearAuxLen_pairs_ok n)
  stretch := fun n => by
    have hs := nwNonlinearCircuit_size 8 (explicitExpanderMat (n + 64))
      (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n)
    show (nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
        (nonlinearAuxLen_pairs_ok n)).inLen <
      (nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
        (nonlinearAuxLen_pairs_ok n)).outputs.length
    rw [hs.1, hs.2.1]
    have hlt := nonlinearAuxLen_lt n
    omega

/-- Every member of `nonlinearABSRWGen` is well-formed (`WellFormed`). -/
theorem nonlinearABSRWGen_wf (n : Nat) : (nonlinearABSRWGen.circ n).WellFormed :=
  nwNonlinearCircuit_wf 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
    (nonlinearAuxLen_pairs_ok n) (explicitExpanderMat_exactRowWeight (n + 64) (by omega))

/-- Every member of `nonlinearABSRWGen` is oracle-free (`IsPure`). -/
theorem nonlinearABSRWGen_pure (n : Nat) : (nonlinearABSRWGen.circ n).IsPure :=
  nwNonlinearCircuit_pure 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
    (nonlinearAuxLen_pairs_ok n)

/-- Gate count of `nonlinearABSRWGen.circ n` is `134 * (n + 64)`. -/
theorem nonlinearABSRWGen_gates_length (n : Nat) :
    (nonlinearABSRWGen.circ n).gates.length = 134 * (n + 64) := by
  have hs := (nwNonlinearCircuit_size 8 (explicitExpanderMat (n + 64))
    (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n)).2.2
  have hg : (xorAndCircuit 8).gates.length = 67 := by decide
  change (nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
    (nonlinearAuxLen_pairs_ok n)).gates.length = 134 * (n + 64)
  rw [hs, hg]; ring

/-- Upper bound `nonlinearABSRWGen.tauSize n ≤ 138 * (n + 64)`. -/
theorem nonlinearABSRWGen_tauSize_le (n : Nat) :
    nonlinearABSRWGen.tauSize n ≤ 138 * (n + 64) := by
  unfold PCGen.tauSize
  have hs := nwNonlinearCircuit_size 8 (explicitExpanderMat (n + 64))
    (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n)
  have hg := nonlinearABSRWGen_gates_length n
  have hk := nonlinearAuxLen_lt n
  change (nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
      (nonlinearAuxLen_pairs_ok n)).inLen +
    (nonlinearABSRWGen.circ n).gates.length +
    (nwNonlinearCircuit 8 (explicitExpanderMat (n + 64)) (nonlinearAuxLen n)
      (nonlinearAuxLen_pairs_ok n)).outputs.length ≤ 138 * (n + 64)
  rw [hs.1, hs.2.1, hg]
  omega

/-- `nonlinearABSRWGen` has linear (hence polynomial) circuit size (`PCGen.PolySize`). -/
theorem nonlinearABSRWGen_polySize : nonlinearABSRWGen.PolySize := by
  refine ⟨67, 1, fun n => ?_⟩
  have hs := (nwNonlinearCircuit_size 8 (explicitExpanderMat (n + 64))
    (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n)).2.1
  rw [nonlinearABSRWGen_gates_length]
  change 134 * (n + 64) ≤ 67 * ((nwNonlinearCircuit 8 (explicitExpanderMat (n + 64))
    (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n)).outputs.length + 1) ^ 1
  rw [hs, Nat.pow_one]
  omega

/-- **Unconditional Immunity of `nonlinearABSRWGen` Against `𝔽₂`-Linear Parity-Sum Witnesses:**
for every `n : Nat` and every nonempty linear combination `u : Fin (2 * (n + 64)) → Bool`,
the parity sum of outputs `uᵀ · nonlinearABSRWGen_n(z)` is never `𝔽₂`-affine or constant. -/
theorem nonlinearABSRWGen_no_f2_linear_witness (n : Nat)
    (u : Fin (2 * (n + 64)) → Bool) (hnonzero : ∃ i₀, u i₀ = true) :
    ∀ (c : Bool) (w : Fin ((n + 64) + nonlinearAuxLen n) → Bool),
      (fun z => f2Dot u (nwNonlinearFn (explicitExpanderMat (n + 64))
        (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n) z)) ≠
      (fun z => xor c (f2Dot w z)) :=
  nwNonlinearFn_no_f2_linear_witness (explicitExpanderMat (n + 64))
    (nonlinearAuxLen n) (nonlinearAuxLen_pairs_ok n) u hnonzero

/-! ## Section 4: Stretching `PHP`-Gadget Proof-Complexity Generator (`phpGenCircuit`, `phpPCGen`) -/

/-- 4-gate `OR` gadget `p ∨ q = ¬(¬p ∧ ¬q)` appended at gate offset `L`. -/
def or2Gates (p q L : Nat) : List OracleCircuit.Gate :=
  [.neg p, .neg q, .conj L (L + 1), .neg (L + 2)]

/-- `or2Gates p q L` has exactly `4` gates. -/
@[simp] theorem or2Gates_length (p q L : Nat) : (or2Gates p q L).length = 4 := rfl

/-- Evaluation of `or2Gates p q acc.length` computes `lookup acc p || lookup acc q`. -/
theorem evalGates_or2Gates (x acc : Word) {p q : Nat} (_hp : p < acc.length) (hq : q < acc.length) :
    let L := acc.length
    lookup (evalGates emptyOracle x (or2Gates p q L) acc) (L + 3) =
      (lookup acc p || lookup acc q) := by
  intro L
  let vp := lookup acc p
  let vq := lookup acc q
  let w1 := acc ++ [!vp]
  let w2 := w1 ++ [!vq]
  let w3 := w2 ++ [!vp && !vq]
  let w4 := w3 ++ [!(!vp && !vq)]
  have hl1 : w1.length = L + 1 := by simp [w1, L]
  have hl2 : w2.length = L + 2 := by simp [w2, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, hl2]
  have hstep : ∀ (w : Word) (b : Bool) (k : Nat), k < w.length → lookup (w ++ [b]) k = lookup w k :=
    fun w b k hk => lookup_append_left_lt hk
  have hlast : ∀ (w : Word) (b : Bool), lookup (w ++ [b]) w.length = b :=
    fun w b => lookup_append_singleton_eq rfl
  have hq1 : lookup w1 q = vq := hstep acc (!vp) q hq
  have hg0_2 : lookup w2 L = !vp := by rw [hstep w1 _ L (by omega)]; exact hlast acc (!vp)
  have hg1_2 : lookup w2 (L + 1) = !vq := by rw [← hl1]; exact hlast w1 (!vq)
  have hg2_3 : lookup w3 (L + 2) = (!vp && !vq) := by rw [← hl2]; exact hlast w2 _
  have hev : evalGates emptyOracle x (or2Gates p q L) acc = w4 := by
    dsimp only [or2Gates]
    rw [evalGates]
    change evalGates emptyOracle x [.neg q, .conj L (L + 1), .neg (L + 2)] w1 = w4
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hq1]
    change evalGates emptyOracle x [.conj L (L + 1), .neg (L + 2)] w2 = w4
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg0_2, hg1_2]
    change evalGates emptyOracle x [.neg (L + 2)] w3 = w4
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg2_3]; rfl
  rw [hev, ← hl3, hlast w3 _]
  dsimp only [vp, vq]
  cases lookup acc p <;> cases lookup acc q <;> rfl

/-- `OR`-chain computing `x_{base} ∨ x_{base + 1} ∨ ⋯ ∨ x_{base + k}` starting at gate offset `off`. -/
def orChainGates (base off : Nat) : Nat → List OracleCircuit.Gate
  | 0 => [.input base]
  | k + 1 =>
      let prev := orChainGates base off k
      prev ++ [.input (base + k + 1)] ++
        or2Gates (off + prev.length - 1) (off + prev.length) (off + prev.length + 1)

/-- Gate count of `orChainGates base off k` is `5 * k + 1`. -/
@[simp] theorem orChainGates_length (base off k : Nat) :
    (orChainGates base off k).length = 5 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [orChainGates, List.length_append, List.length_singleton, or2Gates_length, ih]; omega

/-- Prefix invariance of `orChainGates`. -/
theorem orChainGates_prefix (base off : Nat) :
    ∀ {t k : Nat} (_htk : t ≤ k) (o : Nat) (ho : o < (orChainGates base off t).length),
      let gk := orChainGates base off k
      let gt := orChainGates base off t
      gk[o]'(by dsimp only [gk]; rw [orChainGates_length] at ho ⊢; omega) = gt[o]'ho
  | t, 0, htk, o, ho => by
      have ht0 : t = 0 := by omega
      subst ht0; rfl
  | t, k + 1, htk, o, ho => by
      rcases Nat.eq_or_lt_of_le htk with rfl | hlt
      · rfl
      · have hle : t ≤ k := Nat.le_of_lt_succ hlt
        have ho' : o < (orChainGates base off k).length := by
          rw [orChainGates_length] at ho ⊢; omega
        simp only [orChainGates, List.append_assoc, List.getElem_append_left ho']
        exact orChainGates_prefix base off hle o ho

/-- Exact evaluation of `orChainGates base acc.length k`: computes `⋁_{j ≤ k} lookup x (base + j)`. -/
theorem evalGates_orChainGates (base : Nat) (x acc : Word) :
    ∀ (k : Nat),
      lookup (evalGates emptyOracle x (orChainGates base acc.length k) acc)
        (acc.length + 5 * k) =
      (List.range (k + 1)).any (fun j => lookup x (base + j))
  | 0 => by
      simp only [orChainGates, evalGates, OracleCircuit.Gate.eval, Nat.mul_zero, Nat.add_zero,
        List.range_succ, List.range_zero, List.any_append, List.any_nil, List.any_cons,
        Bool.false_or, Bool.or_false]
      exact lookup_append_singleton_eq rfl
  | k + 1 => by
      let prev := orChainGates base acc.length k
      let w0 := evalGates emptyOracle x prev acc
      have hplen : prev.length = 5 * k + 1 := orChainGates_length base acc.length k
      have hw0 : w0.length = acc.length + 5 * k + 1 := by
        dsimp only [w0]; rw [evalGates_length, hplen]; omega
      let w1 := w0 ++ [lookup x (base + k + 1)]
      have hw1 : w1.length = acc.length + 5 * k + 2 := by simp [w1, hw0]
      have h1 : acc.length + prev.length - 1 = acc.length + 5 * k := by omega
      have h2 : acc.length + prev.length = acc.length + 5 * k + 1 := by omega
      have h3 : acc.length + prev.length + 1 = w1.length := by omega
      have h4 : acc.length + 5 * (k + 1) = w1.length + 3 := by omega
      change lookup (evalGates emptyOracle x
        (prev ++ [.input (base + k + 1)] ++
          or2Gates (acc.length + prev.length - 1) (acc.length + prev.length)
            (acc.length + prev.length + 1)) acc) (acc.length + 5 * (k + 1)) = _
      rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append]
      have hev1 : evalGates emptyOracle x [.input (base + k + 1)] w0 = w1 := rfl
      change lookup (evalGates emptyOracle x
        (or2Gates (acc.length + prev.length - 1) (acc.length + prev.length)
          (acc.length + prev.length + 1))
        (evalGates emptyOracle x [.input (base + k + 1)] w0)) (acc.length + 5 * (k + 1)) = _
      rw [hev1, h3, h4, evalGates_or2Gates x w1 (by omega) (by omega)]
      have hL : lookup w1 (acc.length + prev.length - 1) =
          (List.range (k + 1)).any (fun j => lookup x (base + j)) := by
        rw [h1, lookup_append_left_lt (by omega)]
        exact evalGates_orChainGates base x acc k
      have hR : lookup w1 (acc.length + prev.length) = lookup x (base + k + 1) := by
        rw [h2]; dsimp only [w1]; rw [← hw0]; exact lookup_append_singleton_eq rfl
      rw [hL, hR, List.range_succ (n := k + 1), List.any_append, List.any_cons, List.any_nil,
        Bool.or_false]
      rfl

/-- Number of gates per pigeon totality block in `phpGenCircuit n` (`5 * (n - 1) + 1`). -/
def phpTotBlockLen (n : Nat) : Nat := 5 * (n - 1) + 1

/-- Totality gate blocks for the first `t` pigeons (`0 ≤ t ≤ n + 1`). -/
def phpTotGatesPrefix (n : Nat) : Nat → List OracleCircuit.Gate
  | 0 => []
  | t + 1 => phpTotGatesPrefix n t ++ orChainGates (t * n) (t * phpTotBlockLen n) (n - 1)

/-- Gate count of `phpTotGatesPrefix n t` is `t * phpTotBlockLen n`. -/
@[simp] theorem phpTotGatesPrefix_length (n t : Nat) :
    (phpTotGatesPrefix n t).length = t * phpTotBlockLen n := by
  induction t with
  | zero => simp [phpTotGatesPrefix]
  | succ t ih =>
      rw [phpTotGatesPrefix, List.length_append, ih, orChainGates_length]
      show t * phpTotBlockLen n + phpTotBlockLen n = (t + 1) * phpTotBlockLen n
      rw [Nat.succ_mul]

/-- Exact gate lookup in `phpTotGatesPrefix n t` at pigeon `i < t` and offset `r < phpTotBlockLen n`. -/
theorem phpTotGatesPrefix_getElem (n : Nat) :
    ∀ (t i r : Nat) (hi : i < t) (hr : r < phpTotBlockLen n),
      let gs := phpTotGatesPrefix n t
      let blk := orChainGates (i * n) (i * phpTotBlockLen n) (n - 1)
      gs[i * phpTotBlockLen n + r]'(by
        dsimp only [gs]; rw [phpTotGatesPrefix_length]; exact ProofComplexityGenerators.block_lt hi hr) =
      blk[r]'(by dsimp only [blk]; rw [orChainGates_length]; exact hr)
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | t + 1, i, r, hi, hr => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hl : i * phpTotBlockLen n + r < (phpTotGatesPrefix n t).length := by
          rw [phpTotGatesPrefix_length]; exact ProofComplexityGenerators.block_lt hlt hr
        dsimp only [phpTotGatesPrefix]
        rw [List.getElem_append_left hl]
        exact phpTotGatesPrefix_getElem n t i r hlt hr
      · have hge : (phpTotGatesPrefix n i).length ≤ i * phpTotBlockLen n + r := by
          rw [phpTotGatesPrefix_length]; omega
        dsimp only [phpTotGatesPrefix]
        rw [List.getElem_append_right hge]
        congr 1; rw [phpTotGatesPrefix_length]; omega

/-- All injectivity triples `(i₁, i₂, j)` with `i₁ < i₂ < n + 1` and `j < n`. -/
def phpInjPairs (n : Nat) : List (Fin (n + 1) × Fin (n + 1) × Fin n) :=
  (List.finRange (n + 1)).flatMap fun i₁ =>
    ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
      (List.finRange n).map fun j => (i₁, i₂, j)

/-- Membership characterization for `phpInjPairs n`. -/
theorem mem_phpInjPairs_iff (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    (i₁, i₂, j) ∈ phpInjPairs n ↔ i₁.val < i₂.val := by
  dsimp only [phpInjPairs]
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, c, heq⟩
    have h1 : a = i₁ := congrArg Prod.fst heq
    have h2 : b = i₂ := congrArg (fun p => p.2.1) heq
    subst h1; subst h2; exact hab
  · intro hlt
    exact ⟨i₁, i₂, hlt, j, rfl⟩

/-- Exact cardinality of `phpInjPairs n`: `2 * (phpInjPairs n).length = (n + 1) * n * n`. -/
theorem phpInjPairs_length_mul_two (n : Nat) :
    2 * (phpInjPairs n).length = (n + 1) * n * n := by
  have hfilt : ∀ (k : Nat) (a : Nat), a ≤ k →
      ((List.finRange k).filter (fun x => decide (a < x.val))).length = k - (a + 1) := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
        intro a ha
        have hstep : List.finRange (k + 1) =
            (List.finRange k).map Fin.castSucc ++ [Fin.last k] := List.finRange_succ_last
        rw [hstep, List.filter_append, List.length_append, List.filter_map, List.length_map]
        rcases Nat.eq_or_lt_of_le ha with rfl | hlt
        · have h1 : (List.finRange k).filter
              ((fun x : Fin (k + 1) => decide (k + 1 < x.val)) ∘ Fin.castSucc) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x _; simp only [Function.comp_apply, Fin.val_castSucc, decide_eq_true_eq]; omega
          rw [h1]
          have hnk : ¬(k + 1 < k) := by omega
          simp only [List.length_nil, List.filter_cons, Fin.val_last, decide_eq_false hnk,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil]
          omega
        · have hka : a ≤ k := Nat.le_of_lt_succ hlt
          rw [show ((fun x : Fin (k + 1) => decide (a < x.val)) ∘ Fin.castSucc) =
              (fun x : Fin k => decide (a < x.val)) from rfl, ih a hka]
          by_cases hak : a < k
          · simp only [List.filter_cons, Fin.val_last, decide_eq_true hak, ↓reduceIte,
              List.filter_nil, List.length_singleton]; omega
          · have hke : a = k := by omega
            subst hke
            simp only [List.filter_cons, Fin.val_last, Nat.lt_irrefl, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil]; omega
  have hsum : ∀ m : Nat, 2 * ((List.finRange (m + 1)).map (fun i => m - i.val)).sum = (m + 1) * m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        have hstep : List.finRange (m + 2) =
            (0 : Fin (m + 2)) :: (List.finRange (m + 1)).map Fin.succ := List.finRange_succ
        rw [hstep, List.map_cons, List.sum_cons, List.map_map]
        have heq : ((fun i : Fin (m + 2) => m + 1 - i.val) ∘ Fin.succ) =
            (fun i : Fin (m + 1) => m - i.val) := by
          funext i; simp only [Function.comp_apply, Fin.val_succ]; omega
        rw [heq]; simp only [Fin.val_zero, Nat.sub_zero, Nat.mul_add, ih]
        ring
  have hlen : (phpInjPairs n).length =
      ((List.finRange (n + 1)).map (fun i => n - i.val)).sum * n := by
    dsimp only [phpInjPairs]
    rw [List.length_flatMap]
    have h1 : (List.finRange (n + 1)).map (fun i₁ =>
        (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
          (List.finRange n).map fun j => (i₁, i₂, j)).length) =
        (List.finRange (n + 1)).map (fun i₁ => (n - i₁.val) * n) := by
      refine List.map_congr_left fun i₁ _ => ?_
      rw [List.length_flatMap]
      have hconst : ∀ (l : List (Fin (n + 1))),
          (l.map fun i₂ => ((List.finRange n).map fun j => (i₁, i₂, j)).length).sum =
            l.length * n := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx => simp [ihx, Nat.succ_mul]; omega
      rw [hconst, hfilt (n + 1) i₁.val (Nat.le_of_lt i₁.isLt)]
      have : n + 1 - (i₁.val + 1) = n - i₁.val := by omega
      rw [this]
    rw [h1]
    have hmul : ∀ l : List Nat, (l.map (· * n)).sum = l.sum * n := by
      intro l; induction l with
      | nil => simp
      | cons x xs ihx => simp [ihx, Nat.add_mul]
    have hmap2 : ((List.finRange (n + 1)).map (fun i : Fin (n + 1) => n - i.val)).map (· * n) =
        (List.finRange (n + 1)).map (fun i₁ => (n - i₁.val) * n) := List.map_map
    rw [← hmap2, hmul]
  rw [hlen, ← Nat.mul_assoc, hsum n]

/-- 4-gate injectivity block computing `¬(x_{i₁, j} ∧ x_{i₂, j})` at gate offset `off`. -/
def phpInjBlockGates (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) (off : Nat) :
    List OracleCircuit.Gate :=
  [.input (phpVar n i₁ j).val, .input (phpVar n i₂ j).val, .conj off (off + 1), .neg (off + 2)]

/-- Gate list for a list of injectivity pairs starting at gate offset `baseOff + 4 * k`. -/
def phpInjGatesAux (n baseOff : Nat) :
    Nat → List (Fin (n + 1) × Fin (n + 1) × Fin n) → List OracleCircuit.Gate
  | _, [] => []
  | k, (i₁, i₂, j) :: rest =>
      phpInjBlockGates n i₁ i₂ j (baseOff + 4 * k) ++ phpInjGatesAux n baseOff (k + 1) rest

/-- Gate count of `phpInjGatesAux` is `4 * ps.length`. -/
@[simp] theorem phpInjGatesAux_length (n baseOff k : Nat)
    (ps : List (Fin (n + 1) × Fin (n + 1) × Fin n)) :
    (phpInjGatesAux n baseOff k ps).length = 4 * ps.length := by
  induction ps generalizing k with
  | nil => simp [phpInjGatesAux]
  | cons p ps ih =>
      rcases p with ⟨i₁, i₂, j⟩
      simp only [phpInjGatesAux, phpInjBlockGates, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega

/-- Exact gate lookup inside `phpInjGatesAux`. -/
theorem phpInjGatesAux_getElem (n baseOff : Nat) :
    ∀ (k : Nat) (ps : List (Fin (n + 1) × Fin (n + 1) × Fin n)) (idx r : Nat)
      (hidx : idx < ps.length) (hr : r < 4),
      let gs := phpInjGatesAux n baseOff k ps
      let p := ps[idx]'hidx
      let blk := phpInjBlockGates n p.1 p.2.1 p.2.2 (baseOff + 4 * (k + idx))
      gs[4 * idx + r]'(by dsimp only [gs]; rw [phpInjGatesAux_length]; omega) =
      blk[r]'(by simp [blk, phpInjBlockGates]; omega)
  | _, [], _, _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | k, (i₁, i₂, j) :: ps, 0, r, _, hr => by
      dsimp only [phpInjGatesAux]
      rw [List.getElem_append_left (by simp [phpInjBlockGates]; omega)]
      simp [Nat.add_zero]
  | k, (i₁, i₂, j) :: ps, idx + 1, r, hidx, hr => by
      dsimp only [phpInjGatesAux]
      rw [List.getElem_append_right (by simp [phpInjBlockGates]; omega)]
      have hsub : 4 * (idx + 1) + r - (phpInjBlockGates n i₁ i₂ j (baseOff + 4 * k)).length =
          4 * idx + r := by simp [phpInjBlockGates]; omega
      have hidx' : idx < ps.length := Nat.lt_of_succ_lt_succ hidx
      have ih := phpInjGatesAux_getElem n baseOff (k + 1) ps idx r hidx' hr
      have harith : k + 1 + idx = k + (idx + 1) := by omega
      simp only [hsub, List.getElem_cons_succ, harith] at ih ⊢
      exact ih

/-- **Explicit Stretching `PHP`-Gadget Multi-Output Circuit (`phpGenCircuit n`):**
maps `((n + 1) * n)` Boolean variables to `(n + 1)` pigeon totality outputs followed by
`n * C(n + 1, 2)` hole injectivity outputs. -/
def phpGenCircuit (n : Nat) : MultiOutputCircuit where
  inLen := (n + 1) * n
  gates := phpTotGatesPrefix n (n + 1) ++
    phpInjGatesAux n ((n + 1) * phpTotBlockLen n) 0 (phpInjPairs n)
  outputs :=
    (List.range (n + 1)).map (fun i => i * phpTotBlockLen n + (phpTotBlockLen n - 1)) ++
    (List.range (phpInjPairs n).length).map (fun k => (n + 1) * phpTotBlockLen n + 4 * k + 3)

/-- All-ones target word for `phpGenCircuit n`: asserts every totality and injectivity constraint
holds simultaneously, hence lies outside `range(phpGenCircuit n)` by `phpCNF_unsat`. -/
def phpTargetWord (n : Nat) : Word :=
  List.replicate (phpGenCircuit n).outputs.length true

/-- Output count of `phpGenCircuit n` equals `(n + 1) + (phpInjPairs n).length`. -/
theorem phpGenCircuit_outputs_length (n : Nat) :
    (phpGenCircuit n).outputs.length = (n + 1) + (phpInjPairs n).length := by
  simp [phpGenCircuit]

/-- Gate count of `phpGenCircuit n` equals `(n + 1) * phpTotBlockLen n + 4 * (phpInjPairs n).length`. -/
theorem phpGenCircuit_gates_length (n : Nat) :
    (phpGenCircuit n).gates.length = (n + 1) * phpTotBlockLen n + 4 * (phpInjPairs n).length := by
  simp [phpGenCircuit]

/-- `phpGenCircuit n` is strictly stretching (`inLen < outputs.length`) for all `n ≥ 2`. -/
theorem phpGenCircuit_stretching {n : Nat} (hn : 2 ≤ n) :
    (phpGenCircuit n).inLen < (phpGenCircuit n).outputs.length := by
  rw [phpGenCircuit_outputs_length]
  change (n + 1) * n < (n + 1) + (phpInjPairs n).length
  have h2 := phpInjPairs_length_mul_two n
  have hmul : 2 * ((n + 1) * n) ≤ (n + 1) * n * n := by
    rw [Nat.mul_comm 2 ((n + 1) * n)]
    exact Nat.mul_le_mul_left ((n + 1) * n) hn
  omega

/-- `phpGenCircuit n` is oracle-free (`IsPure`) for every `n`. -/
theorem phpGenCircuit_pure (n : Nat) : (phpGenCircuit n).IsPure := by
  have hor2 : ∀ p q L g, g ∈ or2Gates p q L → isPureGate g = true := by
    intro p q L g hg
    simp only [or2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rfl
  have horc : ∀ base off k g, g ∈ orChainGates base off k → isPureGate g = true := by
    intro base off k
    induction k with
    | zero => intro g hg; obtain rfl := List.mem_singleton.mp hg; rfl
    | succ k ih =>
        intro g hg
        simp only [orChainGates, List.mem_append, List.mem_singleton] at hg
        rcases hg with (h1 | rfl) | h2
        · exact ih g h1
        · rfl
        · exact hor2 _ _ _ g h2
  have htot : ∀ t g, g ∈ phpTotGatesPrefix n t → isPureGate g = true := by
    intro t
    induction t with
    | zero => intro _ h; cases h
    | succ t ih =>
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact ih g h1
        · exact horc _ _ _ g h2
  have hinj : ∀ k ps g, g ∈ phpInjGatesAux n ((n + 1) * phpTotBlockLen n) k ps →
      isPureGate g = true := by
    intro k ps
    induction ps generalizing k with
    | nil => intro _ h; cases h
    | cons p ps ih =>
        rcases p with ⟨i₁, i₂, j⟩
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · simp only [phpInjBlockGates, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl <;> rfl
        · exact ih (k + 1) g h2
  intro g hg
  rcases List.mem_append.mp hg with h1 | h2
  · exact htot (n + 1) g h1
  · exact hinj 0 (phpInjPairs n) g h2

/-- `phpGenCircuit n` is well-formed for every `n ≥ 1`. -/
theorem phpGenCircuit_wf {n : Nat} (hn : 1 ≤ n) : (phpGenCircuit n).WellFormed := by
  have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
  have htotLen : (phpTotGatesPrefix n (n + 1)).length = (n + 1) * phpTotBlockLen n :=
    phpTotGatesPrefix_length n (n + 1)
  have horc_wf : ∀ (base off k : Nat), base + k < (n + 1) * n →
      ∀ (r : Nat) (hr : r < (orChainGates base off k).length),
        let gs := orChainGates base off k
        (gs[r]'hr).valid ((n + 1) * n) (off + r) = true := by
    intro base off k
    induction k with
    | zero =>
        intro hb r hr
        have hr0 : r = 0 := by rw [orChainGates_length] at hr; omega
        subst hr0
        simp only [orChainGates, List.getElem_cons_zero, OracleCircuit.Gate.valid,
          decide_eq_true_eq]
        omega
    | succ k ih =>
        intro hb r hr
        let prev := orChainGates base off k
        let cur := orChainGates base off (k + 1)
        have hpl : prev.length = 5 * k + 1 := orChainGates_length base off k
        by_cases h1 : r < prev.length
        · have hget : cur[r]'hr = prev[r]'h1 := by
            simp only [cur, orChainGates, prev, List.append_assoc, List.getElem_append_left h1]
          show (cur[r]'hr).valid ((n + 1) * n) (off + r) = true
          rw [hget]
          exact ih (by omega) r h1
        · by_cases h2 : r = prev.length
          · subst h2
            have hget : cur[prev.length]'hr = .input (base + k + 1) := by
              simp only [cur, orChainGates, prev, List.append_assoc,
                List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.cons_append,
                List.nil_append, List.getElem_cons_zero]
            show (cur[prev.length]'hr).valid ((n + 1) * n) (off + prev.length) = true
            rw [hget]
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]
            omega
          · have hge : (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length ≤ r := by simp; omega
            have hrem : r - (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length < 4 := by
              rw [orChainGates_length] at hr; simp [hpl] at *; omega
            let o2 := or2Gates (off + prev.length - 1) (off + prev.length) (off + prev.length + 1)
            have hget : cur[r]'hr =
                o2[r - (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length]'(by
                  dsimp only [o2]; rw [or2Gates_length]; exact hrem) := by
              simp only [cur, orChainGates, prev, o2, List.getElem_append_right hge]
            show (cur[r]'hr).valid ((n + 1) * n) (off + r) = true
            rw [hget]
            have hidx : r - (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length = 0 ∨
                r - (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length = 1 ∨
                r - (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length = 2 ∨
                r - (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length = 3 := by omega
            have hpl' : (prev ++ [OracleCircuit.Gate.input (base + k + 1)]).length = 5 * k + 2 := by
              simp [hpl]
            rcases hidx with hc | hc | hc | hc <;>
              simp only [hc, o2, or2Gates, List.getElem_cons_zero, List.getElem_cons_succ,
                OracleCircuit.Gate.valid, decide_eq_true_eq] <;> omega
  refine ⟨?_, ?_⟩
  · intro idx hi
    change ((phpGenCircuit n).gates[idx]'hi).valid ((n + 1) * n) idx = true
    by_cases hlt : idx < (n + 1) * phpTotBlockLen n
    · let totGs := phpTotGatesPrefix n (n + 1)
      have hget : (phpGenCircuit n).gates[idx]'hi = totGs[idx]'(htotLen ▸ hlt) := by
        dsimp only [phpGenCircuit, totGs]; exact List.getElem_append_left (htotLen ▸ hlt)
      rw [hget]
      let i := idx / phpTotBlockLen n
      let r := idx % phpTotBlockLen n
      have hi_lt : i < n + 1 := (Nat.div_lt_iff_lt_mul hBpos).mpr hlt
      have hr_lt : r < phpTotBlockLen n := Nat.mod_lt _ hBpos
      have hdm : i * phpTotBlockLen n + r = idx := by
        dsimp only [i, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (phpTotBlockLen n)
      have hget2 := phpTotGatesPrefix_getElem n (n + 1) i r hi_lt hr_lt
      let blk := orChainGates (i * n) (i * phpTotBlockLen n) (n - 1)
      have hget3 : totGs[idx]'(htotLen ▸ hlt) =
          blk[r]'(by dsimp only [blk]; rw [orChainGates_length]; exact hr_lt) := by
        simpa only [totGs, blk, hdm] using hget2
      rw [hget3, ← hdm]
      refine horc_wf (i * n) (i * phpTotBlockLen n) (n - 1) ?_ r _
      have hm : i * n ≤ n * n := Nat.mul_le_mul_right n (Nat.lt_succ_iff.mp hi_lt)
      rw [Nat.succ_mul]; omega
    · have hge : (phpTotGatesPrefix n (n + 1)).length ≤ idx := by omega
      let injGs := phpInjGatesAux n ((n + 1) * phpTotBlockLen n) 0 (phpInjPairs n)
      let rem := idx - (n + 1) * phpTotBlockLen n
      have hrem_lt : rem < injGs.length := by
        have hgl := phpGenCircuit_gates_length n
        dsimp only [injGs, rem]; rw [phpInjGatesAux_length]; omega
      have hget : (phpGenCircuit n).gates[idx]'hi = injGs[rem]'hrem_lt := by
        simp only [phpGenCircuit, injGs, rem, List.getElem_append_right hge, htotLen]
      rw [hget]
      let k := rem / 4
      let r := rem % 4
      have hk_lt : k < (phpInjPairs n).length := by
        have hgl := phpGenCircuit_gates_length n; omega
      have hr_lt : r < 4 := Nat.mod_lt _ (by omega)
      have hdm : 4 * k + r = rem := by dsimp only [k, r]; exact Nat.div_add_mod rem 4
      have hget2 := phpInjGatesAux_getElem n ((n + 1) * phpTotBlockLen n) 0 (phpInjPairs n) k r
        hk_lt hr_lt
      let ps := phpInjPairs n
      let p := ps[k]'hk_lt
      let iblk := phpInjBlockGates n p.1 p.2.1 p.2.2 ((n + 1) * phpTotBlockLen n + 4 * k)
      have hget3 : injGs[rem]'hrem_lt = iblk[r]'(by simp [iblk, phpInjBlockGates]; omega) := by
        simpa only [injGs, iblk, ps, p, hdm, Nat.zero_add] using hget2
      rw [hget3]
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hcases with hc | hc | hc | hc
      · simp only [hc, iblk, phpInjBlockGates, List.getElem_cons_zero, OracleCircuit.Gate.valid,
          decide_eq_true_eq]
        exact (phpVar n _ _).isLt
      · simp only [hc, iblk, phpInjBlockGates, List.getElem_cons_succ, List.getElem_cons_zero,
          OracleCircuit.Gate.valid, decide_eq_true_eq]
        exact (phpVar n _ _).isLt
      · simp only [hc, iblk, phpInjBlockGates, List.getElem_cons_succ, List.getElem_cons_zero,
          OracleCircuit.Gate.valid, decide_eq_true_eq]
        omega
      · simp only [hc, iblk, phpInjBlockGates, List.getElem_cons_succ, List.getElem_cons_zero,
          OracleCircuit.Gate.valid, decide_eq_true_eq]
        omega
  · intro o ho
    rw [phpGenCircuit_gates_length]
    rcases List.mem_append.mp ho with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      have hilt : i < n + 1 := List.mem_range.mp hi
      have hblk := ProofComplexityGenerators.block_lt hilt (Nat.sub_lt hBpos Nat.one_pos)
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h2
      have hklt : k < (phpInjPairs n).length := List.mem_range.mp hk
      omega

/-- **Exact Avoidance Soundness of `phpTargetWord n`:** for every `n ≥ 1`, `phpTargetWord n`
lies outside `range(phpGenCircuit n)` (`IsAvoidSolution (phpGenCircuit n) (phpTargetWord n)`),
because any preimage `x` would satisfy every totality and injectivity clause of `phpCNF n`. -/
theorem phpTargetWord_isAvoidSolution {n : Nat} (hn : 1 ≤ n) :
    IsAvoidSolution (phpGenCircuit n) (phpTargetWord n) := by
  refine ⟨by simp [phpTargetWord], fun x hx hev => ?_⟩
  let a : Assignment ((n + 1) * n) := wordToFinVec ((n + 1) * n) x
  have ha_val : ∀ (i : Fin (n + 1)) (j : Fin n), a (phpVar n i j) = lookup x (i.val * n + j.val) :=
    fun _ _ => rfl
  let wTot := evalGates emptyOracle x (phpTotGatesPrefix n (n + 1)) []
  have hwTot_len : wTot.length = (n + 1) * phpTotBlockLen n := by
    dsimp only [wTot]; rw [evalGates_length, List.length_nil, Nat.zero_add,
      phpTotGatesPrefix_length]
  let wAll := evalGates emptyOracle x (phpGenCircuit n).gates []
  have hwAll_eq : wAll = evalGates emptyOracle x
      (phpInjGatesAux n ((n + 1) * phpTotBlockLen n) 0 (phpInjPairs n)) wTot := by
    dsimp only [wAll, wTot, phpGenCircuit]
    exact OracleCircuit.evalGates_append emptyOracle x _ _ []
  have hpref_all : ∀ (gs : List OracleCircuit.Gate) (acc : Word) (pos : Nat),
      pos < acc.length → lookup (evalGates emptyOracle x gs acc) pos = lookup acc pos := by
    intro gs
    induction gs with
    | nil => intro _ _ _; rfl
    | cons g gs ihg =>
        intro acc pos hpos
        rw [evalGates, ihg _ pos (by simp; omega), lookup_append_left_lt hpos]
  have htot_eval : ∀ (t : Nat) (i : Nat), i < t →
      lookup (evalGates emptyOracle x (phpTotGatesPrefix n t) [])
        (i * phpTotBlockLen n + (phpTotBlockLen n - 1)) =
      (List.range n).any (fun j => lookup x (i * n + j)) := by
    intro t
    induction t with
    | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ t ih =>
        intro i hi
        dsimp only [phpTotGatesPrefix]
        rw [OracleCircuit.evalGates_append]
        have hlen_t : (evalGates emptyOracle x (phpTotGatesPrefix n t) []).length =
            t * phpTotBlockLen n := by
          rw [evalGates_length, List.length_nil, Nat.zero_add, phpTotGatesPrefix_length]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
          have hidx_lt : i * phpTotBlockLen n + (phpTotBlockLen n - 1) <
              (evalGates emptyOracle x (phpTotGatesPrefix n t) []).length := by
            rw [hlen_t]
            exact ProofComplexityGenerators.block_lt hlt (Nat.sub_lt hBpos Nat.one_pos)
          rw [hpref_all _ _ _ hidx_lt]
          exact ih i hlt
        · have hsub : phpTotBlockLen n - 1 = 5 * (n - 1) := by unfold phpTotBlockLen; omega
          rw [hsub, ← hlen_t, evalGates_orChainGates (i * n) x _ (n - 1)]
          have hn1 : n - 1 + 1 = n := by omega
          rw [hn1]
  have hinj_eval : ∀ (ps : List (Fin (n + 1) × Fin (n + 1) × Fin n)) (k : Nat) (acc : Word),
      acc.length = (n + 1) * phpTotBlockLen n + 4 * k →
      ∀ (idx : Nat) (hidx : idx < ps.length),
        lookup (evalGates emptyOracle x
            (phpInjGatesAux n ((n + 1) * phpTotBlockLen n) k ps) acc)
          ((n + 1) * phpTotBlockLen n + 4 * (k + idx) + 3) =
        !(lookup x ((phpVar n (ps[idx]'hidx).1 (ps[idx]'hidx).2.2).val) &&
          lookup x ((phpVar n (ps[idx]'hidx).2.1 (ps[idx]'hidx).2.2).val)) := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _ hidx; exact absurd hidx (Nat.not_lt_zero _)
    | cons p ps ih =>
        rcases p with ⟨i₁, i₂, j⟩
        intro k acc hacc idx hidx
        dsimp only [phpInjGatesAux]
        rw [OracleCircuit.evalGates_append]
        let v1 := lookup x (phpVar n i₁ j).val
        let v2 := lookup x (phpVar n i₂ j).val
        let off := (n + 1) * phpTotBlockLen n + 4 * k
        have hoff : acc.length = off := hacc
        let w1 := acc ++ [v1]
        let w2 := w1 ++ [v2]
        let w3 := w2 ++ [v1 && v2]
        let w4 := w3 ++ [!(v1 && v2)]
        have hl1 : w1.length = off + 1 := by simp [w1, hoff]
        have hl2 : w2.length = off + 2 := by simp [w2, hl1]
        have hl3 : w3.length = off + 3 := by simp [w3, hl2]
        have hl4 : w4.length = (n + 1) * phpTotBlockLen n + 4 * (k + 1) := by
          simp [w4, hl3, off]; omega
        have hblk : evalGates emptyOracle x (phpInjBlockGates n i₁ i₂ j off) acc = w4 := by
          dsimp only [phpInjBlockGates]
          rw [evalGates]
          change evalGates emptyOracle x
            [.input (phpVar n i₂ j).val, .conj off (off + 1), .neg (off + 2)] w1 = w4
          rw [evalGates]
          change evalGates emptyOracle x [.conj off (off + 1), .neg (off + 2)] w2 = w4
          have hlu0 : lookup w2 off = v1 := by
            rw [lookup_append_left_lt (by omega)]; dsimp only [w1]
            exact lookup_append_singleton_eq hoff
          have hlu1 : lookup w2 (off + 1) = v2 := by
            dsimp only [w2]; exact lookup_append_singleton_eq hl1
          rw [evalGates]; simp only [OracleCircuit.Gate.eval, hlu0, hlu1]
          change evalGates emptyOracle x [.neg (off + 2)] w3 = w4
          have hlu2 : lookup w3 (off + 2) = (v1 && v2) := by
            dsimp only [w3]; exact lookup_append_singleton_eq hl2
          rw [evalGates]; simp only [OracleCircuit.Gate.eval, hlu2]; rfl
        change lookup (evalGates emptyOracle x
          (phpInjGatesAux n ((n + 1) * phpTotBlockLen n) (k + 1) ps)
          (evalGates emptyOracle x (phpInjBlockGates n i₁ i₂ j off) acc)) _ = _
        rw [hblk]
        cases idx with
        | zero =>
            have hk0 : (n + 1) * phpTotBlockLen n + 4 * (k + 0) + 3 = off + 3 := by
              dsimp only [off]; omega
            rw [hk0, hpref_all _ w4 (off + 3) (by simp [w4, hl3])]
            dsimp only [w4]
            exact lookup_append_singleton_eq hl3
        | succ idx =>
            have hk1 : (n + 1) * phpTotBlockLen n + 4 * (k + (idx + 1)) + 3 =
                (n + 1) * phpTotBlockLen n + 4 * (k + 1 + idx) + 3 := by omega
            rw [hk1]
            exact ih (k + 1) w4 hl4 idx (Nat.lt_of_succ_lt_succ hidx)
  let evWord := evalMulti (phpGenCircuit n) x
  let tgtWord := phpTargetWord n
  have hsat : (phpCNF n).eval a = true := by
    rw [CNF.eval, List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      have hlt1 : i.val < evWord.length := by
        dsimp only [evWord]; rw [evalMulti_length, phpGenCircuit_outputs_length]; omega
      have hout_i : evWord[i.val]'hlt1 = true := by
        have hlt2 : i.val < tgtWord.length := by
          simp [tgtWord, phpTargetWord, phpGenCircuit_outputs_length]; omega
        have hget := congrArg (fun l => l[i.val]?) hev
        change evWord[i.val]? = tgtWord[i.val]? at hget
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
        have hrep : tgtWord[i.val]'hlt2 = true := by simp [tgtWord, phpTargetWord]
        rw [hrep] at hget
        exact Option.some.inj hget
      have heval_i : evWord[i.val]'hlt1 =
          (List.range n).any (fun j => lookup x (i.val * n + j)) := by
        simp only [evWord, evalMulti, List.getElem_map]
        have hog : (phpGenCircuit n).outputs[i.val]'(by rw [phpGenCircuit_outputs_length]; omega) =
            i.val * phpTotBlockLen n + (phpTotBlockLen n - 1) := by
          have hltL : i.val < ((List.range (n + 1)).map
              (fun j => j * phpTotBlockLen n + (phpTotBlockLen n - 1))).length := by
            simp [i.isLt]
          simp only [phpGenCircuit]
          rw [List.getElem_append_left hltL, List.getElem_map, List.getElem_range]
        rw [hog]
        change lookup wAll (i.val * phpTotBlockLen n + (phpTotBlockLen n - 1)) = _
        have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
        rw [hwAll_eq, hpref_all _ wTot _ (by
          rw [hwTot_len]; exact ProofComplexityGenerators.block_lt i.isLt (Nat.sub_lt hBpos Nat.one_pos))]
        exact htot_eval (n + 1) i.val i.isLt
      rw [heval_i, List.any_eq_true] at hout_i
      obtain ⟨j, hj, hxj⟩ := hout_i
      have hjlt : j < n := List.mem_range.mp hj
      rw [Clause.eval, List.any_eq_true]
      refine ⟨⟨phpVar n i ⟨j, hjlt⟩, true⟩,
        List.mem_map.mpr ⟨⟨j, hjlt⟩, List.mem_finRange _, rfl⟩, ?_⟩
      simp only [Lit.eval, beq_true, ha_val i ⟨j, hjlt⟩, hxj]
    · obtain ⟨i₁, _, hrest1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, hi₂, hrest2⟩ := List.mem_flatMap.mp hrest1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrest2
      have hlt12 : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
      have hmem : (i₁, i₂, j) ∈ phpInjPairs n := (mem_phpInjPairs_iff n i₁ i₂ j).mpr hlt12
      obtain ⟨idx, hidx, heq_p⟩ := List.getElem_of_mem hmem
      let pos := (n + 1) + idx
      have hlt_pos : pos < evWord.length := by
        dsimp only [evWord]; rw [evalMulti_length, phpGenCircuit_outputs_length]; omega
      have hout_p : evWord[pos]'hlt_pos = true := by
        have hlt2 : pos < tgtWord.length := by
          simp [tgtWord, phpTargetWord, phpGenCircuit_outputs_length]; omega
        have hget := congrArg (fun l => l[pos]?) hev
        change evWord[pos]? = tgtWord[pos]? at hget
        rw [List.getElem?_eq_getElem hlt_pos, List.getElem?_eq_getElem hlt2] at hget
        have hrep : tgtWord[pos]'hlt2 = true := by simp [tgtWord, phpTargetWord]
        rw [hrep] at hget
        exact Option.some.inj hget
      have heval_p : evWord[pos]'hlt_pos =
          !(lookup x (phpVar n i₁ j).val && lookup x (phpVar n i₂ j).val) := by
        simp only [evWord, evalMulti, List.getElem_map]
        have hog : (phpGenCircuit n).outputs[pos]'(by rw [phpGenCircuit_outputs_length]; omega) =
            (n + 1) * phpTotBlockLen n + 4 * idx + 3 := by
          have hgeL : ((List.range (n + 1)).map
              (fun j => j * phpTotBlockLen n + (phpTotBlockLen n - 1))).length ≤ pos := by
            simp [pos]
          simp only [phpGenCircuit]
          rw [List.getElem_append_right hgeL, List.getElem_map, List.getElem_range]
          simp [pos]
        rw [hog]
        change lookup wAll ((n + 1) * phpTotBlockLen n + 4 * idx + 3) = _
        rw [hwAll_eq]
        have hje := hinj_eval (phpInjPairs n) 0 wTot (by rw [hwTot_len]; omega) idx hidx
        rw [Nat.zero_add, heq_p] at hje
        exact hje
      rw [heval_p] at hout_p
      dsimp only [phpInjectivityClause, Clause.eval, Lit.eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false, ha_val i₁ j, ha_val i₂ j]
      have hv1 : (phpVar n i₁ j).val = i₁.val * n + j.val := rfl
      have hv2 : (phpVar n i₂ j).val = i₂.val * n + j.val := rfl
      rw [hv1, hv2] at hout_p
      cases h1 : lookup x (i₁.val * n + j.val) <;> cases h2 : lookup x (i₂.val * n + j.val) <;>
        simp [h1, h2] at hout_p ⊢
  have hunsat := phpCNF_unsat n a
  rw [hsat] at hunsat
  cases hunsat

/-- **Stretching `PHP`-Gadget Proof-Complexity Generator (`phpPCGen`):**
indexed by `n ↦ phpGenCircuit (n + 2)` so `inLen < outputs.length` holds for every `n : Nat`. -/
def phpPCGen : PCGen where
  circ := fun n => phpGenCircuit (n + 2)
  stretch := fun n => phpGenCircuit_stretching (by omega)

/-- Every member of `phpPCGen` is well-formed (`WellFormed`). -/
theorem phpPCGen_wf (n : Nat) : (phpPCGen.circ n).WellFormed :=
  phpGenCircuit_wf (by omega)

/-- Every member of `phpPCGen` is oracle-free (`IsPure`). -/
theorem phpPCGen_pure (n : Nat) : (phpPCGen.circ n).IsPure :=
  phpGenCircuit_pure (n + 2)

/-- `phpPCGen` has linear-in-output (hence polynomial) circuit size (`PCGen.PolySize`). -/
theorem phpPCGen_polySize : phpPCGen.PolySize := by
  refine ⟨9, 1, fun n => ?_⟩
  change (phpGenCircuit (n + 2)).gates.length ≤ 9 * ((phpGenCircuit (n + 2)).outputs.length + 1) ^ 1
  rw [phpGenCircuit_gates_length, phpGenCircuit_outputs_length, Nat.pow_one]
  have h2 : 2 * (phpInjPairs (n + 2)).length = (n + 3) * (n + 2) * (n + 2) :=
    phpInjPairs_length_mul_two (n + 2)
  have hblk : phpTotBlockLen (n + 2) = 5 * (n + 1) + 1 := rfl
  have hle : (n + 3) * (n + 2) ≤ (phpInjPairs (n + 2)).length := by
    have hm : 2 * ((n + 3) * (n + 2)) ≤ (n + 3) * (n + 2) * (n + 2) := by
      rw [Nat.mul_comm 2 _]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have htot : (n + 3) * (5 * (n + 1) + 1) ≤ 5 * ((n + 3) * (n + 2)) := by
    have : 5 * (n + 1) + 1 ≤ 5 * (n + 2) := by omega
    calc (n + 3) * (5 * (n + 1) + 1) ≤ (n + 3) * (5 * (n + 2)) := Nat.mul_le_mul_left _ this
      _ = 5 * ((n + 3) * (n + 2)) := by ring
  rw [hblk]
  change (n + 3) * (5 * (n + 1) + 1) + 4 * (phpInjPairs (n + 2)).length ≤
    9 * ((n + 3) + (phpInjPairs (n + 2)).length + 1)
  omega

/-- Upper bound `phpPCGen.tauSize n ≤ 12 * (n + 3) ^ 3`. -/
theorem phpPCGen_tauSize_le (n : Nat) :
    phpPCGen.tauSize n ≤ 12 * (n + 3) ^ 3 := by
  unfold PCGen.tauSize
  change (phpGenCircuit (n + 2)).inLen + (phpGenCircuit (n + 2)).gates.length +
    (phpGenCircuit (n + 2)).outputs.length ≤ 12 * (n + 3) ^ 3
  rw [phpGenCircuit_gates_length, phpGenCircuit_outputs_length]
  have h2 : 2 * (phpInjPairs (n + 2)).length = (n + 3) * (n + 2) * (n + 2) :=
    phpInjPairs_length_mul_two (n + 2)
  have hblk : phpTotBlockLen (n + 2) = 5 * (n + 1) + 1 := rfl
  have hpair_le : (phpInjPairs (n + 2)).length ≤ (n + 3) ^ 3 := by
    have hmul : (n + 3) * (n + 2) * (n + 2) ≤ (n + 3) ^ 3 := by
      have : (n + 3) ^ 3 = (n + 3) * (n + 3) * (n + 3) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega
  have hsq : (n + 3) * (n + 2) ≤ (n + 3) ^ 3 := by
    have : (n + 3) ^ 3 = (n + 3) * (n + 3) * (n + 3) := by ring
    rw [this]
    have h1 : (n + 3) * (n + 2) ≤ (n + 3) * (n + 3) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have htot : (n + 3) * (5 * (n + 1) + 1) ≤ 5 * (n + 3) ^ 3 := by
    have : 5 * (n + 1) + 1 ≤ 5 * (n + 2) := by omega
    calc (n + 3) * (5 * (n + 1) + 1) ≤ (n + 3) * (5 * (n + 2)) := Nat.mul_le_mul_left _ this
      _ = 5 * ((n + 3) * (n + 2)) := by ring
      _ ≤ 5 * (n + 3) ^ 3 := Nat.mul_le_mul_left 5 hsq
  have hlin : n + 3 ≤ (n + 3) ^ 3 := by
    have : (n + 3) ^ 3 = (n + 3) * ((n + 3) * (n + 3)) := by ring
    rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [hblk]; change (n + 3) * (n + 2) + ((n + 3) * (5 * (n + 1) + 1) + 4 * (phpInjPairs (n + 2)).length) +
    ((n + 3) + (phpInjPairs (n + 2)).length) ≤ 12 * (n + 3) ^ 3
  omega

/-! ## Section 5: Telescoping `(r, 1)`-Boundary Expansion for Iterated Matrix `iterMat A k` -/

/-- The `k`-round iterated constraint matrix `iterMat A k : F2Matrix (k * (2 * s)) (k * s)`
for a length-doubling matrix `A : F2Matrix (2 * s) s`: row `(t, p)` combines row `p` of `A` on
round-`t` seed variables `x_t` with `(x_{t - 1})_{p - s}` when `t > 0` and `p ≥ s`. -/
def iterMat {s : Nat} (A : F2Matrix (2 * s) s) (k : Nat) :
    F2Matrix (k * (2 * s)) (k * s) := fun row col =>
  if hs : s = 0 then false
  else
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    let t := row.val / (2 * s)
    let p := row.val % (2 * s)
    let t' := col.val / s
    let q := col.val % s
    if t = t' then A ⟨p, Nat.mod_lt _ (by omega)⟩ ⟨q, Nat.mod_lt _ hs_pos⟩
    else if t = t' + 1 ∧ p = s + q then true
    else false

/-- Every row of `iterMat A k` has Hamming weight at most `D + 1` whenever `A` has row weight `≤ D`. -/
theorem iterMat_rowWeight_le {s D : Nat} (A : F2Matrix (2 * s) s) (k : Nat)
    (hwt : HasBoundedRowWeight A D) :
    HasBoundedRowWeight (iterMat A k) (D + 1) := by
  intro row
  by_cases hs : s = 0
  · subst hs; exact absurd row.isLt (by simp)
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    let t := row.val / (2 * s)
    let p := row.val % (2 * s)
    let pFin : Fin (2 * s) := ⟨p, Nat.mod_lt _ (by omega)⟩
    have ht_lt : t < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr row.isLt
    let sameCols : List (Fin (k * s)) :=
      (rowSupport A pFin).map fun q =>
        ⟨t * s + q.val, ProofComplexityGenerators.block_lt ht_lt q.isLt⟩
    let prevCols : List (Fin (k * s)) :=
      if hp : t > 0 ∧ p ≥ s then
        [⟨(t - 1) * s + (p - s), ProofComplexityGenerators.block_lt (by omega) (by
          have := pFin.isLt; dsimp only [pFin] at this; omega)⟩]
      else []
    have hsub : ∀ col ∈ rowSupport (iterMat A k) row, col ∈ sameCols ++ prevCols := by
      intro col hcol
      rw [mem_rowSupport_iff] at hcol
      dsimp only [iterMat] at hcol
      simp only [hs, ↓reduceDIte] at hcol
      split_ifs at hcol with h1 h2
      · apply List.mem_append_left
        rw [List.mem_map]
        refine ⟨⟨col.val % s, Nat.mod_lt _ hs_pos⟩,
          (mem_rowSupport_iff A pFin _).mpr hcol, ?_⟩
        apply Fin.ext; dsimp only [t]
        rw [h1]
        have hdm := Nat.div_add_mod col.val s
        rw [Nat.mul_comm] at hdm; exact hdm
      · apply List.mem_append_right
        have h2a : row.val / (2 * s) = col.val / s + 1 := h2.1
        have h2b : row.val % (2 * s) = s + col.val % s := h2.2
        have hp1 : t > 0 := by show row.val / (2 * s) > 0; rw [h2a]; exact Nat.succ_pos _
        have hp2 : p ≥ s := by dsimp only [p]; omega
        have hp : t > 0 ∧ p ≥ s := ⟨hp1, hp2⟩
        have hprev_eq : prevCols = [⟨(t - 1) * s + (p - s), ProofComplexityGenerators.block_lt (by omega) (by
            have := pFin.isLt; dsimp only [pFin] at this; omega)⟩] := by
          dsimp only [prevCols]; split_ifs; rfl
        rw [hprev_eq, List.mem_singleton]
        apply Fin.ext; dsimp only
        have hq : col.val % s = p - s := by dsimp only [p]; omega
        have ht' : col.val / s = t - 1 := by dsimp only [t]; omega
        have hdm := Nat.div_add_mod col.val s
        rw [Nat.mul_comm, ht', hq] at hdm
        exact hdm.symm
    have hle := nodup_length_le_of_subset (rowSupport_nodup (iterMat A k) row) hsub
    have hlen_same : sameCols.length ≤ D := by
      dsimp only [sameCols]; rw [List.length_map]; exact hwt pFin
    have hlen_prev : prevCols.length ≤ 1 := by
      dsimp only [prevCols]; split_ifs <;> simp
    rw [List.length_append] at hle; omega

/-- **Telescoping `(r, 1)`-Boundary Expansion of `iterMat A k` (`iterMat_boundary_expander`):**
if `A : F2Matrix (2 * s) s` is an `(r, 2)`-unique-neighbor boundary expander, then for EVERY
iteration count `k : Nat`, the `k`-round iterated matrix `iterMat A k` is an `(r, 1)`-boundary
expander! -/
theorem iterMat_boundary_expander {s r : Nat} (A : F2Matrix (2 * s) s) (k : Nat)
    (hexp : IsBoundaryExpander A r 2) :
    IsBoundaryExpander (iterMat A k) r 1 := by
  intro I hI_nd hI_len
  rw [Nat.one_mul]
  by_cases hs : s = 0
  · subst hs
    have hI0 : I = [] := by
      cases I with
      | nil => rfl
      | cons x _ => exact absurd x.isLt (by simp)
    rw [hI0]; simp
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    let embedRow (t : Fin k) (p : Fin (2 * s)) : Fin (k * (2 * s)) :=
      ⟨t.val * (2 * s) + p.val, ProofComplexityGenerators.block_lt t.isLt p.isLt⟩
    let embedCol (t : Fin k) (q : Fin s) : Fin (k * s) :=
      ⟨t.val * s + q.val, ProofComplexityGenerators.block_lt t.isLt q.isLt⟩
    let slice (t : Fin k) : List (Fin (2 * s)) :=
      (List.finRange (2 * s)).filter fun p => decide (embedRow t p ∈ I)
    have hslice_nd : ∀ t : Fin k, (slice t).Nodup := fun t => (List.nodup_finRange _).filter _
    have hmem_slice : ∀ t p, p ∈ slice t ↔ embedRow t p ∈ I := fun t p => by
      simp only [slice, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    have hembedRow_inj : ∀ t1 p1 t2 p2, embedRow t1 p1 = embedRow t2 p2 → t1 = t2 ∧ p1 = p2 := by
      intro t1 p1 t2 p2 heq
      have hv := congrArg Fin.val heq; dsimp only [embedRow] at hv
      have hd1 : (t1.val * (2 * s) + p1.val) / (2 * s) = t1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p1.isLt, Nat.add_zero]
      have hd2 : (t2.val * (2 * s) + p2.val) / (2 * s) = t2.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p2.isLt, Nat.add_zero]
      have ht : t1 = t2 := Fin.ext (by rw [← hd1, hv, hd2])
      subst ht
      exact ⟨rfl, Fin.ext (by omega)⟩
    have hembedCol_inj : ∀ t1 q1 t2 q2, embedCol t1 q1 = embedCol t2 q2 → t1 = t2 ∧ q1 = q2 := by
      intro t1 q1 t2 q2 heq
      have hv := congrArg Fin.val heq; dsimp only [embedCol] at hv
      have hd1 : (t1.val * s + q1.val) / s = t1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt q1.isLt, Nat.add_zero]
      have hd2 : (t2.val * s + q2.val) / s = t2.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt q2.isLt, Nat.add_zero]
      have ht : t1 = t2 := Fin.ext (by rw [← hd1, hv, hd2])
      subst ht
      exact ⟨rfl, Fin.ext (by omega)⟩
    let allSlices : List (Fin (k * (2 * s))) :=
      (List.finRange k).flatMap fun t => (slice t).map (embedRow t)
    have hallSlices_nd : allSlices.Nodup := by
      dsimp only [allSlices]
      rw [List.nodup_flatMap]
      refine ⟨fun t _ => (hslice_nd t).map fun a b h => (hembedRow_inj t a t b h).2, ?_⟩
      refine (List.nodup_finRange k).imp_of_mem ?_
      intro t1 t2 _ _ hne x hx1 hx2
      obtain ⟨p1, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨p2, _, heq⟩ := List.mem_map.mp hx2
      exact hne (hembedRow_inj t2 p2 t1 p1 heq).1.symm
    have hI_eq_sum : I.length = ((List.finRange k).map fun t => (slice t).length).sum := by
      have hlen_all : allSlices.length = ((List.finRange k).map fun t => (slice t).length).sum := by
        dsimp only [allSlices]; rw [List.length_flatMap]
        congr 1; refine List.map_congr_left fun t _ => List.length_map _
      rw [← hlen_all]
      refine Nat.le_antisymm (nodup_length_le_of_subset hI_nd fun row hrow => ?_)
        (nodup_length_le_of_subset hallSlices_nd fun row hrow => ?_)
      · dsimp only [allSlices]; rw [List.mem_flatMap]
        let t : Fin k := ⟨row.val / (2 * s), (Nat.div_lt_iff_lt_mul (by omega)).mpr row.isLt⟩
        let p : Fin (2 * s) := ⟨row.val % (2 * s), Nat.mod_lt _ (by omega)⟩
        have hdm : embedRow t p = row := by
          apply Fin.ext; dsimp only [embedRow, t, p]
          rw [Nat.mul_comm]; exact Nat.div_add_mod row.val (2 * s)
        exact ⟨t, List.mem_finRange t, List.mem_map.mpr
          ⟨p, (hmem_slice t p).mpr (hdm.symm ▸ hrow), hdm⟩⟩
      · dsimp only [allSlices] at hrow
        obtain ⟨t, _, hmt⟩ := List.mem_flatMap.mp hrow
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmt
        exact (hmem_slice t p).mp hp
    let good (t : Fin k) : List (Fin s) :=
      (uniqueNeighbors A (slice t)).filter fun q =>
        if ht : t.val + 1 < k then
          decide ((⟨s + q.val, by omega⟩ : Fin (2 * s)) ∉ slice ⟨t.val + 1, ht⟩)
        else true
    have hgood_nd : ∀ t : Fin k, (good t).Nodup := fun t =>
      ((List.nodup_finRange s).filter _).filter _
    have hgood_bound : ∀ t : Fin k,
        (uniqueNeighbors A (slice t)).length ≤
          (good t).length + if ht : t.val + 1 < k then (slice ⟨t.val + 1, ht⟩).length else 0 := by
      intro t
      by_cases ht : t.val + 1 < k
      · simp only [ht, ↓reduceDIte]
        let bad := (uniqueNeighbors A (slice t)).filter fun q =>
          decide ((⟨s + q.val, by omega⟩ : Fin (2 * s)) ∈ slice ⟨t.val + 1, ht⟩)
        have hpart : (uniqueNeighbors A (slice t)).length = (good t).length + bad.length := by
          have hgen : ∀ (l : List (Fin s)) (p : Fin s → Bool),
              l.length = (l.filter (fun x => !p x)).length + (l.filter p).length := by
            intro l p
            induction l with
            | nil => simp
            | cons x xs ih =>
                cases hp : p x <;> simp [List.filter_cons, hp, ih] <;> omega
          have heq_g : good t = (uniqueNeighbors A (slice t)).filter (fun q =>
              !decide ((⟨s + q.val, by omega⟩ : Fin (2 * s)) ∈ slice ⟨t.val + 1, ht⟩)) := by
            dsimp only [good]; congr 1; funext q
            simp only [ht, ↓reduceDIte]
            by_cases hm : (⟨s + q.val, by omega⟩ : Fin (2 * s)) ∈ slice ⟨t.val + 1, ht⟩ <;>
              simp [hm]
          rw [heq_g]; exact hgen (uniqueNeighbors A (slice t)) _
        have hbad_le : bad.length ≤ (slice ⟨t.val + 1, ht⟩).length := by
          let f : Fin s → Fin (2 * s) := fun q => ⟨s + q.val, by omega⟩
          have hbad_nd : bad.Nodup := ((List.nodup_finRange s).filter _).filter _
          have hmap_nd : (bad.map f).Nodup := hbad_nd.map fun a b hab =>
            Fin.ext (by have := congrArg Fin.val hab; dsimp only [f] at this; omega)
          have hsub : ∀ p ∈ bad.map f, p ∈ slice ⟨t.val + 1, ht⟩ := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact of_decide_eq_true (List.mem_filter.mp hq).2
          rw [← List.length_map f]
          exact nodup_length_le_of_subset hmap_nd hsub
        omega
      · simp only [ht, ↓reduceDIte, Nat.add_zero]
        have heq : good t = uniqueNeighbors A (slice t) := by
          dsimp only [good]
          have : (fun q : Fin s => if ht' : t.val + 1 < k then
              decide ((⟨s + q.val, by omega⟩ : Fin (2 * s)) ∉ slice ⟨t.val + 1, ht'⟩)
            else true) = fun _ => true := funext fun _ => by simp only [ht, ↓reduceDIte]
          rw [this, List.filter_true]
        rw [heq]
    let allGood : List (Fin (k * s)) :=
      (List.finRange k).flatMap fun t => (good t).map (embedCol t)
    have hallGood_nd : allGood.Nodup := by
      dsimp only [allGood]
      rw [List.nodup_flatMap]
      refine ⟨fun t _ => (hgood_nd t).map fun a b h => (hembedCol_inj t a t b h).2, ?_⟩
      refine (List.nodup_finRange k).imp_of_mem ?_
      intro t1 t2 _ _ hne col h1 h2
      obtain ⟨q1, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨q2, _, heq⟩ := List.mem_map.mp h2
      exact hne (hembedCol_inj t2 q2 t1 q1 heq).1.symm
    have hallGood_sub : ∀ col ∈ allGood, col ∈ uniqueNeighbors (iterMat A k) I := by
      intro col hcol
      dsimp only [allGood] at hcol
      obtain ⟨t, _, hmt⟩ := List.mem_flatMap.mp hcol
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmt
      obtain ⟨hq_uniq, hq_ok⟩ := List.mem_filter.mp hq
      have hdegA : colDegIn A (slice t) q = 1 :=
        of_decide_eq_true (List.mem_filter.mp hq_uniq).2
      have hcol_div : (embedCol t q).val / s = t.val := by
        dsimp only [embedCol]
        rw [Nat.mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
      have hcol_mod : (embedCol t q).val % s = q.val := by
        dsimp only [embedCol]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
      have hfiltA_eq : ∃ p₀ : Fin (2 * s),
          (slice t).filter (fun p => A p q) = [p₀] := by
        dsimp only [colDegIn] at hdegA
        cases hf : (slice t).filter (fun p => A p q) with
        | nil => rw [hf] at hdegA; cases hdegA
        | cons p₀ rest =>
            cases rest with
            | nil => exact ⟨p₀, rfl⟩
            | cons _ _ => rw [hf] at hdegA; simp at hdegA
      obtain ⟨p₀, hp₀_filt⟩ := hfiltA_eq
      have hp₀_mem : p₀ ∈ (slice t).filter (fun p => A p q) := by rw [hp₀_filt]; exact List.mem_cons_self
      obtain ⟨hp₀_sl, hp₀_A⟩ := List.mem_filter.mp hp₀_mem
      have hp₀_uniq : ∀ p ∈ slice t, A p q = true → p = p₀ := by
        intro p hp hA
        have hm : p ∈ (slice t).filter (fun p => A p q) := List.mem_filter.mpr ⟨hp, hA⟩
        rw [hp₀_filt, List.mem_singleton] at hm; exact hm
      have hfiltI_len : (I.filter fun row => iterMat A k row (embedCol t q)).length = 1 := by
        have hnd_f : (I.filter fun row => iterMat A k row (embedCol t q)).Nodup := hI_nd.filter _
        refine Nat.le_antisymm ?_ ?_
        · have hsub1 : ∀ row ∈ I.filter (fun row => iterMat A k row (embedCol t q)),
              row ∈ [embedRow t p₀] := by
            intro row hrow
            obtain ⟨hrowI, hM⟩ := List.mem_filter.mp hrow
            rw [List.mem_singleton]
            dsimp only [iterMat] at hM
            simp only [hs, ↓reduceDIte, hcol_div, hcol_mod] at hM
            let tr := row.val / (2 * s)
            let pr := row.val % (2 * s)
            have htr_lt : tr < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr row.isLt
            have hpr_lt : pr < 2 * s := Nat.mod_lt _ (by omega)
            have hrow_eq : row = embedRow ⟨tr, htr_lt⟩ ⟨pr, hpr_lt⟩ := by
              apply Fin.ext; dsimp only [embedRow, tr, pr]
              have hdm := Nat.div_add_mod row.val (2 * s)
              rw [Nat.mul_comm] at hdm; exact hdm.symm
            split_ifs at hM with h1 h2
            · have ht_eq : (⟨tr, htr_lt⟩ : Fin k) = t := Fin.ext h1
              have hp_sl : ⟨pr, hpr_lt⟩ ∈ slice t := by
                rw [hmem_slice]
                have : embedRow t ⟨pr, hpr_lt⟩ = row := by rw [← ht_eq]; exact hrow_eq.symm
                exact this.symm ▸ hrowI
              have hp_eq := hp₀_uniq ⟨pr, hpr_lt⟩ hp_sl hM
              rw [hrow_eq, ht_eq, hp_eq]
            · exfalso
              have ht1 : t.val + 1 < k := by omega
              simp only [ht1, ↓reduceDIte] at hq_ok
              apply of_decide_eq_true hq_ok
              rw [hmem_slice]
              have he : embedRow ⟨t.val + 1, ht1⟩ ⟨s + q.val, by omega⟩ = row := by
                apply Fin.ext; dsimp only [embedRow]
                have htr_eq : row.val / (2 * s) = t.val + 1 := h2.1
                have hpr_eq : row.val % (2 * s) = s + q.val := h2.2
                have hdm := Nat.div_add_mod row.val (2 * s)
                rw [Nat.mul_comm, htr_eq, hpr_eq] at hdm; exact hdm
              exact he.symm ▸ hrowI
          exact nodup_length_le_of_subset hnd_f hsub1
        · have hmem1 : embedRow t p₀ ∈ I.filter (fun row => iterMat A k row (embedCol t q)) := by
            rw [List.mem_filter]
            refine ⟨(hmem_slice t p₀).mp hp₀_sl, ?_⟩
            have hr_div : (embedRow t p₀).val / (2 * s) = t.val := by
              dsimp only [embedRow]
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p₀.isLt, Nat.add_zero]
            have hr_mod : (embedRow t p₀).val % (2 * s) = p₀.val := by
              dsimp only [embedRow]
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₀.isLt]
            dsimp only [iterMat]
            simp only [hs, ↓reduceDIte, hr_div, hr_mod, hcol_div, hcol_mod, ↓reduceIte]
            exact hp₀_A
          have hpos : 0 < (I.filter fun row => iterMat A k row (embedCol t q)).length :=
            List.length_pos_of_mem hmem1
          omega
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hfiltI_len⟩
    have hallGood_le : allGood.length ≤ (uniqueNeighbors (iterMat A k) I).length :=
      nodup_length_le_of_subset hallGood_nd hallGood_sub
    have hallGood_len : allGood.length = ((List.finRange k).map fun t => (good t).length).sum := by
      dsimp only [allGood]; rw [List.length_flatMap]
      congr 1; refine List.map_congr_left fun t _ => List.length_map _
    have hsum_le_of_pw : ∀ (l : List (Fin k)) (f g : Fin k → Nat),
        (∀ t ∈ l, f t ≤ g t) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hfg x List.mem_cons_self
          have h2 := ih fun y hy => hfg y (List.mem_cons_of_mem x hy)
          omega
    have hsum_add : ∀ (l : List (Fin k)) (f g : Fin k → Nat),
        (l.map fun t => f t + g t).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hsum_mul : ∀ (l : List (Fin k)) (c : Nat) (f : Fin k → Nat),
        (l.map fun t => c * f t).sum = c * (l.map f).sum := by
      intro l c f
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    have hmem_le_sum : ∀ (l : List (Fin k)) (f : Fin k → Nat) (t : Fin k),
        t ∈ l → f t ≤ (l.map f).sum := by
      intro l f t ht
      induction l with
      | nil => cases ht
      | cons x xs ih =>
          rcases List.mem_cons.mp ht with rfl | htail
          · simp
          · simp only [List.map_cons, List.sum_cons]; have := ih htail; omega
    have hexp_sum : 2 * I.length ≤
        allGood.length +
        ((List.finRange k).map fun t =>
          if ht : t.val + 1 < k then (slice ⟨t.val + 1, ht⟩).length else 0).sum := by
      rw [hI_eq_sum, hallGood_len, ← hsum_mul, ← hsum_add]
      refine hsum_le_of_pw (List.finRange k) _ _ fun t ht => ?_
      have hst_le : (slice t).length ≤ r :=
        Nat.le_trans (hmem_le_sum (List.finRange k) (fun u => (slice u).length) t ht)
          (hI_eq_sum ▸ hI_len)
      exact Nat.le_trans (hexp (slice t) (hslice_nd t) hst_le) (hgood_bound t)
    have hshift_le : ((List.finRange k).map fun t =>
        if ht : t.val + 1 < k then (slice ⟨t.val + 1, ht⟩).length else 0).sum ≤ I.length := by
      rw [hI_eq_sum]
      cases k with
      | zero => simp
      | succ k' =>
          have hL : ((List.finRange (k' + 1)).map fun t =>
              if ht : t.val + 1 < k' + 1 then (slice ⟨t.val + 1, ht⟩).length else 0).sum =
              ((List.finRange k').map fun u => (slice u.succ).length).sum := by
            rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
            have hlast : ¬((Fin.last k').val + 1 < k' + 1) := by simp
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlast, ↓reduceDIte,
              Nat.add_zero]
            congr 1
            refine List.map_congr_left fun u _ => ?_
            have hu : (Fin.castSucc u).val + 1 < k' + 1 := by simp
            simp only [Function.comp_apply, hu, ↓reduceDIte]
            exact congrArg (fun t => (slice t).length) (Fin.ext rfl)
          have hR : ((List.finRange (k' + 1)).map fun t => (slice t).length).sum =
              (slice 0).length + ((List.finRange k').map fun u => (slice u.succ).length).sum := by
            rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
          rw [hL, hR]; omega
    omega

/-! ## Section 6: `nwCircuit` Gate Indexing Helpers -/

/-- Exact gate lookup in `nwGates ℓ S C k` at block `i < k` and offset `o < C.gates.length`. -/
theorem nwGates_getElem {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) :
    ∀ (k : Nat), k ≤ m → ∀ (i o : Nat) (hi : i < k) (ho : o < C.gates.length),
      let gs := nwGates ℓ S C k
      gs[i * C.gates.length + o]'(by
        dsimp only [gs]; rw [nwGates_length]; exact ProofComplexityGenerators.block_lt hi ho) =
      relocGate (nwInputMap ℓ S i) (i * C.gates.length) (C.gates[o]'ho)
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, o, hi, ho => by
      have hlen_k : (nwGates ℓ S C k).length = k * C.gates.length := nwGates_length ℓ S C k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | heq
      · have hlt : i * C.gates.length + o < (nwGates ℓ S C k).length := by
          rw [hlen_k]; exact ProofComplexityGenerators.block_lt hilt ho
        dsimp only [nwGates]
        rw [List.getElem_append_left hlt]
        exact nwGates_getElem ℓ S C k (Nat.le_of_lt hk) i o hilt ho
      · subst heq
        have hge : (nwGates ℓ S C i).length ≤ i * C.gates.length + o := by rw [hlen_k]; omega
        dsimp only [nwGates]
        rw [List.getElem_append_right hge]
        simp only [hlen_k, Nat.add_sub_cancel_left, List.getElem_map]

/-- Total variable count of `tauCNF (nwCircuit ℓ S C) b`. -/
abbrev nwTauVars {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit) :
    Nat :=
  (nwCircuit ℓ S C).inLen + (nwCircuit ℓ S C).gates.length

/-- Variable count of `tauCNF (nwCircuit ℓ S C) b` equals `d + m * C.gates.length`. -/
theorem nwTauVars_eq {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) : nwTauVars ℓ S C = d + m * C.gates.length := by
  dsimp only [nwTauVars]
  rw [(nwGen_circuit_size_poly ℓ S C).1, (nwGen_circuit_size_poly ℓ S C).2.2]

/-- Gate variable index for block `i < m` and offset `o < C.gates.length` in `nwTauVars`. -/
def nwGateVar {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit)
    (i : Fin m) (o : Nat) (ho : o < C.gates.length) : Fin (nwTauVars ℓ S C) :=
  ⟨d + (i.val * C.gates.length + o), by
    rw [nwTauVars_eq]
    have := ProofComplexityGenerators.block_lt i.isLt ho
    omega⟩

end PNP.ABSRWGenerator
