/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import PNP.BoundedDepthFregeAndInterpolation
import PNP.PudlakRealMonotoneCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.PudlakCuttingPlanesLowerBound
import PNP.StabbingPlanesCore
import PNP.StabbingPlanesLowerBounds
import PNP.StabbingPlanesTseitinAndPHP
import PNP.DAGResolutionWidthSize
import PNP.BussFregePHPPolyProof
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingAndSeparations
import PNP.TreeCPCommunicationCore
import PNP.TC0FregeParitySim
import PNP.DisjunctiveCuttingPlanesCore
import PNP.ResCPFeasibleInterpolationCore

/-!
# Exponential Lower Bounds & Strict Separations for Disjunctive Cutting Planes `R(CP)`

This module establishes unconditional exponential lower bounds and strict polynomial-simulation
separations for Krajíček's Disjunctive Cutting Planes systems `R(CP)`, `R_k(CP)`, and
`Tree-R(CP)`:

1. **Bounded-Width `R_k(CP)` & `Unary-R_k(CP)` `Clique–Coloring` Lower Bounds:**
   - Proves `cliqueColoringSplitCNF_maxZLiteralsB_le_one` (`maxZLiterals .clausesB ≤ 1`),
     so both halves of `cliqueColoringSplitCNF n k` have at most one shared edge literal per
     clause.
   - Composes `rcpBoundedWidth_to_monotone_real_interpolant` and
     `unaryRCPBoundedWidth_to_monotone_real_interpolant` (`PNP.ResCPFeasibleInterpolationCore`)
     with `monotone_real_circuit_clique_coloring_exp_lb` and
     `monotone_real_circuit_clique_coloring_superpoly` (`PNP.PudlakCuttingPlanesLowerBound`) to
     obtain unconditional `2 ^ Ω_k(n ^ (1/8))` and superpolynomial lower bounds on
     `Unary-R_k(CP)` (extending up to sublinear width `k = o(n ^ (1/8) / log n)` via
     `unaryRCPBoundedWidth_sublinear_width_clique_coloring_exp_lb`) and on weight-`W` bounded
     `R_k(CP)`.

2. **Arbitrary-Weight Split-Separated `Tree-R(CP)` `Clique–Coloring` Lower Bounds:**
   - Composes `treeRCP_split_extracts_monotone_real_circuit` with Pudlák's monotone real circuit
     lower bound to prove `2 ^ t ≤ 40 * π.size` (`treeRCP_split_clique_coloring_exp_lb`) and
     superpolynomial lower bounds (`treeRCP_split_clique_coloring_superpoly`) even under arbitrary
     binary coefficient weights and unbounded clause width.

3. **`O(n^3)` Small-Weight `PHP_n` Refutations in `R_1(CP)` & Strict Hierarchy Separations:**
   - Proves a generic bit-size vs. unary-weight transfer bound `cpProofBitSize_le_unary`.
   - Constructs an explicit `O(n^3)`-step, `O(n^6)`-unary-weight Cutting Planes refutation of
     `phpCNF n` (`cp_php_poly_small_weight`), lifting via `cp_to_r1cp` to polynomial `R_1(CP)`,
     `Unary-R_1(CP)`, and `R(CP)` refutations, alongside `O(n^4)` `Tree-R(CP)` refutations via
     `sp_refutes_php_poly`.
   - Establishes `DAGRes ≤_p Unary-R_1(CP)` (`r1cp_unary_p_simulates_dagRes`,
     `r1cp_bit_p_simulates_dagRes`, `r1cp_line_p_simulates_dagRes`) and composes with the
     `2 ^ Ω(n ^ (1/125))` `PHP_n` lower bounds for `DAGRes` and `Res(k)` (`k`-DNF Resolution) to
     prove strict separations `DAGRes ⊊_p R_1(CP)`, `Res(1) ⊊_p R_1(CP)`, `DAGRes ⊊_p Tree-R(CP)`,
     `DAGRes ⊊_p R(CP)`, and `Res(k) ⊊_p R(CP)`, as well as `¬ PSimulates (resKSystem k) R_1(CP)`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResCPExponentialLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const intSum_comm
  intSum_congr intSum_nonneg)
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.StabbingPlanes
open PNP.BussFregePHP
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.TreeCPCommunicationCore
open PNP.DisjunctiveCuttingPlanes
open PNP.ResCPFeasibleInterpolationCore

/-! ## Section 1: Bounded-Width `R_k(CP)` & `Unary-R_k(CP)` Lower Bounds on `Clique–Coloring` -/

private theorem zVarsOfClause_eq_nil_of_lt {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hlt : ∀ lt ∈ c, lt.var.val < nA + nB) :
    zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c = [] := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      have h1 : ¬ (nA + nB ≤ lt.var.val) := Nat.not_le_of_lt (hlt lt List.mem_cons_self)
      dsimp only [zVarsOfClause]
      simp only [h1, ↓reduceDIte]
      exact ih fun x hx => hlt x (List.mem_cons_of_mem _ hx)

/-- Every clause in the coloring half `(cliqueColoringSplitCNF n k).clausesB` contains at most one
shared edge variable `z`. -/
theorem cliqueColoringSplitCNF_maxZLiteralsB_le_one (n k : Nat) :
    maxZLiterals (cliqueColoringSplitCNF n k).clausesB ≤ 1 := by
  refine maxZLiterals_le_of_all fun c hc => ?_
  dsimp only [cliqueColoringSplitCNF] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    have hnil := zVarsOfClause_eq_nil_of_lt (nA := k * n) (nB := n * (k - 1)) (nZ := n * n)
      ((List.finRange (k - 1)).map fun c' =>
        ⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u c'), true⟩)
      fun lt hlt => by
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hlt
        dsimp only [splitVarY]
        exact Nat.add_lt_add_left (colorSlotVar n k u c').isLt (k * n)
    rw [hnil, List.length_nil]
    exact Nat.zero_le 1
  · simp only [ccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split_ifs at hmem with huv
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
      have hy1 : ¬ (k * n + n * (k - 1) ≤
          (splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u col)).val) := by
        dsimp only [splitVarY]
        have := (colorSlotVar n k u col).isLt
        omega
      have hy2 : ¬ (k * n + n * (k - 1) ≤
          (splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k v col)).val) := by
        dsimp only [splitVarY]
        have := (colorSlotVar n k v col).isLt
        omega
      have hz : k * n + n * (k - 1) ≤
          (splitVarZ (k * n) (n * (k - 1)) (n * n) (edgeVar n u v)).val := by
        dsimp only [splitVarZ]
        omega
      dsimp only [zVarsOfClause]
      simp only [hy1, hy2, hz, ↓reduceDIte]
      exact Nat.le_refl 1
    · cases hmem

/-- Both halves `clausesA` and `clausesB` of `cliqueColoringSplitCNF n k` have at most one shared
`z`-literal per clause (`max (maxZLiterals clausesA) (maxZLiterals clausesB) ≤ 1`). -/
theorem cliqueColoringSplitCNF_maxZLiterals_both_le_one (n k : Nat) :
    max (maxZLiterals (cliqueColoringSplitCNF n k).clausesA)
        (maxZLiterals (cliqueColoringSplitCNF n k).clausesB) ≤ 1 :=
  Nat.max_le.mpr
    ⟨cliqueColoringSplitCNF_maxZLiterals_le_one n k,
     cliqueColoringSplitCNF_maxZLiteralsB_le_one n k⟩

private theorem separatesMRCCliqueColoring_of_splitMRC {n k : Nat} {C : MonotoneRealCircuit (n * n)}
    (hSep : SeparatesMRC C
      (fun z => ∃ x, (cliqueColoringSplitCNF n k).evalA x z = true)
      (fun z => ∃ y, (cliqueColoringSplitCNF n k).evalB y z = true)) :
    SeparatesMRCCliqueColoring n k C :=
  ⟨fun K hK => hSep.1 (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
   fun col => hSep.2 (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩

/-- **Weight-Parameterized Exponential Lower Bound for `R_k(CP)` on `Clique–Coloring`:**
For `t ≥ 2`, `n ≥ 2048 * t ^ 8`, and any `BoundedWidthRCPProof k` refuting
`cliqueColoringSplitCNF n (t ^ 2 + 1)` whose step coefficients and weights are bounded by `W`,
`2 ^ t ≤ (1 + 2 * (2 * W + 1) ^ (k + 1)) * π.steps.length`. -/
theorem rcpBoundedWidth_clique_coloring_weight_exp_lb {t n k W : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hwt : rcpProofHasWeightBound W π.toRCPProof) :
    2 ^ t ≤ (1 + 2 * (2 * W + 1) ^ (k + 1)) * π.steps.length := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  obtain ⟨I, _, _, hsz, hSep⟩ := rcpBoundedWidth_to_monotone_real_interpolant S
    (Or.inl (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1))) π hwt
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_splitMRC hSep))
  have hmaxZ := cliqueColoringSplitCNF_maxZLiterals_both_le_one n (t ^ 2 + 1)
  have hsq : max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 ≤ 1 := by
    have := Nat.pow_le_pow_left hmaxZ 2
    simpa only [Nat.one_pow] using this
  have hmul : (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
      2 * (2 * W + 1) ^ (k + 1)) * π.steps.length ≤
      (1 + 2 * (2 * W + 1) ^ (k + 1)) * π.steps.length :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hsq _)
  exact Nat.le_trans hlb (Nat.le_trans hsz hmul)

/-- **Superpolynomial Lower Bound for Weight-Bounded `R_k(CP)` on `Clique–Coloring`:**
For any fixed clause width `k` and weight bound `W`, no polynomial-size refutation family of
width `k` and weight `≤ W` exists for `cliqueColoringSplitCNF`. -/
theorem rcpBoundedWidth_weight_clique_coloring_superpoly (k W A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ c : Nat, c ≤ n ∧
        ∀ π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n c).toCNF,
          rcpProofHasWeightBound W π.toRCPProof →
          A * n ^ d < π.steps.length := by
  let M : Nat := 1 + 2 * (2 * W + 1) ^ (k + 1)
  obtain ⟨N, hN⟩ := monotone_real_circuit_clique_coloring_superpoly (M * A + M) d
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨c, hcn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨c, hcn, fun π hwt => ?_⟩
  let S := cliqueColoringSplitCNF n c
  obtain ⟨I, _, _, hsz, hSep⟩ := rcpBoundedWidth_to_monotone_real_interpolant S
    (Or.inl (cliqueColoringSplitCNF_zPosOnlyInA n c)) π hwt
  have hlt := hbound I
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_splitMRC hSep))
  have hmaxZ := cliqueColoringSplitCNF_maxZLiterals_both_le_one n c
  have hsq : max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 ≤ 1 := by
    have := Nat.pow_le_pow_left hmaxZ 2
    simpa only [Nat.one_pow] using this
  have hleI : I.size ≤ M * π.steps.length :=
    Nat.le_trans hsz (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsq _))
  by_contra hnot
  have hpi : π.steps.length ≤ A * n ^ d := Nat.le_of_not_lt hnot
  have hMpi : M * π.steps.length ≤ M * (A * n ^ d) := Nat.mul_le_mul_left M hpi
  have hnd : 1 ≤ n ^ d :=
    Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right _ _) hn))
  have hMpos : 1 ≤ M := by dsimp only [M]; omega
  have hlt2 : M * (A * n ^ d) < (M * A + M) * n ^ d := by
    have hmul : (M * A + M) * n ^ d = M * (A * n ^ d) + M * n ^ d := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hMn : 1 ≤ M * n ^ d := Nat.mul_le_mul hMpos hnd
    omega
  omega

/-- **Polynomial-to-Exponential Bound for `Unary-R_k(CP)` on `Clique–Coloring`:**
For `t ≥ 2` and `n ≥ 2048 * t ^ 8`, every `π : BoundedWidthRCPProof k` refuting
`cliqueColoringSplitCNF n (t ^ 2 + 1)` with unary size `U := π.toRCPProof.unarySize` satisfies
`2 ^ t ≤ (1 + 2 * (2 * U + 1) ^ (k + 1)) * U` and `2 ^ t ≤ 3 * (2 * U + 1) ^ (k + 2)`. -/
theorem unaryRCPBoundedWidth_clique_coloring_poly_lb {t n k : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ (1 + 2 * (2 * π.toRCPProof.unarySize + 1) ^ (k + 1)) * π.toRCPProof.unarySize ∧
    2 ^ t ≤ 3 * (2 * π.toRCPProof.unarySize + 1) ^ (k + 2) := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  obtain ⟨I, _, _, hsz, hSep⟩ := unaryRCPBoundedWidth_to_monotone_real_interpolant S
    (Or.inl (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1))) π
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_splitMRC hSep))
  have hmaxZ := cliqueColoringSplitCNF_maxZLiterals_both_le_one n (t ^ 2 + 1)
  have hsq : max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 ≤ 1 := by
    have := Nat.pow_le_pow_left hmaxZ 2
    simpa only [Nat.one_pow] using this
  let U := π.toRCPProof.unarySize
  have hbound1 : I.size ≤ (1 + 2 * (2 * U + 1) ^ (k + 1)) * U :=
    Nat.le_trans hsz (Nat.mul_le_mul_right U (Nat.add_le_add_right hsq _))
  have hp1 : 2 ^ t ≤ (1 + 2 * (2 * U + 1) ^ (k + 1)) * U := Nat.le_trans hlb hbound1
  have hpow1 : 1 ≤ (2 * U + 1) ^ (k + 1) := Nat.pow_pos (by omega)
  have hfac1 : 1 + 2 * (2 * U + 1) ^ (k + 1) ≤ 3 * (2 * U + 1) ^ (k + 1) := by omega
  have hfac2 : U ≤ 2 * U + 1 := by omega
  have hpow_succ : (2 * U + 1) ^ (k + 1) * (2 * U + 1) = (2 * U + 1) ^ (k + 2) :=
    (Nat.pow_succ (2 * U + 1) (k + 1)).symm
  have hp2 : (1 + 2 * (2 * U + 1) ^ (k + 1)) * U ≤ 3 * (2 * U + 1) ^ (k + 2) := by
    calc (1 + 2 * (2 * U + 1) ^ (k + 1)) * U
        ≤ (3 * (2 * U + 1) ^ (k + 1)) * (2 * U + 1) := Nat.mul_le_mul hfac1 hfac2
      _ = 3 * ((2 * U + 1) ^ (k + 1) * (2 * U + 1)) := by ac_rfl
      _ = 3 * (2 * U + 1) ^ (k + 2) := by rw [hpow_succ]
  exact ⟨hp1, Nat.le_trans hp1 hp2⟩

/-- **Unconditional Exponential Lower Bound for `Unary-R_k(CP)` on `Clique–Coloring`:**
For `t ≥ 2` and `n ≥ 2048 * t ^ 8`, every `π : BoundedWidthRCPProof k` refuting
`cliqueColoringSplitCNF n (t ^ 2 + 1)` requires unary size at least
`2 ^ ((t - 2) / (k + 2) - 1) ≤ π.toRCPProof.unarySize`. -/
theorem unaryRCPBoundedWidth_clique_coloring_exp_lb {t n k : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ ((t - 2) / (k + 2) - 1) ≤ π.toRCPProof.unarySize := by
  let U := π.toRCPProof.unarySize
  have hU_pos : 1 ≤ U := by
    have hlen : 1 ≤ π.toRCPProof.steps.length := List.length_pos_of_ne_nil π.toRCPProof.nonempty
    exact Nat.le_trans hlen π.toRCPProof.length_le_unarySize
  let q := (t - 2) / (k + 2)
  cases hq : q with
  | zero =>
      change 2 ^ (q - 1) ≤ U
      rw [hq]
      simpa only [Nat.zero_sub, Nat.pow_zero] using hU_pos
  | succ m =>
      have hpoly := (unaryRCPBoundedWidth_clique_coloring_poly_lb ht hn π).2
      have hdiv : q * (k + 2) ≤ t - 2 := Nat.div_mul_le_self (t - 2) (k + 2)
      have hpow_le : 4 * (2 ^ q) ^ (k + 2) ≤ 2 ^ t := by
        calc 4 * (2 ^ q) ^ (k + 2)
            = 2 ^ 2 * 2 ^ (q * (k + 2)) := by rw [← Nat.pow_mul]
          _ = 2 ^ (2 + q * (k + 2)) := (Nat.pow_add 2 2 (q * (k + 2))).symm
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_lt : 4 * (2 ^ q) ^ (k + 2) < 4 * (2 * U + 1) ^ (k + 2) := by
        have hpospow : 1 ≤ (2 * U + 1) ^ (k + 2) := Nat.pow_pos (by omega)
        have h1 : 3 * (2 * U + 1) ^ (k + 2) < 4 * (2 * U + 1) ^ (k + 2) := by omega
        exact Nat.lt_of_le_of_lt (Nat.le_trans hpow_le hpoly) h1
      have hbase_lt : (2 ^ q) ^ (k + 2) < (2 * U + 1) ^ (k + 2) := by
        by_contra hnot
        have hle := Nat.le_of_not_lt hnot
        have h4 := Nat.mul_le_mul_left 4 hle
        omega
      have h2q_lt : 2 ^ q < 2 * U + 1 := by
        by_contra hnot
        have hle : 2 * U + 1 ≤ 2 ^ q := Nat.le_of_not_lt hnot
        have hpow := Nat.pow_le_pow_left hle (k + 2)
        omega
      have h2q_le : 2 * 2 ^ (q - 1) ≤ 2 * U := by
        have hqeq : 2 ^ q = 2 * 2 ^ (q - 1) := by
          rw [hq, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
        omega
      change 2 ^ (q - 1) ≤ U
      omega

/-- **Sublinear-Width `2 ^ Ω(n ^ (1/16))` Lower Bound for `Unary-R_k(CP)` on `Clique–Coloring`:**
Even when clause width `k` grows sublinearly with `n` (`2048 * ((k + 2) * (s + 1) + 2) ^ 8 ≤ n`,
allowing e.g. `k = O(n ^ (1/16))` and `s = Ω(n ^ (1/16))`), every `Unary-R_k(CP)` refutation
requires size at least `2 ^ s`. -/
theorem unaryRCPBoundedWidth_sublinear_width_clique_coloring_exp_lb {s k n : Nat}
    (_hs : 1 ≤ s) (hn : 2048 * ((k + 2) * (s + 1) + 2) ^ 8 ≤ n)
    (π : BoundedWidthRCPProof k
      (cliqueColoringSplitCNF n (((k + 2) * (s + 1) + 2) ^ 2 + 1)).toCNF) :
    2 ^ s ≤ π.toRCPProof.unarySize := by
  let t := (k + 2) * (s + 1) + 2
  have ht : 2 ≤ t := by dsimp only [t]; omega
  have hlb := unaryRCPBoundedWidth_clique_coloring_exp_lb ht hn π
  have hdiv : (t - 2) / (k + 2) - 1 = s := by
    have hsub : t - 2 = (k + 2) * (s + 1) := by dsimp only [t]; omega
    rw [hsub, Nat.mul_div_right (s + 1) (by omega), Nat.add_sub_cancel]
  rwa [hdiv] at hlb

/-- **Superpolynomial Lower Bound for `Unary-R_k(CP)` on `Clique–Coloring`:**
For every fixed clause width `k`, constant `A`, and degree `d`, all sufficiently large `n` yield
`c ≤ n` such that every `BoundedWidthRCPProof k (cliqueColoringSplitCNF n c).toCNF` has
`A * n ^ d < π.toRCPProof.unarySize`. -/
theorem unaryRCPBoundedWidth_clique_coloring_superpoly (k A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ c : Nat, c ≤ n ∧
        ∀ π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n c).toCNF,
          A * n ^ d < π.toRCPProof.unarySize := by
  let A' := 3 * (2 * A + 3) ^ (k + 2)
  let d' := d * (k + 2)
  obtain ⟨N, hN⟩ := monotone_real_circuit_clique_coloring_superpoly A' d'
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨c, hcn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨c, hcn, fun π => ?_⟩
  let S := cliqueColoringSplitCNF n c
  obtain ⟨I, _, _, hsz, hSep⟩ := unaryRCPBoundedWidth_to_monotone_real_interpolant S
    (Or.inl (cliqueColoringSplitCNF_zPosOnlyInA n c)) π
  have hlt := hbound I
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_splitMRC hSep))
  have hmaxZ := cliqueColoringSplitCNF_maxZLiterals_both_le_one n c
  have hsq : max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 ≤ 1 := by
    have := Nat.pow_le_pow_left hmaxZ 2
    simpa only [Nat.one_pow] using this
  let U := π.toRCPProof.unarySize
  have hI_le : I.size ≤ 3 * (2 * U + 1) ^ (k + 2) := by
    have hpow1 : 1 ≤ (2 * U + 1) ^ (k + 1) := Nat.pow_pos (by omega)
    have hfac1 : max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
        2 * (2 * U + 1) ^ (k + 1) ≤ 3 * (2 * U + 1) ^ (k + 1) := by omega
    have hpow_succ : (2 * U + 1) ^ (k + 1) * (2 * U + 1) = (2 * U + 1) ^ (k + 2) :=
      (Nat.pow_succ (2 * U + 1) (k + 1)).symm
    calc I.size
        ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
            2 * (2 * U + 1) ^ (k + 1)) * U := hsz
      _ ≤ (3 * (2 * U + 1) ^ (k + 1)) * (2 * U + 1) := Nat.mul_le_mul hfac1 (by omega)
      _ = 3 * ((2 * U + 1) ^ (k + 1) * (2 * U + 1)) := by ac_rfl
      _ = 3 * (2 * U + 1) ^ (k + 2) := by rw [hpow_succ]
  by_contra hnot
  have hU_le : U ≤ A * n ^ d := Nat.le_of_not_lt hnot
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnd : 1 ≤ n ^ d := Nat.pow_pos hn1
  have h2U : 2 * U + 1 ≤ (2 * A + 3) * n ^ d := by
    have : 2 * U + 1 ≤ 2 * (A * n ^ d) + 1 := by omega
    have hr : (2 * A + 3) * n ^ d = 2 * (A * n ^ d) + 3 * n ^ d := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hpow : (2 * U + 1) ^ (k + 2) ≤ (2 * A + 3) ^ (k + 2) * n ^ d' := by
    calc (2 * U + 1) ^ (k + 2)
        ≤ ((2 * A + 3) * n ^ d) ^ (k + 2) := Nat.pow_le_pow_left h2U (k + 2)
      _ = (2 * A + 3) ^ (k + 2) * (n ^ d) ^ (k + 2) := Nat.mul_pow _ _ _
      _ = (2 * A + 3) ^ (k + 2) * n ^ d' := by rw [← Nat.pow_mul]
  have hfin : I.size ≤ A' * n ^ d' := by
    calc I.size ≤ 3 * (2 * U + 1) ^ (k + 2) := hI_le
      _ ≤ 3 * ((2 * A + 3) ^ (k + 2) * n ^ d') := Nat.mul_le_mul_left 3 hpow
      _ = A' * n ^ d' := by dsimp only [A']; rw [Nat.mul_assoc]
  omega

/-! ## Section 2: Arbitrary-Weight Split-Separated `Tree-R(CP)` `Clique–Coloring` Lower Bounds -/

/-- **Unconditional `2 ^ Ω(n ^ (1/8))` Lower Bound for Split-Separated `Tree-R(CP)`:**
For every `t ≥ 2`, `n ≥ 2048 * t ^ 8`, and any split-separated `TreeRCPProof` refuting
`cliqueColoringSplitCNF n (t ^ 2 + 1)` — with arbitrary binary weights and arbitrary clause widths —
`2 ^ t ≤ 40 * π.size`. -/
theorem treeRCP_split_clique_coloring_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : TreeRCPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hsep : IsSplitSeparatedTreeRCP ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree) :
    2 ^ t ≤ 40 * π.size := by
  let k := t ^ 2 + 1
  let S := cliqueColoringSplitCNF n k
  obtain ⟨I, _, _, hsz, hSepMRC⟩ := treeRCP_split_extracts_monotone_real_circuit S
    (cliqueColoringSplitCNF_zPosOnlyInA n k) (cliqueColoringSplitCNF_zNegOnlyInB n k) π hsep
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_splitMRC hSepMRC))
  have hmaxZ : maxZLiterals S.clausesA ≤ 1 := cliqueColoringSplitCNF_maxZLiterals_le_one n k
  have hbound : 8 * (4 + maxZLiterals S.clausesA) * π.size ≤ 40 * π.size :=
    Nat.mul_le_mul_right π.size (by omega)
  exact Nat.le_trans hlb (Nat.le_trans hsz hbound)

/-- **Unconditional Superpolynomial Lower Bound for Split-Separated `Tree-R(CP)` on
`Clique–Coloring`:** For every constant `A` and degree `d`, all sufficiently large `n` yield
`k ≤ n` such that every split-separated `TreeRCPProof` (with arbitrary weights and widths) of
`cliqueColoringSplitCNF n k` satisfies `A * n ^ d < π.size`. -/
theorem treeRCP_split_clique_coloring_superpoly (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : TreeRCPProof (cliqueColoringSplitCNF n k).toCNF,
          IsSplitSeparatedTreeRCP (k * n) (n * (k - 1)) (n * n) π.tree →
          A * n ^ d < π.size := by
  obtain ⟨N, hN⟩ := monotone_real_circuit_clique_coloring_superpoly (40 * A + 40) d
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨k, hkn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨k, hkn, fun π hsep => ?_⟩
  let S := cliqueColoringSplitCNF n k
  obtain ⟨I, _, _, hsz, hSepMRC⟩ := treeRCP_split_extracts_monotone_real_circuit S
    (cliqueColoringSplitCNF_zPosOnlyInA n k) (cliqueColoringSplitCNF_zNegOnlyInB n k) π hsep
  have hlt := hbound I
    (strictlySeparatesMRCCliqueColoring_of_separates
      (separatesMRCCliqueColoring_of_splitMRC hSepMRC))
  have hmaxZ : maxZLiterals S.clausesA ≤ 1 := cliqueColoringSplitCNF_maxZLiterals_le_one n k
  have h40 : I.size ≤ 40 * π.size :=
    Nat.le_trans hsz (Nat.mul_le_mul_right π.size (by omega))
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnd : 1 ≤ n ^ d := Nat.pow_pos hn1
  have h40A : (40 * A + 40) * n ^ d = 40 * (A * n ^ d) + 40 * n ^ d := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-! ## Section 3: Explicit `O(n^3)` `R_1(CP)` `PHP_n` Refutations, `DAGRes ≤_p Unary-R_1(CP)`, & Strict Separations -/

/-! ### Part 3A: Generic Binary Bit-Size vs. Unary-Weight Transfer -/

private theorem two_pow_gt_self : ∀ m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := two_pow_gt_self m
      have h1 : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem nat_log2_le_self (m : Nat) : Nat.log2 m ≤ m := by
  by_cases hm : m = 0
  · subst hm; decide
  · by_contra hnot
    have hlt : m < Nat.log2 m := Nat.lt_of_not_ge hnot
    have hle : m ≤ Nat.log2 m := Nat.le_of_lt hlt
    have hpow : 2 ^ m ≤ m := (Nat.le_log2 hm).mp hle
    have hgt := two_pow_gt_self m
    omega

private theorem rcpLB_natBitLen_le_succ (k : Nat) : natBitLen k ≤ k + 1 := by
  dsimp only [natBitLen]
  split_ifs with h
  · omega
  · have hlog : Nat.log 2 k < k := Nat.log_lt_self 2 (by omega)
    omega

private theorem foldl_nat_init_shift {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) (init + c) =
        xs.foldl (fun acc x => acc + f x) init + c
  | [], _ => rfl
  | x :: xs, init => by
      dsimp only [List.foldl_cons]
      rw [Nat.add_right_comm init c (f x)]
      exact foldl_nat_init_shift f c xs (init + f x)

private theorem foldl_natBitLen_le_unary {n : Nat} (l : CPLineq n) :
    ∀ (vs : List (Fin n)) (init₁ init₂ : Nat),
      init₁ ≤ init₂ →
      vs.foldl (fun acc v => acc + natBitLen (l.coeffs v).natAbs) init₁ ≤
        vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init₂ + vs.length
  | [], _, _, h => by simp only [List.foldl_nil, List.length_nil, Nat.add_zero]; exact h
  | v :: vs, init₁, init₂, h => by
      dsimp only [List.foldl_cons, List.length_cons]
      have hstep := rcpLB_natBitLen_le_succ (l.coeffs v).natAbs
      have ih := foldl_natBitLen_le_unary l vs (init₁ + natBitLen (l.coeffs v).natAbs)
        (init₂ + (l.coeffs v).natAbs + 1) (by omega)
      rw [foldl_nat_init_shift (fun w => (l.coeffs w).natAbs) 1] at ih
      omega

/-- Binary bit-length encoding of any `CPLineq n` is bounded by `cplineqUnaryWeight l + n`. -/
theorem lineqBitSize_le_unary_add {n : Nat} (l : CPLineq n) :
    lineqBitSize l ≤ cplineqUnaryWeight l + n := by
  have h := foldl_natBitLen_le_unary l (List.finRange n) (natBitLen l.rhs.natAbs)
    (l.rhs.natAbs + 1) (rcpLB_natBitLen_le_succ l.rhs.natAbs)
  rwa [List.length_finRange] at h

private theorem cpStepBitSize_le_unary_add {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    cpStepBitSize prev s ≤ cpStepUnarySize prev s + 3 * n + 2 := by
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepBitSize, cpStepUnarySize]
      have h := lineqBitSize_le_unary_add (spBoxNonneg v)
      omega
  | axiomUpper v =>
      dsimp only [cpStepBitSize, cpStepUnarySize]
      have h := lineqBitSize_le_unary_add (spBoxUpper v)
      omega
  | axiomClause c =>
      dsimp only [cpStepBitSize, cpStepUnarySize]
      have h := lineqBitSize_le_unary_add (clauseToCPLineq c)
      omega
  | add i j =>
      dsimp only [cpStepBitSize, cpStepUnarySize]
      have h1 := lineqBitSize_le_unary_add (prev.getD i (.zero n))
      have h2 := lineqBitSize_le_unary_add (prev.getD j (.zero n))
      have h3 := lineqBitSize_le_unary_add ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
      omega
  | scale k i =>
      dsimp only [cpStepBitSize, cpStepUnarySize]
      have h1 := lineqBitSize_le_unary_add (prev.getD i (.zero n))
      have h2 := lineqBitSize_le_unary_add ((prev.getD i (.zero n)).scale k)
      have hlog := nat_log2_le_self (k + 1)
      omega
  | div d i =>
      dsimp only [cpStepBitSize, cpStepUnarySize]
      have h1 := lineqBitSize_le_unary_add (prev.getD i (.zero n))
      have h2 := lineqBitSize_le_unary_add ((prev.getD i (.zero n)).div d)
      have hlog := nat_log2_le_self (d + 1)
      omega

private theorem cpStepsBitSizeAux_le_unary {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      cpStepsBitSizeAux prev ss ≤ cpStepsUnarySizeAux prev ss + (3 * n + 2) * ss.length
  | _, [] => by simp [cpStepsBitSizeAux, cpStepsUnarySizeAux]
  | prev, s :: ss => by
      dsimp only [cpStepsBitSizeAux, cpStepsUnarySizeAux, List.length_cons]
      have hs := cpStepBitSize_le_unary_add prev s
      have ih := cpStepsBitSizeAux_le_unary (prev ++ [s.ineq prev]) ss
      rw [Nat.mul_succ]
      omega

/-- Binary bit size of any `CPProof` is bounded by `cpProofUnaryWeightSize π + (3 * n + 2) * π.size`. -/
theorem cpProofBitSize_le_unary {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    cpProofBitSize π ≤ cpProofUnaryWeightSize π + (3 * n + 2) * π.size :=
  cpStepsBitSizeAux_le_unary [] π.steps

private theorem foldl_nat_abs_bound {n : Nat} (l : CPLineq n) (B : Nat)
    (hc : ∀ v : Fin n, (l.coeffs v).natAbs ≤ B) :
    ∀ (vs : List (Fin n)) (init : Nat),
      vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init ≤ init + vs.length * B
  | [], init => by simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | v :: vs, init => by
      dsimp only [List.foldl_cons, List.length_cons]
      have ih := foldl_nat_abs_bound l B hc vs (init + (l.coeffs v).natAbs)
      have hv := hc v
      rw [Nat.succ_mul]
      omega

private theorem cplineqUnaryWeight_le_of_bounds {n B R : Nat} {l : CPLineq n}
    (hc : ∀ v : Fin n, (l.coeffs v).natAbs ≤ B) (hr : l.rhs.natAbs ≤ R) :
    cplineqUnaryWeight l ≤ n * B + R + 1 := by
  dsimp only [cplineqUnaryWeight]
  have h := foldl_nat_abs_bound l B hc (List.finRange n) (l.rhs.natAbs + 1)
  rw [List.length_finRange] at h
  omega

private theorem int_ediv_natAbs_le {a : Int} {d : Nat} (hd : 0 < d) :
    (a / (d : Int)).natAbs ≤ a.natAbs := by
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdm := Int.mul_ediv_add_emod a (d : Int)
  have hm0 : 0 ≤ a % (d : Int) := Int.emod_nonneg a (by omega)
  have hmlt : a % (d : Int) < (d : Int) := Int.emod_lt_of_pos a hd0
  by_cases ha : 0 ≤ a
  · have hq0 : 0 ≤ a / (d : Int) := Int.ediv_nonneg ha (Int.le_of_lt hd0)
    have hql : a / (d : Int) ≤ a := by
      by_contra hlt
      have hq1 : a + 1 ≤ a / (d : Int) := by omega
      have hmul : (d : Int) * (a + 1) ≤ (d : Int) * (a / (d : Int)) :=
        Int.mul_le_mul_of_nonneg_left hq1 (Int.le_of_lt hd0)
      have hda : a + (d : Int) ≤ (d : Int) * (a + 1) := by
        have hdiff : (d : Int) * (a + 1) - (a + (d : Int)) = ((d : Int) - 1) * a := by ring
        have hnn : 0 ≤ ((d : Int) - 1) * a := Int.mul_nonneg (by omega) ha
        omega
      omega
    omega
  · have hql : a ≤ a / (d : Int) := by
      by_contra hlt
      have hq_lt : a / (d : Int) ≤ a - 1 := by omega
      have hmul : (d : Int) * (a / (d : Int)) ≤ (d : Int) * (a - 1) :=
        Int.mul_le_mul_of_nonneg_left hq_lt (Int.le_of_lt hd0)
      have hda : (d : Int) * (a - 1) ≤ a - (d : Int) := by
        have hdiff : (d : Int) * (a - 1) - (a - (d : Int)) = ((d : Int) - 1) * a := by ring
        have hnp : ((d : Int) - 1) * a ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      omega
    have hq_le0 : a / (d : Int) ≤ 0 := by
      by_contra hpos
      have h1 : 1 ≤ a / (d : Int) := by omega
      have hm : (d : Int) * 1 ≤ (d : Int) * (a / (d : Int)) :=
        Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hd0)
      omega
    omega

private theorem spBoxNonneg_unaryWeight_le {n : Nat} (v : Fin n) :
    cplineqUnaryWeight (spBoxNonneg v) ≤ n + 1 :=
  Nat.le_trans
    (cplineqUnaryWeight_le_of_bounds (l := spBoxNonneg v) (B := 1) (R := 0)
      (fun w => by dsimp only [spBoxNonneg]; split_ifs <;> decide)
      (by dsimp only [spBoxNonneg]; decide))
    (by omega)

private theorem spBoxUpper_unaryWeight_le {n : Nat} (v : Fin n) :
    cplineqUnaryWeight (spBoxUpper v) ≤ n + 2 :=
  Nat.le_trans
    (cplineqUnaryWeight_le_of_bounds (l := spBoxUpper v) (B := 1) (R := 1)
      (fun w => by dsimp only [spBoxUpper]; split_ifs <;> decide)
      (by dsimp only [spBoxUpper]; decide))
    (by omega)

private theorem ceilDiv_natAbs_le {b : Int} {d : Nat} (hd : 0 < d) :
    (ceilDiv b d).natAbs ≤ b.natAbs := by
  dsimp only [ceilDiv]
  have h := int_ediv_natAbs_le (a := -b) hd
  omega

private theorem cplineqUnaryWeight_div_le {n : Nat} (l : CPLineq n) {d : Nat} (hd : 0 < d) :
    cplineqUnaryWeight (l.div d) ≤ cplineqUnaryWeight l := by
  dsimp only [cplineqUnaryWeight, CPLineq.div]
  suffices h : ∀ (vs : List (Fin n)) (i₁ i₂ : Nat),
      i₁ ≤ i₂ →
      vs.foldl (fun acc v => acc + (l.coeffs v / (d : Int)).natAbs) i₁ ≤
        vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) i₂ from
    h (List.finRange n) ((ceilDiv l.rhs d).natAbs + 1) (l.rhs.natAbs + 1)
      (Nat.add_le_add_right (ceilDiv_natAbs_le hd) 1)
  intro vs
  induction vs with
  | nil => intro _ _ h; exact h
  | cons v vs ih =>
      intro i₁ i₂ h
      dsimp only [List.foldl_cons]
      exact ih _ _ (Nat.add_le_add h (int_ediv_natAbs_le hd))

private theorem cplineqUnaryWeight_add_le {n : Nat} (l₁ l₂ : CPLineq n) :
    cplineqUnaryWeight (l₁.add l₂) ≤ cplineqUnaryWeight l₁ + cplineqUnaryWeight l₂ := by
  dsimp only [cplineqUnaryWeight, CPLineq.add]
  suffices h : ∀ (vs : List (Fin n)) (i₁ i₂ i : Nat),
      i ≤ i₁ + i₂ →
      vs.foldl (fun acc v => acc + (l₁.coeffs v + l₂.coeffs v).natAbs) i ≤
        vs.foldl (fun acc v => acc + (l₁.coeffs v).natAbs) i₁ +
        vs.foldl (fun acc v => acc + (l₂.coeffs v).natAbs) i₂ by
    exact h (List.finRange n) (l₁.rhs.natAbs + 1) (l₂.rhs.natAbs + 1)
      ((l₁.rhs + l₂.rhs).natAbs + 1) (by omega)
  intro vs
  induction vs with
  | nil => intro _ _ _ h; exact h
  | cons v vs ih =>
      intro i₁ i₂ i h
      dsimp only [List.foldl_cons]
      exact ih _ _ _ (by omega)

/-! ### Part 3B: Explicit Small-Weight `O(n^3)` `CP` / `R_1(CP)` / `Tree-R(CP)` Refutations of `PHP_n` -/

private theorem rcpLB_decodePhpVar_phpVar {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_inj (phpVar_decodePhpVar (n := n) (phpVar n i j))
  exact Prod.ext h.1 h.2

private theorem rcpLB_intSum_single_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      have ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have h0 : intSum xs f = 0 := by
          rw [← intSum_const xs (0 : Int) |>.trans (Int.mul_zero _)]
          exact intSum_congr fun w hw => hz w (List.mem_cons_of_mem _ hw)
            (fun heq => hx_nin (heq ▸ hw))
        rw [h0, Int.add_zero]
      · rw [hz x List.mem_cons_self (fun heq => hx_nin (heq ▸ hmem)), Int.zero_add]
        exact ih hxs_nd hmem fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne

private theorem rcpLB_phpInjectivity_coeffs {n : Nat} {i₁ i₂ : Fin (n + 1)}
    (j : Fin n) (v : Fin ((n + 1) * n)) :
    (clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)).coeffs v =
      (if v == phpVar n i₁ j then -1 else 0) + (if v == phpVar n i₂ j then -1 else 0) := by
  dsimp only [clauseToCPLineq, phpInjectivityClause]
  rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
  have heq1 : (phpVar n i₁ j == v) = (v == phpVar n i₁ j) := by
    by_cases h : v = phpVar n i₁ j
    · rw [beq_iff_eq.mpr h.symm, beq_iff_eq.mpr h]
    · rw [beq_false_of_ne (fun e => h e.symm), beq_false_of_ne h]
  have heq2 : (phpVar n i₂ j == v) = (v == phpVar n i₂ j) := by
    by_cases h : v = phpVar n i₂ j
    · rw [beq_iff_eq.mpr h.symm, beq_iff_eq.mpr h]
    · rw [beq_false_of_ne (fun e => h e.symm), beq_false_of_ne h]
  rw [heq1, heq2]; rfl

private theorem rcpLB_phpInjectivity_rhs {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    (clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)).rhs = -1 := by
  dsimp only [clauseToCPLineq, phpInjectivityClause]
  rw [intSum_cons, intSum_cons, intSum_nil]; rfl

private theorem rcpLB_phpTotality_coeffs {n : Nat} (i : Fin (n + 1))
    (v : Fin ((n + 1) * n)) :
    (clauseToCPLineq (phpTotalityClause n i)).coeffs v =
      if (decodePhpVar n v).1 == i then 1 else 0 := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  rw [intSum_map]
  by_cases hi : (decodePhpVar n v).1 = i
  · have hii : ((decodePhpVar n v).1 == i) = true := beq_iff_eq.mpr hi
    simp only [hii, ↓reduceIte]
    have hsingle := rcpLB_intSum_single_of_nodup (List.nodup_finRange n)
      (List.mem_finRange (decodePhpVar n v).2)
      (f := fun j => if phpVar n i j == v then (1 : Int) else 0)
      fun j _ hne => by
        have hbf : (phpVar n i j == v) = false := beq_false_of_ne fun heq => by
          have hd := congrArg (decodePhpVar n) heq
          rw [rcpLB_decodePhpVar_phpVar] at hd
          exact hne (congrArg Prod.snd hd)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [hsingle]
    have hself : phpVar n i (decodePhpVar n v).2 = v := by
      rw [← hi]; exact phpVar_decodePhpVar (n := n) v
    simp only [beq_iff_eq.mpr hself, ↓reduceIte]
  · have hii : ((decodePhpVar n v).1 == i) = false := beq_false_of_ne hi
    simp only [hii, Bool.false_eq_true, ↓reduceIte]
    have hz0 : intSum (List.finRange n) (fun _ => (0 : Int)) = 0 := by
      rw [intSum_const, Int.mul_zero]
    exact (intSum_congr fun j _ => by
      have hbf : (phpVar n i j == v) = false := beq_false_of_ne fun heq => by
        have hd := congrArg (decodePhpVar n) heq
        rw [rcpLB_decodePhpVar_phpVar] at hd
        exact hi (congrArg Prod.fst hd).symm
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]).trans hz0

private theorem rcpLB_phpTotality_rhs {n : Nat} (i : Fin (n + 1)) :
    (clauseToCPLineq (phpTotalityClause n i)).rhs = 1 := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  rw [intSum_map]
  have hz0 : intSum (List.finRange n) (fun _ => (0 : Int)) = 0 := by
    rw [intSum_const, Int.mul_zero]
  have h0 : intSum (List.finRange n) (fun j =>
      if ({ var := phpVar n i j, sign := true } : Lit ((n + 1) * n)).sign then (0 : Int) else 1) =
      0 :=
    (intSum_congr fun _ _ => rfl).trans hz0
  rw [h0]; rfl

private theorem phpVar_beq_decode (n : Nat) (v : Fin ((n + 1) * n))
    (i : Fin (n + 1)) (j : Fin n) :
    (v == phpVar n i j) =
      ((decodePhpVar n v).2 == j && ((decodePhpVar n v).1.val == i.val)) := by
  by_cases h : v = phpVar n i j
  · subst h; rw [rcpLB_decodePhpVar_phpVar]
    simp only [beq_self_eq_true, Bool.true_and]
  · have hf : (v == phpVar n i j) = false := beq_false_of_ne h
    rw [hf]; symm; rw [Bool.and_eq_false_iff]
    by_cases hj : (decodePhpVar n v).2 = j
    · right
      exact beq_false_of_ne fun hrow => h (by
        have h1 : (decodePhpVar n v).1 = i := Fin.ext hrow
        rw [← phpVar_decodePhpVar (n := n) v, h1, hj])
    · exact Or.inl (beq_false_of_ne hj)

private theorem cplineqUnaryWeight_phpLine_le (n : Nat) {l : CPLineq ((n + 1) * n)}
    (hc : ∀ v, (l.coeffs v).natAbs ≤ n + 1) (hr : l.rhs.natAbs ≤ 2 * (n + 1)) :
    cplineqUnaryWeight l ≤ 4 * (n + 1) ^ 3 := by
  have h1 := cplineqUnaryWeight_le_of_bounds hc hr
  have hsq : (n + 1) * n * (n + 1) ≤ (n + 1) ^ 3 := by
    have h3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by ring
    rw [h3]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n))
  have hlin : 2 * (n + 1) + 1 ≤ 3 * (n + 1) ^ 3 := by
    have hpos : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
    have hcube : (n + 1) ≤ (n + 1) ^ 3 := by
      calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hpos
        _ = (n + 1) ^ 3 := by rw [← Nat.pow_succ']
    omega
  omega

private theorem php_cpStepUnarySize_add_le (n : Nat) {l₁ l₂ : CPLineq ((n + 1) * n)}
    (h1c : ∀ v, (l₁.coeffs v).natAbs ≤ n + 1) (h1r : l₁.rhs.natAbs ≤ 2 * (n + 1))
    (h2c : ∀ v, (l₂.coeffs v).natAbs ≤ n + 1) (h2r : l₂.rhs.natAbs ≤ 2 * (n + 1)) :
    1 + cplineqUnaryWeight l₁ + cplineqUnaryWeight l₂ + cplineqUnaryWeight (l₁.add l₂) ≤
      18 * (n + 1) ^ 3 := by
  have hw1 := cplineqUnaryWeight_phpLine_le n h1c h1r
  have hw2 := cplineqUnaryWeight_phpLine_le n h2c h2r
  have hadd := cplineqUnaryWeight_add_le l₁ l₂
  have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
  omega

private theorem php_cpStepUnarySize_scale_le (n : Nat) {k : Nat} (hk : k ≤ n)
    {l : CPLineq ((n + 1) * n)}
    (hc : ∀ v, (l.coeffs v).natAbs ≤ 1) (hr : l.rhs.natAbs ≤ 1) :
    1 + k + cplineqUnaryWeight l + cplineqUnaryWeight (l.scale k) ≤ 18 * (n + 1) ^ 3 := by
  have hw1 : cplineqUnaryWeight l ≤ 4 * (n + 1) ^ 3 :=
    cplineqUnaryWeight_phpLine_le n (fun v => Nat.le_trans (hc v) (by omega))
      (Nat.le_trans hr (by omega))
  have hw2 : cplineqUnaryWeight (l.scale k) ≤ 4 * (n + 1) ^ 3 := by
    refine cplineqUnaryWeight_phpLine_le n (fun v => ?_) ?_
    · dsimp only [CPLineq.scale]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have := hc v
      nlinarith
    · dsimp only [CPLineq.scale]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith
  have hkn : k ≤ (n + 1) ^ 3 := by
    have hpos : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
    calc k ≤ n := hk
      _ ≤ n + 1 := Nat.le_succ n
      _ = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hpos
      _ = (n + 1) ^ 3 := by rw [← Nat.pow_succ']
  have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
  omega

private structure PHPOut (n : Nat) (base : CPBuilder (phpCNF n))
    (P : CPLineq ((n + 1) * n) → Prop) (budget : Nat) where
  b : CPBuilder (phpCNF n)
  idx : Nat
  idx_lt : idx < b.steps.length
  ext_len : base.steps.length ≤ b.steps.length
  ext_get : ∀ k < base.steps.length, b.run.getD k (.zero _) = base.run.getD k (.zero _)
  len_le : b.steps.length ≤ base.steps.length + budget
  unary_le : cpStepsUnarySizeAux [] b.steps ≤
    cpStepsUnarySizeAux [] base.steps + budget * (18 * (n + 1) ^ 3)
  spec : P (b.run.getD idx (.zero _))

private theorem php_ext_trans {n : Nat} {b₁ b₂ b₃ : CPBuilder (phpCNF n)}
    (hl12 : b₁.steps.length ≤ b₂.steps.length)
    (hg12 : ∀ k < b₁.steps.length, b₂.run.getD k (.zero _) = b₁.run.getD k (.zero _))
    (hl23 : b₂.steps.length ≤ b₃.steps.length)
    (hg23 : ∀ k < b₂.steps.length, b₃.run.getD k (.zero _) = b₂.run.getD k (.zero _)) :
    b₁.steps.length ≤ b₃.steps.length ∧
    ∀ k < b₁.steps.length, b₃.run.getD k (.zero _) = b₁.run.getD k (.zero _) :=
  ⟨Nat.le_trans hl12 hl23, fun k hk => by rw [hg23 k (Nat.lt_of_lt_of_le hk hl12), hg12 k hk]⟩

private def phpPushAdd {n : Nat} (b : CPBuilder (phpCNF n)) {i j : Nat}
    (hi : i < b.steps.length) (hj : j < b.steps.length)
    (h1c : ∀ v, ((b.run.getD i (.zero _)).coeffs v).natAbs ≤ n + 1)
    (h1r : (b.run.getD i (.zero _)).rhs.natAbs ≤ 2 * (n + 1))
    (h2c : ∀ v, ((b.run.getD j (.zero _)).coeffs v).natAbs ≤ n + 1)
    (h2r : (b.run.getD j (.zero _)).rhs.natAbs ≤ 2 * (n + 1)) :
    { p : CPBuilder (phpCNF n) × Nat //
      p.1.steps = b.steps ++ [.add i j] ∧
      p.2 = b.steps.length ∧
      p.2 < p.1.steps.length ∧
      p.1.run.getD p.2 (.zero _) = (b.run.getD i (.zero _)).add (b.run.getD j (.zero _)) ∧
      p.1.steps.length = b.steps.length + 1 ∧
      (∀ k < b.steps.length, p.1.run.getD k (.zero _) = b.run.getD k (.zero _)) ∧
      cpStepsUnarySizeAux [] p.1.steps ≤ cpStepsUnarySizeAux [] b.steps + 18 * (n + 1) ^ 3 } := by
  have hv : (CPStep.add i j).isValid (phpCNF n) b.run = true := by
    dsimp only [CPStep.isValid]
    rw [b.run_length, decide_eq_true hi, decide_eq_true hj]; rfl
  obtain ⟨⟨b', idx⟩, hst, hidx, hlt, hget, _, hun⟩ := b.push (.add i j) hv
  dsimp only at hst hidx hlt hget hun
  have hu : cpStepUnarySize b.run (.add i j) ≤ 18 * (n + 1) ^ 3 :=
    php_cpStepUnarySize_add_le n h1c h1r h2c h2r
  refine ⟨(b', idx), hst, hidx, hlt, hget, ?_, fun k hk => ?_, ?_⟩
  · rw [hst, List.length_append, List.length_singleton]
  · exact (b.run_mono hst hk).2
  · dsimp only; omega

private theorem phpAddPairwiseLoop (n m : Nat) (hm : m + 1 < n + 1) (j : Fin n) :
    ∀ (k : Nat), k ≤ m + 1 →
    ∀ (base : CPBuilder (phpCNF n)) (accIdx : Nat),
      accIdx < base.steps.length →
      (∀ v : Fin ((n + 1) * n),
        (base.run.getD accIdx (.zero _)).coeffs v =
          if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m then -(m : Int) else 0) →
      (base.run.getD accIdx (.zero _)).rhs = -(m : Int) →
      Nonempty (PHPOut n base
        (fun l =>
          (∀ v : Fin ((n + 1) * n), l.coeffs v =
            if (decodePhpVar n v).2 == j then
              if (decodePhpVar n v).1.val ≤ m then
                -(m : Int) - (if (decodePhpVar n v).1.val < k then 1 else 0)
              else if (decodePhpVar n v).1.val == m + 1 then -(k : Int)
              else 0
            else 0) ∧
          l.rhs = -((m : Int) + (k : Int)))
        (2 * k))
  | 0, _, base, accIdx, hacc_lt, hacc_c, hacc_r =>
      ⟨{
        b := base, idx := accIdx, idx_lt := hacc_lt,
        ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
        len_le := Nat.le_refl _,
        unary_le := by simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        spec := by
          refine ⟨fun v => ?_, by rw [Int.ofNat_zero, Int.add_zero]; exact hacc_r⟩
          rw [hacc_c v]
          by_cases hj : (decodePhpVar n v).2 = j
          · have hjb : ((decodePhpVar n v).2 == j) = true := beq_iff_eq.mpr hj
            by_cases hrm : (decodePhpVar n v).1.val ≤ m
            · rw [decide_eq_true hrm]
              simp only [hjb, hrm, Nat.not_lt_zero, ↓reduceIte, Bool.true_and,
                Bool.false_eq_true, Int.sub_zero]
            · rw [decide_eq_false hrm]
              cases hr1 : (decodePhpVar n v).1.val == m + 1 <;>
                simp only [hjb, hrm, hr1, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
                  Int.ofNat_zero, Int.neg_zero]
          · have hjb : ((decodePhpVar n v).2 == j) = false := beq_false_of_ne hj
            simp only [hjb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] }⟩
  | k' + 1, hk, base, accIdx, hacc_lt, hacc_c, hacc_r => by
      obtain ⟨prev⟩ := phpAddPairwiseLoop n m hm j k' (Nat.le_of_succ_le hk)
        base accIdx hacc_lt hacc_c hacc_r
      let i₁ : Fin (n + 1) := ⟨k', by omega⟩
      let i₂ : Fin (n + 1) := ⟨m + 1, hm⟩
      let c := phpInjectivityClause n i₁ i₂ j
      have hc_val : (CPStep.axiomClause c).isValid (phpCNF n) prev.b.run = true :=
        decide_eq_true (phpInjectivityClause_mem_phpCNF (n := n) (by exact hk) j)
      obtain ⟨⟨b₁, cIdx⟩, hst1, hcIdx, hc_lt, hc_eq, _, hu1⟩ := prev.b.push (.axiomClause c) hc_val
      dsimp only at hst1 hcIdx hc_lt hc_eq hu1
      have hu1_step : cpStepUnarySize prev.b.run (.axiomClause c) ≤ 18 * (n + 1) ^ 3 := by
        dsimp only [cpStepUnarySize]
        have hw := cplineqUnaryWeight_phpLine_le n (l := clauseToCPLineq c)
          (fun v => by rw [rcpLB_phpInjectivity_coeffs]; omega)
          (by rw [rcpLB_phpInjectivity_rhs]; omega)
        have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
        omega
      have hprev_lt₁ : prev.idx < b₁.steps.length := by
        rw [hst1, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt prev.idx_lt
      have hacc_eq1 : b₁.run.getD prev.idx (.zero _) = prev.b.run.getD prev.idx (.zero _) :=
        (prev.b.run_mono hst1 prev.idx_lt).2
      have hpc : ∀ v, ((b₁.run.getD prev.idx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
        rw [hacc_eq1, prev.spec.1 v]
        split_ifs <;> omega
      have hpr : (b₁.run.getD prev.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hacc_eq1, prev.spec.2]; omega
      have hcc : ∀ v, ((b₁.run.getD cIdx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
        rw [hc_eq]; dsimp only [CPStep.ineq]; rw [rcpLB_phpInjectivity_coeffs]; omega
      have hcr : (b₁.run.getD cIdx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hc_eq]; dsimp only [CPStep.ineq]; rw [rcpLB_phpInjectivity_rhs]; omega
      obtain ⟨⟨b₂, addIdx⟩, hst2, haddIdx, hadd_lt, hadd_eq, hlen2, hg2, hu2⟩ :=
        phpPushAdd b₁ hprev_lt₁ hc_lt hpc hpr hcc hcr
      dsimp only at hst2 haddIdx hadd_lt hadd_eq hlen2 hg2 hu2
      have hext1 : prev.b.steps.length ≤ b₁.steps.length := by
        rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _
      have hg1 : ∀ q < prev.b.steps.length, b₁.run.getD q (.zero _) = prev.b.run.getD q (.zero _) :=
        fun q hq => (prev.b.run_mono hst1 hq).2
      have hext12 := php_ext_trans prev.ext_len prev.ext_get hext1 hg1
      have hext23 := php_ext_trans hext12.1 hext12.2 (by rw [hlen2]; exact Nat.le_succ _) hg2
      refine ⟨{
        b := b₂, idx := addIdx, idx_lt := hadd_lt,
        ext_len := hext23.1, ext_get := hext23.2,
        len_le := by
          have h1 : b₁.steps.length = prev.b.steps.length + 1 := by
            rw [hst1, List.length_append, List.length_singleton]
          have hp := prev.len_le
          omega,
        unary_le := by
          have hp := prev.unary_le
          have hm : 2 * k' * (18 * (n + 1) ^ 3) + 18 * (n + 1) ^ 3 + 18 * (n + 1) ^ 3 =
              (2 * (k' + 1)) * (18 * (n + 1) ^ 3) := by ring
          omega,
        spec := by
          rw [hadd_eq, hacc_eq1, hc_eq]
          dsimp only [CPStep.ineq, CPLineq.add]
          refine ⟨fun v => ?_, ?_⟩
          · rw [prev.spec.1 v, rcpLB_phpInjectivity_coeffs, phpVar_beq_decode, phpVar_beq_decode]
            dsimp only [i₁, i₂]
            by_cases hj : ((decodePhpVar n v).2 == j) = true
            · simp only [hj, Bool.true_and, ↓reduceIte]
              by_cases hrm : (decodePhpVar n v).1.val ≤ m
              · have hnot_m1 : ((decodePhpVar n v).1.val == m + 1) = false :=
                  beq_false_of_ne (by omega)
                simp only [hrm, hnot_m1, ↓reduceIte, Bool.false_eq_true]
                by_cases hrk : (decodePhpVar n v).1.val < k'
                · have hlt1 : (decodePhpVar n v).1.val < k' + 1 := Nat.lt_succ_of_lt hrk
                  have hnek : ((decodePhpVar n v).1.val == k') = false :=
                    beq_false_of_ne (Nat.ne_of_lt hrk)
                  simp only [hrk, hlt1, hnek, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
                · by_cases heqk : (decodePhpVar n v).1.val = k'
                  · have hlt1 : (decodePhpVar n v).1.val < k' + 1 := heqk ▸ Nat.lt_succ_self _
                    have heqkb : ((decodePhpVar n v).1.val == k') = true := beq_iff_eq.mpr heqk
                    simp only [hrk, ↓reduceIte, heqkb, hlt1]
                    omega
                  · have hlt1 : ¬((decodePhpVar n v).1.val < k' + 1) := by omega
                    have hnek : ((decodePhpVar n v).1.val == k') = false := beq_false_of_ne heqk
                    simp only [hrk, hlt1, hnek, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
              · simp only [hrm, ↓reduceIte]
                have hnek : ((decodePhpVar n v).1.val == k') = false := beq_false_of_ne (by omega)
                simp only [hnek, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
                by_cases hm1 : ((decodePhpVar n v).1.val == m + 1) = true
                · simp only [hm1, ↓reduceIte]; omega
                · simp only [hm1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            · simp only [hj, Bool.false_and, ↓reduceIte, Bool.false_eq_true, Int.add_zero, Int.zero_add]
          · rw [prev.spec.2, rcpLB_phpInjectivity_rhs]; omega }⟩

private theorem phpHoleStep (n : Nat) (j : Fin n) :
    ∀ (m : Nat), m < n + 1 →
    ∀ (base : CPBuilder (phpCNF n)),
      Nonempty (PHPOut n base
        (fun l =>
          (∀ v : Fin ((n + 1) * n), l.coeffs v =
            if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m then -1 else 0) ∧
          l.rhs = -1)
        (1 + m * (2 * n + 2)))
  | 0, _, base => by
      let v₀ := phpVar n ⟨0, Nat.zero_lt_succ n⟩ j
      obtain ⟨⟨b₁, axIdx⟩, hst1, haxIdx, hax_lt, hax_eq, _, hu1⟩ := base.push (.axiomUpper v₀) rfl
      dsimp only at hst1 haxIdx hax_lt hax_eq hu1
      have hu1_step : cpStepUnarySize base.run (.axiomUpper v₀) ≤ 18 * (n + 1) ^ 3 := by
        dsimp only [cpStepUnarySize]
        have hw : cplineqUnaryWeight (spBoxUpper v₀) ≤ 4 * (n + 1) ^ 3 :=
          cplineqUnaryWeight_phpLine_le n (l := spBoxUpper v₀)
            (fun v => by dsimp only [spBoxUpper]; split_ifs <;> omega)
            (by dsimp only [spBoxUpper]; omega)
        have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
        omega
      refine ⟨{
        b := b₁, idx := axIdx, idx_lt := hax_lt,
        ext_len := by rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _,
        ext_get := fun k hk => (base.run_mono hst1 hk).2,
        len_le := by rw [hst1, List.length_append, List.length_singleton, Nat.zero_mul, Nat.add_zero],
        unary_le := by simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]; omega,
        spec := by
          rw [hax_eq]
          refine ⟨fun v => ?_, rfl⟩
          dsimp only [CPStep.ineq]
          by_cases hv : v = v₀
          · subst hv; rw [rcpLB_decodePhpVar_phpVar]
            simp only [beq_self_eq_true, Bool.true_and, Nat.zero_le, decide_true, ↓reduceIte]
          · have hbf : (v == v₀) = false := beq_false_of_ne hv
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            symm
            by_cases hj : (decodePhpVar n v).2 = j
            · by_cases hrow : (decodePhpVar n v).1.val ≤ 0
              · exfalso; apply hv
                have h0 : (decodePhpVar n v).1 = ⟨0, Nat.zero_lt_succ n⟩ :=
                  Fin.ext (Nat.eq_zero_of_le_zero hrow)
                rw [← phpVar_decodePhpVar (n := n) v, h0, hj]
              · simp only [beq_iff_eq.mpr hj, Bool.true_and, decide_eq_false hrow]; rfl
            · simp only [beq_false_of_ne hj, Bool.false_and]; rfl }⟩
  | m' + 1, hm, base => by
      obtain ⟨prev⟩ := phpHoleStep n j m' (Nat.lt_of_succ_lt hm) base
      have hsc_val : (CPStep.scale m' prev.idx).isValid (phpCNF n) prev.b.run = true := by
        dsimp only [CPStep.isValid]; rw [prev.b.run_length]; exact decide_eq_true prev.idx_lt
      obtain ⟨⟨b₁, scIdx⟩, hst1, hscIdx, hsc_lt, hsc_eq, _, hu1⟩ :=
        prev.b.push (.scale m' prev.idx) hsc_val
      dsimp only at hst1 hscIdx hsc_lt hsc_eq hu1
      have hu1_step : cpStepUnarySize prev.b.run (.scale m' prev.idx) ≤ 18 * (n + 1) ^ 3 :=
        php_cpStepUnarySize_scale_le n (by omega)
          (fun v => by rw [prev.spec.1 v]; split_ifs <;> decide)
          (by rw [prev.spec.2]; decide)
      have hsc_c : ∀ v : Fin ((n + 1) * n),
          (b₁.run.getD scIdx (.zero _)).coeffs v =
            if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m' then -(m' : Int) else 0 := by
        intro v
        rw [hsc_eq]; dsimp only [CPStep.ineq, CPLineq.scale]; rw [prev.spec.1 v]
        split_ifs <;> omega
      have hsc_r : (b₁.run.getD scIdx (.zero _)).rhs = -(m' : Int) := by
        rw [hsc_eq]; dsimp only [CPStep.ineq, CPLineq.scale]; rw [prev.spec.2]; exact Int.mul_neg_one _
      obtain ⟨loop⟩ := phpAddPairwiseLoop n m' hm j (m' + 1) (Nat.le_refl _) b₁ scIdx hsc_lt hsc_c hsc_r
      have hdiv_all : (List.finRange ((n + 1) * n)).all
          (fun v => (loop.b.run.getD loop.idx (.zero _)).coeffs v % ((m' + 1 : Nat) : Int) == 0) =
            true := by
        rw [List.all_eq_true]
        intro v _
        rw [beq_iff_eq, loop.spec.1 v]
        by_cases hj : ((decodePhpVar n v).2 == j) = true
        · simp only [hj, Bool.true_and, ↓reduceIte]
          by_cases hrm : (decodePhpVar n v).1.val ≤ m'
          · have hltm1 : (decodePhpVar n v).1.val < m' + 1 := Nat.lt_succ_of_le hrm
            simp only [hrm, hltm1, ↓reduceIte]
            have hneg : -(m' : Int) - 1 = -((m' + 1 : Nat) : Int) := by omega
            rw [hneg, Int.neg_emod_self]
          · simp only [hrm, ↓reduceIte]
            by_cases hm1 : ((decodePhpVar n v).1.val == m' + 1) = true
            · simp only [hm1, ↓reduceIte]; exact Int.neg_emod_self _
            · simp only [hm1, ↓reduceIte, Bool.false_eq_true, Int.zero_emod]
        · simp only [hj, ↓reduceIte, Bool.false_eq_true, Int.zero_emod]
      have hdiv_val : (CPStep.div (m' + 1) loop.idx).isValid (phpCNF n) loop.b.run = true := by
        dsimp only [CPStep.isValid]
        rw [loop.b.run_length, decide_eq_true loop.idx_lt, decide_eq_true (Nat.succ_pos m'),
          hdiv_all]
        rfl
      obtain ⟨⟨b₂, divIdx⟩, hst2, hdivIdx, hdiv_lt, hdiv_eq, _, hu2⟩ :=
        loop.b.push (.div (m' + 1) loop.idx) hdiv_val
      dsimp only at hst2 hdivIdx hdiv_lt hdiv_eq hu2
      have hu2_step : cpStepUnarySize loop.b.run (.div (m' + 1) loop.idx) ≤ 18 * (n + 1) ^ 3 := by
        dsimp only [cpStepUnarySize]
        have hlc : ∀ v, ((loop.b.run.getD loop.idx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
          rw [loop.spec.1 v]; split_ifs <;> omega
        have hlr : (loop.b.run.getD loop.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
          rw [loop.spec.2]; omega
        have hw1 := cplineqUnaryWeight_phpLine_le n hlc hlr
        have hw2 : cplineqUnaryWeight ((loop.b.run.getD loop.idx (.zero _)).div (m' + 1)) ≤
            cplineqUnaryWeight (loop.b.run.getD loop.idx (.zero _)) :=
          cplineqUnaryWeight_div_le (loop.b.run.getD loop.idx (.zero _)) (Nat.succ_pos m')
        have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
        have hm1_le : m' + 1 ≤ (n + 1) ^ 3 := by
          have hpos : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
          calc m' + 1 ≤ n + 1 := by omega
            _ = (n + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hpos
            _ = (n + 1) ^ 3 := by rw [← Nat.pow_succ']
        omega
      have hext1 : prev.b.steps.length ≤ b₁.steps.length := by
        rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _
      have hg1 : ∀ q < prev.b.steps.length, b₁.run.getD q (.zero _) = prev.b.run.getD q (.zero _) :=
        fun q hq => (prev.b.run_mono hst1 hq).2
      have hext12 := php_ext_trans prev.ext_len prev.ext_get hext1 hg1
      have hext13 := php_ext_trans hext12.1 hext12.2 loop.ext_len loop.ext_get
      have hext2 : loop.b.steps.length ≤ b₂.steps.length := by
        rw [hst2, List.length_append, List.length_singleton]; exact Nat.le_succ _
      have hg2 : ∀ q < loop.b.steps.length, b₂.run.getD q (.zero _) = loop.b.run.getD q (.zero _) :=
        fun q hq => (loop.b.run_mono hst2 hq).2
      have hext_fin := php_ext_trans hext13.1 hext13.2 hext2 hg2
      refine ⟨{
        b := b₂, idx := divIdx, idx_lt := hdiv_lt,
        ext_len := hext_fin.1, ext_get := hext_fin.2,
        len_le := by
          have h1 : b₁.steps.length = prev.b.steps.length + 1 := by
            rw [hst1, List.length_append, List.length_singleton]
          have h2 : b₂.steps.length = loop.b.steps.length + 1 := by
            rw [hst2, List.length_append, List.length_singleton]
          have hp := prev.len_le
          have hl := loop.len_le
          have haddm : (m' + 1) * (2 * n + 2) = m' * (2 * n + 2) + (2 * n + 2) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega,
        unary_le := by
          have hp := prev.unary_le
          have hl := loop.unary_le
          set C := 18 * (n + 1) ^ 3
          have hbudget : 1 + m' * (2 * n + 2) + 1 + 2 * (m' + 1) + 1 ≤
              1 + (m' + 1) * (2 * n + 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle_mul := Nat.mul_le_mul_right C hbudget
          have hexp : (1 + m' * (2 * n + 2) + 1 + 2 * (m' + 1) + 1) * C =
              (1 + m' * (2 * n + 2)) * C + C + (2 * (m' + 1)) * C + C := by ring
          omega,
        spec := by
          rw [hdiv_eq]; dsimp only [CPStep.ineq, CPLineq.div]
          refine ⟨fun v => ?_, ?_⟩
          · rw [loop.spec.1 v]
            by_cases hj : ((decodePhpVar n v).2 == j) = true
            · simp only [hj, Bool.true_and, ↓reduceIte]
              by_cases hrm : (decodePhpVar n v).1.val ≤ m'
              · have hltm1 : (decodePhpVar n v).1.val < m' + 1 := Nat.lt_succ_of_le hrm
                have hle1 : (decodePhpVar n v).1.val ≤ m' + 1 := Nat.le_succ_of_le hrm
                simp only [hrm, hltm1, hle1, decide_true, ↓reduceIte]
                have hneg : -(m' : Int) - 1 = -((m' + 1 : Nat) : Int) := by omega
                rw [hneg, Int.neg_ediv_of_dvd (Int.dvd_refl _),
                  Int.ediv_self (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m'))]
              · simp only [hrm, ↓reduceIte]
                by_cases hm1 : ((decodePhpVar n v).1.val == m' + 1) = true
                · have hle1 : (decodePhpVar n v).1.val ≤ m' + 1 :=
                    Nat.le_of_eq (beq_iff_eq.mp hm1)
                  simp only [hm1, hle1, decide_true, ↓reduceIte]
                  rw [Int.neg_ediv_of_dvd (Int.dvd_refl _),
                    Int.ediv_self (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m'))]
                · have hnot1 : ¬((decodePhpVar n v).1.val ≤ m' + 1) := by
                    intro hle; apply hrm
                    have hne : (decodePhpVar n v).1.val ≠ m' + 1 := fun heq =>
                      hm1 (beq_iff_eq.mpr heq)
                    omega
                  simp only [hm1, hnot1, decide_false, ↓reduceIte, Bool.false_eq_true, Int.zero_ediv]
            · simp only [hj, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_ediv]
          · rw [loop.spec.2]
            have hrhs : -((m' : Int) + ((m' + 1 : Nat) : Int)) = -(2 * (m' : Int) + 1) := by omega
            rw [hrhs]
            exact ceilDiv_neg_two_mul_add_one m' }⟩

private theorem phpAllHoles (n : Nat) (_hn : 1 ≤ n) :
    ∀ (k : Nat), k ≤ n →
    ∀ (base : CPBuilder (phpCNF n)) (zeroIdx : Nat),
      zeroIdx < base.steps.length →
      (∀ v, (base.run.getD zeroIdx (.zero _)).coeffs v = 0) →
      (base.run.getD zeroIdx (.zero _)).rhs = 0 →
      Nonempty (PHPOut n base
        (fun l =>
          (∀ v : Fin ((n + 1) * n),
            l.coeffs v = if (decodePhpVar n v).2.val < k then -1 else 0) ∧
          l.rhs = -(k : Int))
        (k * (2 + n * (2 * n + 2))))
  | 0, _, base, zeroIdx, hz_lt, hz_c, hz_r =>
      ⟨{
        b := base, idx := zeroIdx, idx_lt := hz_lt,
        ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
        len_le := Nat.le_add_right _ _,
        unary_le := by simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        spec := ⟨fun v => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hz_c v,
          by rw [Int.ofNat_zero, Int.neg_zero]; exact hz_r⟩ }⟩
  | k' + 1, hk, base, zeroIdx, hz_lt, hz_c, hz_r => by
      obtain ⟨prev⟩ := phpAllHoles n _hn k' (Nat.le_of_succ_le hk) base zeroIdx hz_lt hz_c hz_r
      let j : Fin n := ⟨k', hk⟩
      obtain ⟨hole⟩ := phpHoleStep n j n (Nat.lt_succ_self n) prev.b
      have hprev_lt : prev.idx < hole.b.steps.length := Nat.lt_of_lt_of_le prev.idx_lt hole.ext_len
      have hprev_eq : hole.b.run.getD prev.idx (.zero _) = prev.b.run.getD prev.idx (.zero _) :=
        hole.ext_get prev.idx prev.idx_lt
      have hpc : ∀ v, ((hole.b.run.getD prev.idx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
        rw [hprev_eq, prev.spec.1 v]; split_ifs <;> omega
      have hpr : (hole.b.run.getD prev.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hprev_eq, prev.spec.2]; omega
      have hhc : ∀ v, ((hole.b.run.getD hole.idx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
        rw [hole.spec.1 v]; split_ifs <;> omega
      have hhr : (hole.b.run.getD hole.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hole.spec.2]; omega
      obtain ⟨⟨b₁, addIdx⟩, hst1, haddIdx, hadd_lt, hadd_eq, hlen1, hg1, hu1⟩ :=
        phpPushAdd hole.b hprev_lt hole.idx_lt hpc hpr hhc hhr
      dsimp only at hst1 haddIdx hadd_lt hadd_eq hlen1 hg1 hu1
      have hext12 := php_ext_trans prev.ext_len prev.ext_get hole.ext_len hole.ext_get
      have hext_fin := php_ext_trans hext12.1 hext12.2 (by rw [hlen1]; exact Nat.le_succ _) hg1
      refine ⟨{
        b := b₁, idx := addIdx, idx_lt := hadd_lt,
        ext_len := hext_fin.1, ext_get := hext_fin.2,
        len_le := by
          have hp := prev.len_le; have hh := hole.len_le
          have hexp_len : (k' + 1) * (2 + n * (2 * n + 2)) =
              k' * (2 + n * (2 * n + 2)) + (2 + n * (2 * n + 2)) := by
            rw [Nat.succ_mul]
          omega,
        unary_le := by
          have hp := prev.unary_le; have hh := hole.unary_le
          set C := 18 * (n + 1) ^ 3
          have hexp : (k' + 1) * (2 + n * (2 * n + 2)) * C =
              k' * (2 + n * (2 * n + 2)) * C + (1 + n * (2 * n + 2)) * C + C := by ring
          omega,
        spec := by
          rw [hadd_eq, hprev_eq]; dsimp only [CPLineq.add]
          refine ⟨fun v => ?_, ?_⟩
          · rw [prev.spec.1 v, hole.spec.1 v]
            have hle_n : (decodePhpVar n v).1.val ≤ n := Nat.le_of_lt_succ (decodePhpVar n v).1.isLt
            rw [decide_eq_true hle_n, Bool.and_true]
            by_cases hlt : (decodePhpVar n v).2.val < k'
            · have hne : ((decodePhpVar n v).2 == j) = false :=
                beq_false_of_ne (fun heq => by have hv := congrArg Fin.val heq; dsimp only [j] at hv; omega)
              have hlt1 : (decodePhpVar n v).2.val < k' + 1 := Nat.lt_succ_of_lt hlt
              simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            · by_cases heq : (decodePhpVar n v).2 = j
              · have hjb : ((decodePhpVar n v).2 == j) = true := beq_iff_eq.mpr heq
                have hlt1 : (decodePhpVar n v).2.val < k' + 1 := by rw [heq]; dsimp only [j]; omega
                simp only [hlt, hjb, hlt1, ↓reduceIte, Bool.false_eq_true]
                omega
              · have hne : ((decodePhpVar n v).2 == j) = false := beq_false_of_ne heq
                have hvne : (decodePhpVar n v).2.val ≠ k' := fun h => heq (Fin.ext h)
                have hnot1 : ¬((decodePhpVar n v).2.val < k' + 1) := by omega
                simp only [hlt, hne, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · rw [prev.spec.2, hole.spec.2]; omega }⟩

private theorem phpAllPigeons (n : Nat) :
    ∀ (k : Nat), k ≤ n + 1 →
    ∀ (base : CPBuilder (phpCNF n)) (zeroIdx : Nat),
      zeroIdx < base.steps.length →
      (∀ v, (base.run.getD zeroIdx (.zero _)).coeffs v = 0) →
      (base.run.getD zeroIdx (.zero _)).rhs = 0 →
      Nonempty (PHPOut n base
        (fun l =>
          (∀ v : Fin ((n + 1) * n),
            l.coeffs v = if (decodePhpVar n v).1.val < k then 1 else 0) ∧
          l.rhs = (k : Int))
        (2 * k))
  | 0, _, base, zeroIdx, hz_lt, hz_c, hz_r =>
      ⟨{
        b := base, idx := zeroIdx, idx_lt := hz_lt,
        ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
        len_le := Nat.le_refl _,
        unary_le := by simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        spec := ⟨fun v => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hz_c v,
          by rw [Int.ofNat_zero]; exact hz_r⟩ }⟩
  | k' + 1, hk, base, zeroIdx, hz_lt, hz_c, hz_r => by
      obtain ⟨prev⟩ := phpAllPigeons n k' (Nat.le_of_succ_le hk) base zeroIdx hz_lt hz_c hz_r
      let i : Fin (n + 1) := ⟨k', hk⟩
      let c := phpTotalityClause n i
      have hc_val : (CPStep.axiomClause c).isValid (phpCNF n) prev.b.run = true :=
        decide_eq_true (phpTotalityClause_mem_phpCNF n i)
      obtain ⟨⟨b₁, cIdx⟩, hst1, hcIdx, hc_lt, hc_eq, _, hu1⟩ := prev.b.push (.axiomClause c) hc_val
      dsimp only at hst1 hcIdx hc_lt hc_eq hu1
      have hu1_step : cpStepUnarySize prev.b.run (.axiomClause c) ≤ 18 * (n + 1) ^ 3 := by
        dsimp only [cpStepUnarySize]
        have hw := cplineqUnaryWeight_phpLine_le n (l := clauseToCPLineq c)
          (fun v => by rw [rcpLB_phpTotality_coeffs]; split_ifs <;> omega)
          (by rw [rcpLB_phpTotality_rhs]; omega)
        have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
        omega
      have hprev_lt₁ : prev.idx < b₁.steps.length := by
        rw [hst1, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt prev.idx_lt
      have hprev_eq1 : b₁.run.getD prev.idx (.zero _) = prev.b.run.getD prev.idx (.zero _) :=
        (prev.b.run_mono hst1 prev.idx_lt).2
      have hpc : ∀ v, ((b₁.run.getD prev.idx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
        rw [hprev_eq1, prev.spec.1 v]; split_ifs <;> omega
      have hpr : (b₁.run.getD prev.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hprev_eq1, prev.spec.2]; omega
      have hcc : ∀ v, ((b₁.run.getD cIdx (.zero _)).coeffs v).natAbs ≤ n + 1 := fun v => by
        rw [hc_eq]; dsimp only [CPStep.ineq]; rw [rcpLB_phpTotality_coeffs]; split_ifs <;> omega
      have hcr : (b₁.run.getD cIdx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hc_eq]; dsimp only [CPStep.ineq]; rw [rcpLB_phpTotality_rhs]; omega
      obtain ⟨⟨b₂, addIdx⟩, hst2, haddIdx, hadd_lt, hadd_eq, hlen2, hg2, hu2⟩ :=
        phpPushAdd b₁ hprev_lt₁ hc_lt hpc hpr hcc hcr
      dsimp only at hst2 haddIdx hadd_lt hadd_eq hlen2 hg2 hu2
      have hext1 : prev.b.steps.length ≤ b₁.steps.length := by
        rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _
      have hg1 : ∀ q < prev.b.steps.length, b₁.run.getD q (.zero _) = prev.b.run.getD q (.zero _) :=
        fun q hq => (prev.b.run_mono hst1 hq).2
      have hext12 := php_ext_trans prev.ext_len prev.ext_get hext1 hg1
      have hext23 := php_ext_trans hext12.1 hext12.2 (by rw [hlen2]; exact Nat.le_succ _) hg2
      refine ⟨{
        b := b₂, idx := addIdx, idx_lt := hadd_lt,
        ext_len := hext23.1, ext_get := hext23.2,
        len_le := by
          have h1 : b₁.steps.length = prev.b.steps.length + 1 := by
            rw [hst1, List.length_append, List.length_singleton]
          have hp := prev.len_le
          omega,
        unary_le := by
          have hp := prev.unary_le
          have hm : 2 * k' * (18 * (n + 1) ^ 3) + 18 * (n + 1) ^ 3 + 18 * (n + 1) ^ 3 =
              (2 * (k' + 1)) * (18 * (n + 1) ^ 3) := by ring
          omega,
        spec := by
          rw [hadd_eq, hprev_eq1, hc_eq]; dsimp only [CPStep.ineq, CPLineq.add]
          refine ⟨fun v => ?_, ?_⟩
          · rw [prev.spec.1 v, rcpLB_phpTotality_coeffs]
            by_cases hlt : (decodePhpVar n v).1.val < k'
            · have hne : ((decodePhpVar n v).1 == i) = false :=
                beq_false_of_ne (fun heq => by have hv := congrArg Fin.val heq; dsimp only [i] at hv; omega)
              have hlt1 : (decodePhpVar n v).1.val < k' + 1 := Nat.lt_succ_of_lt hlt
              simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            · by_cases heq : (decodePhpVar n v).1 = i
              · have hib : ((decodePhpVar n v).1 == i) = true := beq_iff_eq.mpr heq
                have hlt1 : (decodePhpVar n v).1.val < k' + 1 := by rw [heq]; dsimp only [i]; omega
                simp only [hlt, hib, hlt1, ↓reduceIte, Bool.false_eq_true]; rfl
              · have hne : ((decodePhpVar n v).1 == i) = false := beq_false_of_ne heq
                have hvne : (decodePhpVar n v).1.val ≠ k' := fun h => heq (Fin.ext h)
                have hnot1 : ¬((decodePhpVar n v).1.val < k' + 1) := by omega
                simp only [hlt, hne, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · rw [prev.spec.2, rcpLB_phpTotality_rhs]; omega }⟩

/-- **Explicit `O(n^3)`-Step, `O(n^6)`-Weight Cutting Planes Refutation of `PHP_n`:**
Constructs a Cutting Planes refutation `π : CPProof (phpCNF n)` with simultaneously polynomial
line count `π.size ≤ 3 * (n + 1) ^ 3`, polynomial unary weight
`cpProofUnaryWeightSize π ≤ 54 * (n + 1) ^ 6`, and polynomial binary bit size
`cpProofBitSize π ≤ 70 * (n + 1) ^ 6`. -/
theorem cp_php_poly_small_weight (n : Nat) :
    ∃ π : CPProof (phpCNF n),
      π.size ≤ 3 * (n + 1) ^ 3 ∧
      cpProofUnaryWeightSize π ≤ 54 * (n + 1) ^ 6 ∧
      cpProofBitSize π ≤ 70 * (n + 1) ^ 6 := by
  cases n with
  | zero =>
      have hc_mem : ([] : Clause ((0 + 1) * 0)) ∈ phpCNF 0 :=
        phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
      have hval : cpStepsValid (phpCNF 0) [] [CPStep.axiomClause []] = true := by
        simp only [cpStepsValid, CPStep.isValid, decide_eq_true hc_mem, Bool.and_self]
      let π : CPProof (phpCNF 0) :=
        { steps := [CPStep.axiomClause []]
          valid := hval
          nonempty := List.cons_ne_nil _ _
          last_contra := by
            simp only [cpRun, CPStep.ineq, clauseToCPLineq, CPLineq.isContradiction, intSum_nil,
              List.all_eq_true, Bool.and_eq_true]
            exact ⟨fun v _ => rfl, rfl⟩ }
      have hsz : π.size = 1 := rfl
      have hun : cpProofUnaryWeightSize π = 3 := by
        simp [cpProofUnaryWeightSize, cpStepsUnarySizeAux, cpStepUnarySize, π,
          cplineqUnaryWeight, clauseToCPLineq, intSum_nil]
      have hbit : cpProofBitSize π ≤ cpProofUnaryWeightSize π + (3 * ((0 + 1) * 0) + 2) * π.size :=
        cpProofBitSize_le_unary π
      refine ⟨π, by omega, by omega, by omega⟩
  | succ m =>
      let n := m + 1
      have hn : 1 ≤ n := Nat.succ_pos m
      let b0 := CPBuilder.empty (phpCNF n)
      obtain ⟨⟨b1, ax0Idx⟩, hst1, hax0Idx, hax0_lt, hax0_eq, _, hu1⟩ :=
        b0.push (.axiomNonneg (phpVar n ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hn⟩)) rfl
      dsimp only at hst1 hax0Idx hax0_lt hax0_eq hu1
      have hsc_val : (CPStep.scale 0 0).isValid (phpCNF n) b1.run = true := by
        dsimp only [CPStep.isValid]; rw [b1.run_length, hst1]; rfl
      obtain ⟨⟨b2, scIdx⟩, hst2, hscIdx, hz_lt, hz_eq, _, hu2⟩ := b1.push (.scale 0 0) hsc_val
      dsimp only at hst2 hscIdx hz_lt hz_eq hu2
      have hscIdx1 : scIdx = 1 := by rw [hscIdx, hst1]; rfl
      have hget1 : b2.run.getD 1 (.zero _) = b2.run.getD scIdx (.zero _) :=
        congrArg (fun idx => b2.run.getD idx (.zero _)) hscIdx1.symm
      have hz_c : ∀ v, (b2.run.getD 1 (.zero _)).coeffs v = 0 := fun v => by
        rw [hget1, hz_eq]; dsimp only [CPStep.ineq, CPLineq.scale]; exact Int.zero_mul _
      have hz_r : (b2.run.getD 1 (.zero _)).rhs = 0 := by
        rw [hget1, hz_eq]; dsimp only [CPStep.ineq, CPLineq.scale]; exact Int.zero_mul _
      have hb2_len : b2.steps.length = 2 := by
        rw [hst2, hst1, List.length_append, List.length_append]; rfl
      have hz_lt1 : 1 < b2.steps.length := by rw [hb2_len]; decide
      obtain ⟨holesOut⟩ := phpAllHoles n hn n (Nat.le_refl n) b2 1 hz_lt1 hz_c hz_r
      have hz_lt' : 1 < holesOut.b.steps.length := Nat.lt_of_lt_of_le hz_lt1 holesOut.ext_len
      have hz_c' : ∀ v, (holesOut.b.run.getD 1 (.zero _)).coeffs v = 0 := fun v => by
        rw [holesOut.ext_get 1 hz_lt1, hz_c v]
      have hz_r' : (holesOut.b.run.getD 1 (.zero _)).rhs = 0 := by
        rw [holesOut.ext_get 1 hz_lt1, hz_r]
      obtain ⟨pigOut⟩ := phpAllPigeons n (n + 1) (Nat.le_refl _) holesOut.b 1 hz_lt' hz_c' hz_r'
      have hholes_lt' : holesOut.idx < pigOut.b.steps.length :=
        Nat.lt_of_lt_of_le holesOut.idx_lt pigOut.ext_len
      have hholes_eq : pigOut.b.run.getD holesOut.idx (.zero _) =
          holesOut.b.run.getD holesOut.idx (.zero _) :=
        pigOut.ext_get holesOut.idx holesOut.idx_lt
      have hhc : ∀ v, ((pigOut.b.run.getD holesOut.idx (.zero _)).coeffs v).natAbs ≤ n + 1 :=
        fun v => by rw [hholes_eq, holesOut.spec.1 v]; split_ifs <;> omega
      have hhr : (pigOut.b.run.getD holesOut.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [hholes_eq, holesOut.spec.2]; omega
      have hpc : ∀ v, ((pigOut.b.run.getD pigOut.idx (.zero _)).coeffs v).natAbs ≤ n + 1 :=
        fun v => by rw [pigOut.spec.1 v]; split_ifs <;> omega
      have hpr : (pigOut.b.run.getD pigOut.idx (.zero _)).rhs.natAbs ≤ 2 * (n + 1) := by
        rw [pigOut.spec.2]; omega
      obtain ⟨⟨bFin, finIdx⟩, hstFin, hfinIdx, hfin_lt, hfin_eq, hlenFin, _, huFin⟩ :=
        phpPushAdd pigOut.b hholes_lt' pigOut.idx_lt hhc hhr hpc hpr
      dsimp only at hstFin hfinIdx hfin_lt hfin_eq hlenFin huFin
      have hcontra : (bFin.run.getD (bFin.steps.length - 1) (.zero _)).isContradiction = true := by
        have hidx_eq : bFin.steps.length - 1 = finIdx := by
          rw [hlenFin, Nat.add_sub_cancel, ← hfinIdx]
        rw [hidx_eq, hfin_eq, hholes_eq]
        dsimp only [CPLineq.add, CPLineq.isContradiction]
        rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun v _ => ?_, ?_⟩
        · rw [beq_iff_eq, holesOut.spec.1 v, pigOut.spec.1 v]
          simp only [(decodePhpVar n v).2.isLt, (decodePhpVar n v).1.isLt, ↓reduceIte]
          rfl
        · rw [holesOut.spec.2, pigOut.spec.2]
          have h1 : (1 : Int) ≤ -(n : Int) + ((n + 1 : Nat) : Int) := by omega
          exact decide_eq_true h1
      have hne : bFin.steps ≠ [] := fun h => by
        rw [h, List.length_nil] at hlenFin; cases hlenFin
      let π : CPProof (phpCNF n) :=
        { steps := bFin.steps, valid := bFin.valid, nonempty := hne, last_contra := hcontra }
      have h3 : (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) := Nat.pow_succ (n + 1) 2
      have h1 : 2 + n * (2 * n + 2) ≤ 2 * (n + 1) ^ 2 := by
        have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
        have hmul : n * (2 * n + 2) = 2 * (n * n) + 2 * n := by ring
        rw [hsq, hmul]; omega
      have hholes_bound : n * (2 + n * (2 * n + 2)) ≤ 2 * (n + 1) ^ 3 := by
        have hstep2 := Nat.le_trans (Nat.mul_le_mul_left n h1)
          (Nat.mul_le_mul_right _ (Nat.le_succ n))
        have hcube : (n + 1) * (2 * (n + 1) ^ 2) = 2 * (n + 1) ^ 3 := by ring
        exact hcube ▸ hstep2
      have hlin_bound : 2 + 2 * (n + 1) + 1 ≤ (n + 1) ^ 3 := by
        have h2le : 2 ≤ n + 1 := Nat.succ_le_succ hn
        have h4le : 4 ≤ (n + 1) ^ 2 :=
          (show (2 : Nat) ^ 2 = 4 from rfl) ▸ Nat.pow_le_pow_left h2le 2
        have h4mul : 4 * (n + 1) ≤ (n + 1) ^ 3 := h3 ▸ Nat.mul_le_mul_right (n + 1) h4le
        omega
      have htot_steps : 2 + n * (2 + n * (2 * n + 2)) + 2 * (n + 1) + 1 ≤ 3 * (n + 1) ^ 3 := by
        omega
      have hcubic : π.size ≤ 3 * (n + 1) ^ 3 := by
        have hh := holesOut.len_le
        have hp := pigOut.len_le
        dsimp only [π, CPProof.size]
        omega
      have hub2 : cpStepsUnarySizeAux [] b2.steps ≤ 2 * (18 * (n + 1) ^ 3) := by
        have hb0_u : cpStepsUnarySizeAux [] b0.steps = 0 := rfl
        have hu1s : cpStepUnarySize b0.run (.axiomNonneg (phpVar n ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hn⟩)) ≤
            18 * (n + 1) ^ 3 := by
          dsimp only [cpStepUnarySize]
          have hw := cplineqUnaryWeight_phpLine_le n
            (l := spBoxNonneg (phpVar n ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hn⟩))
            (fun v => by dsimp only [spBoxNonneg]; split_ifs <;> omega)
            (by dsimp only [spBoxNonneg]; omega)
          have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
          omega
        have hu2s : cpStepUnarySize b1.run (.scale 0 0) ≤ 18 * (n + 1) ^ 3 := by
          dsimp only [cpStepUnarySize]
          have hget0 : b1.run.getD 0 (.zero _) = b1.run.getD ax0Idx (.zero _) :=
            congrArg (fun k => b1.run.getD k (.zero _)) hax0Idx.symm
          have h10 : b1.run.getD 0 (.zero _) = spBoxNonneg (phpVar n ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hn⟩) := by
            rw [hget0, hax0_eq]; rfl
          have hw1 : cplineqUnaryWeight (b1.run.getD 0 (.zero _)) ≤ 4 * (n + 1) ^ 3 := by
            rw [h10]
            exact cplineqUnaryWeight_phpLine_le n
              (l := spBoxNonneg (phpVar n ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hn⟩))
              (fun v => by dsimp only [spBoxNonneg]; split_ifs <;> omega)
              (by dsimp only [spBoxNonneg]; omega)
          have hw2 : cplineqUnaryWeight ((b1.run.getD 0 (.zero _)).scale 0) ≤ 4 * (n + 1) ^ 3 := by
            refine cplineqUnaryWeight_phpLine_le n (fun v => ?_) ?_
            · dsimp only [CPLineq.scale]; rw [Int.natCast_zero, Int.zero_mul]; omega
            · dsimp only [CPLineq.scale]; rw [Int.natCast_zero, Int.zero_mul]; omega
          have hc3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
          omega
        omega
      have hunary : cpProofUnaryWeightSize π ≤ 54 * (n + 1) ^ 6 := by
        dsimp only [cpProofUnaryWeightSize, π]
        have hh := holesOut.unary_le
        have hp := pigOut.unary_le
        set C := 18 * (n + 1) ^ 3
        have hexp : (2 + n * (2 + n * (2 * n + 2)) + 2 * (n + 1) + 1) * C =
            2 * C + n * (2 + n * (2 * n + 2)) * C + 2 * (n + 1) * C + C := by ring
        have hstep_le : cpStepsUnarySizeAux [] bFin.steps ≤
            (2 + n * (2 + n * (2 * n + 2)) + 2 * (n + 1) + 1) * C := by
          omega
        calc cpStepsUnarySizeAux [] bFin.steps
            ≤ (2 + n * (2 + n * (2 * n + 2)) + 2 * (n + 1) + 1) * C := hstep_le
          _ ≤ (3 * (n + 1) ^ 3) * C := Nat.mul_le_mul_right C htot_steps
          _ = 54 * (n + 1) ^ 6 := by dsimp only [C]; ring
      have hbit : cpProofBitSize π ≤ 70 * (n + 1) ^ 6 := by
        have hb := cpProofBitSize_le_unary π
        have hlin : 3 * ((n + 1) * n) + 2 ≤ 5 * (n + 1) ^ 3 := by
          have hpos : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
          have hmul : (n + 1) * n ≤ (n + 1) ^ 3 := by
            have h2 : (n + 1) * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
            have h3' : (n + 1) * (n + 1) ≤ (n + 1) ^ 3 := by
              rw [h3, Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
            exact Nat.le_trans h2 h3'
          omega
        have hprod : (3 * ((n + 1) * n) + 2) * π.size ≤ 15 * (n + 1) ^ 6 := by
          calc (3 * ((n + 1) * n) + 2) * π.size
              ≤ (5 * (n + 1) ^ 3) * (3 * (n + 1) ^ 3) := Nat.mul_le_mul hlin hcubic
            _ = 15 * (n + 1) ^ 6 := by ring
        omega
      exact ⟨π, hcubic, hunary, hbit⟩

/-- **Polynomial `R_1(CP)` & `Unary-R_1(CP)` Refutations of `PHP_n`:**
Every `phpCNF n` has an explicit width-`1` `R_1(CP)` refutation with `≤ 3 * (n + 1)^3 + 1` lines,
`≤ 108 * (n + 1)^6 + 1` unary weight, and `≤ 140 * (n + 1)^6 + 1` bit size. -/
theorem r1cp_php_poly_size (n : Nat) :
    ∃ π : BoundedWidthRCPProof 1 (phpCNF n),
      π.steps.length ≤ 3 * (n + 1) ^ 3 + 1 ∧
      π.toRCPProof.unarySize ≤ 108 * (n + 1) ^ 6 + 1 ∧
      π.toRCPProof.bitSize ≤ 140 * (n + 1) ^ 6 + 1 := by
  obtain ⟨πCP, hsz, hun, hbit⟩ := cp_php_poly_small_weight n
  dsimp only [CPProof.size] at hsz
  obtain ⟨πR, hrLen, hrBit, hrUn⟩ := cp_to_r1cp πCP
  exact ⟨πR, by omega, by omega, by omega⟩

/-- **Polynomial `R(CP)` & `Unary-R(CP)` Refutations of `PHP_n`.** -/
theorem rcp_php_poly_size (n : Nat) :
    ∃ π : RCPProof (phpCNF n),
      π.numLines ≤ 3 * (n + 1) ^ 3 + 1 ∧
      π.unarySize ≤ 108 * (n + 1) ^ 6 + 1 ∧
      π.bitSize ≤ 140 * (n + 1) ^ 6 + 1 := by
  obtain ⟨πR, h1, h2, h3⟩ := r1cp_php_poly_size n
  exact ⟨πR.toRCPProof, h1, h2, h3⟩

/-- **Polynomial `Tree-R(CP)` Refutations of `PHP_n` (`≤ 64 * (n + 1) ^ 4`):**
Derived from the balanced `sp_refutes_php_poly` refutation via `spToTreeRCP`. -/
theorem treeRCP_php_poly_size (n : Nat) :
    ∃ π : TreeRCPProof (phpCNF n), π.size ≤ 64 * (n + 1) ^ 4 := by
  obtain ⟨πSP, _, hproof, _⟩ := sp_refutes_php_poly n
  exact ⟨spToTreeRCP πSP, Nat.le_trans (spToTreeRCP_size_le πSP) (by omega)⟩

/-! ### Part 3C: `DAGRes ≤_p Unary-R_1(CP)` & `DAGRes ≤_p R_1(CP)` -/

private theorem ceilDiv_two_mul_sub_one (R : Int) : ceilDiv (2 * R - 1) 2 = R := by
  dsimp only [ceilDiv]
  have h1 : -(2 * R - 1) = 1 + (2 : Int) * (-R) := by omega
  have h2 : (1 + (2 : Int) * (-R)) / (2 : Int) = -R := by
    rw [Int.add_mul_ediv_left 1 (-R) (by decide), (by decide : (1 : Int) / 2 = 0), Int.zero_add]
  rw [h1]
  change -((1 + (2 : Int) * (-R)) / (2 : Int)) = R
  rw [h2, Int.neg_neg]

private theorem rcpLB_memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact or_congr_right ih

private theorem rcpLB_clauseIsTaut_iff {n : Nat} (c : Clause n) :
    clauseIsTaut c = true ↔ ∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c := by
  dsimp only [clauseIsTaut]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, _, hv⟩
    simp only [Bool.and_eq_true, clauseHasPos, clauseHasNeg, rcpLB_memBool_iff] at hv
    exact ⟨v, hv⟩
  · rintro ⟨v, hp, hn⟩
    refine ⟨v, List.mem_finRange v, ?_⟩
    simp only [Bool.and_eq_true, clauseHasPos, clauseHasNeg, rcpLB_memBool_iff]
    exact ⟨hp, hn⟩

private def uCountEq {α : Type} [DecidableEq α] (xs : List α) (a : α) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + uCountEq xs a

private theorem uCountEq_le_length {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    uCountEq xs a ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => dsimp only [uCountEq, List.length_cons]; split_ifs <;> omega

private theorem uCountEq_pos_iff_mem {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    0 < uCountEq xs a ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uCountEq]
  | cons x xs ih =>
      dsimp only [uCountEq, List.mem_cons]
      by_cases hxa : x = a
      · subst hxa; simp
      · have hne : a ≠ x := Ne.symm hxa
        simp [hxa, hne, ih]

private theorem rcpLB_intSum_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : intSum xs f ≤ intSum xs g := by
  induction xs with
  | nil => simp only [intSum_nil, Int.le_refl]
  | cons x xs ih =>
      rw [intSum_cons, intSum_cons]
      exact Int.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem uClauseToCPLineq_coeffs {n : Nat} (c : Clause n) (v : Fin n) :
    (clauseToCPLineq c).coeffs v =
      (uCountEq c ⟨v, true⟩ : Int) - (uCountEq c ⟨v, false⟩ : Int) := by
  induction c with
  | nil => simp [clauseToCPLineq, uCountEq, intSum_nil]
  | cons l ls ih =>
      rcases l with ⟨lv, lsgn⟩
      dsimp only [clauseToCPLineq, uCountEq] at ih ⊢
      rw [intSum_cons, ih]
      by_cases hlv : lv = v
      · subst hlv
        have hself : (lv == lv) = true := beq_iff_eq.mpr rfl
        cases lsgn
        · have hp : ({ var := lv, sign := false } : Lit n) ≠ ⟨lv, true⟩ := fun h => by cases h
          have hn : ({ var := lv, sign := false } : Lit n) = ⟨lv, false⟩ := rfl
          simp only [hself, ↓reduceIte, hp, hn, Bool.false_eq_true, Nat.zero_add,
            Int.natCast_add]
          omega
        · have hp : ({ var := lv, sign := true } : Lit n) = ⟨lv, true⟩ := rfl
          have hn : ({ var := lv, sign := true } : Lit n) ≠ ⟨lv, false⟩ := fun h => by cases h
          simp only [hself, ↓reduceIte, hp, hn, Nat.zero_add, Int.natCast_add]
          omega
      · have hne : (lv == v) = false := beq_false_of_ne hlv
        have hp : ({ var := lv, sign := lsgn } : Lit n) ≠ ⟨v, true⟩ :=
          fun h => hlv (congrArg Lit.var h)
        have hn : ({ var := lv, sign := lsgn } : Lit n) ≠ ⟨v, false⟩ :=
          fun h => hlv (congrArg Lit.var h)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hp, hn, Nat.zero_add, Int.zero_add]

private theorem uCountNeg_eq {n : Nat} (c : Clause n) (v : Fin n) :
    (uCountEq c ⟨v, false⟩ : Int) =
      intSum c (fun l => if l.var == v then (if l.sign then 0 else 1) else 0) := by
  induction c with
  | nil => simp [uCountEq, intSum_nil]
  | cons l ls ih =>
      rcases l with ⟨lv, lsgn⟩
      dsimp only [uCountEq]; rw [intSum_cons, ← ih]
      by_cases hlv : lv = v
      · subst hlv
        have hself : (lv == lv) = true := beq_iff_eq.mpr rfl
        cases lsgn
        · have hn : ({ var := lv, sign := false } : Lit n) = ⟨lv, false⟩ := rfl
          simp only [hself, ↓reduceIte, hn, Bool.false_eq_true, Int.natCast_add]
          omega
        · have hn : ({ var := lv, sign := true } : Lit n) ≠ ⟨lv, false⟩ := fun h => by cases h
          simp only [hself, ↓reduceIte, hn, Nat.zero_add, Int.zero_add]
      · have hne : (lv == v) = false := beq_false_of_ne hlv
        have hn : ({ var := lv, sign := lsgn } : Lit n) ≠ ⟨v, false⟩ :=
          fun h => hlv (congrArg Lit.var h)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hn, Nat.zero_add, Int.zero_add]

private theorem uClauseToCPLineq_rhs {n : Nat} (c : Clause n) :
    (clauseToCPLineq c).rhs =
      1 - intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) := by
  dsimp only [clauseToCPLineq]
  congr 1
  have h1 : intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) =
      intSum (List.finRange n) (fun v =>
        intSum c (fun l => if l.var == v then (if l.sign then (0 : Int) else 1) else 0)) :=
    intSum_congr fun v _ => uCountNeg_eq c v
  rw [h1, intSum_comm]
  refine intSum_congr fun l _ => ?_
  rw [rcpLB_intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
    (fun w _ hne => by rw [beq_false_of_ne (Ne.symm hne)]; simp)]
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem canonClauseIneq_bounds {n : Nat} (c : Clause n) :
    (∀ v : Fin n, ((canonClauseIneq c).coeffs v).natAbs ≤ 1) ∧
    (canonClauseIneq c).rhs.natAbs ≤ n + 1 := by
  dsimp only [canonClauseIneq]
  split_ifs with ht
  · exact ⟨fun _ => by dsimp only [CPLineq.zero]; decide, by dsimp only [CPLineq.zero]; omega⟩
  · refine ⟨fun v => by dsimp only; split_ifs <;> decide, ?_⟩
    have h0 : (0 : Int) ≤ intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) :=
      intSum_nonneg fun v _ => by split_ifs <;> omega
    have hle : intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) ≤
        (n : Int) := by
      have hc : intSum (List.finRange n) (fun _ => (1 : Int)) = (n : Int) := by
        rw [intSum_const, List.length_finRange, Int.mul_one]
      rw [← hc]
      exact rcpLB_intSum_le _ _ _ fun v _ => by split_ifs <;> omega
    dsimp only
    set S := intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0)
    omega

private structure UOut {n : Nat} (cnf : CNF n) (base : CPBuilder cnf)
    (P : CPLineq n → Prop) (budget : Nat) (uBudget : Nat) where
  b : CPBuilder cnf
  idx : Nat
  idx_lt : idx < b.steps.length
  ext_len : base.steps.length ≤ b.steps.length
  ext_get : ∀ k < base.steps.length, b.run.getD k (.zero n) = base.run.getD k (.zero n)
  len_le : b.steps.length ≤ base.steps.length + budget
  unary_le : cpStepsUnarySizeAux [] b.steps ≤ cpStepsUnarySizeAux [] base.steps + uBudget
  spec : P (b.run.getD idx (.zero n))

private theorem u_ext_trans {n : Nat} {cnf : CNF n} {b₁ b₂ b₃ : CPBuilder cnf}
    (hl12 : b₁.steps.length ≤ b₂.steps.length)
    (hg12 : ∀ k < b₁.steps.length, b₂.run.getD k (.zero n) = b₁.run.getD k (.zero n))
    (hl23 : b₂.steps.length ≤ b₃.steps.length)
    (hg23 : ∀ k < b₂.steps.length, b₃.run.getD k (.zero n) = b₂.run.getD k (.zero n)) :
    b₁.steps.length ≤ b₃.steps.length ∧
    ∀ k < b₁.steps.length, b₃.run.getD k (.zero n) = b₁.run.getD k (.zero n) :=
  ⟨Nat.le_trans hl12 hl23, fun k hk => by rw [hg23 k (Nat.lt_of_lt_of_le hk hl12), hg12 k hk]⟩

private theorem uSimAddBound {n : Nat} {cnf : CNF n} (base : CPBuilder cnf)
    (curIdx : Nat) (hcur : curIdx < base.steps.length)
    (v : Fin n) (isUpper : Bool) (k : Nat)
    {M R : Nat}
    (hcur_c : ∀ w : Fin n, ((base.run.getD curIdx (.zero n)).coeffs w).natAbs ≤ M)
    (hcur_r : (base.run.getD curIdx (.zero n)).rhs.natAbs ≤ R) :
    Nonempty (UOut cnf base
      (fun l =>
        (∀ w : Fin n, l.coeffs w =
          (base.run.getD curIdx (.zero n)).coeffs w +
            (if w == v then (if isUpper then -(k : Int) else (k : Int)) else 0)) ∧
        l.rhs = (base.run.getD curIdx (.zero n)).rhs + (if isUpper then -(k : Int) else 0))
      3 (12 + 2 * (n * M + R) + 4 * k + 3 * (n * k) + 2 * n)) := by
  let ax : CPStep n := if isUpper then .axiomUpper v else .axiomNonneg v
  have hax_val : ax.isValid cnf base.run = true := by cases isUpper <;> rfl
  obtain ⟨⟨b1, axIdx⟩, hst1, haxIdx, hax_lt, hax_eq, _, hu1⟩ := base.push ax hax_val
  dsimp only at hst1 haxIdx hax_lt hax_eq hu1
  have hsc_val : (CPStep.scale k axIdx).isValid cnf b1.run = true := by
    dsimp only [CPStep.isValid]; rw [b1.run_length]; exact decide_eq_true hax_lt
  obtain ⟨⟨b2, scIdx⟩, hst2, hscIdx, hsc_lt, hsc_eq, _, hu2⟩ := b1.push (.scale k axIdx) hsc_val
  dsimp only at hst2 hscIdx hsc_lt hsc_eq hu2
  have hcur2 : curIdx < b2.steps.length := by
    rw [hst2, hst1, List.length_append, List.length_append, List.length_singleton]; omega
  have hadd_val : (CPStep.add curIdx scIdx).isValid cnf b2.run = true := by
    dsimp only [CPStep.isValid]
    rw [b2.run_length, decide_eq_true hcur2, decide_eq_true hsc_lt]; rfl
  obtain ⟨⟨b3, addIdx⟩, hst3, haddIdx, hadd_lt, hadd_eq, _, hu3⟩ :=
    b2.push (.add curIdx scIdx) hadd_val
  dsimp only at hst3 haddIdx hadd_lt hadd_eq hu3
  have hcur_eq : b2.run.getD curIdx (.zero n) = base.run.getD curIdx (.zero n) := by
    rw [(b1.run_mono hst2 (by rw [hst1, List.length_append]; omega)).2,
      (base.run_mono hst1 hcur).2]
  have hax_eq' : b1.run.getD axIdx (.zero n) = ax.ineq base.run := hax_eq
  have hsc_eq' : b2.run.getD scIdx (.zero n) = (ax.ineq base.run).scale k := by
    rw [hsc_eq]; dsimp only [CPStep.ineq]; rw [hax_eq']; rfl
  have hw_ax_fix : cplineqUnaryWeight (ax.ineq base.run) ≤ n + 2 := by
    cases isUpper <;> dsimp only [ax, CPStep.ineq]
    · exact Nat.le_trans (spBoxNonneg_unaryWeight_le v) (Nat.le_succ _)
    · exact spBoxUpper_unaryWeight_le v
  have hw_sc : cplineqUnaryWeight ((ax.ineq base.run).scale k) ≤ n * k + k + 1 := by
    refine cplineqUnaryWeight_le_of_bounds (B := k) (R := k) (fun w => ?_) ?_
    · cases isUpper <;> dsimp only [ax, CPStep.ineq, CPLineq.scale] <;>
        rw [Int.natAbs_mul, Int.natAbs_natCast] <;> by_cases hwv : w = v <;> simp [hwv]
    · cases isUpper <;> dsimp only [ax, CPStep.ineq, CPLineq.scale] <;>
        rw [Int.natAbs_mul, Int.natAbs_natCast] <;> simp
  have hw_cur : cplineqUnaryWeight (base.run.getD curIdx (.zero n)) ≤ n * M + R + 1 :=
    cplineqUnaryWeight_le_of_bounds hcur_c hcur_r
  have hu1_b : cpStepUnarySize base.run ax ≤ 1 + (n + 2) := by
    cases isUpper <;> dsimp only [ax, cpStepUnarySize]
    · exact Nat.add_le_add_left (Nat.le_trans (spBoxNonneg_unaryWeight_le v) (Nat.le_succ _)) 1
    · exact Nat.add_le_add_left (spBoxUpper_unaryWeight_le v) 1
  have hu2_b : cpStepUnarySize b1.run (.scale k axIdx) ≤ 1 + k + (n + 2) + (n * k + k + 1) := by
    dsimp only [cpStepUnarySize]
    rw [hax_eq']
    omega
  have hu3_b : cpStepUnarySize b2.run (.add curIdx scIdx) ≤
      1 + (n * M + R + 1) + (n * k + k + 1) + ((n * M + R + 1) + (n * k + k + 1)) := by
    dsimp only [cpStepUnarySize]
    rw [hcur_eq, hsc_eq']
    have hadd_le := cplineqUnaryWeight_add_le (base.run.getD curIdx (.zero n))
      ((ax.ineq base.run).scale k)
    omega
  have hext1 : base.steps.length ≤ b1.steps.length := by
    rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _
  have hext2 : b1.steps.length ≤ b2.steps.length := by
    rw [hst2, List.length_append, List.length_singleton]; exact Nat.le_succ _
  have hext3 : b2.steps.length ≤ b3.steps.length := by
    rw [hst3, List.length_append, List.length_singleton]; exact Nat.le_succ _
  have hext12 := u_ext_trans hext1 (fun q hq => (base.run_mono hst1 hq).2)
    hext2 (fun q hq => (b1.run_mono hst2 hq).2)
  have hext_fin := u_ext_trans hext12.1 hext12.2 hext3 (fun q hq => (b2.run_mono hst3 hq).2)
  refine ⟨{
    b := b3, idx := addIdx, idx_lt := hadd_lt,
    ext_len := hext_fin.1, ext_get := hext_fin.2,
    len_le := by
      have h1 : b1.steps.length = base.steps.length + 1 := by
        rw [hst1, List.length_append, List.length_singleton]
      have h2 : b2.steps.length = b1.steps.length + 1 := by
        rw [hst2, List.length_append, List.length_singleton]
      have h3 : b3.steps.length = b2.steps.length + 1 := by
        rw [hst3, List.length_append, List.length_singleton]
      omega,
    unary_le := by
      omega,
    spec := by
      rw [hadd_eq]
      dsimp only [CPStep.ineq, CPLineq.add]
      rw [hcur_eq, hsc_eq']
      cases isUpper
      · refine ⟨fun w => ?_, ?_⟩
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]
          by_cases hwv : w = v
          · simp [hwv, beq_iff_eq.mpr hwv]
          · simp [hwv, beq_false_of_ne hwv]
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]; simp
      · refine ⟨fun w => ?_, ?_⟩
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]
          by_cases hwv : w = v
          · simp [hwv, beq_iff_eq.mpr hwv]
          · simp [hwv, beq_false_of_ne hwv]
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]; simp }⟩

private theorem uSimAdjustVars {n : Nat} {cnf : CNF n} :
    ∀ (vs : List (Fin n)), vs.Nodup →
    ∀ (dPos dNeg : Fin n → Nat) (base : CPBuilder cnf) (startIdx : Nat),
      startIdx < base.steps.length →
      ∀ (B0 R0 K : Nat),
      (∀ w : Fin n, dPos w ≤ K ∧ dNeg w ≤ K) →
      (∀ w ∈ vs, ((base.run.getD startIdx (.zero n)).coeffs w).natAbs ≤ B0) →
      (∀ w : Fin n, ((base.run.getD startIdx (.zero n)).coeffs w).natAbs ≤ B0 + K) →
      (base.run.getD startIdx (.zero n)).rhs.natAbs ≤ R0 →
      Nonempty (UOut cnf base
        (fun l =>
          (∀ w : Fin n, l.coeffs w =
            (base.run.getD startIdx (.zero n)).coeffs w +
              (if w ∈ vs then (dPos w : Int) - (dNeg w : Int) else 0)) ∧
          l.rhs = (base.run.getD startIdx (.zero n)).rhs -
            intSum vs (fun v => (dNeg v : Int)))
        (6 * vs.length)
        (vs.length * (24 + 4 * (n * (B0 + K) + (R0 + vs.length * K)) + 8 * K + 6 * (n * K) + 4 * n)))
  | [], _, _, _, base, startIdx, hstart, _, _, _, _, _, _, _ =>
      ⟨{
        b := base, idx := startIdx, idx_lt := hstart,
        ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
        len_le := Nat.le_refl _,
        unary_le := by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        spec := ⟨fun _ => by simp, by simp [intSum_nil]⟩ }⟩
  | v :: vs, hnd, dPos, dNeg, base, startIdx, hstart, B0, R0, K, hK, hB_vs, hB_all, hR0 => by
      have ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hBv : ((base.run.getD startIdx (.zero n)).coeffs v).natAbs ≤ B0 :=
        hB_vs v List.mem_cons_self
      have hR_le1 : (base.run.getD startIdx (.zero n)).rhs.natAbs ≤ R0 + (v :: vs).length * K :=
        Nat.le_trans hR0 (Nat.le_add_right _ _)
      obtain ⟨out1⟩ := uSimAddBound base startIdx hstart v false (dPos v) hB_all hR_le1
      have h1_c : ∀ w : Fin n, ((out1.b.run.getD out1.idx (.zero n)).coeffs w).natAbs ≤ B0 + K :=
        fun w => by
          rw [out1.spec.1 w]
          by_cases hwv : w = v
          · subst hwv; have := (hK w).1
            simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
          · have hbf : (w == v) = false := beq_false_of_ne hwv
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
            exact hB_all w
      have h1_r : (out1.b.run.getD out1.idx (.zero n)).rhs.natAbs ≤ R0 + (v :: vs).length * K := by
        rw [out1.spec.2]; simpa only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] using hR_le1
      obtain ⟨out2⟩ := uSimAddBound out1.b out1.idx out1.idx_lt v true (dNeg v) h1_c h1_r
      have h2_c_vs : ∀ w ∈ vs, ((out2.b.run.getD out2.idx (.zero n)).coeffs w).natAbs ≤ B0 :=
        fun w hw => by
          rw [out2.spec.1 w, out1.spec.1 w]
          have hwv : w ≠ v := fun heq => hv_nin (heq ▸ hw)
          have hbf : (w == v) = false := beq_false_of_ne hwv
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          exact hB_vs w (List.mem_cons_of_mem _ hw)
      have h2_c_all : ∀ w : Fin n, ((out2.b.run.getD out2.idx (.zero n)).coeffs w).natAbs ≤ B0 + K :=
        fun w => by
          rw [out2.spec.1 w, out1.spec.1 w]
          by_cases hwv : w = v
          · subst hwv; have := (hK w).1; have := (hK w).2
            simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
          · have hbf : (w == v) = false := beq_false_of_ne hwv
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
            exact hB_all w
      have h2_r : (out2.b.run.getD out2.idx (.zero n)).rhs.natAbs ≤ R0 + K := by
        rw [out2.spec.2, out1.spec.2]
        have := (hK v).2
        simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero, ↓reduceIte]
        omega
      obtain ⟨out3⟩ := uSimAdjustVars vs hvs_nd dPos dNeg out2.b out2.idx out2.idx_lt
        B0 (R0 + K) K hK h2_c_vs h2_c_all h2_r
      have hext12 := u_ext_trans out1.ext_len out1.ext_get out2.ext_len out2.ext_get
      have hext_fin := u_ext_trans hext12.1 hext12.2 out3.ext_len out3.ext_get
      refine ⟨{
        b := out3.b, idx := out3.idx, idx_lt := out3.idx_lt,
        ext_len := hext_fin.1, ext_get := hext_fin.2,
        len_le := by
          have h1 := out1.len_le; have h2 := out2.len_le; have h3 := out3.len_le
          have hlen_eq : (v :: vs).length = vs.length + 1 := rfl
          omega,
        unary_le := by
          have hu1 := out1.unary_le; have hu2 := out2.unary_le; have hu3 := out3.unary_le
          have hk1 := (hK v).1; have hk2 := (hK v).2
          have hR_eq : R0 + K + vs.length * K = R0 + (v :: vs).length * K := by
            rw [List.length_cons, Nat.succ_mul]; omega
          have hu3' : cpStepsUnarySizeAux [] out3.b.steps ≤
              cpStepsUnarySizeAux [] out2.b.steps +
                vs.length * (24 + 4 * (n * (B0 + K) + (R0 + (v :: vs).length * K)) +
                  8 * K + 6 * (n * K) + 4 * n) :=
            Nat.le_trans hu3 (by rw [hR_eq])
          set C := 24 + 4 * (n * (B0 + K) + (R0 + (v :: vs).length * K)) +
            8 * K + 6 * (n * K) + 4 * n
          have htail : (12 + 2 * (n * (B0 + K) + (R0 + (v :: vs).length * K)) +
              4 * dPos v + 3 * (n * dPos v) + 2 * n) +
              (12 + 2 * (n * (B0 + K) + (R0 + (v :: vs).length * K)) +
              4 * dNeg v + 3 * (n * dNeg v) + 2 * n) ≤ C := by
            have hn1 : n * dPos v ≤ n * K := Nat.mul_le_mul_left n hk1
            have hn2 : n * dNeg v ≤ n * K := Nat.mul_le_mul_left n hk2
            dsimp only [C]
            omega
          have hcons : (v :: vs).length * C = vs.length * C + C := by
            rw [List.length_cons, Nat.succ_mul]
          omega,
        spec := by
          refine ⟨fun w => ?_, ?_⟩
          · rw [out3.spec.1 w, out2.spec.1 w, out1.spec.1 w]
            by_cases hwv : w = v
            · subst hwv
              simp only [List.mem_cons, true_or, ↓reduceIte, beq_self_eq_true, hv_nin,
                Bool.false_eq_true]
              omega
            · have hbf : (w == v) = false := beq_false_of_ne hwv
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hwv, false_or,
                Int.add_zero]
          · rw [out3.spec.2, out2.spec.2, out1.spec.2, intSum_cons]
            simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
            omega }⟩

private theorem uSimDivStep {n : Nat} {cnf : CNF n} (base : CPBuilder cnf)
    (idx : Nat) (hidx : idx < base.steps.length) (d : Nat) (hd : 0 < d)
    (hdiv : ∀ v : Fin n, ((base.run.getD idx (.zero n)).coeffs v) % (d : Int) = 0)
    {M R : Nat}
    (hc : ∀ v : Fin n, ((base.run.getD idx (.zero n)).coeffs v).natAbs ≤ M)
    (hr : (base.run.getD idx (.zero n)).rhs.natAbs ≤ R) :
    Nonempty (UOut cnf base (fun l => l = (base.run.getD idx (.zero n)).div d) 1
      (1 + d + 2 * (n * M + R + 1))) := by
  have hval : (CPStep.div d idx).isValid cnf base.run = true := by
    dsimp only [CPStep.isValid]
    rw [base.run_length, decide_eq_true hidx, decide_eq_true hd, Bool.true_and, Bool.true_and,
      List.all_eq_true]
    intro v _; exact beq_iff_eq.mpr (hdiv v)
  obtain ⟨⟨b1, divIdx⟩, hst1, _, hdiv_lt, hdiv_eq, _, hu1⟩ := base.push (.div d idx) hval
  dsimp only at hst1 hdiv_lt hdiv_eq hu1
  have hw1 : cplineqUnaryWeight (base.run.getD idx (.zero n)) ≤ n * M + R + 1 :=
    cplineqUnaryWeight_le_of_bounds hc hr
  have hw2 := cplineqUnaryWeight_div_le (base.run.getD idx (.zero n)) hd
  refine ⟨{
    b := b1, idx := divIdx, idx_lt := hdiv_lt,
    ext_len := by rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _,
    ext_get := fun q hq => (base.run_mono hst1 hq).2,
    len_le := by rw [hst1, List.length_append, List.length_singleton],
    unary_le := by
      dsimp only [cpStepUnarySize] at hu1
      omega,
    spec := by rw [hdiv_eq]; rfl }⟩

private theorem uSimAxiomClause {n : Nat} {cnf : CNF n} (base : CPBuilder cnf)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : base.run.getD zeroIdx (.zero n) = .zero n)
    (c : Clause n) (hc : c ∈ cnf) :
    Nonempty (UOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)
      (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2))) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      b := base, idx := zeroIdx, idx_lt := hzero_lt,
      ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
      len_le := Nat.le_add_right _ _, unary_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ v : Fin n, ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) :=
      fun v ⟨hp, hn⟩ => htaut ((rcpLB_clauseIsTaut_iff c).mpr
        ⟨v, rcpLB_memBool_iff.mp hp, rcpLB_memBool_iff.mp hn⟩)
    have hax_val : (CPStep.axiomClause c).isValid cnf base.run = true := decide_eq_true hc
    obtain ⟨⟨b1, cIdx⟩, hst1, hcIdx, hc_lt, hc_eq, _, hu1⟩ :=
      base.push (.axiomClause c) hax_val
    dsimp only at hst1 hcIdx hc_lt hc_eq hu1
    let M : Nat := c.length + 1
    have hMpos : 0 < M := Nat.succ_pos _
    have hM_cnf : M ≤ cnfSize cnf := length_lt_cnfSize hc
    let dPos : Fin n → Nat := fun v => if clauseHasPos c v then M - uCountEq c ⟨v, true⟩ else 0
    let dNeg : Fin n → Nat := fun v => if clauseHasNeg c v then M - uCountEq c ⟨v, false⟩ else 0
    have hK : ∀ w : Fin n, dPos w ≤ M ∧ dNeg w ≤ M := fun w => by
      dsimp only [dPos, dNeg]; constructor <;> split_ifs <;> omega
    have hc0 : ∀ w : Fin n, ((b1.run.getD cIdx (.zero n)).coeffs w).natAbs ≤ M := fun w => by
      rw [hc_eq]; dsimp only [CPStep.ineq]; rw [uClauseToCPLineq_coeffs]
      have h1 := uCountEq_le_length c ⟨w, true⟩
      have h2 := uCountEq_le_length c ⟨w, false⟩
      dsimp only [M]; omega
    have hr0 : (b1.run.getD cIdx (.zero n)).rhs.natAbs ≤ M := by
      rw [hc_eq]; dsimp only [CPStep.ineq]; rw [uClauseToCPLineq_rhs]
      have hsum_nn : 0 ≤ intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) :=
        intSum_nonneg fun _ _ => Int.natCast_nonneg _
      have hsum_le : intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) ≤
          (c.length : Int) := by
        have h1 : intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) =
            intSum c (fun l => if l.sign then (0 : Int) else 1) := by
          have h2 : intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) =
              intSum (List.finRange n) (fun v =>
                intSum c (fun l => if l.var == v then (if l.sign then (0 : Int) else 1) else 0)) :=
            intSum_congr fun v _ => uCountNeg_eq c v
          rw [h2, intSum_comm]
          refine intSum_congr fun l _ => ?_
          rw [rcpLB_intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
            (fun w _ hne => by rw [beq_false_of_ne (Ne.symm hne)]; simp)]
          simp only [beq_self_eq_true, ↓reduceIte]
        rw [h1]
        have hc_const : intSum c (fun _ => (1 : Int)) = (c.length : Int) := by
          rw [intSum_const, Int.mul_one]
        rw [← hc_const]
        exact rcpLB_intSum_le _ _ _ fun l _ => by cases l.sign <;> decide
      dsimp only [M]; omega
    obtain ⟨adj⟩ := uSimAdjustVars (List.finRange n) (List.nodup_finRange n) dPos dNeg
      b1 cIdx hc_lt M M M hK (fun w _ => hc0 w) (fun w => Nat.le_trans (hc0 w) (Nat.le_add_right _ _)) hr0
    have hcoeff_adj : ∀ v : Fin n,
        (adj.b.run.getD adj.idx (.zero n)).coeffs v =
          (M : Int) * (if clauseHasPos c v then 1 else if clauseHasNeg c v then -1 else 0) := by
      intro v
      rw [adj.spec.1 v, hc_eq]; dsimp only [CPStep.ineq]; rw [uClauseToCPLineq_coeffs]
      simp only [List.mem_finRange, ↓reduceIte, dPos, dNeg]
      by_cases hp : clauseHasPos c v = true
      · have hn : clauseHasNeg c v = false := Bool.eq_false_iff.mpr fun h => hnotBoth v ⟨hp, h⟩
        have hcn0 : uCountEq c ⟨v, false⟩ = 0 := by
          cases hc0' : uCountEq c ⟨v, false⟩ with
          | zero => rfl
          | succ m =>
              exfalso
              have hnt : clauseHasNeg c v = true :=
                rcpLB_memBool_iff.mpr ((uCountEq_pos_iff_mem c ⟨v, false⟩).mp (by omega))
              rw [hn] at hnt; cases hnt
        have hle : uCountEq c ⟨v, true⟩ ≤ M := Nat.le_trans (uCountEq_le_length c _) (Nat.le_succ _)
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte, hcn0]; omega
      · have hpF : clauseHasPos c v = false := Bool.eq_false_iff.mpr hp
        have hcp0 : uCountEq c ⟨v, true⟩ = 0 := by
          cases hc0' : uCountEq c ⟨v, true⟩ with
          | zero => rfl
          | succ m =>
              exfalso
              have hpt : clauseHasPos c v = true :=
                rcpLB_memBool_iff.mpr ((uCountEq_pos_iff_mem c ⟨v, true⟩).mp (by omega))
              rw [hpF] at hpt; cases hpt
        by_cases hn : clauseHasNeg c v = true
        · have hle : uCountEq c ⟨v, false⟩ ≤ M := Nat.le_trans (uCountEq_le_length c _) (Nat.le_succ _)
          simp only [hpF, hn, Bool.false_eq_true, ↓reduceIte, hcp0]; omega
        · have hnF : clauseHasNeg c v = false := Bool.eq_false_iff.mpr hn
          have hcn0 : uCountEq c ⟨v, false⟩ = 0 := by
            cases hc0' : uCountEq c ⟨v, false⟩ with
            | zero => rfl
            | succ m =>
                exfalso
                have hnt : clauseHasNeg c v = true :=
                  rcpLB_memBool_iff.mpr ((uCountEq_pos_iff_mem c ⟨v, false⟩).mp (by omega))
                rw [hnF] at hnt; cases hnt
          simp only [hpF, hnF, Bool.false_eq_true, ↓reduceIte, hcp0, hcn0]; omega
    have hrhs_adj : (adj.b.run.getD adj.idx (.zero n)).rhs =
        1 - (M : Int) * intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) := by
      rw [adj.spec.2, hc_eq]; dsimp only [CPStep.ineq]; rw [uClauseToCPLineq_rhs, intSum_mul_left]
      have hsum : intSum (List.finRange n) (fun v => (uCountEq c ⟨v, false⟩ : Int)) +
          intSum (List.finRange n) (fun v => (dNeg v : Int)) =
          intSum (List.finRange n) (fun v => (M : Int) * (if clauseHasNeg c v then 1 else 0)) := by
        rw [← intSum_add]
        refine intSum_congr fun v _ => ?_
        dsimp only [dNeg]
        by_cases hn : clauseHasNeg c v = true
        · have hle : uCountEq c ⟨v, false⟩ ≤ M := Nat.le_trans (uCountEq_le_length c _) (Nat.le_succ _)
          simp only [hn, ↓reduceIte]; omega
        · have hnF : clauseHasNeg c v = false := Bool.eq_false_iff.mpr hn
          have hcn0 : uCountEq c ⟨v, false⟩ = 0 := by
            cases hc0' : uCountEq c ⟨v, false⟩ with
            | zero => rfl
            | succ m =>
                exfalso
                have hnt : clauseHasNeg c v = true :=
                  rcpLB_memBool_iff.mpr ((uCountEq_pos_iff_mem c ⟨v, false⟩).mp (by omega))
                rw [hnF] at hnt; cases hnt
          simp only [hnF, Bool.false_eq_true, ↓reduceIte, hcn0]; omega
      omega
    have hdiv_all : ∀ v : Fin n, (adj.b.run.getD adj.idx (.zero n)).coeffs v % (M : Int) = 0 := by
      intro v; rw [hcoeff_adj v, Int.mul_emod_right]
    have hadj_c : ∀ v : Fin n, ((adj.b.run.getD adj.idx (.zero n)).coeffs v).natAbs ≤ M := fun v => by
      rw [hcoeff_adj v, Int.natAbs_mul, Int.natAbs_natCast]
      split_ifs <;> simp
    have hadj_r : (adj.b.run.getD adj.idx (.zero n)).rhs.natAbs ≤ (n + 1) * M := by
      rw [hrhs_adj]
      have h0 : 0 ≤ intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) :=
        intSum_nonneg fun _ _ => by split_ifs <;> omega
      have hle : intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) ≤
          (n : Int) := by
        have hc' : intSum (List.finRange n) (fun _ => (1 : Int)) = (n : Int) := by
          rw [intSum_const, List.length_finRange, Int.mul_one]
        rw [← hc']
        exact rcpLB_intSum_le _ _ _ fun _ _ => by split_ifs <;> omega
      have hmul : (M : Int) * intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) ≤
          (n : Int) * (M : Int) := by
        have := Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg M)
        rw [Int.mul_comm (M : Int) (n : Int)] at this; exact this
      have hnn : 0 ≤ (M : Int) * intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) :=
        Int.mul_nonneg (Int.natCast_nonneg M) h0
      rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨divOut⟩ := uSimDivStep adj.b adj.idx adj.idx_lt M hMpos hdiv_all hadj_c hadj_r
    have hext1 : base.steps.length ≤ b1.steps.length := by
      rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _
    have hext12 := u_ext_trans hext1 (fun q hq => (base.run_mono hst1 hq).2)
      adj.ext_len adj.ext_get
    have hext_fin := u_ext_trans hext12.1 hext12.2 divOut.ext_len divOut.ext_get
    refine ⟨{
      b := divOut.b, idx := divOut.idx, idx_lt := divOut.idx_lt,
      ext_len := hext_fin.1, ext_get := hext_fin.2,
      len_le := by
        have h1 : b1.steps.length = base.steps.length + 1 := by
          rw [hst1, List.length_append, List.length_singleton]
        have h2 : adj.b.steps.length ≤ b1.steps.length + 6 * n :=
          Nat.le_trans adj.len_le (by rw [List.length_finRange])
        have h3 := divOut.len_le
        omega,
      unary_le := by
        have hu1_b : cpStepUnarySize base.run (.axiomClause c) ≤ 1 + (n * M + M + 1) := by
          dsimp only [cpStepUnarySize]
          have hc' : ∀ w, ((clauseToCPLineq c).coeffs w).natAbs ≤ M := fun w => by
            rw [uClauseToCPLineq_coeffs]
            have h1 := uCountEq_le_length c ⟨w, true⟩
            have h2 := uCountEq_le_length c ⟨w, false⟩
            dsimp only [M]; omega
          have hr' : (clauseToCPLineq c).rhs.natAbs ≤ M := by
            simpa only [hc_eq, CPStep.ineq] using hr0
          have := cplineqUnaryWeight_le_of_bounds hc' hr'
          omega
        have hu_adj : cpStepsUnarySizeAux [] adj.b.steps ≤
            cpStepsUnarySizeAux [] b1.steps +
              n * (24 + 4 * (n * (M + M) + (M + n * M)) + 8 * M + 6 * (n * M) + 4 * n) :=
          Nat.le_trans adj.unary_le (by rw [List.length_finRange])
        have hu_div := divOut.unary_le
        set S := cnfSize cnf + n + 2
        have hM_S : M ≤ S := by dsimp only [S]; omega
        have hS2 : 2 ≤ S := by dsimp only [S]; omega
        have hnS : n ≤ S := by dsimp only [S]; omega
        have h_term1 : 24 + 4 * (n * (M + M) + (M + n * M)) + 8 * M + 6 * (n * M) + 4 * n ≤
            50 * (n + 1) * S := by
          have h1 : n * (M + M) ≤ 2 * n * S := by nlinarith
          have h2 : M + n * M ≤ (n + 1) * S := by nlinarith
          have h3 : n * M ≤ n * S := by nlinarith
          nlinarith
        have h_loop : n * (24 + 4 * (n * (M + M) + (M + n * M)) + 8 * M + 6 * (n * M) + 4 * n) ≤
            50 * (n + 1) ^ 2 * S := by
          have := Nat.mul_le_mul_left n h_term1
          nlinarith
        have h_div_b : 1 + M + 2 * (n * M + (n + 1) * M + 1) ≤ 10 * (n + 1) ^ 2 * S := by
          nlinarith
        have h_ax_b : 1 + (n * M + M + 1) ≤ 10 * (n + 1) ^ 2 * S := by nlinarith
        nlinarith,
      spec := by
        rw [divOut.spec]
        dsimp only [CPLineq.div, canonClauseIneq]
        rw [htautF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        · funext v; rw [hcoeff_adj v, Int.mul_ediv_cancel_left _ (by omega)]
        · rw [hrhs_adj]
          let K : Nat := ((List.finRange n).filter (fun v => clauseHasNeg c v)).length
          have hK_eq : intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) =
              (K : Int) := by
            suffices h : ∀ (l : List (Fin n)),
                intSum l (fun v => if clauseHasNeg c v then (1 : Int) else 0) =
                  ((l.filter (fun v => clauseHasNeg c v)).length : Int) from h (List.finRange n)
            intro l
            induction l with
            | nil => simp [intSum_nil]
            | cons x xs ih =>
                rw [intSum_cons, List.filter_cons, ih]
                (cases clauseHasNeg c x <;> simp); omega
          rw [hK_eq]
          dsimp only [ceilDiv]
          have hnum : -(1 - (M : Int) * (K : Int)) = ((M : Int) * (K : Int) - 1) := by omega
          have hM1 : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
          by_cases hK0 : K = 0
          · simp only [hK0, Int.ofNat_zero, Int.mul_zero, Int.sub_zero]
            have hm1 : (-1 : Int) / (M : Int) = -1 := by
              have hq : (-1 : Int) = (M : Int) * (-1) + ((M - 1 : Nat) : Int) := by rw [hM1]; ring
              conv_lhs => rw [hq]
              rw [Int.mul_add_ediv_left _ _ (by omega),
                Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.add_zero]
            change -((-1 : Int) / (M : Int)) = 1 - ((0 : Nat) : Int)
            rw [hm1]; decide
          · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
            have hK1 : (K : Int) = ((K - 1 : Nat) : Int) + 1 := by omega
            have hnum2 : -(1 - (M : Int) * (K : Int)) =
                ((M - 1 : Nat) : Int) + (M : Int) * ((K - 1 : Nat) : Int) := by
              rw [hM1, hK1]; ring
            rw [hnum2, Int.add_mul_ediv_left _ _ (by omega),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]
            omega }⟩

private theorem uSimWeaken {n : Nat} {cnf : CNF n} (base : CPBuilder cnf)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : base.run.getD zeroIdx (.zero n) = .zero n)
    (c₀ c : Clause n) (hsub : ∀ l ∈ c₀, l ∈ c)
    (idx0 : Nat) (hidx0 : idx0 < base.steps.length)
    (hspec0 : base.run.getD idx0 (.zero n) = canonClauseIneq c₀) :
    Nonempty (UOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)
      (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2))) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      b := base, idx := zeroIdx, idx_lt := hzero_lt,
      ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
      len_le := Nat.le_add_right _ _, unary_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ v : Fin n, ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) :=
      fun v ⟨hp, hn⟩ => htaut ((rcpLB_clauseIsTaut_iff c).mpr
        ⟨v, rcpLB_memBool_iff.mp hp, rcpLB_memBool_iff.mp hn⟩)
    have ht0F : clauseIsTaut c₀ = false := by
      cases h : clauseIsTaut c₀ with
      | false => rfl
      | true =>
          obtain ⟨v, hp, hn⟩ := (rcpLB_clauseIsTaut_iff c₀).mp h
          exact False.elim (htaut ((rcpLB_clauseIsTaut_iff c).mpr ⟨v, hsub _ hp, hsub _ hn⟩))
    let dPos : Fin n → Nat := fun v => if clauseHasPos c v && !clauseHasPos c₀ v then 1 else 0
    let dNeg : Fin n → Nat := fun v => if clauseHasNeg c v && !clauseHasNeg c₀ v then 1 else 0
    have hK : ∀ w : Fin n, dPos w ≤ 1 ∧ dNeg w ≤ 1 := fun w => by
      dsimp only [dPos, dNeg]; constructor <;> split_ifs <;> omega
    have hb0 : (∀ w : Fin n, ((base.run.getD idx0 (.zero n)).coeffs w).natAbs ≤ 1) ∧
        (base.run.getD idx0 (.zero n)).rhs.natAbs ≤ n + 1 := by
      rw [hspec0]; exact canonClauseIneq_bounds c₀
    obtain ⟨adj⟩ := uSimAdjustVars (List.finRange n) (List.nodup_finRange n) dPos dNeg
      base idx0 hidx0 1 (n + 1) 1 hK (fun w _ => hb0.1 w)
      (fun w => Nat.le_trans (hb0.1 w) (Nat.le_add_right _ _)) hb0.2
    refine ⟨{
      b := adj.b, idx := adj.idx, idx_lt := adj.idx_lt,
      ext_len := adj.ext_len, ext_get := adj.ext_get,
      len_le := by
        have h : adj.b.steps.length ≤ base.steps.length + 6 * n :=
          Nat.le_trans adj.len_le (by rw [List.length_finRange])
        omega,
      unary_le := by
        have h : cpStepsUnarySizeAux [] adj.b.steps ≤
            cpStepsUnarySizeAux [] base.steps +
              n * (24 + 4 * (n * (1 + 1) + (n + 1 + n * 1)) + 8 * 1 + 6 * (n * 1) + 4 * n) :=
          Nat.le_trans adj.unary_le (by rw [List.length_finRange])
        set S := cnfSize cnf + n + 2
        have hS : n + 1 ≤ S := by dsimp only [S]; omega
        have hS2 : 2 ≤ S := by dsimp only [S]; omega
        have hn1 : n ≤ S := by dsimp only [S]; omega
        have ht1 : 24 + 4 * (n * (1 + 1) + (n + 1 + n * 1)) + 8 * 1 + 6 * (n * 1) + 4 * n ≤
            50 * (n + 1) * S := by nlinarith
        have ht2 : n * (24 + 4 * (n * (1 + 1) + (n + 1 + n * 1)) + 8 * 1 + 6 * (n * 1) + 4 * n) ≤
            80 * (n + 1) ^ 2 * S := by
          have := Nat.mul_le_mul_left n ht1
          nlinarith
        exact Nat.le_trans h (Nat.add_le_add_left ht2 _),
      spec := by
        apply cplineq_ext
        · intro v
          rw [adj.spec.1 v, hspec0]
          dsimp only [canonClauseIneq]; rw [ht0F, htautF]
          simp only [List.mem_finRange, Bool.false_eq_true, ↓reduceIte, dPos, dNeg]
          have hpos_imp : clauseHasPos c₀ v = true → clauseHasPos c v = true :=
            fun h => rcpLB_memBool_iff.mpr (hsub _ (rcpLB_memBool_iff.mp h))
          have hneg_imp : clauseHasNeg c₀ v = true → clauseHasNeg c v = true :=
            fun h => rcpLB_memBool_iff.mpr (hsub _ (rcpLB_memBool_iff.mp h))
          cases hp₀ : clauseHasPos c₀ v <;> cases hn₀ : clauseHasNeg c₀ v <;>
            cases hp : clauseHasPos c v <;> cases hn : clauseHasNeg c v <;>
            simp only [hp₀, hn₀, hp, hn, Bool.not_true, Bool.not_false, Bool.and_true,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          all_goals first
            | rfl
            | exact False.elim (hnotBoth v ⟨hp, hn⟩)
            | (have := hpos_imp hp₀; rw [hp] at this; cases this)
            | (have := hneg_imp hn₀; rw [hn] at this; cases this)
        · rw [adj.spec.2, hspec0]
          dsimp only [canonClauseIneq]; rw [ht0F, htautF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum : intSum (List.finRange n) (fun v => if clauseHasNeg c₀ v then (1 : Int) else 0) +
              intSum (List.finRange n) (fun v => (dNeg v : Int)) =
              intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) := by
            rw [← intSum_add]
            refine intSum_congr fun v _ => ?_
            dsimp only [dNeg]
            have hneg_imp : clauseHasNeg c₀ v = true → clauseHasNeg c v = true :=
              fun h => rcpLB_memBool_iff.mpr (hsub _ (rcpLB_memBool_iff.mp h))
            cases hn₀ : clauseHasNeg c₀ v <;> cases hn : clauseHasNeg c v <;> simp
            have := hneg_imp hn₀; rw [hn] at this; cases this
          omega }⟩

private theorem uSimResolve {n : Nat} {cnf : CNF n} (base : CPBuilder cnf)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : base.run.getD zeroIdx (.zero n) = .zero n)
    (v : Fin n) (cL cR c : Clause n)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (idxL idxR : Nat) (hidxL : idxL < base.steps.length) (hidxR : idxR < base.steps.length)
    (hspecL : base.run.getD idxL (.zero n) = canonClauseIneq cL)
    (hspecR : base.run.getD idxR (.zero n) = canonClauseIneq cR) :
    Nonempty (UOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)
      (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2))) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      b := base, idx := zeroIdx, idx_lt := hzero_lt,
      ext_len := Nat.le_refl _, ext_get := fun _ _ => rfl,
      len_le := Nat.le_add_right _ _, unary_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ w : Fin n, ¬ (clauseHasPos c w = true ∧ clauseHasNeg c w = true) :=
      fun w ⟨hp, hn⟩ => htaut ((rcpLB_clauseIsTaut_iff c).mpr
        ⟨w, rcpLB_memBool_iff.mp hp, rcpLB_memBool_iff.mp hn⟩)
    by_cases htL : clauseIsTaut cL = true
    · obtain ⟨u, hup, hun⟩ := (rcpLB_clauseIsTaut_iff cL).mp htL
      by_cases huv : u = v
      · subst huv
        have hsubRc : ∀ l ∈ cR, l ∈ c := fun l hl =>
          (hsubR l hl).elim (fun h => h ▸ (hsubL ⟨u, false⟩ hun).elim (fun e => by cases e) id) id
        exact uSimWeaken base zeroIdx hzero_lt hzero_eq cR c hsubRc idxR hidxR hspecR
      · exfalso
        have hup' := (hsubL _ hup).elim (fun h => absurd (congrArg Lit.var h) huv) id
        have hun' := (hsubL _ hun).elim (fun h => by cases h) id
        exact htaut ((rcpLB_clauseIsTaut_iff c).mpr ⟨u, hup', hun'⟩)
    · by_cases htR : clauseIsTaut cR = true
      · obtain ⟨u, hup, hun⟩ := (rcpLB_clauseIsTaut_iff cR).mp htR
        by_cases huv : u = v
        · subst huv
          have hsubLc : ∀ l ∈ cL, l ∈ c := fun l hl =>
            (hsubL l hl).elim (fun h => h ▸ (hsubR ⟨u, true⟩ hup).elim (fun e => by cases e) id) id
          exact uSimWeaken base zeroIdx hzero_lt hzero_eq cL c hsubLc idxL hidxL hspecL
        · exfalso
          have hup' := (hsubR _ hup).elim (fun h => by cases h) id
          have hun' := (hsubR _ hun).elim (fun h => absurd (congrArg Lit.var h) huv) id
          exact htaut ((rcpLB_clauseIsTaut_iff c).mpr ⟨u, hup', hun'⟩)
      · have htLF : clauseIsTaut cL = false := Bool.eq_false_iff.mpr htL
        have htRF : clauseIsTaut cR = false := Bool.eq_false_iff.mpr htR
        have hadd_val : (CPStep.add idxL idxR).isValid cnf base.run = true := by
          dsimp only [CPStep.isValid]
          rw [base.run_length, decide_eq_true hidxL, decide_eq_true hidxR]; rfl
        obtain ⟨⟨b1, sumIdx⟩, hst1, hsumIdx, hsum_lt, hsum_eq, _, hu1⟩ :=
          base.push (.add idxL idxR) hadd_val
        dsimp only at hst1 hsumIdx hsum_lt hsum_eq hu1
        have hsum_eq' : b1.run.getD sumIdx (.zero n) = (canonClauseIneq cL).add (canonClauseIneq cR) := by
          rw [hsum_eq]; dsimp only [CPStep.ineq]; rw [hspecL, hspecR]
        let cntPos : Fin n → Nat := fun w =>
          (if w ≠ v ∧ clauseHasPos cL w then 1 else 0) + (if clauseHasPos cR w then 1 else 0)
        let cntNeg : Fin n → Nat := fun w =>
          (if clauseHasNeg cL w then 1 else 0) + (if w ≠ v ∧ clauseHasNeg cR w then 1 else 0)
        let dPos : Fin n → Nat := fun w => if clauseHasPos c w then 2 - cntPos w else 0
        let dNeg : Fin n → Nat := fun w => if clauseHasNeg c w then 2 - cntNeg w else 0
        have hK : ∀ w : Fin n, dPos w ≤ 2 ∧ dNeg w ≤ 2 := fun w => by
          dsimp only [dPos, dNeg]; constructor <;> split_ifs <;> omega
        have hbL := canonClauseIneq_bounds cL
        have hbR := canonClauseIneq_bounds cR
        have hs_c : ∀ w : Fin n, ((b1.run.getD sumIdx (.zero n)).coeffs w).natAbs ≤ 2 := fun w => by
          rw [hsum_eq']; dsimp only [CPLineq.add]; have := hbL.1 w; have := hbR.1 w; omega
        have hs_r : (b1.run.getD sumIdx (.zero n)).rhs.natAbs ≤ 2 * n + 2 := by
          rw [hsum_eq']; dsimp only [CPLineq.add]; have := hbL.2; have := hbR.2; omega
        obtain ⟨adj⟩ := uSimAdjustVars (List.finRange n) (List.nodup_finRange n) dPos dNeg
          b1 sumIdx hsum_lt 2 (2 * n + 2) 2 hK (fun w _ => hs_c w)
          (fun w => Nat.le_trans (hs_c w) (Nat.le_add_right _ _)) hs_r
        have hpvL : clauseHasPos cL v = true := rcpLB_memBool_iff.mpr hvL
        have hnvR : clauseHasNeg cR v = true := rcpLB_memBool_iff.mpr hvR
        have hnvL : clauseHasNeg cL v = false := by
          cases h : clauseHasNeg cL v with
          | false => rfl
          | true => exact False.elim (htL ((rcpLB_clauseIsTaut_iff cL).mpr
              ⟨v, hvL, rcpLB_memBool_iff.mp h⟩))
        have hpvR : clauseHasPos cR v = false := by
          cases h : clauseHasPos cR v with
          | false => rfl
          | true => exact False.elim (htR ((rcpLB_clauseIsTaut_iff cR).mpr
              ⟨v, rcpLB_memBool_iff.mp h, hvR⟩))
        have hnotBothL : ∀ w, ¬ (clauseHasPos cL w = true ∧ clauseHasNeg cL w = true) :=
          fun w ⟨hp, hn⟩ => htL ((rcpLB_clauseIsTaut_iff cL).mpr
            ⟨w, rcpLB_memBool_iff.mp hp, rcpLB_memBool_iff.mp hn⟩)
        have hnotBothR : ∀ w, ¬ (clauseHasPos cR w = true ∧ clauseHasNeg cR w = true) :=
          fun w ⟨hp, hn⟩ => htR ((rcpLB_clauseIsTaut_iff cR).mpr
            ⟨w, rcpLB_memBool_iff.mp hp, rcpLB_memBool_iff.mp hn⟩)
        have hcoeff_adj : ∀ w : Fin n,
            (adj.b.run.getD adj.idx (.zero n)).coeffs w =
              2 * (if clauseHasPos c w then 1 else if clauseHasNeg c w then -1 else 0) := by
          intro w
          rw [adj.spec.1 w, hsum_eq']
          dsimp only [CPLineq.add, canonClauseIneq]
          rw [htLF, htRF]
          simp only [List.mem_finRange, Bool.false_eq_true, ↓reduceIte, dPos, dNeg, cntPos, cntNeg]
          by_cases hwv : w = v
          · subst hwv
            simp only [hpvL, hnvL, hpvR, hnvR, ne_eq, not_true_eq_false, false_and,
              Bool.false_eq_true, ↓reduceIte]
            cases hp : clauseHasPos c w <;> cases hn : clauseHasNeg c w <;> simp
            exact False.elim (hnotBoth w ⟨hp, hn⟩)
          · have hpL_imp : clauseHasPos cL w = true → clauseHasPos c w = true := fun h =>
              rcpLB_memBool_iff.mpr ((hsubL _ (rcpLB_memBool_iff.mp h)).elim
                (fun e => absurd (congrArg Lit.var e) hwv) id)
            have hnL_imp : clauseHasNeg cL w = true → clauseHasNeg c w = true := fun h =>
              rcpLB_memBool_iff.mpr ((hsubL _ (rcpLB_memBool_iff.mp h)).elim
                (fun e => by cases e) id)
            have hpR_imp : clauseHasPos cR w = true → clauseHasPos c w = true := fun h =>
              rcpLB_memBool_iff.mpr ((hsubR _ (rcpLB_memBool_iff.mp h)).elim
                (fun e => by cases e) id)
            have hnR_imp : clauseHasNeg cR w = true → clauseHasNeg c w = true := fun h =>
              rcpLB_memBool_iff.mpr ((hsubR _ (rcpLB_memBool_iff.mp h)).elim
                (fun e => absurd (congrArg Lit.var e) hwv) id)
            simp only [hwv, ne_eq, not_false_eq_true, true_and]
            cases hpL : clauseHasPos cL w <;> cases hnL : clauseHasNeg cL w <;>
              cases hpR : clauseHasPos cR w <;> cases hnR : clauseHasNeg cR w <;>
              cases hp : clauseHasPos c w <;> cases hn : clauseHasNeg c w
            all_goals first
              | exact False.elim (hnotBoth w ⟨hp, hn⟩)
              | exact False.elim (hnotBothL w ⟨hpL, hnL⟩)
              | exact False.elim (hnotBothR w ⟨hpR, hnR⟩)
              | (have := hpL_imp hpL; rw [hp] at this; exact absurd this Bool.false_ne_true)
              | (have := hnL_imp hnL; rw [hn] at this; exact absurd this Bool.false_ne_true)
              | (have := hpR_imp hpR; rw [hp] at this; exact absurd this Bool.false_ne_true)
              | (have := hnR_imp hnR; rw [hn] at this; exact absurd this Bool.false_ne_true)
              | rfl
        have hrhs_adj : (adj.b.run.getD adj.idx (.zero n)).rhs =
            2 * (1 - intSum (List.finRange n) (fun w => if clauseHasNeg c w then 1 else 0)) - 1 := by
          rw [adj.spec.2, hsum_eq']
          dsimp only [CPLineq.add, canonClauseIneq]
          rw [htLF, htRF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum_neg : intSum (List.finRange n) (fun w => if clauseHasNeg cL w then (1 : Int) else 0) +
              intSum (List.finRange n) (fun w => if clauseHasNeg cR w then (1 : Int) else 0) +
              intSum (List.finRange n) (fun w => (dNeg w : Int)) =
              1 + 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
            have hv1 : intSum (List.finRange n) (fun w => if w == v then (1 : Int) else 0) = 1 :=
              rcpLB_intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
                (fun w _ hne => by rw [beq_false_of_ne hne]; rfl) |>.trans
                  (by simp only [beq_self_eq_true, ↓reduceIte])
            calc intSum (List.finRange n) (fun w => if clauseHasNeg cL w then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun w => if clauseHasNeg cR w then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun w => (dNeg w : Int))
                = intSum (List.finRange n) (fun w =>
                    (if clauseHasNeg cL w then (1 : Int) else 0) +
                    (if clauseHasNeg cR w then (1 : Int) else 0) + (dNeg w : Int)) := by
                  rw [← intSum_add, ← intSum_add]
              _ = intSum (List.finRange n) (fun w =>
                    (if w == v then (1 : Int) else 0) +
                    2 * (if clauseHasNeg c w then (1 : Int) else 0)) := by
                  refine intSum_congr fun w _ => ?_
                  dsimp only [dNeg, cntNeg]
                  by_cases hwv : w = v
                  · subst hwv
                    simp only [hnvL, hnvR, beq_self_eq_true, ne_eq, not_true_eq_false, false_and,
                      Bool.false_eq_true, ↓reduceIte]
                    cases clauseHasNeg c w <;> simp
                  · have hbf : (w == v) = false := beq_false_of_ne hwv
                    have hnL_imp : clauseHasNeg cL w = true → clauseHasNeg c w = true := fun h =>
                      rcpLB_memBool_iff.mpr ((hsubL _ (rcpLB_memBool_iff.mp h)).elim
                        (fun e => by cases e) id)
                    have hnR_imp : clauseHasNeg cR w = true → clauseHasNeg c w = true := fun h =>
                      rcpLB_memBool_iff.mpr ((hsubR _ (rcpLB_memBool_iff.mp h)).elim
                        (fun e => absurd (congrArg Lit.var e) hwv) id)
                    simp only [hwv, hbf, ne_eq, not_false_eq_true, true_and,
                      Bool.false_eq_true, ↓reduceIte]
                    cases hnL : clauseHasNeg cL w <;> cases hnR : clauseHasNeg cR w <;>
                      cases hn : clauseHasNeg c w
                    all_goals first
                      | (have := hnL_imp hnL; rw [hn] at this; exact absurd this Bool.false_ne_true)
                      | (have := hnR_imp hnR; rw [hn] at this; exact absurd this Bool.false_ne_true)
                      | rfl
              _ = 1 + 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
                  rw [intSum_add, hv1, ← intSum_mul_left]
          omega
        have hdiv_all : ∀ w : Fin n, (adj.b.run.getD adj.idx (.zero n)).coeffs w % (2 : Int) = 0 := by
          intro w; rw [hcoeff_adj w, Int.mul_emod_right]
        have hadj_c : ∀ w : Fin n, ((adj.b.run.getD adj.idx (.zero n)).coeffs w).natAbs ≤ 2 := fun w => by
          rw [hcoeff_adj w]; split_ifs <;> decide
        have hadj_r : (adj.b.run.getD adj.idx (.zero n)).rhs.natAbs ≤ 2 * n + 3 := by
          rw [hrhs_adj]
          have h0 : 0 ≤ intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) :=
            intSum_nonneg fun _ _ => by split_ifs <;> omega
          have hle : intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) ≤
              (n : Int) := by
            have hc' : intSum (List.finRange n) (fun _ => (1 : Int)) = (n : Int) := by
              rw [intSum_const, List.length_finRange, Int.mul_one]
            rw [← hc']
            exact rcpLB_intSum_le _ _ _ fun _ _ => by split_ifs <;> omega
          omega
        obtain ⟨divOut⟩ := uSimDivStep adj.b adj.idx adj.idx_lt 2 (by decide) hdiv_all hadj_c hadj_r
        have hext1 : base.steps.length ≤ b1.steps.length := by
          rw [hst1, List.length_append, List.length_singleton]; exact Nat.le_succ _
        have hext12 := u_ext_trans hext1 (fun q hq => (base.run_mono hst1 hq).2)
          adj.ext_len adj.ext_get
        have hext_fin := u_ext_trans hext12.1 hext12.2 divOut.ext_len divOut.ext_get
        refine ⟨{
          b := divOut.b, idx := divOut.idx, idx_lt := divOut.idx_lt,
          ext_len := hext_fin.1, ext_get := hext_fin.2,
          len_le := by
            have h1 : b1.steps.length = base.steps.length + 1 := by
              rw [hst1, List.length_append, List.length_singleton]
            have h2 : adj.b.steps.length ≤ b1.steps.length + 6 * n :=
              Nat.le_trans adj.len_le (by rw [List.length_finRange])
            have h3 := divOut.len_le
            omega,
          unary_le := by
            have hu1_b : cpStepUnarySize base.run (.add idxL idxR) ≤ 8 * n + 14 := by
              dsimp only [cpStepUnarySize]; rw [hspecL, hspecR]
              have hwL := cplineqUnaryWeight_le_of_bounds hbL.1 hbL.2
              have hwR := cplineqUnaryWeight_le_of_bounds hbR.1 hbR.2
              have hwa := cplineqUnaryWeight_add_le (canonClauseIneq cL) (canonClauseIneq cR)
              omega
            have hu_adj : cpStepsUnarySizeAux [] adj.b.steps ≤
                cpStepsUnarySizeAux [] b1.steps +
                  n * (24 + 4 * (n * (2 + 2) + (2 * n + 2 + n * 2)) + 8 * 2 + 6 * (n * 2) + 4 * n) :=
              Nat.le_trans adj.unary_le (by rw [List.length_finRange])
            have hu_div := divOut.unary_le
            set S := cnfSize cnf + n + 2
            have hS : n + 1 ≤ S := by dsimp only [S]; omega
            have hS2 : 2 ≤ S := by dsimp only [S]; omega
            have hnS : n ≤ S := by dsimp only [S]; omega
            have hadd_b : 8 * n + 14 ≤ 14 * (n + 1) * S := by nlinarith
            have hdiv_b : 1 + 2 + 2 * (n * 2 + (2 * n + 3) + 1) ≤ 12 * (n + 1) * S := by nlinarith
            have hloop_term : 24 + 4 * (n * (2 + 2) + (2 * n + 2 + n * 2)) +
                8 * 2 + 6 * (n * 2) + 4 * n ≤ 50 * (n + 1) * S := by nlinarith
            have hloop : n * (24 + 4 * (n * (2 + 2) + (2 * n + 2 + n * 2)) +
                8 * 2 + 6 * (n * 2) + 4 * n) ≤ 50 * (n + 1) ^ 2 * S := by
              have := Nat.mul_le_mul_left n hloop_term
              nlinarith
            nlinarith,
          spec := by
            rw [divOut.spec]
            dsimp only [CPLineq.div, canonClauseIneq]
            rw [htautF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            · funext w
              have h2 : ((2 : Nat) : Int) = (2 : Int) := rfl
              rw [hcoeff_adj w, h2, Int.mul_ediv_cancel_left _ (by decide)]
            · rw [hrhs_adj]
              exact ceilDiv_two_mul_sub_one _ }⟩

private theorem rcpLB_getD_append_left {α : Type} (d : α) (xs ys : List α) {i : Nat}
    (h : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem rcpLB_getD_append_single {α : Type} (d : α) (xs : List α) (x : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem uSimDagSteps {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (DAGResStep n)) (prevC : List (Clause n))
      (base : CPBuilder cnf) (zeroIdx : Nat),
      zeroIdx < base.steps.length →
      base.run.getD zeroIdx (.zero n) = .zero n →
      ∀ (idxMap : List Nat),
        idxMap.length = prevC.length →
        (∀ i < prevC.length,
          idxMap.getD i 0 < base.steps.length ∧
          base.run.getD (idxMap.getD i 0) (.zero n) = canonClauseIneq (prevC.getD i [])) →
        dagStepsValid cnf prevC ss = true →
        ∃ (bFin : CPBuilder cnf) (idxMap' : List Nat),
          bFin.steps.length ≤ base.steps.length + (6 * n + 2) * ss.length ∧
          cpStepsUnarySizeAux [] bFin.steps ≤
            cpStepsUnarySizeAux [] base.steps + ss.length * (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2)) ∧
          idxMap'.length = (prevC ++ ss.map DAGResStep.clause).length ∧
          ∀ i < (prevC ++ ss.map DAGResStep.clause).length,
            idxMap'.getD i 0 < bFin.steps.length ∧
            bFin.run.getD (idxMap'.getD i 0) (.zero n) =
              canonClauseIneq ((prevC ++ ss.map DAGResStep.clause).getD i [])
  | [], prevC, base, _, _, _, idxMap, hmlen, hinv, _ =>
      ⟨base, idxMap, Nat.le_refl _,
        by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        by simpa using hmlen, by simpa using hinv⟩
  | s :: ss, prevC, base, zeroIdx, hz_lt, hz_eq, idxMap, hlen, hinv, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      rcases hv with ⟨hs_val, hss_val⟩
      have hstep : Nonempty (UOut cnf base (fun l => l = canonClauseIneq s.clause) (6 * n + 2)
          (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2))) := by
        cases s with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hs_val
            exact uSimAxiomClause base zeroIdx hz_lt hz_eq c hs_val
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hget : prevC[idx]? with
            | none => rw [hget] at hs_val; cases hs_val
            | some c₀ =>
                rw [hget] at hs_val
                obtain ⟨hi_lt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
                have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                  of_decide_eq_true (List.all_eq_true.mp hs_val l hl)
                have ⟨hidx0_lt, hspec0⟩ := hinv idx hi_lt
                have hc0_eq : prevC.getD idx [] = c₀ := by
                  rw [List.getD_eq_getElem?_getD, hget]; rfl
                rw [hc0_eq] at hspec0
                exact uSimWeaken base zeroIdx hz_lt hz_eq c₀ c hsub (idxMap.getD idx 0)
                  hidx0_lt hspec0
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hL : prevC[iL]? with
            | none => rw [hL] at hs_val; cases hs_val
            | some cL =>
                cases hR : prevC[iR]? with
                | none => rw [hL, hR] at hs_val; cases hs_val
                | some cR =>
                    rw [hL, hR] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_val
                    obtain ⟨hiL_lt, _⟩ := List.getElem?_eq_some_iff.mp hL
                    obtain ⟨hiR_lt, _⟩ := List.getElem?_eq_some_iff.mp hR
                    have hcL_eq : prevC.getD iL [] = cL := by
                      rw [List.getD_eq_getElem?_getD, hL]; rfl
                    have hcR_eq : prevC.getD iR [] = cR := by
                      rw [List.getD_eq_getElem?_getD, hR]; rfl
                    obtain ⟨hL_lt, hL_eq⟩ := hinv iL hiL_lt
                    obtain ⟨hR_lt, hR_eq⟩ := hinv iR hiR_lt
                    rw [hcL_eq] at hL_eq; rw [hcR_eq] at hR_eq
                    exact uSimResolve base zeroIdx hz_lt hz_eq v cL cR c
                      hs_val.1.1.1 hs_val.1.1.2 hs_val.1.2 hs_val.2
                      (idxMap.getD iL 0) (idxMap.getD iR 0) hL_lt hR_lt hL_eq hR_eq
      obtain ⟨out⟩ := hstep
      have hz_lt' : zeroIdx < out.b.steps.length := Nat.lt_of_lt_of_le hz_lt out.ext_len
      have hz_eq' : out.b.run.getD zeroIdx (.zero n) = .zero n := by
        rw [out.ext_get zeroIdx hz_lt, hz_eq]
      have hinv1 : ∀ i < (prevC ++ [s.clause]).length,
          (idxMap ++ [out.idx]).getD i 0 < out.b.steps.length ∧
          out.b.run.getD ((idxMap ++ [out.idx]).getD i 0) (.zero n) =
            canonClauseIneq ((prevC ++ [s.clause]).getD i []) := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevC.length
        · have hlt' : i < idxMap.length := hlen ▸ hlt
          rw [rcpLB_getD_append_left 0 idxMap [out.idx] hlt',
            rcpLB_getD_append_left [] prevC [s.clause] hlt]
          have ⟨h1, h2⟩ := hinv i hlt
          exact ⟨Nat.lt_of_lt_of_le h1 out.ext_len, by rw [out.ext_get _ h1, h2]⟩
        · have heq : i = prevC.length := by omega
          subst heq
          have h1 : (idxMap ++ [out.idx]).getD prevC.length 0 = out.idx := by
            rw [← hlen]; exact rcpLB_getD_append_single 0 idxMap out.idx
          have h2 : (prevC ++ [s.clause]).getD prevC.length [] = s.clause :=
            rcpLB_getD_append_single [] prevC s.clause
          rw [h1, h2]
          exact ⟨out.idx_lt, out.spec⟩
      obtain ⟨bFin, idxMap', hb_len, hu_len, hmap_len, hb_inv⟩ :=
        uSimDagSteps cnf ss (prevC ++ [s.clause]) out.b zeroIdx hz_lt' hz_eq'
          (idxMap ++ [out.idx]) (by simp [hlen]) hinv1 hss_val
      refine ⟨bFin, idxMap', ?_, ?_, ?_, ?_⟩
      · have h1 := out.len_le
        rw [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · have h1 := out.unary_le
        rw [List.length_cons, Nat.succ_mul]
        omega
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hmap_len
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hb_inv

/-- **Constructive Compilation `DAGRes → Unary-CP` (`DAGRes ≤_p Unary-CP`):**
Every general `DAGResProof` of size `S` compiles to a Cutting Planes refutation `CPProof` with
simultaneously polynomial step count and polynomial unary coefficient weight. -/
theorem dagRes_to_unaryCP {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ πCP : CPProof cnf, cpProofUnaryWeightSize πCP ≤ 100 * (π.size + cnfSize cnf + n + 2) ^ 4 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hnil : ([] : Clause 0) ∈ cnf := by
      have hunsat : cnf.Unsatisfiable := dagRes_sound π
      have hf : cnf.eval (fun v => Fin.elim0 v) = false := hunsat _
      by_contra hnot
      have ht : cnf.eval (fun v => Fin.elim0 v) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        cases c with
        | nil => exact False.elim (hnot hc)
        | cons l _ => exact Fin.elim0 l.var
      rw [ht] at hf; cases hf
    have hval : cpStepsValid cnf [] [.axiomClause []] = true := by
      simp only [cpStepsValid, CPStep.isValid, decide_eq_true hnil, Bool.and_self]
    let πCP : CPProof cnf :=
      { steps := [.axiomClause []]
        valid := hval
        nonempty := List.cons_ne_nil _ _
        last_contra := by
          simp only [cpRun, CPStep.ineq, clauseToCPLineq, CPLineq.isContradiction, intSum_nil,
            List.all_eq_true, Bool.and_eq_true]
          exact ⟨fun v _ => rfl, rfl⟩ }
    have hu : cpProofUnaryWeightSize πCP = 3 := by
      simp [cpProofUnaryWeightSize, cpStepsUnarySizeAux, cpStepUnarySize, πCP,
        cplineqUnaryWeight, clauseToCPLineq, intSum_nil]
    refine ⟨πCP, ?_⟩
    rw [hu]
    have hpow : 1 ≤ (π.size + cnfSize cnf + 0 + 2) ^ 4 := Nat.pow_pos (by omega)
    omega
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    let b0 := CPBuilder.empty cnf
    obtain ⟨⟨b1, _⟩, hst1, _, _, _, _, hu1⟩ := b0.push (.axiomNonneg ⟨0, hnpos⟩) rfl
    dsimp only at hst1 hu1
    have hsc_val : (CPStep.scale 0 0).isValid cnf b1.run = true := by
      dsimp only [CPStep.isValid]; rw [b1.run_length, hst1]; rfl
    obtain ⟨⟨b2, scIdx⟩, hst2, hscIdx, _, hz_eq, _, hu2⟩ := b1.push (.scale 0 0) hsc_val
    dsimp only at hst2 hscIdx hz_eq hu2
    have hidx1 : scIdx = 1 := by rw [hscIdx, hst1]; rfl
    have hget1 : b2.run.getD 1 (.zero n) = b2.run.getD scIdx (.zero n) :=
      congrArg (fun k => b2.run.getD k (.zero n)) hidx1.symm
    have hz_eq' : b2.run.getD 1 (.zero n) = .zero n := by
      rw [hget1, hz_eq]; dsimp only [CPStep.ineq, CPLineq.scale, CPLineq.zero]
      apply cplineq_ext <;> simp [Int.zero_mul]
    have hlen2 : b2.steps.length = 2 := by
      rw [hst2, hst1, List.length_append, List.length_append]; rfl
    have hz_lt1 : 1 < b2.steps.length := by rw [hlen2]; decide
    obtain ⟨bFin, idxMap, _, hu_len, hmap_len, hb_inv⟩ :=
      uSimDagSteps cnf π.steps [] b2 1 hz_lt1 hz_eq' [] rfl (fun _ hi => by simp at hi) π.valid
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hb_inv hmap_len
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let mapped := π.steps.map DAGResStep.clause
    have hlast_lt : π.steps.length - 1 < mapped.length := by
      dsimp only [mapped]; rw [List.length_map]; exact Nat.sub_lt hpos Nat.one_pos
    have ⟨hidx_lt, hidx_eq⟩ := hb_inv (π.steps.length - 1) hlast_lt
    have hcl_last : mapped.getD (π.steps.length - 1) [] = [] := by
      dsimp only [mapped]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos), Option.map_some, Option.getD_some]
      have hgl : π.steps[π.steps.length - 1] = π.steps.getLast π.nonempty := by
        rw [List.getLast_eq_getElem]
      rw [hgl]; exact π.last_nil
    rw [hcl_last] at hidx_eq
    have hadd_val : (CPStep.scale 1 (idxMap.getD (π.steps.length - 1) 0)).isValid cnf bFin.run = true := by
      dsimp only [CPStep.isValid]; rw [bFin.run_length]; exact decide_eq_true hidx_lt
    obtain ⟨⟨bOut, finIdx⟩, hstOut, hfinIdx, _, hfin_eq, _, huOut⟩ :=
      bFin.push (.scale 1 (idxMap.getD (π.steps.length - 1) 0)) hadd_val
    dsimp only at hstOut hfinIdx hfin_eq huOut
    have hlenOut : bOut.steps.length = bFin.steps.length + 1 := by
      rw [hstOut, List.length_append, List.length_singleton]
    have hcontra : (bOut.run.getD (bOut.steps.length - 1) (.zero n)).isContradiction = true := by
      have hsub : bOut.steps.length - 1 = finIdx := by rw [hfinIdx, hlenOut, Nat.add_sub_cancel]
      rw [hsub, hfin_eq]; dsimp only [CPStep.ineq]; rw [hidx_eq]
      have : (canonClauseIneq ([] : Clause n)).scale 1 = canonClauseIneq ([] : Clause n) := by
        apply cplineq_ext <;> simp [CPLineq.scale]
      rw [this]; exact canonClauseIneq_nil_isContradiction n
    have hne : bOut.steps ≠ [] := fun h => by rw [h, List.length_nil] at hlenOut; cases hlenOut
    let πCP : CPProof cnf :=
      { steps := bOut.steps, valid := bOut.valid, nonempty := hne, last_contra := hcontra }
    refine ⟨πCP, ?_⟩
    have hb0_u : cpStepsUnarySizeAux [] b0.steps = 0 := rfl
    have h1_u : cpStepUnarySize b0.run (.axiomNonneg ⟨0, hnpos⟩) ≤ n + 2 := by
      dsimp only [cpStepUnarySize]
      have hw := cplineqUnaryWeight_le_of_bounds (n := n) (B := 1) (R := 0)
        (l := spBoxNonneg ⟨0, hnpos⟩)
        (fun v => by dsimp only [spBoxNonneg]; split_ifs <;> omega)
        (by dsimp only [spBoxNonneg]; omega)
      omega
    have h2_u : cpStepUnarySize b1.run (.scale 0 0) ≤ n + 3 := by
      dsimp only [cpStepUnarySize]
      have hb10 : b1.run.getD 0 (.zero n) = spBoxNonneg ⟨0, hnpos⟩ := by
        dsimp only [CPBuilder.run]; rw [hst1]; rfl
      rw [hb10]
      have hw1 := cplineqUnaryWeight_le_of_bounds (n := n) (B := 1) (R := 0)
        (l := spBoxNonneg ⟨0, hnpos⟩)
        (fun v => by dsimp only [spBoxNonneg]; split_ifs <;> omega)
        (by dsimp only [spBoxNonneg]; omega)
      have hw2 : cplineqUnaryWeight ((spBoxNonneg (⟨0, hnpos⟩ : Fin n)).scale 0) ≤ n * 0 + 0 + 1 :=
        cplineqUnaryWeight_le_of_bounds (n := n) (B := 0) (R := 0)
          (l := (spBoxNonneg (⟨0, hnpos⟩ : Fin n)).scale 0)
          (fun v => by simp [CPLineq.scale])
          (by simp [CPLineq.scale])
      simp only [Nat.mul_one, Nat.mul_zero] at hw1 hw2
      omega
    have hlast_u : cpStepUnarySize bFin.run (.scale 1 (idxMap.getD (π.steps.length - 1) 0)) ≤
        4 * n + 6 := by
      dsimp only [cpStepUnarySize]
      rw [hidx_eq]
      have hb := canonClauseIneq_bounds ([] : Clause n)
      have hw1 := cplineqUnaryWeight_le_of_bounds hb.1 hb.2
      have hw2 : cplineqUnaryWeight ((canonClauseIneq ([] : Clause n)).scale 1) ≤
          n * 1 + (n + 1) + 1 :=
        cplineqUnaryWeight_le_of_bounds
          (fun v => by dsimp only [CPLineq.scale]; rw [Int.natCast_one, Int.one_mul]; exact hb.1 v)
          (by dsimp only [CPLineq.scale]; rw [Int.natCast_one, Int.one_mul]; exact hb.2)
      omega
    dsimp only [cpProofUnaryWeightSize, πCP, DAGResProof.size]
    set Z := π.steps.length + cnfSize cnf + n + 2
    have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
    have hn1_Z : n + 1 ≤ Z := by dsimp only [Z]; omega
    have hS_Z : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have hlen_Z : π.steps.length ≤ Z := by dsimp only [Z]; omega
    have hZ_le4 : Z ≤ Z ^ 4 := by
      calc Z = Z ^ 1 := (Nat.pow_one Z).symm
        _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by decide)
    have hmul4 : π.steps.length * (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2)) ≤ 80 * Z ^ 4 := by
      have hsq : (n + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hn1_Z 2
      have hp3 : (n + 1) ^ 2 * (cnfSize cnf + n + 2) ≤ Z ^ 2 * Z := Nat.mul_le_mul hsq hS_Z
      have hp4 : π.steps.length * ((n + 1) ^ 2 * (cnfSize cnf + n + 2)) ≤ Z * (Z ^ 2 * Z) :=
        Nat.mul_le_mul hlen_Z hp3
      have hpow4 : Z * (Z ^ 2 * Z) = Z ^ 4 := by
        have h1 : Z ^ 2 = Z * Z := Nat.pow_two Z
        have h4 : Z ^ 4 = Z * (Z * Z * Z) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [h1, h4]
      rw [hpow4] at hp4
      calc π.steps.length * (80 * (n + 1) ^ 2 * (cnfSize cnf + n + 2))
          = 80 * (π.steps.length * ((n + 1) ^ 2 * (cnfSize cnf + n + 2))) := by ac_rfl
        _ ≤ 80 * Z ^ 4 := Nat.mul_le_mul_left 80 hp4
    have htail_u : 6 * n + 11 ≤ 12 * Z := by dsimp only [Z]; omega
    have htail4 : 12 * Z ≤ 12 * Z ^ 4 := Nat.mul_le_mul_left 12 hZ_le4
    omega

/-- **Polynomial Simulation `DAGRes ≤_p Unary-CP`.** -/
theorem unaryCPWeight_p_simulates_dagRes : PSimulates unaryCPWeightSystem dagResSystem := by
  refine ⟨100, 4, fun {n cnf} π => ?_⟩
  obtain ⟨πCP, hle⟩ := dagRes_to_unaryCP π
  exact ⟨πCP, hle⟩

private theorem cpStepUnarySize_pos_local {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    1 ≤ cpStepUnarySize prev s := by
  cases s <;> dsimp only [cpStepUnarySize] <;> omega

private theorem cpStepsUnarySizeAux_len_le {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)), ss.length ≤ cpStepsUnarySizeAux prev ss
  | _, [] => Nat.le_refl 0
  | prev, s :: ss => by
      dsimp only [cpStepsUnarySizeAux, List.length_cons]
      have hs := cpStepUnarySize_pos_local prev s
      have ih := cpStepsUnarySizeAux_len_le (prev ++ [s.ineq prev]) ss
      omega

/-- **Polynomial Simulation `DAGRes ≤_p Unary-R_1(CP)`.** -/
theorem r1cp_unary_p_simulates_dagRes : PSimulates (unaryBoundedWidthRCPSystem 1) dagResSystem := by
  refine ⟨201, 4, fun {n cnf} π => ?_⟩
  obtain ⟨πCP, hle⟩ := dagRes_to_unaryCP π
  obtain ⟨πR, _, _, hrUn⟩ := cp_to_r1cp πCP
  refine ⟨πR, ?_⟩
  dsimp only [unaryBoundedWidthRCPSystem, dagResSystem] at hle hrUn ⊢
  have hpow : 1 ≤ (π.size + cnfSize cnf + n + 2) ^ 4 := Nat.pow_pos (by omega)
  omega

/-- **Polynomial Simulation `DAGRes ≤_p R_1(CP)` (binary bit size).** -/
theorem r1cp_bit_p_simulates_dagRes : PSimulates (boundedWidthRCPSystem 1) dagResSystem := by
  refine ⟨801, 5, fun {n cnf} π => ?_⟩
  obtain ⟨πCP, hle⟩ := dagRes_to_unaryCP π
  obtain ⟨πR, _, hrBit, _⟩ := cp_to_r1cp πCP
  refine ⟨πR, ?_⟩
  set Z := π.size + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hlen_u : πCP.size ≤ cpProofUnaryWeightSize πCP := cpStepsUnarySizeAux_len_le [] πCP.steps
  have hbit := cpProofBitSize_le_unary πCP
  have hlin : 3 * n + 2 ≤ 3 * Z := by dsimp only [Z]; omega
  have hZ4 : 1 ≤ Z ^ 4 := Nat.pow_pos hZ1
  have hZ5 : Z ^ 5 = Z * Z ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hprod : (3 * n + 2) * πCP.size ≤ 300 * Z ^ 5 := by
    calc (3 * n + 2) * πCP.size
        ≤ (3 * Z) * (100 * Z ^ 4) := Nat.mul_le_mul hlin (Nat.le_trans hlen_u hle)
      _ = 300 * (Z * Z ^ 4) := by ring
      _ = 300 * Z ^ 5 := by rw [hZ5]
  have hle5 : 100 * Z ^ 4 ≤ 100 * Z ^ 5 := by
    have : Z ^ 4 ≤ Z ^ 5 := by rw [hZ5]; exact Nat.le_mul_of_pos_left _ hZ1
    omega
  have hpow5 : 1 ≤ Z ^ 5 := Nat.pow_pos hZ1
  dsimp only [boundedWidthRCPSystem, dagResSystem] at hrBit ⊢
  calc πR.bitSize
      ≤ 2 * cpProofBitSize πCP + 1 := hrBit
    _ ≤ 2 * (cpProofUnaryWeightSize πCP + (3 * n + 2) * πCP.size) + 1 := by omega
    _ ≤ 2 * (100 * Z ^ 5 + 300 * Z ^ 5) + 1 := by omega
    _ ≤ 801 * Z ^ 5 := by omega

/-- **Polynomial Simulation `DAGRes ≤_p (R_1(CP))_lines` (line count).** -/
theorem r1cp_line_p_simulates_dagRes : PSimulates (lineBoundedWidthRCPSystem 1) dagResSystem := by
  refine ⟨7, 2, fun {n cnf} π => ?_⟩
  obtain ⟨ρ, hρ⟩ := cp_p_simulates_dagRes π
  obtain ⟨πR, hrLen, _, _⟩ := cp_to_r1cp ρ
  refine ⟨πR, ?_⟩
  set Z := π.size + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ2 : Z ^ 2 = Z * Z := Nat.pow_two Z
  have h1 : 6 * n + 2 ≤ 6 * Z := by dsimp only [Z]; omega
  have hpi : π.size ≤ Z := by dsimp only [Z]; omega
  have hmul : (6 * n + 2) * π.size ≤ 6 * Z ^ 2 := by
    calc (6 * n + 2) * π.size ≤ (6 * Z) * Z := Nat.mul_le_mul h1 hpi
      _ = 6 * Z ^ 2 := by rw [hZ2, Nat.mul_assoc]
  have h4_le : 4 ≤ Z ^ 2 := by
    have h2 : 2 ≤ Z := by dsimp only [Z]; omega
    calc 4 = 2 ^ 2 := rfl
      _ ≤ Z ^ 2 := Nat.pow_le_pow_left h2 2
  dsimp only [lineBoundedWidthRCPSystem, RCPProof.numLines, dagResSystem, CPProof.size] at hρ hrLen ⊢
  change πR.steps.length ≤ 7 * Z ^ 2
  omega

/-- **Polynomial Simulation `DAGRes ≤_p Tree-R(CP)`.** -/
theorem treeRCP_p_simulates_dagRes : PSimulates treeRCPSystem dagResSystem :=
  PNP.TC0Frege.PSimulates.trans treeRCP_p_equiv_sp.2 sp_p_simulates_dagRes

/-! ### Part 3D: Exponential Separations & Strict `p`-Simulation Hierarchy -/

/-- **Exponential Separation `R_1(CP)` vs. `DAGRes` on `PHP_n`:**
For all `n ≥ 4 ^ 125`, `phpCNF n` admits an explicit `O(n^3)`-line, `O(n^6)`-unary-weight `R_1(CP)`
refutation while every general `DAGResProof` requires exponential size. -/
theorem r1cp_exponentially_separates_from_dagRes_on_php (n : Nat) (hn : 4 ^ 125 ≤ n) :
    (∃ π : BoundedWidthRCPProof 1 (phpCNF n),
      π.steps.length ≤ 3 * (n + 1) ^ 3 + 1 ∧
      π.toRCPProof.unarySize ≤ 108 * (n + 1) ^ 6 + 1 ∧
      π.toRCPProof.bitSize ≤ 140 * (n + 1) ^ 6 + 1) ∧
    (∀ π : DAGResProof (phpCNF n),
      4 ≤ PNP.AC0FregePHPLowerBound.natRoot 125 n ∧
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) :=
  ⟨r1cp_php_poly_size n, fun π => dagRes_php_exp_lower_bound n hn π⟩

/-- **Exponential Separation `R_1(CP)` vs. `Res(k)` on `PHP_n`:**
For every `k` and `n ≥ (2 ^ 17) ^ 125`, `phpCNF n` admits an explicit polynomial `R_1(CP)`
refutation while every `ResKProof k` requires size at least `2 ^ (natRoot 125 n / 8)`. -/
theorem r1cp_exponentially_separates_from_resK_on_php (k n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n) :
    (∃ π : BoundedWidthRCPProof 1 (phpCNF n),
      π.steps.length ≤ 3 * (n + 1) ^ 3 + 1 ∧
      π.toRCPProof.unarySize ≤ 108 * (n + 1) ^ 6 + 1 ∧
      π.toRCPProof.bitSize ≤ 140 * (n + 1) ^ 6 + 1) ∧
    (∀ π : ResKProof k (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n / 8) ≤ π.symbolSize) :=
  ⟨r1cp_php_poly_size n, fun π => resK_php_exp_lower_bound k n hn π⟩

/-- **Exponential Separation `Tree-R(CP)` vs. `Res(k)` on `PHP_n`.** -/
theorem treeRCP_exponentially_separates_from_resK_on_php (k n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n) :
    (∃ π : TreeRCPProof (phpCNF n), π.size ≤ 64 * (n + 1) ^ 4) ∧
    (∀ π : ResKProof k (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n / 8) ≤ π.symbolSize) :=
  ⟨treeRCP_php_poly_size n, fun π => resK_php_exp_lower_bound k n hn π⟩

private theorem php_sim_base_bound {C D n : Nat} (sz : Nat) (hsz : sz ≤ C * (n + 2) ^ D) :
    sz + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ (C + 7) * (n + 2) ^ max D 3 := by
  have h1n : 1 ≤ n + 2 := by omega
  have hsz' : sz ≤ C * (n + 2) ^ max D 3 :=
    Nat.le_trans hsz (Nat.mul_le_mul_left C (Nat.pow_le_pow_right h1n (Nat.le_max_left D 3)))
  have hcnf : cnfSize (phpCNF n) ≤ 4 * (n + 2) ^ max D 3 :=
    Nat.le_trans (cnfSize_phpCNF_le n)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right h1n (Nat.le_max_right D 3)))
  have hvar : (n + 1) * n + 2 ≤ 3 * (n + 2) ^ 3 := by
    have hsq : (n + 1) * n ≤ (n + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have hcub : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpos : 2 ≤ (n + 2) ^ 3 := by
      calc 2 ≤ 2 ^ 3 := by decide
        _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hvar' : (n + 1) * n + 2 ≤ 3 * (n + 2) ^ max D 3 :=
    Nat.le_trans hvar (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right h1n (Nat.le_max_right D 3)))
  have hadd : C * (n + 2) ^ max D 3 + 4 * (n + 2) ^ max D 3 + 3 * (n + 2) ^ max D 3 =
      (C + 7) * (n + 2) ^ max D 3 := by
    ring
  omega

private theorem dagRes_cannot_p_simulate_of_php_poly (S : CNFProofSystem)
    (hpoly : ∃ C D : Nat, ∀ n : Nat, ∃ π : S.Proof (phpCNF n), S.size π ≤ C * (n + 2) ^ D) :
    ¬ PSimulates dagResSystem S := by
  intro ⟨c, p, hsim⟩
  obtain ⟨C, D, hC⟩ := hpoly
  obtain ⟨n, _, hlb⟩ := dagRes_php_superpoly_lower_bound (p * max D 3) (c * (C + 7) ^ p)
  obtain ⟨πS, hπS⟩ := hC n
  obtain ⟨πD, hπD⟩ := hsim (cnf := phpCNF n) πS
  have hgt := hlb πD
  have hbase := php_sim_base_bound (S.size πS) hπS
  have hup : πD.size ≤ c * (C + 7) ^ p * (n + 2) ^ (p * max D 3) := by
    calc πD.size
        ≤ c * (S.size πS + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ p := hπD
      _ ≤ c * ((C + 7) * (n + 2) ^ max D 3) ^ p :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase p)
      _ = c * ((C + 7) ^ p * ((n + 2) ^ max D 3) ^ p) := by rw [Nat.mul_pow]
      _ = c * (C + 7) ^ p * (n + 2) ^ (p * max D 3) := by
          rw [← Nat.pow_mul, Nat.mul_comm (max D 3) p, Nat.mul_assoc]
  omega

private theorem resK_cannot_p_simulate_of_php_poly (k : Nat) (S : CNFProofSystem)
    (hpoly : ∃ C D : Nat, ∀ n : Nat, ∃ π : S.Proof (phpCNF n), S.size π ≤ C * (n + 2) ^ D) :
    ¬ PSimulates (resKSystem k) S := by
  intro ⟨c, p, hsim⟩
  obtain ⟨C, D, hC⟩ := hpoly
  obtain ⟨n, _, hlb⟩ := resK_php_superpoly_lower_bound k (p * max D 3) (c * (C + 7) ^ p)
  obtain ⟨πS, hπS⟩ := hC n
  obtain ⟨πK, hπK⟩ := hsim (cnf := phpCNF n) πS
  have hgt := hlb πK
  have hbase := php_sim_base_bound (S.size πS) hπS
  have hup : πK.symbolSize ≤ c * (C + 7) ^ p * (n + 2) ^ (p * max D 3) := by
    calc πK.symbolSize
        ≤ c * (S.size πS + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ p := hπK
      _ ≤ c * ((C + 7) * (n + 2) ^ max D 3) ^ p :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase p)
      _ = c * ((C + 7) ^ p * ((n + 2) ^ max D 3) ^ p) := by rw [Nat.mul_pow]
      _ = c * (C + 7) ^ p * (n + 2) ^ (p * max D 3) := by
          rw [← Nat.pow_mul, Nat.mul_comm (max D 3) p, Nat.mul_assoc]
  omega

private theorem r1cp_lines_php_poly_helper :
    ∃ C D : Nat, ∀ n : Nat,
      ∃ π : (lineBoundedWidthRCPSystem 1).Proof (phpCNF n),
        (lineBoundedWidthRCPSystem 1).size π ≤ C * (n + 2) ^ D := by
  refine ⟨4, 3, fun n => ?_⟩
  obtain ⟨π, hlen, _, _⟩ := r1cp_php_poly_size n
  refine ⟨π, ?_⟩
  dsimp only [lineBoundedWidthRCPSystem, RCPProof.numLines]
  have h1 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hpos : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
  omega

private theorem r1cp_unary_php_poly_helper :
    ∃ C D : Nat, ∀ n : Nat,
      ∃ π : (unaryBoundedWidthRCPSystem 1).Proof (phpCNF n),
        (unaryBoundedWidthRCPSystem 1).size π ≤ C * (n + 2) ^ D := by
  refine ⟨109, 6, fun n => ?_⟩
  obtain ⟨π, _, hun, _⟩ := r1cp_php_poly_size n
  refine ⟨π, ?_⟩
  dsimp only [unaryBoundedWidthRCPSystem]
  have h1 : (n + 1) ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hpos : 1 ≤ (n + 2) ^ 6 := Nat.pow_pos (by omega)
  omega

private theorem r1cp_bit_php_poly_helper :
    ∃ C D : Nat, ∀ n : Nat,
      ∃ π : (boundedWidthRCPSystem 1).Proof (phpCNF n),
        (boundedWidthRCPSystem 1).size π ≤ C * (n + 2) ^ D := by
  refine ⟨141, 6, fun n => ?_⟩
  obtain ⟨π, _, _, hbit⟩ := r1cp_php_poly_size n
  refine ⟨π, ?_⟩
  dsimp only [boundedWidthRCPSystem]
  have h1 : (n + 1) ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hpos : 1 ≤ (n + 2) ^ 6 := Nat.pow_pos (by omega)
  omega

private theorem treeRCP_php_poly_helper :
    ∃ C D : Nat, ∀ n : Nat,
      ∃ π : treeRCPSystem.Proof (phpCNF n), treeRCPSystem.size π ≤ C * (n + 2) ^ D := by
  refine ⟨64, 4, fun n => ?_⟩
  obtain ⟨π, hsz⟩ := treeRCP_php_poly_size n
  refine ⟨π, ?_⟩
  dsimp only [treeRCPSystem]
  have h1 : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  omega

/-- General DAG Resolution cannot `p`-simulate line-count `R_1(CP)`. -/
theorem dagRes_cannot_p_simulate_r1cp_lines :
    ¬ PSimulates dagResSystem (lineBoundedWidthRCPSystem 1) :=
  dagRes_cannot_p_simulate_of_php_poly _ r1cp_lines_php_poly_helper

/-- General DAG Resolution cannot `p`-simulate `Unary-R_1(CP)`. -/
theorem dagRes_cannot_p_simulate_unaryR1CP :
    ¬ PSimulates dagResSystem (unaryBoundedWidthRCPSystem 1) :=
  dagRes_cannot_p_simulate_of_php_poly _ r1cp_unary_php_poly_helper

/-- General DAG Resolution cannot `p`-simulate binary `R_1(CP)`. -/
theorem dagRes_cannot_p_simulate_r1cp :
    ¬ PSimulates dagResSystem (boundedWidthRCPSystem 1) :=
  dagRes_cannot_p_simulate_of_php_poly _ r1cp_bit_php_poly_helper

/-- General DAG Resolution cannot `p`-simulate `Tree-R(CP)`. -/
theorem dagRes_cannot_p_simulate_treeRCP :
    ¬ PSimulates dagResSystem treeRCPSystem :=
  dagRes_cannot_p_simulate_of_php_poly _ treeRCP_php_poly_helper

/-- For every `w ≥ 1`, general DAG Resolution cannot `p`-simulate binary `R_w(CP)`. -/
theorem dagRes_cannot_p_simulate_boundedWidthRCP (w : Nat) (hw : 1 ≤ w) :
    ¬ PSimulates dagResSystem (boundedWidthRCPSystem w) :=
  fun h => dagRes_cannot_p_simulate_r1cp (PNP.TC0Frege.PSimulates.trans h (boundedWidthRCP_mono hw))

/-- General DAG Resolution cannot `p`-simulate binary `R(CP)`. -/
theorem dagRes_cannot_p_simulate_rcp : ¬ PSimulates dagResSystem rcpSystem :=
  fun h => dagRes_cannot_p_simulate_r1cp
    (PNP.TC0Frege.PSimulates.trans h (rcp_p_simulates_boundedWidthRCP 1))

/-- General DAG Resolution cannot `p`-simulate `Unary-R(CP)`. -/
theorem dagRes_cannot_p_simulate_unaryRCP : ¬ PSimulates dagResSystem unaryRCPSystem :=
  fun h => dagRes_cannot_p_simulate_unaryR1CP
    (PNP.TC0Frege.PSimulates.trans h (unaryRCP_p_simulates_unaryBoundedWidthRCP 1))

/-- General DAG Resolution cannot `p`-simulate line-count `R(CP)`. -/
theorem dagRes_cannot_p_simulate_rcpLine : ¬ PSimulates dagResSystem rcpLineSystem :=
  fun h => dagRes_cannot_p_simulate_r1cp_lines
    (PNP.TC0Frege.PSimulates.trans h (rcpLine_p_simulates_lineBoundedWidthRCP 1))

/-- `Res(k)` cannot `p`-simulate line-count `R_1(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_r1cp_lines (k : Nat) :
    ¬ PSimulates (resKSystem k) (lineBoundedWidthRCPSystem 1) :=
  resK_cannot_p_simulate_of_php_poly k _ r1cp_lines_php_poly_helper

/-- `Res(k)` cannot `p`-simulate `Unary-R_1(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_unaryR1CP (k : Nat) :
    ¬ PSimulates (resKSystem k) (unaryBoundedWidthRCPSystem 1) :=
  resK_cannot_p_simulate_of_php_poly k _ r1cp_unary_php_poly_helper

/-- `Res(k)` cannot `p`-simulate binary `R_1(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_r1cp (k : Nat) :
    ¬ PSimulates (resKSystem k) (boundedWidthRCPSystem 1) :=
  resK_cannot_p_simulate_of_php_poly k _ r1cp_bit_php_poly_helper

/-- `Res(k)` cannot `p`-simulate `Tree-R(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_treeRCP (k : Nat) :
    ¬ PSimulates (resKSystem k) treeRCPSystem :=
  resK_cannot_p_simulate_of_php_poly k _ treeRCP_php_poly_helper

/-- For every `w ≥ 1` and `k`, `Res(k)` cannot `p`-simulate `R_w(CP)`. -/
theorem resK_cannot_p_simulate_boundedWidthRCP (k w : Nat) (hw : 1 ≤ w) :
    ¬ PSimulates (resKSystem k) (boundedWidthRCPSystem w) :=
  fun h => resK_cannot_p_simulate_r1cp k (PNP.TC0Frege.PSimulates.trans h (boundedWidthRCP_mono hw))

/-- `Res(k)` cannot `p`-simulate binary `R(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_rcp (k : Nat) : ¬ PSimulates (resKSystem k) rcpSystem :=
  fun h => resK_cannot_p_simulate_r1cp k
    (PNP.TC0Frege.PSimulates.trans h (rcp_p_simulates_boundedWidthRCP 1))

/-- `Res(k)` cannot `p`-simulate `Unary-R(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_unaryRCP (k : Nat) : ¬ PSimulates (resKSystem k) unaryRCPSystem :=
  fun h => resK_cannot_p_simulate_unaryR1CP k
    (PNP.TC0Frege.PSimulates.trans h (unaryRCP_p_simulates_unaryBoundedWidthRCP 1))

/-- `Res(k)` cannot `p`-simulate line-count `R(CP)` for any `k`. -/
theorem resK_cannot_p_simulate_rcpLine (k : Nat) : ¬ PSimulates (resKSystem k) rcpLineSystem :=
  fun h => resK_cannot_p_simulate_r1cp_lines k
    (PNP.TC0Frege.PSimulates.trans h (rcpLine_p_simulates_lineBoundedWidthRCP 1))

/-- **Strict Separation `DAGRes ⊊_p R_1(CP)` (Binary Bit Size).** -/
theorem dagRes_strictly_p_dominated_by_r1cp :
    PSimulates (boundedWidthRCPSystem 1) dagResSystem ∧
    ¬ PSimulates dagResSystem (boundedWidthRCPSystem 1) :=
  ⟨r1cp_bit_p_simulates_dagRes, dagRes_cannot_p_simulate_r1cp⟩

/-- **Strict Separation `DAGRes ⊊_p Unary-R_1(CP)`.** -/
theorem dagRes_strictly_p_dominated_by_unaryR1CP :
    PSimulates (unaryBoundedWidthRCPSystem 1) dagResSystem ∧
    ¬ PSimulates dagResSystem (unaryBoundedWidthRCPSystem 1) :=
  ⟨r1cp_unary_p_simulates_dagRes, dagRes_cannot_p_simulate_unaryR1CP⟩

/-- **Strict Separation `DAGRes ⊊_p (R_1(CP))_lines`.** -/
theorem dagRes_strictly_p_dominated_by_r1cp_lines :
    PSimulates (lineBoundedWidthRCPSystem 1) dagResSystem ∧
    ¬ PSimulates dagResSystem (lineBoundedWidthRCPSystem 1) :=
  ⟨r1cp_line_p_simulates_dagRes, dagRes_cannot_p_simulate_r1cp_lines⟩

/-- **Strict Separation `Res(1) ⊊_p R_1(CP)` (via `Res(1) ≡_p DAGRes`).** -/
theorem res1_strictly_p_dominated_by_r1cp :
    PSimulates (boundedWidthRCPSystem 1) (resKSystem 1) ∧
    ¬ PSimulates (resKSystem 1) (boundedWidthRCPSystem 1) :=
  ⟨PNP.TC0Frege.PSimulates.trans r1cp_bit_p_simulates_dagRes dagRes_p_simulates_res1,
   resK_cannot_p_simulate_r1cp 1⟩

/-- **Strict Separation `DAGRes ⊊_p Tree-R(CP)`.** -/
theorem dagRes_strictly_p_dominated_by_treeRCP :
    PSimulates treeRCPSystem dagResSystem ∧
    ¬ PSimulates dagResSystem treeRCPSystem :=
  ⟨treeRCP_p_simulates_dagRes, dagRes_cannot_p_simulate_treeRCP⟩

/-- **Strict Separation `DAGRes ⊊_p R(CP)` (Binary Bit Size).** -/
theorem dagRes_strictly_p_dominated_by_rcp :
    PSimulates rcpSystem dagResSystem ∧
    ¬ PSimulates dagResSystem rcpSystem :=
  ⟨rcp_p_simulates_dagRes, dagRes_cannot_p_simulate_rcp⟩

/-- **Strict Separation `DAGRes ⊊_p Unary-R(CP)`.** -/
theorem dagRes_strictly_p_dominated_by_unaryRCP :
    PSimulates unaryRCPSystem dagResSystem ∧
    ¬ PSimulates dagResSystem unaryRCPSystem :=
  ⟨unaryRCP_p_simulates_dagRes, dagRes_cannot_p_simulate_unaryRCP⟩

/-- **Strict Separation `Res(k) ⊊_p R(CP)` (Binary Bit Size) for Every `k : Nat`.** -/
theorem resK_strictly_p_dominated_by_rcp (k : Nat) :
    PSimulates rcpSystem (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) rcpSystem :=
  ⟨rcp_p_simulates_resK k, resK_cannot_p_simulate_rcp k⟩

/-- **Strict Separation `Res(k) ⊊_p Unary-R(CP)` for Every `k : Nat`.** -/
theorem resK_strictly_p_dominated_by_unaryRCP (k : Nat) :
    PSimulates unaryRCPSystem (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) unaryRCPSystem :=
  ⟨unaryRCP_p_simulates_resK k, resK_cannot_p_simulate_unaryRCP k⟩

/-- **Strict Separation `Res(k) ⊊_p (R(CP))_lines` for Every `k : Nat`.** -/
theorem resK_strictly_p_dominated_by_rcpLine (k : Nat) :
    PSimulates rcpLineSystem (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) rcpLineSystem :=
  ⟨rcpLine_p_simulates_resK k, resK_cannot_p_simulate_rcpLine k⟩

/-- **Module Synthesis — Disjunctive Cutting Planes Lower Bounds & Strict Separations:**
Bundles the unconditional exponential and superpolynomial `Clique–Coloring` lower bounds for
`Unary-R_k(CP)` and split-separated `Tree-R(CP)`, the `O(n^3)` small-weight `PHP_n` upper bound
for `R_1(CP)`, and the strict hierarchy separations above `DAGRes` and `Res(k)`. -/
theorem resCP_exponential_lower_bounds_synthesis :
    (∀ {t n k : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ ((t - 2) / (k + 2) - 1) ≤ π.toRCPProof.unarySize) ∧
    (∀ k A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ c : Nat, c ≤ n ∧
      ∀ π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n c).toCNF,
        A * n ^ d < π.toRCPProof.unarySize) ∧
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : TreeRCPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitSeparatedTreeRCP ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree →
        2 ^ t ≤ 40 * π.size) ∧
    (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ k : Nat, k ≤ n ∧
      ∀ π : TreeRCPProof (cliqueColoringSplitCNF n k).toCNF,
        IsSplitSeparatedTreeRCP (k * n) (n * (k - 1)) (n * n) π.tree →
        A * n ^ d < π.size) ∧
    (∀ n : Nat, ∃ π : BoundedWidthRCPProof 1 (phpCNF n),
      π.steps.length ≤ 3 * (n + 1) ^ 3 + 1 ∧
      π.toRCPProof.unarySize ≤ 108 * (n + 1) ^ 6 + 1 ∧
      π.toRCPProof.bitSize ≤ 140 * (n + 1) ^ 6 + 1) ∧
    (PSimulates (boundedWidthRCPSystem 1) dagResSystem ∧
      ¬ PSimulates dagResSystem (boundedWidthRCPSystem 1)) ∧
    (PSimulates treeRCPSystem dagResSystem ∧ ¬ PSimulates dagResSystem treeRCPSystem) ∧
    (∀ k : Nat, PSimulates rcpSystem (resKSystem k) ∧ ¬ PSimulates (resKSystem k) rcpSystem) :=
  ⟨fun ht hn π => unaryRCPBoundedWidth_clique_coloring_exp_lb ht hn π,
   unaryRCPBoundedWidth_clique_coloring_superpoly,
   fun ht hn π hsep => treeRCP_split_clique_coloring_exp_lb ht hn π hsep,
   treeRCP_split_clique_coloring_superpoly,
   r1cp_php_poly_size,
   dagRes_strictly_p_dominated_by_r1cp,
   dagRes_strictly_p_dominated_by_treeRCP,
   resK_strictly_p_dominated_by_rcp⟩

end PNP.ResCPExponentialLowerBounds
