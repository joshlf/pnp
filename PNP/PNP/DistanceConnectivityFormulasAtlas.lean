/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RossmanDistConnFormulaLowerBound
import PNP.MonotoneDepthConnectivityAtlas

/-!
# Atlas: Formulas versus Circuits for Small Distance Connectivity

This atlas assembles the results of `PNP.RossmanDistConnCircuitCore`,
`PNP.RossmanPathsetFormulaMeasureCore`, and `PNP.RossmanDistConnFormulaLowerBound` around the
question asked by Benjamin Rossman's *Formulas versus Circuits for Small Distance Connectivity*
(*STOC 2014*, pp. 203–212, doi:10.1145/2591796.2591828; *SIAM J. Comput.* 47(5):1986–2028, 2018,
doi:10.1137/15m1027310): how much larger must a formula be than a circuit for deciding whether
`s` and `t` lie at distance at most `k` in an `n`-vertex directed graph?

1. **Upper Bounds (`DistConnUpperBoundPackage`):** monotone formulas of leaf size
   `(2 * n) ^ Nat.clog 2 k` (Savitch's midpoint recursion) and monotone circuits of size
   `4 * n ^ 3 * Nat.clog 2 k` and depth `Nat.clog 2 k * (Nat.log 2 (n + 1) + 2)` (repeated Boolean
   matrix products). The paper states the circuit side for unbounded fan-in circuits (depth
   `O(log k)`, size `O(k n³)`); the bounded fan-in version proved here has the same polynomial
   size up to the `log k` factor.

2. **Unconditional Monotone Lower Bounds (`DistConnMonotoneLowerBoundPackage`):** for `k ≥ 2` and
   `6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`, every monotone formula has
   `n ^ Nat.log 2 k ≤ (1024 * size ^ 8) ^ 6` and `Nat.log 2 k * Nat.log 2 n ≤ 12 * depth`, every
   monotone circuit has `Nat.log 2 k * Nat.log 2 n ≤ 12 * depth`, and the complete pathset of a
   layered sub-instance has path–cut separation complexity `n^{Ω(log k)}`. With the upper bounds,
   the monotone formula complexity is `n^{Θ(log k)}` and the monotone formula depth is
   `Θ(log k · log n)` in this range.

3. **Super-Polynomial Formula/Circuit Gap (`distConn_formula_circuit_gap`):** for every exponent
   `e`, once `48 * e + 350 ≤ Nat.log 2 k`, the explicit `O(n³ log k)`-gate monotone circuit is
   smaller than every monotone formula by a factor exceeding `n ^ e`. The regime `k = log n`
   (`distConn_log_regime`) gives `n^{Ω(log log n)}` formula size against `O(n³ log log n)` gates.

4. **Non-Monotone Bounded-Depth Case (Interface):** `RossmanBoundedDepthDistConnLB` records the
   paper's bounded-depth De Morgan formula theorem as a hypothesis (not proved here);
   `rossman_interface_superpoly` derives its super-polynomial consequence, the negation-free
   case of its conclusion is proved unconditionally, and so is the non-monotone depth-2 case: every
   DNF needs at least `W ^ (L - 1)` terms, one per layered path.

5. **Bridge to Unbounded Connectivity:** `DistanceConnectivityFormulasGrandAtlas` also carries the
   `Θ(log² N)` monotone depth package `STConnTightDepthPackage` of
   `PNP.MonotoneDepthConnectivityAtlas`, the unbounded-distance counterpart obtained from the same
   path–cut round-elimination theorem.

**Scope.** Items 1–3 and 5 are unconditional. Rossman's non-monotone theorem for bounded-depth
formulas and his density-restricted pathset complexity are not formalized; general De Morgan
formula lower bounds for distance connectivity remain open (they would separate `NC¹` from `NL`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DistanceConnectivityFormulasAtlas

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.MonotoneNCHierarchyCore (ComputesMonoFn circuitDepth)
open PNP.SemiMonotoneKRWComposition (monoLeafSize monoLeafSize_pos)
open PNP.STConnMonotoneKWGameCore (layeredNumVerts)
open PNP.RossmanDistConnCircuitCore (distConnFn distConn_formula_ub distConn_circuit_ub)
open PNP.RossmanPathsetFormulaMeasureCore (Pathset Cutset pathCutComplexity)
open PNP.RossmanDistConnFormulaLowerBound
  (distConn_monotone_depth_lb_asymp distConn_monotone_leafSize_lb_asymp
    distConn_monotone_circuit_depth_lb_asymp pathCutComplexity_lb_asymp DMFormula
    RossmanBoundedDepthDistConnLB rossmanBoundedDepth_negationFree rossmanBoundedDepth_superpoly
    six_mul_add_le_two_pow DNFTerm DNFComputes dnf_term_count_lb)
open PNP.MonotoneDepthConnectivityAtlas (STConnTightDepthPackage stConn_tight_depth_package)

/-! ## Section 1: Upper Bounds -/

/-- **Upper-bound package:** Savitch formulas of leaf size `(2 * n) ^ Nat.clog 2 k` and monotone
circuits of size `4 * n ^ 3 * Nat.clog 2 k` and depth `Nat.clog 2 k * (Nat.log 2 (n + 1) + 2)`
for distance-`k` connectivity on `n ≥ 2` vertices. -/
structure DistConnUpperBoundPackage : Prop where
  -- `n^{O(log k)}` monotone formulas.
  formula_ub : ∀ (n : Nat) (hn : 2 ≤ n) (k : Nat),
    ∃ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn k z) ∧
      monoLeafSize φ ≤ (2 * n) ^ Nat.clog 2 k
  -- `O(n³ log k)`-size, `O(log k · log n)`-depth monotone circuits.
  circuit_ub : ∀ (n : Nat) (hn : 2 ≤ n) (k : Nat),
    ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) ∧
      C.size ≤ 4 * n ^ 3 * Nat.clog 2 k ∧
      circuitDepth C ≤ Nat.clog 2 k * (Nat.log 2 (n + 1) + 2)

/-- Both upper bounds hold unconditionally. -/
theorem distConn_upper_bound_package : DistConnUpperBoundPackage :=
  ⟨distConn_formula_ub, distConn_circuit_ub⟩

/-! ## Section 2: Unconditional Monotone Lower Bounds -/

/-- **Lower-bound package** in the range `k ≥ 2`, `6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`. -/
structure DistConnMonotoneLowerBoundPackage : Prop where
  -- `n^{Ω(log k)}` monotone formula size.
  formula_size_lb : ∀ (n k : Nat) (hn : 2 ≤ n), 2 ≤ k → 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n →
    ∀ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ Nat.log 2 k ≤ (1024 * monoLeafSize φ ^ 8) ^ 6
  -- `Ω(log k · log n)` monotone formula depth.
  formula_depth_lb : ∀ (n k : Nat) (hn : 2 ≤ n), 2 ≤ k → 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n →
    ∀ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn k z) →
      Nat.log 2 k * Nat.log 2 n ≤ 12 * φ.depth
  -- `Ω(log k · log n)` monotone circuit depth.
  circuit_depth_lb : ∀ (n k : Nat) (hn : 2 ≤ n), 2 ≤ k → 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n →
    ∀ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) →
      Nat.log 2 k * Nat.log 2 n ≤ 12 * circuitDepth C
  -- `n^{Ω(log k)}` path–cut separation complexity of a complete layered pathset.
  pathset_lb : ∀ (n k : Nat), 2 ≤ k → 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n →
    ∃ (L W : Nat) (hN : layeredNumVerts L W ≤ n), 2 ≤ L ∧ L ≤ k ∧
      n ^ Nat.log 2 k ≤
        (1024 * pathCutComplexity hN (Set.univ : Pathset L W) (Set.univ : Cutset L W) ^ 8) ^ 6

/-- All four lower bounds hold unconditionally. -/
theorem distConn_monotone_lower_bound_package : DistConnMonotoneLowerBoundPackage where
  formula_size_lb := fun n k hn hk hnk φ hcomp =>
    distConn_monotone_leafSize_lb_asymp n k hn hk hnk φ hcomp
  formula_depth_lb := fun n k hn hk hnk φ hcomp =>
    distConn_monotone_depth_lb_asymp n k hn hk hnk φ hcomp
  circuit_depth_lb := fun n k hn hk hnk C hcomp =>
    distConn_monotone_circuit_depth_lb_asymp n k hn hk hnk C hcomp
  pathset_lb := fun n k hk hnk => pathCutComplexity_lb_asymp n k hk hnk

/-! ## Section 3: Super-Polynomial Formula/Circuit Gap -/

/-- `Nat.clog 2 k ≤ Nat.log 2 k + 1`. -/
theorem clog_le_log_succ (k : Nat) : Nat.clog 2 k ≤ Nat.log 2 k + 1 :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) k))

/-- **Formula/circuit gap.** For every exponent `e`, if `k ≥ 2`,
`6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`, and `48 * e + 350 ≤ Nat.log 2 k`, there is a monotone circuit
for distance-`k` connectivity with at most `4 * n ^ 3 * Nat.clog 2 k` gates such that every monotone
formula for the same function has more than `n ^ e * C.size` leaves. -/
theorem distConn_formula_circuit_gap (e n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hnk : 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n) (hke : 48 * e + 350 ≤ Nat.log 2 k) :
    ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) ∧
      C.size ≤ 4 * n ^ 3 * Nat.clog 2 k ∧
      ∀ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn k z) →
        n ^ e * C.size < monoLeafSize φ := by
  obtain ⟨C, hC, hsz, _⟩ := distConn_circuit_ub n hn k
  refine ⟨C, hC, hsz, fun φ hcomp => ?_⟩
  have hclog : Nat.clog 2 k ≤ n := by
    have h1 := clog_le_log_succ k
    have h2 := Nat.log_le_self 2 n
    omega
  have hCs : C.size ≤ 4 * n ^ 4 :=
    calc C.size ≤ 4 * n ^ 3 * Nat.clog 2 k := hsz
      _ ≤ 4 * n ^ 3 * n := Nat.mul_le_mul_left _ hclog
      _ = 4 * n ^ 4 := by ring
  by_contra hlt
  have hle : monoLeafSize φ ≤ n ^ e * (4 * n ^ 4) :=
    Nat.le_trans (Nat.not_lt.mp hlt) (Nat.mul_le_mul_left _ hCs)
  have hlb := distConn_monotone_leafSize_lb_asymp n k hn hk hnk φ hcomp
  have hup : (1024 * monoLeafSize φ ^ 8) ^ 6 ≤ 2 ^ 156 * n ^ (48 * e + 192) :=
    calc (1024 * monoLeafSize φ ^ 8) ^ 6 ≤ (1024 * (n ^ e * (4 * n ^ 4)) ^ 8) ^ 6 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 8)) 6
      _ = 2 ^ 156 * n ^ (48 * e + 192) := by ring
  have hdown : n ^ (48 * e + 192) * 2 ^ 158 ≤ n ^ Nat.log 2 k :=
    calc n ^ (48 * e + 192) * 2 ^ 158 ≤ n ^ (48 * e + 192) * n ^ 158 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 158)
      _ = n ^ (48 * e + 350) := by rw [← Nat.pow_add]
      _ ≤ n ^ Nat.log 2 k := Nat.pow_le_pow_right (by omega) hke
  have hX : 1 ≤ n ^ (48 * e + 192) := Nat.one_le_pow _ _ (by omega)
  generalize n ^ (48 * e + 192) = X at hup hdown hX
  have h4 : (2 : Nat) ^ 158 = 2 ^ 156 * 4 := by norm_num
  have hP : 1 ≤ (2 : Nat) ^ 156 := Nat.one_le_two_pow
  rw [h4] at hdown
  generalize (2 : Nat) ^ 156 = P at hup hdown hP
  nlinarith

/-- **The regime `k = log n`.** For `n ≥ 2 ^ 128` and `k = Nat.log 2 n`, every monotone formula
for distance-`k` connectivity satisfies `n ^ Nat.log 2 (Nat.log 2 n) ≤ (1024 * size ^ 8) ^ 6`
(size `n^{Ω(log log n)}`) and has depth with
`Nat.log 2 (Nat.log 2 n) * Nat.log 2 n ≤ 12 * depth`, while a monotone circuit with at most
`4 * n ^ 3 * Nat.clog 2 (Nat.log 2 n)` gates exists. -/
theorem distConn_log_regime (n : Nat) (hn128 : 2 ^ 128 ≤ n) (hn : 2 ≤ n) :
    (∀ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn (Nat.log 2 n) z) →
      n ^ Nat.log 2 (Nat.log 2 n) ≤ (1024 * monoLeafSize φ ^ 8) ^ 6 ∧
      Nat.log 2 (Nat.log 2 n) * Nat.log 2 n ≤ 12 * φ.depth) ∧
    ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn (Nat.log 2 n)) ∧
      C.size ≤ 4 * n ^ 3 * Nat.clog 2 (Nat.log 2 n) := by
  have hℓ : 128 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr hn128
  have ha : 7 ≤ Nat.log 2 (Nat.log 2 n) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hpow : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
  have hrange : 6 * Nat.log 2 (Nat.log 2 n) + 41 ≤ Nat.log 2 n :=
    Nat.le_trans (six_mul_add_le_two_pow ha) hpow
  have hk : 2 ≤ Nat.log 2 n := by omega
  refine ⟨fun φ hcomp => ⟨distConn_monotone_leafSize_lb_asymp n _ hn hk hrange φ hcomp,
    distConn_monotone_depth_lb_asymp n _ hn hk hrange φ hcomp⟩, ?_⟩
  obtain ⟨C, hC, hsz, _⟩ := distConn_circuit_ub n hn (Nat.log 2 n)
  exact ⟨C, hC, hsz⟩

/-! ## Section 4: Non-Monotone Bounded-Depth Interface -/

/-- **Conditional super-polynomial bound from Rossman's theorem.** If
`RossmanBoundedDepthDistConnLB` holds, then for every exponent `q` there are constants
`c, e, n₁` such that, for `n ≥ n₁`, `2 ≤ k ≤ log log n` with `c * (q + 1) ≤ Nat.log 2 k`, and
depth `d` with `d * (log log n) ^ e ≤ log n`, every De Morgan formula of unbounded fan-in depth
`≤ d` computing distance-`k` connectivity has more than `n ^ q` leaves. -/
theorem rossman_interface_superpoly (hR : RossmanBoundedDepthDistConnLB) (q : Nat) :
    ∃ c e n₁ : Nat, ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
      n₁ ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) → c * (q + 1) ≤ Nat.log 2 k →
      d * Nat.log 2 (Nat.log 2 n) ^ e ≤ Nat.log 2 n →
      φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ q < φ.leafSize := by
  obtain ⟨c, e, n₀, hR'⟩ := hR
  refine ⟨c, e, n₀ + c + 1, fun n hn k d φ hn₁ hk hkn hq hd hdep hcomp => ?_⟩
  exact rossmanBoundedDepth_superpoly c e n₀ hR' q n hn (by omega) (by omega) k d hk hkn hq hd φ
    hdep hcomp

/-! ## Section 5: Grand Atlas -/

/-- **Grand atlas** for formulas versus circuits on small distance connectivity. -/
structure DistanceConnectivityFormulasGrandAtlas : Prop where
  -- Upper bounds: Savitch formulas and `O(n³ log k)` monotone circuits.
  upper : DistConnUpperBoundPackage
  -- Unconditional `n^{Ω(log k)}` monotone lower bounds.
  lower : DistConnMonotoneLowerBoundPackage
  -- Super-polynomial monotone formula/circuit gap.
  gap : ∀ (e n k : Nat) (hn : 2 ≤ n), 2 ≤ k → 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n →
    48 * e + 350 ≤ Nat.log 2 k →
    ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) ∧
      C.size ≤ 4 * n ^ 3 * Nat.clog 2 k ∧
      ∀ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn k z) →
        n ^ e * C.size < monoLeafSize φ
  -- Negation-free case of the conclusion of Rossman's bounded-depth theorem.
  negation_free : ∀ (n : Nat) (hn : 2 ≤ n) (k : Nat) (φ : DMFormula (n * n)),
    2 ^ 128 ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) → φ.NegationFree →
    (∀ z, φ.eval z = distConnFn n hn k z) →
    n ^ Nat.log 2 k ≤ 2 ^ 60 * φ.leafSize ^ (2 ^ 60)
  -- Unconditional non-monotone depth-2 case: one DNF term per layered path.
  dnf_lb : ∀ {L W N k : Nat}, 2 ≤ L → L ≤ k → layeredNumVerts L W ≤ N → ∀ (hn : 2 ≤ N)
    (D : List (DNFTerm (N * N))), DNFComputes D (distConnFn N hn k) → W ^ (L - 1) ≤ D.length
  -- Unbounded `s-t` connectivity: tight `Θ(log² N)` monotone depth package.
  stconn : STConnTightDepthPackage

/-- Every component of the grand atlas holds unconditionally. -/
theorem distance_connectivity_formulas_grand_atlas : DistanceConnectivityFormulasGrandAtlas where
  upper := distConn_upper_bound_package
  lower := distConn_monotone_lower_bound_package
  gap := fun e n k hn hk hnk hke => distConn_formula_circuit_gap e n k hn hk hnk hke
  negation_free := rossmanBoundedDepth_negationFree
  dnf_lb := fun hL hLk hN hn D hD => dnf_term_count_lb hL hLk hN hn D hD
  stconn := stConn_tight_depth_package

end PNP.DistanceConnectivityFormulasAtlas
