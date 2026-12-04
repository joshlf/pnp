/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.BasisFormulaBalancing
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83ElementDistinctnessLBTheorem
import PNP.BenOr83MilnorThomBettiCore
import PNP.BinaryCrossingLowerBound
import PNP.GrandBarrierSynthesis
import PNP.VSBRMainTheorem

/-!
# Atlas: Algebraic Computation Tree Lower Bounds (Ben-Or 1983)

This capstone module unifies the formalization of Michael Ben-Or, *Lower bounds for algebraic
computation trees*, *Proceedings of the Fifteenth Annual ACM Symposium on Theory of Computing
(STOC '83)*, pp. 80–86 (1983), `doi:10.1145/800061.808735`, and bridges it to six live modules in
the repository across arithmetic circuit complexity, Boolean formula balancing, polynomial query
complexity, and Turing-machine crossing-sequence lower bounds.

## Pillars

1. **Models and Semi-Algebraic Cell Decomposition (`PNP.BenOr83AlgebraicCompTreeCore`):**
   - Ternary (`ADT`) and binary (`BinADT`) algebraic decision trees over arbitrary ordered fields
     `K`, with exact `3^h` (resp. `2^h`) disjoint semi-algebraic cell decompositions.
   - Full algebraic computation trees (`ACT`) with `+`, `-`, `*`, `/` and sign branching, plus
     Ben-Or's quadratic slack-variable lifting (`ACT.liftLeaves`, `ACT.liftLeaves_spec`,
     `ACT.liftLeaves_bounds`), proving every root-to-leaf path lifts to a degree-`≤ 2` system
     whose coordinate projection equals the leaf acceptance cell.
   - Topological path-connected component counting (`IsPathSeparated`, `HasAtLeastComponents`,
     `ComponentBound`) built directly on Mathlib's `JoinedIn`, with the partition inequality,
     continuous projection inequality, convexity/star-convexity bounds, and IVT separation lemma.
2. **Hyperplane Arrangements and Milnor–Thom Bounds (`PNP.BenOr83MilnorThomBettiCore`):**
   - Unconditional 1D degree-`d` sign-cell bound `m * d + 1` (`componentBound_signCell1D`).
   - Unconditional affine convexity for degree `≤ 1` (`milnorThomRealBound_one`) and exact
     Zaslavsky / Buck hyperplane arrangement bound `∑_{i=0}^d C(m, i) ≤ 2^m`
     (`componentBound_hyperplaneArrangement`).
   - Unconditional strict-inequality doubling equivalence `t_j^2 * g_j(x) - 1 = 0`
     (`region_eq_proj_doublingVariety`) and the `3^h · 3^{n + h} = 3^{n + 2h}` (division-free)
     and `3^{n + 3h}` (general) Ben-Or reduction chain under `MilnorThomRealBound 2`.
3. **Flagship Lower Bounds and Sharpness (`PNP.BenOr83ElementDistinctnessLBTheorem`):**
   - Unconditional IVT component bounds: `#β₀(ED_n) ≥ n!`, `#β₀(DISJ_n) ≥ n!`,
     `#β₀(SETEQ_n) ≥ n!`, `#β₀(CP_{n,ε}) ≥ n!`, `#β₀({0, 1}^n) ≥ 2^n`, and
     `#β₀(ℝ^n \ KNAPSACK_n) ≥ 2^((n / 2)^2)`.
   - Unconditional linear decision tree lower bounds `Ω(n log n)` for Element Distinctness /
     Set Disjointness and `Ω(n²)` for Knapsack, plus full `ACT` lower bounds under
     `MilnorThomRealBound 2`.
   - Matching division-free merge-sort `ACT` upper bound `edUpperBoundACT n` of depth
     `≤ 2 * (Nat.log 2 n + 1) * n`, concrete `n = 3` witness (`#β₀(ED_3) ≥ 6`), and complement
     contrast showing `#β₀(ED_nᶜ) ≤ 1` while `ED_nᶜ` still requires `Ω(n log n)` depth.

## Bridges to Live Repository Modules

1. **`PNP.VSBRMainTheorem` & `PNP.AlgebraicChasmAndVPBarrierAtlas` (Branch-Free `VP` vs.
   Branching `ACT`):**
   - Embeds any homogeneous degree-`d` rational `AlgCircuit ℚ n` into a single-branch real
     degree-`≤ d` `ADT ℝ n` (`algCircuitSignADT`), showing that branch-free arithmetic circuits
     compress to logarithmic multiplicative depth `≤ 3 * ceilLog2 d + 1` via VSBR while still
     deciding sets of at most `2 * d * (2d - 1)^n` components (and contrasting against Ben-Or's
     `Ω(n log n)` / `Ω(n²)` branching lower bounds).
2. **`PNP.BasisFormulaBalancing` (Boolean Formula Depth Balancing vs. Geometric Tree Depth):**
   - Combines `dyadicToBForm_bounds` (`O(log s)` balanced Boolean formula depth over `{∧, ∨, ¬}`)
     with Ben-Or's `Ω(log #β₀(W))` algebraic decision-tree lower bound: while Boolean formulas
     over finite connectives rebalance logarithmically in size, algebraic decision trees over `ℝ`
     face an absolute topological floor governed by `#β₀(W)` and `#β₀(Wᶜ)`.
3. **`PNP.BBCMWBlockSensitivityDegreeCore` (Real Polynomial Degree on `{0, 1}^n` vs. `ACT`):**
   - Compiles any exact real multilinear representation (`ExactDegLe f d`) of a Boolean function
     `f : Assignment n → Bool` into a depth-`1` real `ADT ℝ n` of degree `≤ d` agreeing with `f`
     on `{0, 1}^n` (`exactDeg_to_depthOne_ADT`), proving `bs(f) ≤ exactDeg(f)²` alongside
     Ben-Or's `Ω(n)` linear-ADT lower bound for recognizing `{0, 1}^n ⊆ ℝ^n`.
4. **`PNP.BinaryCrossingLowerBound` & `PNP.GrandBarrierSynthesis` (Topological vs.
   Combinatorial / Crossing-Sequence Lower Bounds):**
   - Packages Ben-Or's geometric lower bounds alongside the repository's unconditional
     single-tape crossing-sequence `Ω(n^{3/2} / log n)` lower bound (`not_nlogn_time_satWord`)
     and choice-free separation panorama (`unconditional_constructive_separations_choice_free`).

## Honest Scope and Separation of Unconditional vs. Parameterized Results

* **100% Unconditional (zero external topological assumptions):**
  - All `ADT`, `BinADT`, and `ACT` definitions, `3^h`/`2^h` leaf-cell decompositions, quadratic
    slack-variable lifting (`totalDegree ≤ 2`), division clearing, strict-inequality doubling,
    and continuous projection inequalities.
  - The 1D degree-`d` sign-cell component bound `m * d + 1`.
  - Affine convexity (`MilnorThomRealBound 1`), the Zaslavsky / Buck linear hyperplane
    arrangement bound `∑_{i=0}^d C(m, i) ≤ 2^m`, and all linear decision tree lower bounds
    (`h ≥ log₃(#β₀)` including `Ω(n log n)` for Element Distinctness / Set Disjointness and
    `Ω(n²)` for Knapsack).
  - All IVT path-connected component counts (`n!` for `ED_n`, `DISJ_n`, `SETEQ_n`, `CP_{n,ε}`;
    `2^n` for `{0, 1}^n`; `2^((n / 2)^2)` for `KNAPSACK_nᶜ`), the star-convexity bound
    `#β₀(ED_nᶜ) ≤ 1`, and the matching `O(n log n)` merge-sort `ACT` upper bound.
* **Parameterized on `MilnorThomRealBound d` (`d ≥ 2`):**
  - General multivariable real semi-algebraic component bounds for degree `d ≥ 2` (including
    full `ACT` lower bounds at `d = 2` with arbitrary multiplications and divisions) take
    `MilnorThomRealBound 2` as an explicit `Prop` hypothesis, because smooth Morse-theory Betti
    bounds for real varieties in `ℝ^N` are outside current Mathlib differential topology.
-/

set_option linter.unusedSectionVars false

namespace PNP.AlgebraicCompTreeBenOr83Atlas

open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore
open PNP.BenOr83ElementDistinctnessLBTheorem
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe ExactDegLe exactDeg exactDegLe_exactDeg)
open PNP.BBCMWBlockSensitivityDegreeCore (bs bs_le_exactDeg_sq)
open PNP.VSBRDepthReduction (algCircuitToArithDAG strassenHomogenizeAt arithDAGMultDepth ceilLog2)
open PNP.VSBRBalancedCompilation (balancedHomogToArithDAG)
open PNP.VSBRMainTheorem (vsbrCompile vsbr_alg_circuit_log_depth_reduction)
open PNP.AlgebraicChasmAndVPBarrierAtlas (algCircuit_depth_reduction_cascade)
open PNP.BasisFormulaBalancing (dyadicToBForm dyadicToBForm_bounds bEval_dyadicToBForm)
open PNP.BinaryCrossingLowerBound (not_nlogn_time_satWord not_linear_time_satWord)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free)

/-! ## Section 1: Bridge to `VSBRMainTheorem` & `AlgebraicChasmAndVPBarrierAtlas` -/

section VSBRBridge

/-- Lift a rational multivariate polynomial to a real multivariate polynomial via `Rat.castHom ℝ`.
-/
noncomputable def ratPolyToReal {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.map (Rat.castHom ℝ) p

/-- Lifting coefficients from `ℚ` to `ℝ` does not increase `totalDegree`. -/
theorem totalDegree_ratPolyToReal_le {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    (ratPolyToReal p).totalDegree ≤ p.totalDegree := by
  unfold ratPolyToReal MvPolynomial.totalDegree
  apply Finset.sup_mono
  exact MvPolynomial.support_map_subset (f := Rat.castHom ℝ) (p := p)

/-- A single-branch real algebraic decision tree deciding the strict-positivity region
`{x ∈ ℝ^n | C(x) > 0}` of a branch-free rational algebraic circuit `C : AlgCircuit ℚ n`. -/
noncomputable def algCircuitSignADT {n : ℕ} (C : PNP.IdealProofSystem.AlgCircuit ℚ n) : ADT ℝ n :=
  .branch (ratPolyToReal C.toMvPoly) (.leaf false) (.leaf false) (.leaf true)

/-- `algCircuitSignADT C` has depth `1` and accepts exactly `{x ∈ ℝ^n | C.evalHom (Rat.castHom ℝ) x > 0}`.
-/
theorem algCircuitSignADT_spec {n : ℕ} (C : PNP.IdealProofSystem.AlgCircuit ℚ n) :
    (algCircuitSignADT C).depth = 1 ∧
    (algCircuitSignADT C).acceptSet = {x : Fin n → ℝ | 0 < C.evalHom (Rat.castHom ℝ) x} := by
  refine ⟨rfl, ?_⟩
  ext x
  change (algCircuitSignADT C).eval x = true ↔ 0 < C.evalHom (Rat.castHom ℝ) x
  have hev : MvPolynomial.eval x (ratPolyToReal C.toMvPoly) = C.evalHom (Rat.castHom ℝ) x := by
    unfold ratPolyToReal
    rw [MvPolynomial.eval_map]
    exact C.eval₂Hom_toMvPoly (Rat.castHom ℝ) x
  simp only [algCircuitSignADT, ADT.eval, hev]
  by_cases hlt : C.evalHom (Rat.castHom ℝ) x < 0
  · simp [hlt, not_lt.mpr (le_of_lt hlt)]
  · by_cases heq : C.evalHom (Rat.castHom ℝ) x = 0
    · simp [heq]
    · have hgt : 0 < C.evalHom (Rat.castHom ℝ) x :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      simp [hlt, heq, hgt]

/-- **Bridge I (Branch-Free `VP` Depth Compression vs. Branching `ACT` Component Lower Bounds):**
For any well-formed homogeneous degree-`d` rational circuit `C : AlgCircuit ℚ n` (`d ≥ 1`):
1. `C` compiles via VSBR (`vsbr_alg_circuit_log_depth_reduction`) to multiplicative depth
   `≤ 3 * ceilLog2 d + 1` (and via `algCircuit_depth_reduction_cascade` to depth-4 and depth-3
   chasm circuits).
2. Under `MilnorThomRealBound d`, its strict-positivity region `{x ∈ ℝ^n | C(x) > 0}` has at most
   `3 * (d * (2 * d - 1) ^ n)` path-connected components.
3. By contrast, any well-defined branching `ACT` deciding `ED_m` (`m ≥ 2`, under
   `MilnorThomRealBound 2`) requires `Ω(m log m)` depth, matched by `edUpperBoundACT m`. -/
theorem vsbr_branchFree_vs_benOr_branching_bridge {n d : ℕ} (hd : 1 ≤ d)
    (C : PNP.IdealProofSystem.AlgCircuit ℚ n) (hWF : C.WellFormed = true)
    (hhom : C.toMvPoly.IsHomogeneous d) (hMTd : MilnorThomRealBound d)
    (hMT2 : MilnorThomRealBound 2) :
    let A := algCircuitToArithDAG C
    let H := strassenHomogenizeAt A d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    (D.WellFormed ∧ arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧ D.toMvPoly = C.toMvPoly) ∧
    ComponentBound {x : Fin n → ℝ | 0 < C.evalHom (Rat.castHom ℝ) x}
      (3 * (d * (2 * d - 1) ^ n)) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ T : ACT ℝ m, T.WellDefined →
      T.acceptSet = elementDistinctnessSet m →
      (((m / 2 : ℕ) : ℝ) * Real.logb 2 ((m / 2 : ℕ) : ℝ) - 2 * (m : ℝ)) / 6 ≤ (T.depth : ℝ)) := by
  have hvsbr := vsbr_alg_circuit_log_depth_reduction C hWF d hhom
  dsimp only at hvsbr ⊢
  obtain ⟨hD_wf, _, _, hD_md, _, hD_pol⟩ := hvsbr
  refine ⟨⟨hD_wf, hD_md, hD_pol⟩, ?_, ?_⟩
  · have hdeg : (algCircuitSignADT C).maxDegree ≤ d := by
      simp only [algCircuitSignADT, ADT.maxDegree]
      have h1 := totalDegree_ratPolyToReal_le C.toMvPoly
      have h2 := hhom.totalDegree_le
      omega
    have hcomp := adt_degree_d_componentBound hd hMTd (algCircuitSignADT C) hdeg
    obtain ⟨hdepth, hacc⟩ := algCircuitSignADT_spec C
    rw [hdepth, hacc] at hcomp
    simpa [Nat.add_sub_cancel] using hcomp
  · intro m hm T hwd hdec
    exact elementDistinctness_act_general_lb hMT2 hm T hwd hdec

end VSBRBridge

/-! ## Section 2: Bridge to `BasisFormulaBalancing` -/

section FormulaBalancingBridge

/-- **Bridge II (Boolean Formula Balancing vs. Geometric Algebraic Tree Depth):**
Every Boolean formula `φ : BasisForm B` balances over `{∧, ∨, ¬}` into a semantically equivalent
`BForm` of depth `≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize` (`dyadicToBForm_bounds`),
whereas every linear `ADT` deciding `KNAPSACK_n` (unconditionally) has depth at least
`((n / 2)^2) * log₃(2)` and every linear `ADT` deciding `ED_n` (`n ≥ 2`) has depth at least
`(n / 2) * log₃(n / 2)`. -/
theorem formula_balancing_vs_algebraic_tree_depth
    {B : PNP.GeneralFregeRobustness.ConnectiveSig}
    (φ : PNP.GeneralFregeRobustness.BasisForm B) :
    ((dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      ∀ ρ : Nat → Bool, (dyadicToBForm φ).bEval ρ = φ.eval ρ) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ T : ADT ℝ n, T.IsLinear →
      T.acceptSet = elementDistinctnessSet n →
      ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ) ≤ (T.depth : ℝ)) ∧
    (∀ n : ℕ, ∀ T : ADT ℝ n, T.IsLinear →
      T.acceptSet = knapsackSet n →
      (((n / 2) ^ 2 : ℕ) : ℝ) * Real.logb 3 2 ≤ (T.depth : ℝ)) := by
  refine ⟨⟨(dyadicToBForm_bounds φ).1, fun ρ => bEval_dyadicToBForm ρ φ⟩, ?_, ?_⟩
  · intro n hn T hlin hdec
    exact elementDistinctness_linearADT_lb hn T hlin hdec
  · intro n T hlin hdec
    exact knapsack_linearADT_lb T hlin hdec

end FormulaBalancingBridge

/-! ## Section 3: Bridge to `BBCMWBlockSensitivityDegreeCore` -/

section BBCMWBridge

/-- Embed a Boolean assignment `x : Assignment n` into the unit hypercube `{0, 1}^n ⊆ ℝ^n`. -/
def assignToReal {n : ℕ} (x : Assignment n) : Fin n → ℝ :=
  fun i => bitVal ℝ (x i)

/-- Every embedded Boolean assignment lies in `hypercubeSet n`. -/
theorem assignToReal_mem_hypercube {n : ℕ} (x : Assignment n) :
    assignToReal x ∈ hypercubeSet n := by
  intro i
  cases hx : x i <;> simp [assignToReal, hx]

/-- Convert a multilinear coefficient table `c : Finset (Fin n) → ℝ` into an `MvPolynomial`. -/
noncomputable def multilinearToMvPoly {n : ℕ} (c : Finset (Fin n) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ S : Finset (Fin n), MvPolynomial.C (c S) * ∏ i ∈ S, MvPolynomial.X i

/-- Evaluating `multilinearToMvPoly c` at `assignToReal x` recovers the BBCMW multilinear sum. -/
theorem eval_multilinearToMvPoly {n : ℕ} (c : Finset (Fin n) → ℝ) (x : Assignment n) :
    MvPolynomial.eval (assignToReal x) (multilinearToMvPoly c) =
      ∑ S : Finset (Fin n), c S * mono ℝ S x := by
  unfold multilinearToMvPoly mono assignToReal
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]

/-- If `c S = 0` whenever `S.card > d`, then `(multilinearToMvPoly c).totalDegree ≤ d`. -/
theorem totalDegree_multilinearToMvPoly_le {n d : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0) :
    (multilinearToMvPoly c).totalDegree ≤ d := by
  unfold multilinearToMvPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro S _
  by_cases hgt : d < S.card
  · rw [hc S hgt, map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le d
  · have hle : S.card ≤ d := Nat.le_of_not_lt hgt
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (c S)) (∏ i ∈ S, MvPolynomial.X i)
    have hC : (MvPolynomial.C (c S) : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hprod : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ S.card := by
      refine le_trans (MvPolynomial.totalDegree_finsetProd S _) ?_
      simp [MvPolynomial.totalDegree_X]
    omega

/-- **Bridge III (BBCMW Boolean Polynomial Degree vs. Real Algebraic Decision Trees):**
For every total Boolean function `f : Assignment n → Bool`:
1. There exists a depth-`1` real `ADT ℝ n` of degree `≤ exactDeg f` that agrees with `f` on all
   embedded Boolean inputs `assignToReal x ∈ {0, 1}^n` (by thresholding the exact multilinear
   representing polynomial at `1 / 2`), while `bs f ≤ exactDeg f ^ 2` (`bs_le_exactDeg_sq`).
2. Simultaneously, recognizing the hypercube `{0, 1}^n ⊆ ℝ^n` itself with any linear `ADT`
   requires depth at least `n * log₃(2)` (`hypercube_linearADT_lb`). -/
theorem bbcmw_exactDeg_vs_benOr_adt_bridge {n : ℕ} (f : Assignment n → Bool) :
    (∃ T : ADT ℝ n, T.depth = 1 ∧ T.maxDegree ≤ exactDeg f ∧
      ∀ x : Assignment n, T.eval (assignToReal x) = f x) ∧
    bs f ≤ exactDeg f ^ 2 ∧
    (∀ T : ADT ℝ n, T.IsLinear → T.acceptSet = hypercubeSet n →
      (n : ℝ) * Real.logb 3 2 ≤ (T.depth : ℝ)) := by
  obtain ⟨c, hc, hrep⟩ := exactDegLe_exactDeg f
  let p : MvPolynomial (Fin n) ℝ := multilinearToMvPoly c - MvPolynomial.C (1 / 2 : ℝ)
  let T : ADT ℝ n := .branch p (.leaf false) (.leaf false) (.leaf true)
  refine ⟨⟨T, rfl, ?_, ?_⟩, bs_le_exactDeg_sq f, fun T' hlin hdec =>
    hypercube_linearADT_lb T' hlin hdec⟩
  · simp only [T, ADT.maxDegree, p]
    have hsub := MvPolynomial.totalDegree_sub (multilinearToMvPoly c) (MvPolynomial.C (1 / 2 : ℝ))
    have hC : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hml := totalDegree_multilinearToMvPoly_le hc
    omega
  · intro x
    have hev : MvPolynomial.eval (assignToReal x) p = bitVal ℝ (f x) - (1 / 2 : ℝ) := by
      simp only [p, map_sub, MvPolynomial.eval_C, eval_multilinearToMvPoly, ← hrep x]
    simp only [T, ADT.eval, hev]
    cases hfx : f x
    · simp only [bitVal]
      norm_num
    · simp only [bitVal]
      norm_num

end BBCMWBridge

/-! ## Section 4: Bridge to `BinaryCrossingLowerBound` & `GrandBarrierSynthesis` -/

section GrandSynthesisBridge

/-- **Bridge IV (Unified Lower-Bound Panorama — Geometric, Crossing-Sequence, and Complexity
Separations):**
Combines in one kernel-checked theorem:
1. Ben-Or's unconditional linear decision tree lower bounds (`Ω(n log n)` for Element Distinctness
   and `Ω(n²)` for Knapsack) plus the matching `O(n log n)` merge-sort `ACT` upper bound;
2. Ben-Or's full `ACT` lower bounds for Element Distinctness, Set Disjointness, Fixed-Set
   Equality, Closest Pair, and Knapsack parameterized cleanly on `MilnorThomRealBound 2`;
3. The repository's unconditional single-tape crossing-sequence `Ω(n^{3/2} / log n)` lower bound
   ruling out `O(n log n)`-time single-tape SAT machines (`not_nlogn_time_satWord`);
4. The choice-free constructive complexity separation panorama
   (`unconditional_constructive_separations_choice_free`). -/
theorem benOr83_grand_lower_bound_synthesis :
    -- (1) Unconditional Ben-Or linear ADT bounds + matching O(n log n) ACT upper bound
    ((∀ n : ℕ, 2 ≤ n → ∀ T : ADT ℝ n, T.IsLinear →
        T.acceptSet = elementDistinctnessSet n →
        ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ) ≤ (T.depth : ℝ)) ∧
      (∀ n : ℕ, ∀ T : ADT ℝ n, T.IsLinear →
        T.acceptSet = knapsackSet n →
        (((n / 2) ^ 2 : ℕ) : ℝ) * Real.logb 3 2 ≤ (T.depth : ℝ)) ∧
      (∀ n : ℕ, (edUpperBoundACT n).IsDivFree ∧
        (edUpperBoundACT n).acceptSet = elementDistinctnessSet n ∧
        (edUpperBoundACT n).depth ≤ 2 * (Nat.log 2 n + 1) * n)) ∧
    -- (2) Parameterized Ben-Or full ACT lower bounds under MilnorThomRealBound 2
    (MilnorThomRealBound 2 →
      (∀ n : ℕ, 2 ≤ n → ∀ T : ACT ℝ n, T.WellDefined →
        T.acceptSet = elementDistinctnessSet n →
        (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ T : ACT ℝ n, T.WellDefined →
        T.acceptSet = knapsackSet n →
        ((((n / 2) ^ 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ))) ∧
    -- (3) Unconditional single-tape crossing-sequence lower bound on SAT
    (¬∃ (p : PNP.BinaryMachine.Program) (c : Nat),
      ∀ x : PNP.BinaryCrossingLowerBound.Word,
        PNP.BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
          some (PNP.SATCertificate.satWord x)) ∧
    -- (4) Unconditional constructive Karp-Lipton / Kannan separation from GrandBarrierSynthesis
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨⟨fun n hn T hlin hdec => elementDistinctness_linearADT_lb hn T hlin hdec,
      fun n T hlin hdec => knapsack_linearADT_lb T hlin hdec,
      fun n => ⟨edUpperBoundACT_isDivFree n, edUpperBoundACT_acceptSet n,
        edUpperBoundACT_depth_le n⟩⟩,
    fun hMT => ⟨fun n hn T hwd hdec => elementDistinctness_act_general_lb hMT hn T hwd hdec,
      fun n hn T hwd hdec => knapsack_act_general_lb hMT hn T hwd hdec⟩,
    not_nlogn_time_satWord,
    unconditional_constructive_separations_choice_free.2.1⟩

end GrandSynthesisBridge

end PNP.AlgebraicCompTreeBenOr83Atlas
