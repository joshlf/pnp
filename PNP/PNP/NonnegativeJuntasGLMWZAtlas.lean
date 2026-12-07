/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GLMWZExtensionComplexityAndLogRankSep
import PNP.LovaszSchrijverNOFLowerBoundsAtlas

/-!
# Nonnegative Juntas, Extension Complexity, and `log rank` Separations Atlas (GLMWZ 2015 / 2016)

Capstone synthesis package uniting the three pillars of Göös, Lovett, Meka, Watson, and Zuckerman's
(*STOC 2015*, pp. 257–266, `doi:10.1145/2746539.2746596`; *SIAM J. Comput.* 45(5):1835–1869, 2016,
`doi:10.1137/15m103145x`) **rectangles-are-nonnegative-juntas** framework with the deterministic
query-to-communication lifting and multiparty NOF / Lovász–Schrijver atlases:

1. **Pillar 1 — Conical Juntas, Farkas Duality, & Nonnegative-Rank Hierarchy
   (`PNP.ConicalJuntaAndNonnegRankCore`):**
   - Finite-dimensional Farkas cone separation (`farkas_cone_dichotomy`) and exact pseudo-expectation
     characterization of exact conical junta degree (`hasConicalDeg_iff_no_dual_witness`,
     `hasConicalDeg_rat_iff_real`), plus robust weak duality for zero-on-zeros `ε`-approximate
     conical juntas (`dual_witness_blocks_approx_conicalDeg`).
   - Exact rank / nonnegative-rank / partition / cover / communication inequalities
     (`matrix_rank_le_nonnegRank`, `hasOneRectPartition_implies_hasNonnegRank`,
     `hasNonnegRank_implies_hasRectCover`, `monoRectPartition_implies_hasOneRectPartition`,
     `log2_nonnegRank_le_ccCost`, `hasDTDepth_implies_hasConicalDeg`,
     `conicalJunta_lift_nonnegRank`).

2. **Pillar 2 — Blockwise Min-Entropy & GLMWZ Rectangle-to-Conical-Junta Lifting
   (`PNP.GLMWZRectangleToJuntaCore`):**
   - Two-sided central moment fiber projection (`two_sided_moment_fiber_bound`), computable greedy
     density-restoring carving (`carveRectLoop`), and the **GLMWZ Rectangle-to-Conical-Junta Lemma**
     (`glmwz_rectangle_to_conical_junta`): any rectangle `A × B` under `Ind_m^N` (`m = M^5`,
     `256 * N ≤ M`) compiles into a `ConicalJunta N F` `J` of width `d` with `d * log₂ M ≤ C`,
     pointwise bounded by `(8 / 7) * μ_z(A × B)` and at least `(8 / 9) * μ_z(A × B) - 2^{-C}`.
   - **GLMWZ Conical-Junta Lifting Theorem (`glmwz_nonneg_rank_lifting`):** any rank-`r` nonnegative
     factorization of `commMatrix F (liftedFn f (M^5))` implies a zero-on-zeros `(1 / 3)`-approximate
     conical junta of width `d` satisfying `d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8` and
     `d * Nat.log 2 (M^5) ≤ 6 * (Nat.log 2 (r + 1) + 8)`, paired with the dual lower bound
     (`glmwz_nonneg_rank_lb_of_dual`) and exact junta-to-rectangle compilation
     (`glmwz_nonneg_rank_upper_of_conicalDeg`).

3. **Pillar 3 — Extension Complexity, Super-Linear `log rank` vs. `D^{cc}`, & `rank_+` vs. `rank`
   (`PNP.GLMWZExtensionComplexityAndLogRankSep`):**
   - **Yannakakis Theorem & `AND_n ∘ Ind_m^n` `2^{Ω(n log n)}` Extension Complexity:**
     `yannakakis_nonnegRank_le_extComplexity` (`HasNonnegRank (slackMatrix P) (s + 1)`),
     `glmwz_andFn_nonnegRank_lb`, and `glmwz_extension_complexity_lb`
     (`2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)`).
   - **Iterated Kushilevitz Gadget & Super-Linear `log rank` vs. `D^{cc}`:**
     `iterK6_dt_lb` (`6^t ≤ dtDepth T`), `iterK6_commMatrix_hasFactorRank` (`rank ≤ (6m)^{3^t}`),
     `glmwz_superlinear_log_rank_gap` (`3^q < 6^p` implies `(C * (log₂ rank + 1))^q < D^{cc}^p`,
     instantiated at `α = 3/2` and `α = 8/5`), and `glmwz_log_nonnegRank_vs_cc_gap`
     (`D^{cc}(F) = Ω((log₂ nonnegRank(M_F))^{5/4})`).
   - **Kaibel–Weltge Exponential `nonnegRank` vs. `rank` & Correlation Polytope Gap:**
     `nonnegRank_exp_vs_rank` (`rank (udisjSqMat n F) ≤ n^2 + 1` vs. `3^n ≤ r * 2^n`) and
     `corrPolytope_extComplexity_lb` (`dim = n + n^2`, `3^n ≤ (s + 1) * 2^n`).

4. **Neighboring Atlases:**
   - Integrates directly with `PNP.DeterministicLiftingAndPartitionAtlas.gpw_deterministic_lifting_grand_atlas`,
     `PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas`, and
     `PNP.LovaszSchrijverNOFLowerBoundsAtlas.lovasz_schrijver_nof_lower_bounds_atlas`.

## Scope

- All theorems hold over standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`)
  with zero `sorry`, `admit`, or custom axioms.
- Gadget block size is fixed uniformly at `m = M ^ 5` with `256 * N ≤ M`, matching the
  density-restoration parameter regime inherited from `PNP.GPWBlockMinEntropyDensityRestore` and
  `PNP.GPWQueryToCommLiftingTheorem`.
- `glmwz_nonneg_rank_lifting` extracts a zero-on-zeros `(1 / 3)`-approximate conical junta
  (`HasZeroOnZerosApproxConicalDeg f (1 / 3 : F) d`) rather than an exact representation
  (`HasConicalDeg`), matching the weak-duality obstruction criterion
  `dual_witness_blocks_approx_conicalDeg` (`1 / 3 * ‖ψ‖₁ < ⟨ψ, boolInd F f⟩`);
  `glmwz_nonneg_rank_upper_of_conicalDeg` uses exact `HasConicalDeg` (`(2 * N + 1)^d * m^d`).
- `glmwz_superlinear_log_rank_gap` proves every rational exponent `α = p / q` below Kushilevitz's
  `log₃ 6 ≈ 1.6309` threshold (including `α = 3 / 2` and `α = 8 / 5`) uniformly over every field `F`;
  `glmwz_log_nonnegRank_vs_cc_gap` establishes `D^{cc}(F) = Ω((log₂ rank_+(M_F))^{5/4})` over every
  linearly ordered semiring `F` (including `ℚ` and `ℝ`). Cheated-`AND` / `Clique vs. IS`
  constructions in the literature reach quadratic gaps; the `log₃ 6` and `5 / 4` separations
  formalized here are self-contained and unconditional.
- `corrPolytope n F` has explicit dimension `n + n * n`, polynomial rank `≤ n ^ 2 + 1`, and
  exponential nonnegative rank / LP extension complexity `s + 1 ≥ (3 / 2) ^ n`.

## References

- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2015 / 2016),
  *Rectangles are nonnegative juntas*, *STOC 2015*, pp. 257–266, `doi:10.1145/2746539.2746596`;
  *SIAM J. Comput.* 45(5):1835–1869 (2016), `doi:10.1137/15m103145x`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *FOCS 2015*, pp. 1077–1088; *SIAM J. Comput.* 47(6):2435–2459.
- Mihalis Yannakakis (1991), *Expressing combinatorial optimization problems by linear programs*,
  *J. Comput. System Sci.* 43(3):441–466.
- Volker Kaibel and Stefan Weltge (2015), *A short proof that the extension complexity of the
  correlation polytope grows exponentially*, *Discrete & Computational Geometry* 53(2):397–401.
- Eyal Kushilevitz (1994), cited in Nisan–Wigderson (1995), *On rank vs. communication complexity*,
  *Combinatorica* 15(4):557–565.
-/

set_option maxHeartbeats 800000

namespace PNP.NonnegativeJuntasGLMWZAtlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom MDense yFiber)
open PNP.DeterministicQueryLiftingCore
  (QueryDT dtDepth dtComputeFn HasDTDepth liftedFn MonoRectPartition DetCommProtocol)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.GPWBlockMinEntropyDensityRestore
open PNP.DeterministicLiftingAndPartitionAtlas
  (GPWDeterministicLiftingAtlasPackage gpw_deterministic_lifting_grand_atlas)
open PNP.CommunicationLiftingGrandAtlas
  (CommunicationLiftingGrandAtlasPackage communication_lifting_grand_atlas)
open PNP.AlgebraicNaturalProofsCore (HasFactorRank)
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.GLMWZRectangleToJuntaCore
open PNP.GLMWZExtensionComplexityAndLogRankSep
open PNP.LovaszSchrijverNOFLowerBoundsAtlas
  (LovaszSchrijverNOFLowerBoundsAtlasPackage lovasz_schrijver_nof_lower_bounds_atlas)

/-- Bundled Pillar 1 package covering conical juntas, Farkas duality, and the matrix rank /
nonnegative-rank / partition / communication hierarchy (`PNP.ConicalJuntaAndNonnegRankCore`). -/
structure ConicalJuntaAndRankFoundationPackage : Prop where
  -- Finite-dimensional Farkas separation lemma over any linearly ordered field `F`.
  farkas_cone_sep :
    ∀ {N : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (W : List (Fin N → F)) (b : Fin N → F),
      InCone F W b ↔ ¬ ∃ ψ : Fin N → F, (∀ w ∈ W, vecDot w ψ ≤ 0) ∧ 0 < vecDot b ψ
  -- Exact Farkas dual-witness equivalence for exact conical junta degree.
  conicalDeg_duality :
    ∀ {n d : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (h : Assignment n → F),
      HasConicalDeg h d ↔
        ¬ ∃ ψ : Assignment n → F,
          (∀ c : Cube n, c.width ≤ d → dotAssign ψ (c.ind F) ≤ 0) ∧ 0 < dotAssign ψ h
  -- Equivalence between rational and real exact conical junta degrees.
  conicalDeg_rat_iff_real :
    ∀ {n d : Nat} (f : Assignment n → Bool),
      HasConicalDeg (boolInd ℚ f) d ↔ HasConicalDeg (boolInd ℝ f) d
  -- Robust weak duality blocking zero-on-zeros `ε`-approximate conical juntas.
  dual_blocks_approx_conicalDeg :
    ∀ {n d : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      {f : Assignment n → Bool} {ε : F}, 0 ≤ ε →
      ∀ (ψ : Assignment n → F),
        (∀ z : Assignment n, f z = false → ψ z = 0) →
        (∀ c : Cube n, c.width ≤ d → (∀ z, c.mem z = true → f z = true) →
          dotAssign ψ (c.ind F) ≤ 0) →
        ε * l1NormAssign ψ < dotAssign ψ (boolInd F f) →
        ¬ HasZeroOnZerosApproxConicalDeg f ε d
  -- Decision-tree depth upper-bounds exact conical junta degree.
  dt_to_conicalDeg :
    ∀ {n d : Nat} (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
      {f : Assignment n → Bool}, HasDTDepth f d → HasConicalDeg (boolInd F f) d
  -- Algebraic rank is at most nonnegative rank (`M.rank ≤ nonnegRank M`).
  rank_le_nonnegRank :
    ∀ {X Y F : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Field F] [PartialOrder F] [IsOrderedRing F]
      (M : Matrix X Y F), (∀ x y, 0 ≤ M x y) → M.rank ≤ nonnegRank M
  -- Every disjoint `1`-partition gives `HasNonnegRank (commMatrix F f) r`.
  nonnegRank_le_part1 :
    ∀ {X Y F : Type} [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
      {f : X → Y → Bool} {r : Nat},
      HasOneRectPartition f r → HasNonnegRank (commMatrix F f) r
  -- Every nonnegative rank factorization gives a `1`-monochromatic cover of equal size.
  cover1_le_nonnegRank :
    ∀ {X Y F : Type} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
      {f : X → Y → Bool} {r : Nat},
      HasNonnegRank (commMatrix F f) r → HasRectCover f r
  -- Extracting `1`-partitions from two-valued monochromatic partitions.
  part1_le_partition :
    ∀ {X Y : Type} {f : X → Y → Bool} (P : MonoRectPartition f),
      ∃ k ≤ P.size, HasOneRectPartition f k
  -- Deterministic communication protocols bound `log₂ nonnegRank`.
  log2_nonnegRank_le_cc :
    ∀ {X Y F : Type} [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
      {f : X → Y → Bool} (π : DetCommProtocol X Y Bool),
      π.ComputesFn f → Nat.log 2 (nonnegRank (commMatrix F f)) ≤ π.ccCost
  -- Direct exact conical-junta-to-rectangle compilation bound.
  conicalJunta_lift_ub :
    ∀ {n m d : Nat} (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F],
      0 < m → ∀ {f : Assignment n → Bool},
      HasConicalDeg (boolInd F f) d →
      HasNonnegRank (commMatrix F (liftedFn f m)) ((2 * n + 1) ^ d * m ^ d)

/-- Bundled Pillar 2 package covering GLMWZ blockwise min-entropy density restoration, rectangle-to-
conical-junta compilation, and two-sided nonnegative-rank lifting
(`PNP.GLMWZRectangleToJuntaCore` and `PNP.GPWBlockMinEntropyDensityRestore`). -/
structure GLMWZConicalJuntaLiftingPackage : Prop where
  -- Exact equivalence between `MDense` and GPW `BlockMinEntropyDense 4 5`.
  mDense_equiv_blockMinEntropy :
    ∀ {N M : Nat} (A : List (XDom N (M ^ 5))) (J : List (Fin N)),
      MDense A J M ↔ BlockMinEntropyDense 4 5 A J
  -- Dense fiber universal covering across outer assignments matching `(I, ρ)`.
  gpw_dense_fiber_cover :
    ∀ {N M s t : Nat} (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
      (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5))),
      1 ≤ N → 256 * N ≤ M → t ≤ N * Nat.log 2 M → s ≤ 2 * t + 1 →
      I.Nodup → J.Nodup → (∀ v ∈ J, v ∉ I) → (∀ v : Fin N, v ∉ I → v ∈ J) →
      A.Nodup → A ≠ [] → (∀ x ∈ A, ∀ v ∈ I, x v = α v) → MDense A J M →
      B.Nodup → (∀ y ∈ B, y ∈ yFiber I α ρ) → (yFiber I α ρ).length ≤ B.length * 2 ^ s →
      ∀ z : Assignment N, (∀ v ∈ I, z v = ρ v) → ∃ x ∈ A, ∃ y ∈ B, indAssign x y = z
  -- Two-sided moment projection bound for thick vs. light Bob fibers.
  two_sided_moment_fiber :
    ∀ {N M s t : Nat} (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
      (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5))) (z : Assignment N),
      1 ≤ N → 256 * N ≤ M → t ≤ N * Nat.log 2 M → s ≤ 2 * t + 1 →
      I.Nodup → J.Nodup → (∀ v ∈ J, v ∉ I) → (∀ v : Fin N, v ∉ I → v ∈ J) →
      A.Nodup → (∀ x ∈ A, ∀ v ∈ I, x v = α v) → MDense A J M →
      B.Nodup → (∀ y ∈ B, y ∈ yFiber I α ρ) → (∀ v ∈ I, z v = ρ v) →
      (A ≠ [] → (yFiber I α ρ).length ≤ B.length * 2 ^ s →
        7 * (A.length * B.length) < 8 * (2 ^ J.length * rectCount A B z) ∧
        8 * (2 ^ J.length * rectCount A B z) < 9 * (A.length * B.length)) ∧
      (B.length * 2 ^ s ≤ (yFiber I α ρ).length →
        8 * 2 ^ s * (2 ^ J.length * rectCount A B z) ≤ 9 * (A.length * (yFiber I α ρ).length))
  -- GLMWZ Rectangle-to-Conical-Junta Lemma.
  rect_to_conical_junta :
    ∀ {N M C : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      1 ≤ N → 256 * N ≤ M → C ≤ N * Nat.log 2 M →
      ∀ (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5))),
        A.Nodup → B.Nodup →
        ∃ J : ConicalJunta N F,
          J.width * Nat.log 2 M ≤ C ∧
          (∀ z : Assignment N,
            J.eval z ≤ (8 / 7 : F) * ((rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F))) ∧
          (∀ z : Assignment N,
            (8 / 9 : F) * ((rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F)) - ((2 : F) ^ C)⁻¹ ≤
              J.eval z)
  -- GLMWZ Conical-Junta Lifting Theorem (`log₂ nonnegRank = Ω(approxConicalDeg * log₂ m)`).
  nonneg_rank_lifting_lb :
    ∀ {N M r : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      1 ≤ N → 256 * N ≤ M → ∀ {f : Assignment N → Bool},
      HasNonnegRank (commMatrix F (liftedFn f (M ^ 5))) r →
      ∃ d : Nat,
        HasZeroOnZerosApproxConicalDeg f (1 / 3 : F) d ∧
        d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8 ∧
        d * Nat.log 2 (M ^ 5) ≤ 6 * (Nat.log 2 (r + 1) + 8)
  -- Dual-witness nonnegative-rank lower bound via lifted approximate conical juntas.
  nonneg_rank_lb_of_dual :
    ∀ {N M d r : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      1 ≤ N → 256 * N ≤ M → ∀ {f : Assignment N → Bool} (ψ : Assignment N → F),
      (∀ z : Assignment N, f z = false → ψ z = 0) →
      (∀ c : Cube N, c.width ≤ d → (∀ z, c.mem z = true → f z = true) →
        dotAssign ψ (c.ind F) ≤ 0) →
      (1 / 3 : F) * l1NormAssign ψ < dotAssign ψ (boolInd F f) →
      HasNonnegRank (commMatrix F (liftedFn f (M ^ 5))) r →
      (d + 1) * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8
  -- Matching upper bound from exact conical junta degree.
  nonneg_rank_upper_of_conicalDeg :
    ∀ {N m d : Nat} (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F],
      0 < m → ∀ {f : Assignment N → Bool},
      HasConicalDeg (boolInd F f) d →
      HasNonnegRank (commMatrix F (liftedFn f m)) ((2 * N + 1) ^ d * m ^ d)

/-- Bundled Pillar 3 package covering Yannakakis LP extension complexity, `AND_n ∘ Ind_m^n`
`2^{Ω(n log n)}` lower bounds, iterated Kushilevitz `log rank` vs. `D^{cc}` gaps,
`log nonnegRank` vs. `D^{cc}`, and Kaibel–Weltge `nonnegRank` vs. `rank` separations
(`PNP.GLMWZExtensionComplexityAndLogRankSep`). -/
structure GLMWZSeparationsAndExtComplexityPackage : Prop where
  -- Yannakakis's theorem: size-`s` LP extension implies rank-`(s + 1)` nonnegative factorization.
  yannakakis_ext_complexity :
    ∀ {R C : Type} {d s : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (P : PolytopeRep R C d F),
      LPExtension P s → HasNonnegRank (slackMatrix P) (s + 1)
  -- `2^{Ω(n log n)}` nonnegative-rank lower bound for lifted `AND_n`.
  andFn_nonnegRank_lb :
    ∀ {n M r : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      1 ≤ n → 256 * n ≤ M →
      HasNonnegRank (commMatrix F (liftedFn (andFn n) (M ^ 5))) r →
      n * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8 ∧ 2 ^ (n * Nat.log 2 M) ≤ 256 * (r + 1)
  -- `2^{Ω(n log n)}` LP extension complexity lower bound for `andLiftedPolytope`.
  andLifted_ext_complexity_lb :
    ∀ {n M s : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      1 ≤ n → 256 * n ≤ M →
      LPExtension (andLiftedPolytope n (M ^ 5) F) s →
      n * Nat.log 2 M ≤ Nat.log 2 (s + 2) + 8 ∧ 2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)
  -- Full-sensitivity decision-tree depth lower bound `6^t ≤ dtDepth T` for `iterK6 t`.
  iterK6_dt_depth_lb :
    ∀ (t : Nat) {T : QueryDT (pow6 t) Bool}, dtComputeFn T (iterK6 t) → 6 ^ t ≤ dtDepth T
  -- Lifted iterated Kushilevitz rank bound `HasFactorRank _ ((6 * m) ^ (3^t))`.
  iterK6_factor_rank_ub :
    ∀ (t m : Nat) (F : Type) [CommRing F],
      HasFactorRank (commMatrix F (liftedFn (iterK6 t) m)) ((6 * m) ^ (3 ^ t))
  -- General super-linear `log rank` vs. `D^{cc}` gap for all `3^q < 6^p`.
  superlinear_log_rank_gap :
    ∀ {p q : Nat}, 1 ≤ p → 1 ≤ q → 3 ^ q < 6 ^ p → ∀ C : Nat,
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : Assignment N → Bool,
          let m := M ^ 5
          ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
            π.ComputesFn (liftedFn f m) →
            (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ q < π.ccCost ^ p
  -- Concrete `α = 3 / 2` `log rank` vs. `D^{cc}` gap.
  log_rank_vs_cc_3_2 :
    ∀ C : Nat,
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : Assignment N → Bool,
          let m := M ^ 5
          ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
            π.ComputesFn (liftedFn f m) →
            (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 3 < π.ccCost ^ 2
  -- Concrete `α = 8 / 5` `log rank` vs. `D^{cc}` gap.
  log_rank_vs_cc_8_5 :
    ∀ C : Nat,
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : Assignment N → Bool,
          let m := M ^ 5
          ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
            π.ComputesFn (liftedFn f m) →
            (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 8 < π.ccCost ^ 5
  -- Super-linear `log₂ nonnegRank(M_F)` vs. `D^{cc}(F)` gap (`α = 5 / 4`).
  log_nonnegRank_vs_cc_gap :
    ∀ C : Nat,
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : Assignment N → Bool,
          let m := M ^ 5
          ∃ r : Nat,
            (∀ (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F],
              HasNonnegRank (commMatrix F (liftedFn f m)) r ∧
              nonnegRank (commMatrix F (liftedFn f m)) ≤ r) ∧
            ∀ (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
              (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
              π.ComputesFn (liftedFn f m) →
              (C * (Nat.log 2 r + 1)) ^ 5 < π.ccCost ^ 4 ∧
              (C * (Nat.log 2 (nonnegRank (commMatrix F (liftedFn f m))) + 1)) ^ 5 < π.ccCost ^ 4
  -- Kaibel–Weltge exponential separation `rank (udisjSqMat n F) ≤ n^2 + 1` vs. `3^n ≤ r * 2^n`.
  udisjSq_exp_vs_rank :
    ∀ (n : Nat) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      (∀ x y, 0 ≤ udisjSqMat n F x y) ∧
      (udisjSqMat n F).rank ≤ n ^ 2 + 1 ∧
      ∀ r : Nat, HasNonnegRank (udisjSqMat n F) r → 3 ^ n ≤ r * 2 ^ n
  -- Exponential LP extension complexity lower bound for the `n + n^2`-dim correlation polytope.
  corrPolytope_ext_lb :
    ∀ {n s : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      LPExtension (corrPolytope n F) s → 3 ^ n ≤ (s + 1) * 2 ^ n

/-- Complete **GLMWZ Nonnegative-Juntas, Lifting, & Extension Complexity Grand Atlas** uniting
Pillars 1–3 (`ConicalJuntaAndRankFoundationPackage`, `GLMWZConicalJuntaLiftingPackage`,
`GLMWZSeparationsAndExtComplexityPackage`) with `GPWDeterministicLiftingAtlasPackage`,
`CommunicationLiftingGrandAtlasPackage`, and `LovaszSchrijverNOFLowerBoundsAtlasPackage`. -/
structure NonnegativeJuntasGLMWZGrandAtlasPackage : Prop where
  pillar1Foundation : ConicalJuntaAndRankFoundationPackage
  pillar2Lifting : GLMWZConicalJuntaLiftingPackage
  pillar3Separations : GLMWZSeparationsAndExtComplexityPackage
  gpwLiftingAtlas : GPWDeterministicLiftingAtlasPackage
  commLiftingAtlas : CommunicationLiftingGrandAtlasPackage
  lovaszSchrijverNOFAtlas : LovaszSchrijverNOFLowerBoundsAtlasPackage

private theorem pillar1_foundation_inst : ConicalJuntaAndRankFoundationPackage where
  farkas_cone_sep := farkas_cone_dichotomy
  conicalDeg_duality := hasConicalDeg_iff_no_dual_witness
  conicalDeg_rat_iff_real := hasConicalDeg_rat_iff_real
  dual_blocks_approx_conicalDeg := dual_witness_blocks_approx_conicalDeg
  dt_to_conicalDeg := hasDTDepth_implies_hasConicalDeg
  rank_le_nonnegRank := matrix_rank_le_nonnegRank
  nonnegRank_le_part1 := hasOneRectPartition_implies_hasNonnegRank
  cover1_le_nonnegRank := hasNonnegRank_implies_hasRectCover
  part1_le_partition := monoRectPartition_implies_hasOneRectPartition
  log2_nonnegRank_le_cc := log2_nonnegRank_le_ccCost
  conicalJunta_lift_ub := conicalJunta_lift_nonnegRank

private theorem pillar2_lifting_inst : GLMWZConicalJuntaLiftingPackage where
  mDense_equiv_blockMinEntropy := mDense_iff_blockMinEntropyDense
  gpw_dense_fiber_cover := gpw_dense_fiber_covers_all_z
  two_sided_moment_fiber := two_sided_moment_fiber_bound
  rect_to_conical_junta := glmwz_rectangle_to_conical_junta
  nonneg_rank_lifting_lb := glmwz_nonneg_rank_lifting
  nonneg_rank_lb_of_dual := glmwz_nonneg_rank_lb_of_dual
  nonneg_rank_upper_of_conicalDeg := glmwz_nonneg_rank_upper_of_conicalDeg

private theorem pillar3_separations_inst : GLMWZSeparationsAndExtComplexityPackage where
  yannakakis_ext_complexity := yannakakis_nonnegRank_le_extComplexity
  andFn_nonnegRank_lb := glmwz_andFn_nonnegRank_lb
  andLifted_ext_complexity_lb := glmwz_extension_complexity_lb
  iterK6_dt_depth_lb := iterK6_dt_lb
  iterK6_factor_rank_ub := iterK6_commMatrix_hasFactorRank
  superlinear_log_rank_gap := glmwz_superlinear_log_rank_gap
  log_rank_vs_cc_3_2 := glmwz_log_rank_vs_cc_3_2
  log_rank_vs_cc_8_5 := glmwz_log_rank_vs_cc_8_5
  log_nonnegRank_vs_cc_gap := glmwz_log_nonnegRank_vs_cc_gap
  udisjSq_exp_vs_rank := nonnegRank_exp_vs_rank
  corrPolytope_ext_lb := corrPolytope_extComplexity_lb

/-- **Master GLMWZ Nonnegative-Juntas Grand Atlas (`nonnegative_juntas_glmwz16_grand_atlas`):**
Witnesses `NonnegativeJuntasGLMWZGrandAtlasPackage` over standard Lean axioms only. -/
theorem nonnegative_juntas_glmwz16_grand_atlas : NonnegativeJuntasGLMWZGrandAtlasPackage where
  pillar1Foundation := pillar1_foundation_inst
  pillar2Lifting := pillar2_lifting_inst
  pillar3Separations := pillar3_separations_inst
  gpwLiftingAtlas := gpw_deterministic_lifting_grand_atlas
  commLiftingAtlas := communication_lifting_grand_atlas
  lovaszSchrijverNOFAtlas := lovasz_schrijver_nof_lower_bounds_atlas

/-- **Elementary Flagship Headline (`glmwz_nonneg_juntas_headline`):**
Packages the four primary unconditional consequences of GLMWZ (2015 / 2016):
1. **Conical-Junta Lifting (`glmwz_nonneg_rank_lifting`):** any rank-`r` nonnegative factorization of
   `commMatrix ℝ (liftedFn f (M^5))` (`1 ≤ N`, `256 * N ≤ M`) gives a zero-on-zeros
   `(1 / 3)`-approximate conical junta of width `d` with `d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8`.
2. **`AND_n ∘ Ind_m^n` Extension Complexity (`2^{Ω(n log M)}`):** every LP extension of size `s` for
   `andLiftedPolytope n (M^5) ℝ` satisfies `2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)`.
3. **Super-Linear `log rank` & `log rank_+` vs. `D^{cc}` Gaps:** unbounded separations at
   `α = 8 / 5` (`(C * (log₂ rank + 1))^8 < D^{cc}^5`) over `ℚ`/`ℝ` and `α = 5 / 4`
   (`(C * (log₂ nonnegRank + 1))^5 < D^{cc}^4`) over `ℝ`.
4. **Kaibel–Weltge Exponential `nonnegRank` vs. `rank` & Correlation Polytope Gap:** `udisjSqMat n ℝ`
   has `(udisjSqMat n ℝ).rank ≤ n^2 + 1` while `HasNonnegRank (udisjSqMat n ℝ) r → 3^n ≤ r * 2^n`,
   and every LP extension of `corrPolytope n ℝ` (`dim = n + n^2`) satisfies `3^n ≤ (s + 1) * 2^n`. -/
theorem glmwz_nonneg_juntas_headline :
    (∀ (N M r : Nat) (f : Assignment N → Bool),
      1 ≤ N → 256 * N ≤ M →
      HasNonnegRank (commMatrix ℝ (liftedFn f (M ^ 5))) r →
      ∃ d : Nat,
        HasZeroOnZerosApproxConicalDeg f (1 / 3 : ℝ) d ∧
        d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8) ∧
    (∀ (n M s : Nat), 1 ≤ n → 256 * n ≤ M →
      LPExtension (andLiftedPolytope n (M ^ 5) ℝ) s →
      2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)) ∧
    ((∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 8 < π.ccCost ^ 5) ∧
     (∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (nonnegRank (commMatrix ℝ (liftedFn f m))) + 1)) ^ 5 <
            π.ccCost ^ 4)) ∧
    (∀ (n : Nat),
      (udisjSqMat n ℝ).rank ≤ n ^ 2 + 1 ∧
      (∀ r : Nat, HasNonnegRank (udisjSqMat n ℝ) r → 3 ^ n ≤ r * 2 ^ n) ∧
      (∀ s : Nat, LPExtension (corrPolytope n ℝ) s → 3 ^ n ≤ (s + 1) * 2 ^ n)) := by
  refine ⟨fun N M r f hN hM hrk => ?_, fun n M s hn hM E => ?_, ⟨?_, ?_⟩, fun n => ?_⟩
  · obtain ⟨d, hd, hlog, _⟩ := glmwz_nonneg_rank_lifting hN hM hrk
    exact ⟨d, hd, hlog⟩
  · exact (glmwz_extension_complexity_lb hn hM E).2
  · exact glmwz_log_rank_vs_cc_8_5
  · intro C
    obtain ⟨N, M, hN, hM, f, r, _, hgap⟩ := glmwz_log_nonnegRank_vs_cc_gap C
    exact ⟨N, M, hN, hM, f, fun π hcomp => (hgap ℝ π hcomp).2⟩
  · exact ⟨(nonnegRank_exp_vs_rank n ℝ).2.1,
      (nonnegRank_exp_vs_rank n ℝ).2.2,
      fun s E => corrPolytope_extComplexity_lb E⟩

end PNP.NonnegativeJuntasGLMWZAtlas
