/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ajtai05BooleanBPCore
import PNP.Ajtai05RamseyRectangleCore
import PNP.Ajtai05NonlinearBPLowerBoundTheorem
import PNP.RegularResAndROBP
import PNP.SATTimeSpaceTradeoff
import PNP.SherstovDiscrepancyAndCommLB
import PNP.CommunicationLandscapeGPWAtlas
import PNP.NisanZuckermanExtractorCore

/-!
# Boolean Branching Program Time-Space Lower Bound Atlas (Ajtai 2005)

This capstone atlas unifies the three-module formalization of Miklós Ajtai's non-linear time
lower bound for deterministic Boolean branching programs (*A Non-linear Time Lower Bound for
Boolean Branching Programs*, *Theory of Computing* 1(1):149–176, 2005,
`doi:10.4086/toc.2005.v001a008`; preliminary version FOCS 1999) and bridges it to published
branching-program, time-space trade-off, discrepancy, communication-complexity, and
space-bounded pseudorandomness modules:

1. **Pillar 1 (`PNP.Ajtai05BooleanBPCore`):**
   - Deterministic 2-way Boolean branching programs (`BoolBP n`), visibility and uniform-length
     normalization (`BoolBP.normalizeBoolBP`), time-interval segmentation (`checkpoints`,
     `register`, `core`, `cross`, `varDegree`), stem incompatibility
     (`stem_incompatible_of_checkpoints_eq`), pure-`Nat` subpartition density averaging
     (`subpartition_density_bound`), simultaneous independent substitution invariance
     (`simultaneous_substitution_eval_eq`), and embedded rectangles (`EmbeddedRect`).
2. **Pillar 2 (`PNP.Ajtai05RamseyRectangleCore`):**
   - Pure-`Nat` binomial tail bounds (`choose_le_pow_two`, `card_powerset_card_le`), Borodin–
     Razborov–Smolensky bilinear non-constancy over `ZMod 2` (`ajtai05_bilinear_nonconstant`),
     Chebyshev core concentration (`chebyshev_core_lower_bound`), backward-recursive degree
     stratification (`ajtai05_exists_stratified_degree`), and unconditional embedded-rectangle
     extraction (`ajtai05_embedded_rectangle_extraction`).
3. **Pillar 3 (`PNP.Ajtai05NonlinearBPLowerBoundTheorem`):**
   - Multi-scale `ZMod 2` Hankel matrix rigidity (`ajtai05_exists_rigid_hankel_matrix`, built via
     Ajtai's sumset-square lemma `ajtai05_sumset_square_sub` and block-diagonal rank counting
     `ajtai05_hankel_blocks_rank_count`).
   - Ordered monochromatic rectangle impossibility for rigid Hankel quadratic forms
     (`ajtai05_ordered_rect_impossible_for_rigid_hankel`).
   - Explicit polynomial-time Boolean function `hankelEval m : Input (3 * m) → Bool` with
     unconditional linear-time exponential-size lower bound (`ajtai05_linear_time_exp_size_lb`),
     superlinear time lower bound for all polynomial-size deterministic Boolean BPs
     (`ajtai05_superlinear_time_lb_for_poly_size`), unified time-space trade-off
     (`ajtai05_time_space_tradeoff_boolean`), read-once `k = 1` specialization
     (`ajtai05_read_once_exp_size_lb`), and matching constructive upper bounds
     (`hankelEval_poly_size_quadratic_time_bp` and `hankelEval_linear_time_exp_size_bp`).
4. **Cross-Module Bridges (`Section 1`):**
   - `PNP.RegularResAndROBP`: search-ROBP (`k = 1`) / Regular Resolution duality paired with
     Ajtai's `k = 1` and arbitrary constant-`k` Boolean BP exponential size lower bounds.
   - `PNP.SATTimeSpaceTradeoff`: uniform Turing-machine SAT time-space trade-offs (`c^3 < 2`)
     and the indirect-diagonalization ceiling (`c = 2`) contrasted against Ajtai's non-uniform
     superlinear time lower bound for an explicit function in `P`.
   - `PNP.SherstovDiscrepancyAndCommLB`: fixed-partition pattern-matrix discrepancy and sign-rank
     lower bounds paired with Ajtai's adaptive embedded-rectangle discrepancy via BRS bilinear
     non-constancy and Hankel rigidity.
   - `PNP.CommunicationLandscapeGPWAtlas`: two-party communication complexity class landscape
     (`P^{cc}`, `UP^{cc}`, `NP^{cc}`, `BPP^{cc}`, `MA^{cc}`) paired with adaptive embedded
     rectangles and constant-width quadratic-time Boolean BP computability.
   - `PNP.NisanZuckermanExtractorCore`: structured Toeplitz-matrix hashing (`toeplitzHash_lhl`)
     for space-bounded ROBP pseudorandomness paired with its dual structured-matrix rigidity
     object, multi-scale Hankel matrix rigidity (`ajtai05_exists_rigid_hankel_matrix`).

## Honest Scope Boundary

The formalization proves the exact statements exported below and intentionally does not claim
beyond them:
- **Explicit Boolean function in `P`:** The explicit family formalized here is the universal
  upper-triangular Hankel quadratic-form evaluator `hankelEval m : Input (3 * m) → Bool`, which
  is constructively computed by an explicit width-4, length-`3 * m^2`, size-`12 * m^2 + 4`
  deterministic Boolean branching program (`hankelEval_poly_size_quadratic_time_bp`). Ajtai's
  paper also discusses Hamming-distance and element-distinctness problems via related bilinear
  and collision reductions; here we establish the lower bound directly for `hankelEval` via
  uniform multi-scale Hankel rigidity.
- **Dependence on `k` and randomized sharpenings:** For every fixed `k ≥ 1`, any length-`k * n`
  deterministic Boolean BP computing `hankelEval` requires size `> 2 ^ (m / ajtai05SizeExpDiv (3 * k))`,
  yielding `T = ω(n)` for every polynomial size bound. The explicit denominator
  `ajtai05SizeExpDiv (3 * k)` grows recursively with `k` (via the backward degree stratification)
  and is not tightened to the later randomized `Ω(n √(log(n / S) / log log(n / S)))` trade-off
  of Beame–Saks–Sun–Vee (2003).
- **Model scope:** All branching-program lower bounds here apply to deterministic 2-way Boolean
  branching programs (`BoolBP`); randomized and nondeterministic branching programs are outside
  the scope of this formalization.

## References

- Miklós Ajtai (2005), *A Non-linear Time Lower Bound for Boolean Branching Programs*,
  *Theory of Computing* 1(1):149–176, `doi:10.4086/toc.2005.v001a008` (preliminary version:
  *40th IEEE FOCS*, 1999).
- Allan Borodin, Alexander Razborov, and Roman Smolensky (1993), *On lower bounds for read-k-times
  branching programs*, *Computational Complexity* 3(1):1–18.
-/

set_option autoImplicit false

namespace PNP.BooleanBranchingProgramAjtai05Atlas

open PNP.Ajtai05BooleanBPCore
open PNP.Ajtai05RamseyRectangleCore
open PNP.Ajtai05NonlinearBPLowerBoundTheorem

/-! ## Section 1: Cross-Module Complexity Landscape Bridges -/

/-- **Bridge 1 — Read-Once (`k = 1`) Search ROBPs & Regular Resolution vs. Arbitrary-`k` Boolean
Branching Programs (`PNP.RegularResAndROBP`):**
Combines the exact size duality between Regular Resolution and read-once search branching programs
(`RegularResAndROBP.regularRes_duality_and_embeddings`) with Ajtai's `k = 1` read-once exponential
size lower bound (`ajtai05_read_once_exp_size_lb`) and its extension to arbitrary fixed `k ≥ 1`
non-oblivious Boolean branching programs (`ajtai05_linear_time_exp_size_lb`). -/
theorem ajtai05_regularRes_robp_bridge :
    (∀ {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n),
      (∀ π : PNP.RegularResAndROBP.RegularResProof cnf,
        ∃ B : PNP.RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : PNP.RegularResAndROBP.SearchROBP cnf,
        ∃ π : PNP.RegularResAndROBP.RegularResProof cnf, π.size = B.size)) ∧
    (∀ {m : Nat}, ajtai05MinN 3 ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ 3 * m →
        2 ^ (m / ajtai05SizeExpDiv 3) < B.size) ∧
    (∀ {m k : Nat}, 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) :=
  ⟨fun cnf => PNP.RegularResAndROBP.regularRes_duality_and_embeddings.2.1 cnf,
   fun hm B hev hlen => ajtai05_read_once_exp_size_lb hm B hev hlen,
   fun hk hm B hev hlen => ajtai05_linear_time_exp_size_lb hk hm B hev hlen⟩

/-- **Bridge 2 — Uniform SAT Time-Space Trade-offs vs. Non-Uniform Boolean BP Time-Space
Trade-offs (`PNP.SATTimeSpaceTradeoff`):**
Contrasts uniform Turing-machine time-space lower bounds for `SAT` (refuting `c^3 < 2` with the
`c = 2` indirect-diagonalization ceiling) against Ajtai's unconditional non-uniform superlinear
time lower bound (`T = ω(n)` for all polynomial-size `BoolBP`) on the explicit `P` problem
`hankelEval`, together with its matching quadratic-time constant-width BP upper bound. -/
theorem ajtai05_sat_time_space_bridge :
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ (c d k : Nat), 1 ≤ k →
      ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
        ∀ B : BoolBP (3 * m),
          (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
          B.size ≤ c * (3 * m) ^ d + c →
          k * (3 * m) < B.length) ∧
    (∀ m : Nat, 0 < m →
      ∃ B : BoolBP (3 * m),
        B.length = 3 * (m * m) ∧ B.size = 12 * (m * m) + 4 ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) :=
  ⟨@PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   fun c d k hk => ajtai05_superlinear_time_lb_for_poly_size c d k hk,
   fun m hm => hankelEval_poly_size_quadratic_time_bp m hm⟩

/-- **Bridge 3 — Fixed-Partition Pattern-Matrix Discrepancy vs. Adaptive Embedded-Rectangle
Bilinear Non-Constancy (`PNP.SherstovDiscrepancyAndCommLB`):**
Pairs Sherstov's unconditional communication-matrix discrepancy, sign-rank, and `PP` lower bounds
for parity pattern matrices with Ajtai's adaptive embedded-rectangle extraction and Borodin–
Razborov–Smolensky `ZMod 2` bilinear non-constancy lemma. -/
theorem ajtai05_sherstov_discrepancy_bridge :
    (∀ {n t : Nat}, 1 ≤ n → 0 < t →
      ∀ r : Nat,
        PNP.SherstovDiscrepancyAndCommLB.HasSignRankLe
          (fun (x : PNP.SherstovPatternMatrixSpectrumCore.PMRow n t)
               (vw : PNP.SherstovPatternMatrixSpectrumCore.PMCol n t) =>
            PNP.SherstovApproxDegreeDualCore.sgn
              (PNP.SherstovApproxDegreeDualCore.parityBool
                (PNP.SherstovPatternMatrixSpectrumCore.pmExtract x vw))) r →
        Real.sqrt ((t : ℝ) ^ n) ≤ (r : ℝ)) ∧
    (∀ {m m₁ m₂ r : Nat} (B : Matrix (Fin m) (Fin m) (ZMod 2)),
      r ≤ B.rank → ∀ (X Y : Finset (Fin m → ZMod 2)),
      2 ^ m₁ ≤ X.card → 2 ^ m₂ ≤ Y.card → 2 * m < m₁ + m₂ + r →
      ¬ ∃ c : ZMod 2, ∀ x ∈ X, ∀ y ∈ Y, dotProduct (B.mulVec x) y = c) ∧
    (∀ {n k : Nat}, 1 ≤ k → ajtai05MinN k ≤ n →
      ∀ B : BoolBP n, B.length ≤ k * n → B.size ≤ 2 ^ (n / ajtai05SizeExpDiv k) →
        ∃ (rect : EmbeddedRect n) (b : Bool) (r_scale q : Nat),
          rect.IsMonochromatic B.eval b ∧ rect.IsOrdered ∧
          rect.W₁.card = q ∧ rect.W₂.card = q ∧
          1 ≤ r_scale ∧ n ≤ q * 2 ^ r_scale ∧
          16 ≤ q / (8192 * (r_scale + 16) ^ 2) ∧
          2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₁.card ∧
          2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₂.card) :=
  ⟨fun hn ht => (PNP.SherstovDiscrepancyAndCommLB.parity_patternMatrix_unconditional_lb hn ht).2.1,
   fun B hr X Y hX hY hdim => ajtai05_bilinear_nonconstant B hr X Y hX hY hdim,
   fun hk hn B hlen hsz => ajtai05_embedded_rectangle_extraction hk hn B hlen hsz⟩

/-- **Bridge 4 — Communication Complexity Landscape vs. Adaptive Boolean BP Lower & Upper Bounds
(`PNP.CommunicationLandscapeGPWAtlas`):**
Connects the fixed-partition two-party communication separation landscape (`P^{cc} = NP^{cc} ∩
coNP^{cc}`, `IP_n ∉ MA^{cc}`) to Ajtai's non-oblivious embedded-rectangle lower bound and its
matching decision-tree and quadratic-time constant-width Boolean BP upper bounds. -/
theorem ajtai05_communication_landscape_gpw_bridge :
    (∀ F, PNP.CommunicationComplexityClassesCore.InPcc F ↔
      PNP.CommunicationComplexityClassesCore.InNPcc F ∧
      PNP.CommunicationComplexityClassesCore.InCoNPcc F) ∧
    (¬ PNP.CommunicationComplexityClassesCore.InMAcc
        PNP.GPWCommunicationSeparations.ipFamily) ∧
    (∀ {m k : Nat}, 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) ∧
    (∀ m : Nat, 0 < m →
      (∃ B : BoolBP (3 * m),
        B.length = 3 * (m * m) ∧ B.size = 12 * (m * m) + 4 ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) ∧
      (∃ B : BoolBP (3 * m),
        B.length = 3 * m ∧ B.size = 2 ^ (3 * m + 1) ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh)) :=
  ⟨PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_headline.1,
   PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_headline.2.2.2.2.2.2.2.2.2.2.1,
   fun hk hm B hev hlen => ajtai05_linear_time_exp_size_lb hk hm B hev hlen,
   fun m hm => ⟨hankelEval_poly_size_quadratic_time_bp m hm,
     hankelEval_linear_time_exp_size_bp m hm⟩⟩

/-- **Bridge 5 — Two-Universal Leftover Hash Lemma vs. Multi-Scale Rigid Hankel Matrices
(`PNP.NisanZuckermanExtractorCore`):**
Pairs the general `2`-universal Leftover Hash Lemma (`twoUniversal_lhl_minEntropy`, instantiated
by structured Toeplitz matrices for space-bounded ROBP pseudorandomness) with its dual
structured-matrix object over `ZMod 2`: multi-scale rigid Hankel matrices
(`ajtai05_exists_rigid_hankel_matrix`) defeating arbitrary linear-time Boolean branching
programs. -/
theorem ajtai05_nisan_zuckerman_toeplitz_hankel_bridge :
    (∀ {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
      [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
      (H : σ → α → γ),
      PNP.NisanZuckermanExtractorCore.IsAlmostTwoUniversal H 0 →
      ∀ (D : PNP.NisanZuckermanExtractorCore.Dist α) {m k t : Nat},
        PNP.NisanZuckermanExtractorCore.HasMinEntropy D k →
        Fintype.card γ ≤ 2 ^ m → m + 2 * t ≤ k →
        PNP.NisanZuckermanExtractorCore.tvDist
          (PNP.NisanZuckermanExtractorCore.lhlJointDist H D)
          (PNP.NisanZuckermanExtractorCore.unifDist (σ × γ)) ≤
          (1 : ℚ) / (2 : ℚ) ^ (t + 1)) ∧
    (∀ n : Nat,
      ∃ h : Fin (n + n) → ZMod 2,
        ∀ (r_scale q : Nat) (S T : Finset (Fin n)),
          1 ≤ r_scale → n ≤ q * 2 ^ r_scale → S.card = q → T.card = q →
          q / (8192 * (r_scale + 16) ^ 2) ≤ subRank (hankelMatrix n n h) S T) ∧
    (∀ (k m : Nat), 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) :=
  ⟨@PNP.NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy,
   fun n => ajtai05_exists_rigid_hankel_matrix n,
   fun _ _ hk hm B hev hlen => ajtai05_linear_time_exp_size_lb hk hm B hev hlen⟩

/-! ## Section 2: Grand Atlas Package & Headline Synthesis -/

/-- **Ajtai (2005) Boolean Branching Program Grand Atlas Package:**
Bundles all core lower bounds, matching upper bounds, and five live cross-module bridges. -/
structure Ajtai05BooleanBPAtlasPackage : Prop where
  -- Pillar 1: Normalization preserves evaluation, enforces visibility and uniform length.
  bp_normalization :
    ∀ {n : Nat} (hn : 0 < n) (B : BoolBP n) (T' : Nat) (hT : n + B.length ≤ T'),
      let B' := BoolBP.normalizeBoolBP hn B T' hT
      (∀ x : Input n, B'.eval x = B.eval x) ∧ B'.IsVisible ∧ B'.length = T'
  -- Pillar 2: Unconditional degree-stratified embedded-rectangle extraction.
  embedded_rectangle_extraction :
    ∀ {n k : Nat}, 1 ≤ k → ajtai05MinN k ≤ n →
      ∀ B : BoolBP n, B.length ≤ k * n → B.size ≤ 2 ^ (n / ajtai05SizeExpDiv k) →
        ∃ (rect : EmbeddedRect n) (b : Bool) (r_scale q : Nat),
          rect.IsMonochromatic B.eval b ∧ rect.IsOrdered ∧
          rect.W₁.card = q ∧ rect.W₂.card = q ∧
          1 ≤ r_scale ∧ n ≤ q * 2 ^ r_scale ∧
          16 ≤ q / (8192 * (r_scale + 16) ^ 2) ∧
          2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₁.card ∧
          2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₂.card
  -- Pillar 3a: Uniform multi-scale Hankel matrix rigidity over `ZMod 2`.
  rigid_hankel_matrix :
    ∀ n : Nat,
      ∃ h : Fin (n + n) → ZMod 2,
        ∀ (r_scale q : Nat) (S T : Finset (Fin n)),
          1 ≤ r_scale → n ≤ q * 2 ^ r_scale → S.card = q → T.card = q →
          q / (8192 * (r_scale + 16) ^ 2) ≤ subRank (hankelMatrix n n h) S T
  -- Pillar 3b: Flagship linear-time exponential size & superlinear time-space trade-offs.
  time_space_tradeoff :
    (∀ (k m : Nat), 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) ∧
    (∀ (c d k : Nat), 1 ≤ k →
      ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
        ∀ B : BoolBP (3 * m),
          (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
          B.size ≤ c * (3 * m) ^ d + c →
          k * (3 * m) < B.length)
  -- Pillar 3c: Matching quadratic-time constant-width & linear-time decision-tree upper bounds.
  matching_upper_bounds :
    ∀ m : Nat, 0 < m →
      (∃ B : BoolBP (3 * m),
        B.length = 3 * (m * m) ∧ B.size = 12 * (m * m) + 4 ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) ∧
      (∃ B : BoolBP (3 * m),
        B.length = 3 * m ∧ B.size = 2 ^ (3 * m + 1) ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh)
  -- Bridge 1: Regular Resolution / Search-ROBP duality vs. arbitrary-`k` Boolean BPs.
  regularRes_robp_bridge :
    ∀ {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n),
      (∀ π : PNP.RegularResAndROBP.RegularResProof cnf,
        ∃ B : PNP.RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : PNP.RegularResAndROBP.SearchROBP cnf,
        ∃ π : PNP.RegularResAndROBP.RegularResProof cnf, π.size = B.size)
  -- Bridge 2: Uniform SAT time-space trade-off (`c^3 < 2`) and `c = 2` barrier.
  sat_time_space_bridge :
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0
  -- Bridge 3: Sherstov parity pattern-matrix sign-rank lower bound.
  sherstov_signRank_bridge :
    ∀ {n t : Nat}, 1 ≤ n → 0 < t →
      ∀ r : Nat,
        PNP.SherstovDiscrepancyAndCommLB.HasSignRankLe
          (fun (x : PNP.SherstovPatternMatrixSpectrumCore.PMRow n t)
               (vw : PNP.SherstovPatternMatrixSpectrumCore.PMCol n t) =>
            PNP.SherstovApproxDegreeDualCore.sgn
              (PNP.SherstovApproxDegreeDualCore.parityBool
                (PNP.SherstovPatternMatrixSpectrumCore.pmExtract x vw))) r →
        Real.sqrt ((t : ℝ) ^ n) ≤ (r : ℝ)
  -- Bridge 4: GPW communication complexity collapse (`P^{cc} = NP^{cc} ∩ coNP^{cc}`).
  gpw_comm_bridge :
    ∀ F, PNP.CommunicationComplexityClassesCore.InPcc F ↔
      PNP.CommunicationComplexityClassesCore.InNPcc F ∧
      PNP.CommunicationComplexityClassesCore.InCoNPcc F
  -- Bridge 5: Nisan–Zuckerman 2-universal Leftover Hash Lemma.
  nz_lhl_bridge :
    ∀ {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
      [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
      (H : σ → α → γ),
      PNP.NisanZuckermanExtractorCore.IsAlmostTwoUniversal H 0 →
      ∀ (D : PNP.NisanZuckermanExtractorCore.Dist α) {m k t : Nat},
        PNP.NisanZuckermanExtractorCore.HasMinEntropy D k →
        Fintype.card γ ≤ 2 ^ m → m + 2 * t ≤ k →
        PNP.NisanZuckermanExtractorCore.tvDist
          (PNP.NisanZuckermanExtractorCore.lhlJointDist H D)
          (PNP.NisanZuckermanExtractorCore.unifDist (σ × γ)) ≤
          (1 : ℚ) / (2 : ℚ) ^ (t + 1)

/-- **Grand Atlas Theorem (`ajtai05_boolean_bp_grand_atlas`):**
Instantiates `Ajtai05BooleanBPAtlasPackage` exclusively from kernel-checked theorems across
the four-module Ajtai (2005) stack and five live published repository modules. -/
theorem ajtai05_boolean_bp_grand_atlas : Ajtai05BooleanBPAtlasPackage where
  bp_normalization := fun hn B T' hT =>
    ⟨BoolBP.normalizeBoolBP_eval hn B T' hT,
     BoolBP.normalizeBoolBP_isVisible hn B T' hT,
     BoolBP.normalizeBoolBP_length hn B T' hT⟩
  embedded_rectangle_extraction := fun hk hn B hlen hsz =>
    ajtai05_embedded_rectangle_extraction hk hn B hlen hsz
  rigid_hankel_matrix := ajtai05_exists_rigid_hankel_matrix
  time_space_tradeoff := ajtai05_time_space_tradeoff_boolean
  matching_upper_bounds := fun m hm =>
    ⟨hankelEval_poly_size_quadratic_time_bp m hm, hankelEval_linear_time_exp_size_bp m hm⟩
  regularRes_robp_bridge := ajtai05_regularRes_robp_bridge.1
  sat_time_space_bridge := ⟨ajtai05_sat_time_space_bridge.1, ajtai05_sat_time_space_bridge.2.1⟩
  sherstov_signRank_bridge := ajtai05_sherstov_discrepancy_bridge.1
  gpw_comm_bridge := ajtai05_communication_landscape_gpw_bridge.1
  nz_lhl_bridge := ajtai05_nisan_zuckerman_toeplitz_hankel_bridge.1

/-- **Headline Theorem (`ajtai05_boolean_bp_headline`):**
Single-statement synthesis of Ajtai's (2005) non-linear time lower bound for deterministic
Boolean branching programs on the explicit polynomial-time function `hankelEval`:
1. Every linear-time (`B.length ≤ k * (3 * m)`) Boolean BP requires exponential size
   `2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size`;
2. Every polynomial-size Boolean BP requires superlinear time `k * (3 * m) < B.length` for
   every `k ≥ 1` and all sufficiently large `m`;
3. `hankelEval m` admits matching explicit quadratic-time width-4 (`size = 12 * m^2 + 4`,
   `length = 3 * m^2`) and linear-time exponential-size (`size = 2 ^ (3 * m + 1)`,
   `length = 3 * m`) deterministic Boolean branching programs. -/
theorem ajtai05_boolean_bp_headline :
    (∀ (k m : Nat), 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) ∧
    (∀ (c d k : Nat), 1 ≤ k →
      ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
        ∀ B : BoolBP (3 * m),
          (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
          B.size ≤ c * (3 * m) ^ d + c →
          k * (3 * m) < B.length) ∧
    (∀ m : Nat, 0 < m →
      (∃ B : BoolBP (3 * m),
        B.length = 3 * (m * m) ∧ B.size = 12 * (m * m) + 4 ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) ∧
      (∃ B : BoolBP (3 * m),
        B.length = 3 * m ∧ B.size = 2 ^ (3 * m + 1) ∧
        ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh)) :=
  let pkg := ajtai05_boolean_bp_grand_atlas
  ⟨pkg.time_space_tradeoff.1, pkg.time_space_tradeoff.2, pkg.matching_upper_bounds⟩

end PNP.BooleanBranchingProgramAjtai05Atlas
