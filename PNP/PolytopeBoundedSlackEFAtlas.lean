/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BoundedSlackRankAndProtocolCore
import PNP.BoundedSlackGaussianRoundingCore
import PNP.BoundedSlackExtensionTheorem
import PNP.GLMWZExtensionComplexityAndLogRankSep
import PNP.RootOfRankCommunicationAtlas
import PNP.GrandBarrierSynthesis

/-!
# Grand Atlas: Polytopes with Bounded Integral Slack Matrices and Sub-Exponential Extended Formulations

This atlas bundles the complete formalization of Dong and Rothvoss
(*Polytopes with Bounded Integral Slack Matrices Have Sub-Exponential Extension Complexity*,
arXiv:2307.16159 / IPCO 2024, §4.3) together with the repaired algorithmic and geometric proofs,
the exact Yannakakis converse, the `k`-Set-Packing specialization, contrast against real-slack
and correlation-polytope exponential lower bounds, and an isolated Peano barrier capstone:

1. **Deterministic Communication Upper Bound & Shifted Halving Repairs:**
   `dr23_bounded_integral_cc_upper_bound` (`r ≤ 5` base + `r ≥ 6` shifted `(r + 3) / 2` recursion)
   and tight `(r + 1) / 2` companion `dr23_bounded_integral_cc_tight_upper_bound` proving
   `HasCCCost M (O_Δ(√r · log r))` for every `[0, Δ]`-valued matrix of real rank `r`.
2. **Markov Pruning, `Borell1D` Sheppard's Formula, & Claim 14/15 Bounds:**
   Zero-ellipsoid rowspace orthonormalization + Markov column pruning (`markov_prune_cols_and_pad`),
   `sheppard_bivariate_gaussian`, Claim 14 ratio bounds (`4/(3π)` for `r ≥ 1`, `3/(2π)` for `r ≥ 6`,
   total ratio `≤ 1 + 4/(π√(2r))`), Claim 15 integer repetition `claim15_exists_int_k`, and
   monochromatic subrectangle extraction (`dr23_monochromatic_subrectangle`).
3. **Exact Yannakakis Converse & Sharp `rank(S) ≤ d + 1` Slack Bound:**
   `hasNonnegRank_implies_lpExtension` (exact `s = r` LP size via the affine subspace `W_eq`),
   `polytopeRep_slackMatrix_rank_le` (`(slackMatrix P).rank ≤ d + 1`), and explicit sharpness
   witness `simplexPolytope_slackMatrix_rank_eq` (`(slackMatrix (simplexPolytope d F)).rank = d + 1`).
4. **Main Extension Complexity, Sandwiched Polytopes, & `k`-Set-Packing:**
   `dr23_corollary2_bounded_slack_extComplexity`, `dr23_lemma3_sandwiched_polytope`, and
   `kSetPacking_sandwiched_extComplexity` (`2^{O_Δ(√m · log m)}` with box constraints `0 ≤ x_e ≤ 1`).
5. **Contrast with Unrestricted / Real-Slack Lower Bounds & Isolated Peano Capstone:**
   Direct contrast with GLMWZ (`glmwz_extension_complexity_lb`), Kaibel–Weltge
   (`nonnegRank_exp_vs_rank`, `corrPolytope_extComplexity_lb`), Lovett's root-of-rank
   communication bridges (`lovett16_published_bridges`), and the isolated Peano consistency
   barrier synthesis (`polytope_bounded_slack_peano_barrier_capstone`).
-/

namespace PNP.PolytopeBoundedSlackEFAtlas

open PNP.BoundedSlackRankAndProtocolCore
open PNP.BoundedSlackGaussianRoundingCore
open PNP.BoundedSlackExtensionTheorem
open PNP.DeterministicQueryLiftingCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.GLMWZExtensionComplexityAndLogRankSep
open PNP.LovettDiscrepancyAndRankCore
open PNP.RealCommunicationAndDAGProtocolCore
open PNP.FiniteSearch
open PNP.LovettRootRankProtocolTheorem
open PNP.RootOfRankCommunicationAtlas
open PNP.GrandBarrierSynthesis

/-- Unified grand atlas packaging all core theorems of Dong–Rothvoss (`§4.3`), the repaired
protocol/Claim-14/slack-rank corner cases, the exact Yannakakis converse, sandwiched polytopes,
`k`-Set-Packing, and published communication/extension-complexity lower-bound contrasts. -/
structure BoundedSlackEFAtlasPackage : Prop where
  -- Shifted halving protocol construction (`r ≤ 5` base + `(r + 3) / 2` recursion for `r ≥ 6`).
  shifted_halving_protocol :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Nat) (Δ : Nat),
      (∀ x y, M x y ≤ Δ) →
      ∀ (φ : Nat → Nat), (∀ a b, a ≤ b → φ a ≤ φ b) →
      (∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty → 2 ≤ subNatMatRank M A B →
        ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
          A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
          A.card * B.card ≤ A'.card * B'.card * 2 ^ φ (subNatMatRank M A B)) →
      HasCCCost M (shiftedHalvingCCBound φ Δ (natMatRank M))
  -- Zero-ellipsoid rowspace orthonormalization, Markov column pruning, rescaling, and `Fin (r + 2)` padding.
  markov_pruning_padding :
    ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (M : X → Y → Nat) (Δ r : Nat)
      (A : Finset X) (B : Finset Y), 1 ≤ Δ → 1 ≤ r → subNatMatRank M A B = r →
      IsBoundedIntegralOn M Δ A B → A.Nonempty → B.Nonempty →
      let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
      ∃ (B' : Finset Y) (xVec : X → EuclideanSpace ℝ (Fin (r + 2)))
        (yVec : Y → EuclideanSpace ℝ (Fin (r + 2))),
        B' ⊆ B ∧ B'.Nonempty ∧ B.card ≤ 2 * B'.card ∧
        (∀ a ∈ A, ‖xVec a‖ ^ 2 = sSq) ∧
        (∀ b ∈ B', ‖yVec b‖ ^ 2 = sSq) ∧
        (∀ a ∈ A, ∀ b ∈ B', inner ℝ (xVec a) (yVec b) = (M a b : ℝ))
  -- Sheppard's bivariate Gaussian quadrant probability formula via `Borell1D`.
  sheppard_formula :
    ∀ {N : Nat} (u v : EuclideanSpace ℝ (Fin N)), ‖u‖ = 1 → ‖v‖ = 1 →
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {g | inner ℝ u g ≤ 0 ∧ inner ℝ v g ≤ 0} = sheppardKernel (inner ℝ u v)
  -- Claim 14 general step ratio lower bound `1 + 4 / (3 π sSq)` for all `r ≥ 1`.
  claim14_general_step_lb :
    ∀ (Δ r j : Nat), 1 ≤ Δ → 1 ≤ r → 1 ≤ j → j ≤ Δ →
      let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
      1 + 4 / (3 * Real.pi * sSq) ≤
        sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((j - 1 : Nat) : ℝ) / sSq)
  -- Claim 14 strengthened step ratio lower bound `1 + 3 / (2 π sSq)` for `r ≥ 6`.
  claim14_r6_step_lb :
    ∀ (Δ r j : Nat), 1 ≤ Δ → 6 ≤ r → 1 ≤ j → j ≤ Δ →
      let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
      1 + 3 / (2 * Real.pi * sSq) ≤
        sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((j - 1 : Nat) : ℝ) / sSq)
  -- Claim 14 total ratio upper bound `1 + 4 / (π √(2 r))` across all `r ≥ 1`.
  claim14_total_ub :
    ∀ (Δ r j : Nat), 1 ≤ Δ → 1 ≤ r → j ≤ Δ →
      let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
      sheppardKernel ((j : ℝ) / sSq) / sheppardKernel 0 ≤ 1 + 4 / (Real.pi * Real.sqrt (2 * (r : ℝ)))
  -- Large monochromatic subrectangle extraction via Gaussian rounding and DR23 Lemma 7.
  monochromatic_subrectangle :
    ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (M : X → Y → Nat) (Δ : Nat),
      1 ≤ Δ → ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      IsBoundedIntegralOn M Δ A B → 1 ≤ subNatMatRank M A B →
      ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ dr23Phi Δ (subNatMatRank M A B)
  -- Main DR23 deterministic communication upper bound `O_Δ(√r · log r)` via shifted halving.
  bounded_integral_cc_ub :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Nat) (Δ : Nat),
      (∀ x y, M x y ≤ Δ) → HasCCCost M (dr23CCBound Δ (natMatRank M))
  -- Tight `(r + 1) / 2` companion deterministic communication upper bound.
  bounded_integral_cc_tight_ub :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Nat) (Δ : Nat),
      (∀ x y, M x y ≤ Δ) →
      HasCCCost M
        (40 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
          Nat.sqrt (natMatRank M) * Nat.clog 2 (natMatRank M + 2) +
        84 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
          Nat.clog 2 (natMatRank M) +
        2 * Nat.clog 2 (Δ + 1))
  -- Exact Yannakakis converse (`HasNonnegRank (slackMatrix P) r → Nonempty (LPExtension P r)`).
  exact_yannakakis_converse :
    ∀ {R C : Type} {d r : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (P : PolytopeRep R C d F) [Nonempty C],
      HasNonnegRank (slackMatrix P) r → Nonempty (LPExtension P r)
  -- General `d`-dimensional polytope slack rank bound `(slackMatrix P).rank ≤ d + 1`.
  polytope_slack_rank_le :
    ∀ {R C : Type} {d : Nat} {F : Type} [Fintype R] [Fintype C] [Field F] [LinearOrder F]
      (P : PolytopeRep R C d F), (slackMatrix P).rank ≤ d + 1
  -- Sharpness witness refuting `rank ≤ d`: `(slackMatrix (simplexPolytope d F)).rank = d + 1 > d`.
  simplex_slack_rank_sharp :
    ∀ (d : Nat) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      (slackMatrix (simplexPolytope d F)).rank = d + 1 ∧
        d < (slackMatrix (simplexPolytope d F)).rank
  -- DR23 Corollary 2: `2^{O_Δ(√d · log d)}` extended formulation for scaled bounded-integral slack.
  corollary2_ext_complexity :
    ∀ {R C : Type} {d : Nat} [Fintype R] [Fintype C] [Nonempty C]
      (P : PolytopeRep R C d ℝ) (M : R → C → Nat) (Δ : Nat),
      (∀ i j, M i j ≤ Δ) → ∀ (c : ℝ), 0 ≤ c → slackMatrix P = c • natToRealMat M →
      Nonempty (LPExtension P (2 ^ dr23CCBound Δ (d + 1)))
  -- DR23 Lemma 3: `2^{O_Δ(√d · log d)}` sandwiched extended formulation from bounded cross-slack.
  lemma3_sandwiched_polytope :
    ∀ {R_out C_in : Type} {d : Nat} [Fintype R_out] [Fintype C_in] [Nonempty C_in]
      (lhs_out : R_out → Fin d → ℝ) (rhs_out : R_out → ℝ)
      (verts_in : C_in → Fin d → ℝ)
      (hfeas : ∀ (i : R_out) (j : C_in), vecDot (lhs_out i) (verts_in j) ≤ rhs_out i)
      (M : R_out → C_in → Nat) (Δ : Nat),
      (∀ i j, M i j ≤ Δ) → ∀ (c : ℝ), 0 ≤ c →
      (∀ (i : R_out) (j : C_in), rhs_out i - vecDot (lhs_out i) (verts_in j) = c * (M i j : ℝ)) →
      let P_cross : PolytopeRep R_out C_in d ℝ :=
        { lhs := lhs_out, rhs := rhs_out, verts := verts_in, feasible := hfeas }
      ∃ (E : LPExtension P_cross (2 ^ dr23CCBound Δ (d + 1))),
        (∀ (z : Fin E.dimQ → ℝ), (∀ t, vecDot (E.A_Q t) z ≤ E.b_Q t) →
          ∀ i : R_out, vecDot (lhs_out i) (fun a => vecDot (E.projRow a) z + E.projShift a) ≤
            rhs_out i) ∧
        (∀ j : C_in, ∃ z : Fin E.dimQ → ℝ, (∀ t, vecDot (E.A_Q t) z ≤ E.b_Q t) ∧
          ∀ a : Fin d, vecDot (E.projRow a) z + E.projShift a = verts_in j a)
  -- `k`-Set-Packing sandwiched LP extension of size `2^{O_Δ(√m · log m)}` with `[0, 1]^m` box bounds.
  k_set_packing_sandwiched_ef :
    ∀ {u m k Δ : Nat} {E : Type} [Fintype E] (I : KSetPackingInstance u m k Δ E),
      ∃ (ext : LPExtension (kSetPackingPolytope I) (2 ^ dr23CCBound (max 1 Δ) (m + 1))),
        (∀ (z : Fin ext.dimQ → ℝ), (∀ t, vecDot (ext.A_Q t) z ≤ ext.b_Q t) →
          ∀ i : PackingRow u m E,
            vecDot ((kSetPackingPolytope I).lhs i)
              (fun e => vecDot (ext.projRow e) z + ext.projShift e) ≤
                (kSetPackingPolytope I).rhs i) ∧
        (∀ j : ValidPacking I, ∃ z : Fin ext.dimQ → ℝ,
          (∀ t, vecDot (ext.A_Q t) z ≤ ext.b_Q t) ∧
          ∀ e : Fin m, vecDot (ext.projRow e) z + ext.projShift e =
            (kSetPackingPolytope I).verts j e)
  -- Contrast 1 (GLMWZ): unrestricted nonnegative/real-slack `andLiftedPolytope` requires `2^{Ω(n log n)}`.
  glmwz_real_slack_contrast :
    ∀ {n M s : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      1 ≤ n → 256 * n ≤ M →
      LPExtension (andLiftedPolytope n (M ^ 5) F) s →
      n * Nat.log 2 M ≤ Nat.log 2 (s + 2) + 8 ∧ 2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)
  -- Contrast 2 (Kaibel–Weltge): `udisjSqMat n F` & `corrPolytope n F` separate `rank ≤ n^2 + 1` from `xc ≥ (3/2)^n`.
  kaibel_weltge_rank_vs_xc_contrast :
    ∀ (n : Nat) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      (udisjSqMat n F).rank ≤ n ^ 2 + 1 ∧
        (∀ (r : Nat), HasNonnegRank (udisjSqMat n F) r → 3 ^ n ≤ r * 2 ^ n) ∧
        (∀ {s : Nat}, LPExtension (corrPolytope n F) s → 3 ^ n ≤ (s + 1) * 2 ^ n)
  -- Contrast 3 (Lovett): root-of-rank communication bridges with `Eq_n`, GPW lifting, and Kronecker rank.
  lovett16_atlas_and_bridges :
    (∀ (n : Nat),
      matRank (eqFn n) = 2 ^ n ∧
        HasRealCommDepth (eqFn n) 2 ∧
        (∀ (π : DetCommProtocol (Assignment n) (Assignment n) Bool),
          π.ComputesFn (eqFn n) → n ≤ π.ccCost) ∧
        HasCCCost (eqFn n) (n + 1) ∧
        HasCCCost (eqFn n) (lovettCCConst * (Nat.sqrt (2 ^ n) + 1) * (Nat.clog 2 (2 ^ n + 2) + 1)))

/-- **Grand Atlas Instance (`polytope_bounded_slack_subexp_ef_grand_atlas`):**
Unconditional formalization of `BoundedSlackEFAtlasPackage` combining Dong–Rothvoss (`§4.3`),
the repaired shifted-halving / Claim-14 / `rank(S) ≤ d + 1` corner cases, exact Yannakakis
converse, `k`-Set-Packing, GLMWZ/Kaibel–Weltge lower-bound contrasts, and Lovett root-of-rank bridges. -/
theorem polytope_bounded_slack_subexp_ef_grand_atlas : BoundedSlackEFAtlasPackage where
  shifted_halving_protocol := fun M Δ hbd φ hφ_mono hRect =>
    defect1_shifted_halving_protocol M Δ hbd φ hφ_mono hRect
  markov_pruning_padding := fun M Δ r A B hΔ hr hrk hbd hAne hBne =>
    markov_prune_cols_and_pad M Δ r A B hΔ hr hrk hbd hAne hBne
  sheppard_formula := fun u v hu hv =>
    sheppard_bivariate_gaussian u v hu hv
  claim14_general_step_lb := fun Δ r j hΔ hr hj1 hjΔ =>
    claim14_step_ratio_lb Δ r j hΔ hr hj1 hjΔ
  claim14_r6_step_lb := fun Δ r j hΔ hr6 hj1 hjΔ =>
    claim14_step_ratio_lb_r6 Δ r j hΔ hr6 hj1 hjΔ
  claim14_total_ub := fun Δ r j hΔ hr hjΔ =>
    claim14_total_ratio_ub Δ r j hΔ hr hjΔ
  monochromatic_subrectangle := fun M Δ hΔ A B hAne hBne hbd hr =>
    dr23_monochromatic_subrectangle M Δ hΔ A B hAne hBne hbd hr
  bounded_integral_cc_ub := fun M Δ hbd =>
    dr23_bounded_integral_cc_upper_bound M Δ hbd
  bounded_integral_cc_tight_ub := fun M Δ hbd =>
    dr23_bounded_integral_cc_tight_upper_bound M Δ hbd
  exact_yannakakis_converse := fun P _ hrk =>
    hasNonnegRank_implies_lpExtension P hrk
  polytope_slack_rank_le := fun P =>
    polytopeRep_slackMatrix_rank_le P
  simplex_slack_rank_sharp := fun d F =>
    simplexPolytope_slackMatrix_rank_eq d F
  corollary2_ext_complexity := fun P M Δ hbd c hc hs =>
    dr23_corollary2_bounded_slack_extComplexity P M Δ hbd c hc hs
  lemma3_sandwiched_polytope := fun lhs_out rhs_out verts_in hfeas M Δ hbd c hc hcslack =>
    dr23_lemma3_sandwiched_polytope lhs_out rhs_out verts_in hfeas M Δ hbd c hc hcslack
  k_set_packing_sandwiched_ef := fun I =>
    kSetPacking_sandwiched_extComplexity I
  glmwz_real_slack_contrast := fun hn hM E =>
    glmwz_extension_complexity_lb hn hM E
  kaibel_weltge_rank_vs_xc_contrast := fun n F =>
    ⟨(nonnegRank_exp_vs_rank n F).2.1,
      (nonnegRank_exp_vs_rank n F).2.2,
      fun E => corrPolytope_extComplexity_lb E⟩
  lovett16_atlas_and_bridges := lovett16_published_bridges.1

/-- Direct corollary exposing the canonical non-trivial communication and extension complexity
sharpness profile (`simplexPolytope` vs. `corrPolytope`) from `BoundedSlackEFAtlasPackage`. -/
theorem bounded_slack_vs_unbounded_slack_dichotomy (n : Nat) :
    ((slackMatrix (simplexPolytope n ℝ)).rank = n + 1 ∧
      ∃ M : Fin (n + 1) → Fin (n + 1) → Nat,
        (∀ i j, M i j ≤ 1) ∧ slackMatrix (simplexPolytope n ℝ) = natToRealMat M ∧
        Nonempty (LPExtension (simplexPolytope n ℝ) (2 ^ dr23CCBound 1 (n + 1)))) ∧
    ((udisjSqMat n ℝ).rank ≤ n ^ 2 + 1 ∧
      ∀ {s : Nat}, LPExtension (corrPolytope n ℝ) s → 3 ^ n ≤ (s + 1) * 2 ^ n) := by
  have hatlas := polytope_bounded_slack_subexp_ef_grand_atlas
  refine ⟨⟨(hatlas.simplex_slack_rank_sharp n ℝ).1, ?_⟩, ?_⟩
  · refine ⟨fun i j => if i = j then 1 else 0, fun i j => by by_cases h : i = j <;> simp [h], ?_, ?_⟩
    · rw [simplexPolytope_slackMatrix]
      ext i j
      simp only [Matrix.one_apply, natToRealMat, Matrix.of_apply]
      by_cases h : i = j <;> simp [h]
    · exact hatlas.corollary2_ext_complexity (simplexPolytope n ℝ)
        (fun i j => if i = j then 1 else 0) 1
        (fun i j => by by_cases h : i = j <;> simp [h]) 1 zero_le_one
        (by
          rw [one_smul, simplexPolytope_slackMatrix]
          ext i j
          simp only [Matrix.one_apply, natToRealMat, Matrix.of_apply]
          by_cases h : i = j <;> simp [h])
  · exact ⟨(hatlas.kaibel_weltge_rank_vs_xc_contrast n ℝ).1,
      fun E => (hatlas.kaibel_weltge_rank_vs_xc_contrast n ℝ).2.2 E⟩

/-- **Isolated Peano Barrier Capstone (`polytope_bounded_slack_peano_barrier_capstone`):**
Packages the unconditional `BoundedSlackEFAtlasPackage` together with the repository's
constructive separations (`unconditional_constructive_separations_choice_free`) and four-barrier
synthesis (`four_barrier_and_escape_route_synthesis`), keeping `[Consistent Peano]` strictly
isolated on this capstone rather than inside `BoundedSlackEFAtlasPackage`. -/
theorem polytope_bounded_slack_peano_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BoundedSlackEFAtlasPackage ∧
      ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
        NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ (P : NaturalProofsBarrier.TruthTableProperty),
          ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
              NaturalProofsBarrier.LargeDensity P invDenom ∧
              NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat}
        (_a : EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast), False) := by
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨polytope_bounded_slack_subexp_ef_grand_atlas,
    unconditional_constructive_separations_choice_free.2.1,
    hbar.2.1.1,
    hbar.2.2.2.1⟩

end PNP.PolytopeBoundedSlackEFAtlas
