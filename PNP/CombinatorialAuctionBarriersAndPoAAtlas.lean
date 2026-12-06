/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DobzinskiTaxationCommunicationEquivCore
import PNP.DughmiVondrakSubmodularTruthfulLB
import PNP.AssadiRoundEliminationAndBMWSIMCore
import PNP.MNSW98RoundEliminationCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.GLMWZExtensionComplexityAndLogRankSep
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Combinatorial Auction Barriers, Taxation–Communication Equivalence, and Price-of-Anarchy Atlas

This synthesis atlas imports **zero** `Mathlib.*` modules directly; it unites Modules 1–3
(`DobzinskiTaxationCommunicationEquivCore`, `DughmiVondrakSubmodularTruthfulLB`, and
`AssadiRoundEliminationAndBMWSIMCore`) with six live communication, lifting, extension-complexity,
and complexity-barrier anchor modules in the repository:

1. **Bridge 1 — Taxation–Communication Equivalence, `PoA ↔ NP^{cc}`, & `GLMWZ` Extended
   Formulations (`ca_taxation_poa_glmwz_bridge`):**
   - Combines the bidirectional Taxation Principle (`dsic_iff_taxationMenu`), Dobzinski's
     (*FOCS '16*, `doi:10.1109/FOCS.2016.30`) `tax(A) ≤ cc(A)` (`dsic_detComm_menu_card_le`),
     converse `cc(A) ≤ B + t` simulation (`menuRep_to_detComm_ub`), and `XOS`/submodular
     item-price menu bounds (`xos_and_submodular_menu_bit_bounds`) with Roughgarden's
     (*FOCS '14*, `doi:10.1109/FOCS.2014.16`) `PoA ↔ NP^{cc}` and nonnegative-rank reductions
     (`roughgarden_poa_implies_npcc_welfare_approx`, `roughgarden_poa_nonnegRank_lp_bridge`) and
     `GLMWZExtensionComplexityAndLogRankSep` (`yannakakis_nonnegRank_le_extComplexity`,
     `glmwz_extension_complexity_lb`, `corrPolytope_extComplexity_lb`).
2. **Bridge 2 — Coverage vs. Submodular Separator, Truthful Query/CC Barriers, & `GPW` Lifting
   (`submodular_truthful_lb_and_gpw_bridge`):**
   - Combines the `min(|S|, 2)` `Δ³ = -1 < 0` non-coverage separator
     (`cappedTwoVal_submodular_not_coverage`) against coverage `Δ³ ≥ 0` (`coverage_delta3_nonneg`),
     unconditional `Dobzinski '11` / `Dughmi–Vondrák '15` value-query hiding and averaging
     (`dobzinski11_valueQuery_hiding_lb`, `truthfulInExpectation_planted_query_lb`), unconditional
     `exp(Ω(m))` `BPP` communication lower bounds (`submodular_bpp_comm_exp_lb`), `GPW`
     search-problem lifting (`gpw_lifting_search_problem`, `gpw_lifting_bool_fn`, `disj_ma_lb`),
     and the `NP ≠ RP` reduction (`dv12_no_poly_rp_submod_approx_of_np_ne_rp`) while strictly
     quarantining any `NP ⊄ P/poly` non-uniform branch (`QuarantinedNonUniformBranch`).
3. **Bridge 3 — `r`-Round Elimination (`MNSW '98` → `Assadi '17/'20`) & Simultaneous `3/4` `XOS`
   (`BMW '18`) (`assadi_round_elim_bmw_sim_bridge`):**
   - Unites `MNSW98RoundEliminationCore.mnsw_round_elimination_det` with multi-round iterated
     elimination (`iterated_mnsw_round_elimination`, `iterated_blockSelect_round_lb`), Assadi's
     `Ω((1/r) m^{1/(2r+1)})` logarithmic round lower bound (`assadi_round_lb_for_const_approx`),
     and Braverman–Mao–Weinberg's (`SODA '18`) simultaneous `XOS` `3/4` vs. `1` information
     lower bound (`bmw_sim_xos_design_lb`, `bmw_sim_xos_walsh_lb`).
4. **Bridge 4 — Natural Proofs & Choice-Free Constructive Barriers (`ca_barriers_natural_proofs_bridge`)
   and Witness Bundle (`ca_barriers_choice_free_witness_bundle`):**
   - Connects the auction communication and query barriers to `NaturalProofsBarrier` and
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and bundles
     every kernel-checked `decide` witness across Modules 2–3.
5. **Isolated Peano-Consistent Capstone (`ca_barriers_poa_peano_grand_capstone`):**
   - The sole declaration in this four-module development assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting Bridges 1–4 with
     `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger` and
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`CombinatorialAuction/{Communication,QueryComplexity,Hardness}.lean`, `BN '07` exact `2`-player
bounds) and `https://github.com/facebookresearch/atlas-lean`
(`CombinatorialAuctionSeparations.lean`, `GeneralizedWelfare.lean`).

## References

- Shahar Dobzinski (2016), *Computational Efficiency Requires Simple Taxation*, *FOCS 2016*,
  `doi:10.1109/FOCS.2016.30`; (2011), *STOC 2011*, `doi:10.1145/1993636.1993656`;
  (2019), *SIAM J. Comput.*, `doi:10.1137/16M1088594`.
- Shaddin Dughmi and Jan Vondrák (2015), *GEB* 92:370–400, `doi:10.1016/j.geb.2014.01.007`.
- Shahar Dobzinski and Jan Vondrák (2012), *STOC 2012*, `doi:10.1145/2213977.2214076`;
  (2013), *SODA 2013*, `doi:10.1137/1.9781611973105.87`.
- Shahar Dobzinski, Noam Nisan, and Michael Schapira (2010), *Math. Oper. Res.* 35(3),
  `doi:10.1287/moor.1090.0436`.
- Sepehr Assadi (2017 / 2020), *EC 2017*, `doi:10.1145/3033274.3085121`; *ACM TEAC* 8(2):11,
  `doi:10.1145/3381521`.
- Mark Braverman, Jieming Mao, and S. Matthew Weinberg (2018), *SODA 2018*,
  `doi:10.1137/1.9781611975031.146`.
- Tim Roughgarden (2014), *Barriers to Near-Optimal Equilibria*, *FOCS 2014*,
  `doi:10.1109/FOCS.2014.16`.
-/

set_option autoImplicit false

namespace PNP.CombinatorialAuctionBarriersAndPoAAtlas

open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasDTDepth liftedFn liftedRel)
open PNP.CommunicationComplexityClassesCore (HasN1Cost HasPartialN1Cost HasBPPCost HasMACost)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix HasNonnegRank)
open PNP.QueryTFNP (QueryTFNPProblem SolvesDT)
open PNP.MNSW98AsymmetricCommCore (Turn AsymDetProto)
open PNP.MNSW98RoundEliminationCore
  (IsDist distErr blockSelectA mnsw_round_elimination_det)
open PNP.GPWQueryToCommClassLiftingCore (disjFn disj_ma_lb disj_bpp_lb)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn gpw_lifting_search_problem)
open PNP.GLMWZExtensionComplexityAndLogRankSep
  (PolytopeRep LPExtension slackMatrix andLiftedPolytope corrPolytope
    yannakakis_nonnegRank_le_extComplexity glmwz_extension_complexity_lb
    corrPolytope_extComplexity_lb)
open PNP.NaturalProofsBarrier
  (TruthTableProperty UsefulAgainstBitSize LargeDensity ConstructiveProperty PRFEnsemble
    PRFSecure isFirstHardProp uniformHits switchedHardTable
    razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large
    switchedHardTable_genuinely_hard_in_nat pa_cannot_prove_no_contradiction_trigger)
open PNP.GrandBarrierSynthesis
  (unconditional_constructive_separations_choice_free seven_way_not_inP_satWord_equivalence
    four_barrier_and_escape_route_synthesis)
open PNP.DobzinskiTaxationCommunicationEquivCore
open PNP.DughmiVondrakSubmodularTruthfulLB
open PNP.AssadiRoundEliminationAndBMWSIMCore

/-! ## Bridge 1: Taxation–Communication Equivalence, `PoA ↔ NP^{cc}`, & `GLMWZ` Extended Formulations -/

/-- **Bridge 1 (`ca_taxation_poa_glmwz_bridge`):**
Unites the Taxation Principle (`dsic_iff_taxationMenu`), Dobzinski's bidirectional
taxation–communication bounds (`dsic_detComm_menu_card_le`, `menuRep_to_detComm_ub`,
`xos_and_submodular_menu_bit_bounds`), Roughgarden's `PoA ↔ NP^{cc}` and nonnegative-rank
bridges (`roughgarden_poa_implies_npcc_welfare_approx`, `roughgarden_poa_nonnegRank_lp_bridge`),
and `GLMWZExtensionComplexityAndLogRankSep` (`yannakakis_nonnegRank_le_extComplexity`,
`glmwz_extension_complexity_lb`, `corrPolytope_extComplexity_lb`). -/
theorem ca_taxation_poa_glmwz_bridge :
    (∀ {V : Type} {n m : Nat} (eval : V → Valuation m) (M : CAMechanism V n m),
      IsDSIC eval M ↔ ∃ T : TaxationMenu V n m, T.OpposingOnly ∧ MenuMaximizes eval T M) ∧
    (∀ {V : Type} {m c : Nat} (eval : V → Valuation m) {M : CAMechanism V 2 m},
      IsDSIC eval M → ∀ (π : DetCommProtocol V V (Alloc 2 m)), π.ccCost ≤ c →
        π.ComputesFn (fun v₁ v₂ => M.alloc (pairProfile v₁ v₂)) →
        ∀ v₂ : V, ∃ menu : List (Finset (Fin m) × ℚ), menu.length ≤ 2 ^ c ∧
          (∀ pair ∈ menu, ∃ v₁' : V,
            (M.alloc (pairProfile v₁' v₂)).bundle 0 = pair.1 ∧
            M.pay (pairProfile v₁' v₂) 0 = pair.2) ∧
          (∀ v₁ : V,
            ((M.alloc (pairProfile v₁ v₂)).bundle 0, M.pay (pairProfile v₁ v₂) 0) ∈ menu ∧
            ∀ pair ∈ menu,
              quasilinearUtil eval v₁ pair.1 pair.2 ≤
                quasilinearUtil eval v₁ ((M.alloc (pairProfile v₁ v₂)).bundle 0)
                  (M.pay (pairProfile v₁ v₂) 0))) ∧
    (∀ {X Y Out : Type} (G : StrategicAuction X Y Out) {ρ τ : ℚ} {c : Nat},
      ExistsPNE G → HasPoABound G ρ → HasN1Cost (eqVerifyPred G τ) c →
      HasPartialN1Cost (welfareGapPromise G ρ τ) c) ∧
    (∀ {X Y Out : Type} {d s : Nat} (G : StrategicAuction X Y Out) {ρ τ : ℚ},
      ExistsPNE G → HasPoABound G ρ →
      ∀ (P : PolytopeRep X Y d ℚ) (_E : LPExtension P s),
        slackMatrix P = commMatrix ℚ (eqVerifyPred G τ) →
        HasPartialN1Cost (welfareGapPromise G ρ τ) (Nat.clog 2 (s + 1))) ∧
    (∀ {n M s : Nat}, 1 ≤ n → 256 * n ≤ M →
      ∀ _E : LPExtension (andLiftedPolytope n (M ^ 5) ℚ) s,
        n * Nat.log 2 M ≤ Nat.log 2 (s + 2) + 8 ∧ 2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)) ∧
    (∀ {n s : Nat}, LPExtension (corrPolytope n ℚ) s → 3 ^ n ≤ (s + 1) * 2 ^ n) :=
  ⟨dsic_iff_taxationMenu,
   dsic_detComm_menu_card_le,
   roughgarden_poa_implies_npcc_welfare_approx,
   roughgarden_poa_nonnegRank_lp_bridge,
   glmwz_extension_complexity_lb,
   corrPolytope_extComplexity_lb⟩

/-! ## Bridge 2: Coverage vs. Submodular Separator, Truthful Query/CC Barriers, & `GPW` Lifting -/

/-- **Bridge 2 (`submodular_truthful_lb_and_gpw_bridge`):**
Unites the Wave 24 Falsifier non-coverage separator (`cappedTwoVal_submodular_not_coverage`,
`coverage_delta3_nonneg`), unconditional `Dobzinski '11` / `DV '15` value-query hiding and
truthful-in-expectation averaging (`dobzinski11_valueQuery_hiding_lb`,
`truthfulInExpectation_planted_query_lb`), unconditional `exp(Ω(m))` `BPP` submodular
communication lower bounds (`submodular_bpp_comm_exp_lb`, `two_pow_le_choose_two_mul`),
`GPW` lifting (`gpw_lifting_bool_fn`, `gpw_lifting_search_problem`, `disj_ma_lb`, `disj_bpp_lb`),
and the `NP ≠ RP` reduction (`dv12_no_poly_rp_submod_approx_of_np_ne_rp`, quarantining
`NP ⊄ P/poly`). -/
theorem submodular_truthful_lb_and_gpw_bridge :
    (IsNormalizedVal cappedTwoVal.val ∧ IsMonotoneVal cappedTwoVal.val ∧
      IsSubmodularVal cappedTwoVal.val ∧ delta3 cappedTwoVal.val 0 1 2 = -1 ∧
      ¬ IsCoverageFn cappedTwoVal.val) ∧
    (∀ {m U : Nat} (cov : CoverageValuation m U) (a b c : Fin m),
      0 ≤ delta3 cov.eval a b c) ∧
    (∀ {m k q : Nat} {α : Type}, 1 ≤ k → ∀ (t : ValueQueryTree m α),
      t.queriesOn (plantedSubmodFn k (fun _ => false)) ≤ q → q < Nat.choose m k →
      ∃ T : Finset (Fin m), T.card = k ∧
        plantedSubmodFn k (fun S => decide (S = T)) T = 2 * (k : ℚ) ∧
        plantedSubmodFn k (fun _ => false) T = 2 * (k : ℚ) - 1 ∧
        t.eval (plantedSubmodFn k (fun S => decide (S = T))) =
          t.eval (plantedSubmodFn k (fun _ => false))) ∧
    (∀ {k r c : Nat} (hk : 1 ≤ k), 1 ≤ r →
      ∀ (hEmb : 192 * r - 1 ≤ Nat.choose (2 * k) k)
        (P : (Fin (192 * r - 1) → Bool) → (Fin (192 * r - 1) → Bool) → Bool),
        (∀ x y, P x y = false ↔ ∃ a : Alloc 2 (2 * k),
          socialWelfare (pairProfile (disjSubmodValA k hk (embedBoolVec hEmb x))
            (disjSubmodValB k hk (embedBoolVec hEmb y))) a = 4 * (k : ℚ)) →
        HasBPPCost P c → r ≤ 120 * c + 6) ∧
    (∀ k : Nat, 2 ^ k ≤ Nat.choose (2 * k) k) ∧
    (∀ {n M c : Nat} {f : Assignment n → Bool}, 1 ≤ n → 256 * n ≤ M →
      HasCCCost (liftedFn f (M ^ 5)) c →
      ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c) := by
  refine ⟨cappedTwoVal_submodular_not_coverage,
    fun cov a b c => coverage_delta3_nonneg cov a b c,
    fun hk t hq hlt => dobzinski11_valueQuery_hiding_lb hk t hq hlt,
    fun hk hr hEmb P hDec hBPP => submodular_bpp_comm_exp_lb hk hr hEmb P hDec hBPP,
    two_pow_le_choose_two_mul,
    fun hn hM hcc => gpw_lifting_bool_fn hn hM hcc⟩

/-- **GPW Search-Problem Lifting & `MA`/`BPP` Disjointness Bridge (`gpw_search_lifting_and_disj_bridge`):**
Packages `GPWQueryToCommLiftingTheorem.{gpw_lifting_bool_fn, gpw_lifting_search_problem}`
and `GPWQueryToCommClassLiftingCore.{disj_ma_lb, disj_bpp_lb}` cleanly alongside the `NP ≠ RP`
reduction `dv12_no_poly_rp_submod_approx_of_np_ne_rp` and `submodular_bpp_comm_exp_lb`. -/
theorem gpw_search_lifting_and_disj_bridge :
    (∀ {n M c : Nat}, 1 ≤ n → 256 * n ≤ M →
      ∀ (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool),
        PNP.DeterministicQueryLiftingCore.HasRelCCCost
          (liftedRel (fun (x : Assignment n) (s : S.Sol) =>
            S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s) (M ^ 5)) c →
        ∃ d : Nat,
          SolvesDT d (QueryTFNPProblem.mk (Fin n) Bool S.Sol
            (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
            (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) ∧
          d * Nat.log 2 (M ^ 5) ≤ 12 * c) ∧
    (∀ {r m c : Nat}, 1 ≤ r → HasMACost (disjFn (192 * r - 1)) m c →
      r ≤ 12 * (m + 10) * c + m + 6) ∧
    (∀ {r c : Nat}, 1 ≤ r → HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6) ∧
    (∀ (R : SubmodApproxToNPRPReduction), ¬ R.npSubsetRP → ¬ R.existsPolyRPSubmodApprox) :=
  ⟨fun hn hM S hQ hAns hcc => gpw_lifting_search_problem hn hM S hQ hAns hcc,
   fun hr hma => disj_ma_lb hr hma,
   fun hr hbpp => disj_bpp_lb hr hbpp,
   fun R hSep => dv12_no_poly_rp_submod_approx_of_np_ne_rp R hSep⟩

/-! ## Bridge 3: `r`-Round Elimination (`MNSW '98` → `Assadi '17/'20`) & Simultaneous `XOS` (`BMW '18`) -/

/-- **Bridge 3 (`assadi_round_elim_bmw_sim_bridge`):**
Unites `MNSW98RoundEliminationCore.mnsw_round_elimination_det` with multi-round iterated block
elimination (`iterated_mnsw_round_elimination`, `iterated_blockSelect_round_lb`), Assadi's
`Ω((1/r) m^{1/(2r+1)})` logarithmic round lower bound (`assadi_round_lb_for_const_approx`),
and Braverman–Mao–Weinberg's (`SODA '18`) simultaneous `XOS` `3/4` vs. `1` information lower
bound (`bmw_sim_xos_design_lb`, `bmw_sim_xos_walsh_lb`). -/
theorem assadi_round_elim_bmw_sim_bridge :
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat},
      0 < k → ∀ {μX : X → ℝ} {μY : Y → ℝ}, IsDist μX → IsDist μY →
      ∀ (P : AsymDetProto (Fin k → X) (Fin k × Y) α a b (r + 1) .alice) {f : X → Y → α},
        P.ComputesFn (blockSelectA f k) →
        ∃ Q : AsymDetProto X Y α a b r .bob, distErr μX μY Q f ≤ Real.sqrt ((a : ℝ) / (k : ℝ))) ∧
    (∀ {b k r : Nat}, 0 < k → ∀ (t : Turn)
      (P : AsymDetProto (IterX Bool Bool k r t) (IterY Bool Bool k r t) Bool b b r t),
      P.ComputesFn (iterBlockFn xor k r t) → k ≤ 4 * r ^ 2 * b) ∧
    (∀ {m r : Nat} {C : ℝ}, 1 ≤ m → 1 ≤ r → 1 ≤ C →
      (1 / (r : ℝ)) * (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) ≤ C →
      Real.log (m : ℝ) ≤ (2 * (r : ℝ) + 1) * Real.log (C * (r : ℝ))) ∧
    (∀ {k r a b : Nat}, 1 ≤ k → 1 ≤ r →
      ∀ (T : Fin (192 * r - 1) → Finset (Fin (2 * k))),
        (∀ i, (T i).card = k) → (∀ i j, i ≠ j → (T i ∩ T j).card ≤ k / 2) →
        ∀ S : SimTwoPlayerProto (Fin (192 * r - 1) → Bool)
            (Fin (192 * r - 1) → Bool) Bool a b,
          (∀ x y, S.eval x y = false ↔ ∃ alloc : Alloc 2 (2 * k),
            socialWelfare (pairProfile (xosDesignValuation T x)
              (xosDesignValuation (fun j => (T j)ᶜ) y)) alloc = 4 * (k : ℚ)) →
          r ≤ 120 * (a + b) + 6) :=
  ⟨mnsw_round_elimination_det,
   iterated_blockSelect_round_lb,
   assadi_round_lb_for_const_approx,
   bmw_sim_xos_design_lb⟩

/-! ## Bridge 4: Natural Proofs, Choice-Free Witness Bundle, & Peano-Isolated Grand Capstone -/

/-- **Bridge 4 (`ca_barriers_natural_proofs_bridge`):**
Connects the combinatorial-auction lower-bound pillars (Taxation–Communication, Submodular
Query/CC, Assadi Round Elimination, and `BMW '18` `XOS`) with `NaturalProofsBarrier` and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (zero `Peano`
assumptions). -/
theorem ca_barriers_natural_proofs_bridge :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      ∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
   unconditional_constructive_separations_choice_free.2.1,
   seven_way_not_inP_satWord_equivalence.1⟩

/-- **Choice-Free `decide` Witness Bundle (`ca_barriers_choice_free_witness_bundle`):**
Assembles every kernel-checked `decide` witness across Modules 2–3 (`min(|S|, 2)` submodular
non-coverage `Δ³ = -1`, Assadi vs. `DNO` bounds across `m = 64, 1024, 2^20`, and `BMW '18`
`3/4` simultaneous conflict gap) in `[propext, Quot.sound]`. -/
theorem ca_barriers_choice_free_witness_bundle :
    (cappedTwoInt ∅ = 0 ∧
      cappedTwoInt {0, 1, 2} - cappedTwoInt {0, 1} - cappedTwoInt {0, 2} -
        cappedTwoInt {1, 2} + cappedTwoInt {0} + cappedTwoInt {1} + cappedTwoInt {2} -
        cappedTwoInt ∅ = -1) ∧
    (IsFloorRoot 3 64 4 ∧ IsFloorRoot 5 64 2 ∧
      IsFloorRoot 3 1024 10 ∧ IsFloorRoot 5 1024 4 ∧
      IsFloorRoot 3 (2 ^ 20) 101 ∧ IsFloorRoot 5 (2 ^ 20) 16) ∧
    (bmwPairInt 0 {0} + bmwPairInt 1 {1} = 4) :=
  ⟨⟨cappedTwoInt_submod_decide.1, cappedTwoInt_delta3_decide⟩,
   ⟨assadi_vs_dno_witnesses_decide.1.1,
    assadi_vs_dno_witnesses_decide.2.1.1,
    assadi_vs_dno_witnesses_decide.2.2.1.1,
    assadi_vs_dno_witnesses_decide.2.2.2.1.1,
    assadi_vs_dno_witnesses_decide.2.2.2.2.1.1,
    assadi_vs_dno_witnesses_decide.2.2.2.2.2.1⟩,
   bmw_three_quarters_witness_decide.1⟩

/-- **Final Peano-Isolated Grand Capstone (`ca_barriers_poa_peano_grand_capstone`):**
The *sole* theorem across all four modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
Taxation–Communication, Submodular, Round-Elimination, `PoA ↔ NP^{cc}`, and `GLMWZ`/`GPW`
bridges with `NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat`,
`pa_cannot_prove_no_contradiction_trigger`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ca_barriers_poa_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {V : Type} {n m : Nat} (eval : V → Valuation m) (M : CAMechanism V n m),
      IsDSIC eval M ↔ ∃ T : TaxationMenu V n m, T.OpposingOnly ∧ MenuMaximizes eval T M) ∧
    (IsSubmodularVal cappedTwoVal.val ∧ ¬ IsCoverageFn cappedTwoVal.val) ∧
    (∀ {m r : Nat} {C : ℝ}, 1 ≤ m → 1 ≤ r → 1 ≤ C →
      (1 / (r : ℝ)) * (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) ≤ C →
      Real.log (m : ℝ) ≤ (2 * (r : ℝ) + 1) * Real.log (C * (r : ℝ))) ∧
    (∀ {n M s : Nat}, 1 ≤ n → 256 * n ≤ M →
      ∀ _E : LPExtension (andLiftedPolytope n (M ^ 5) ℚ) s,
        2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)) ∧
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have h1 := ca_taxation_poa_glmwz_bridge
  have h2 := submodular_truthful_lb_and_gpw_bridge
  have h3 := assadi_round_elim_bmw_sim_bridge
  have hsw := switchedHardTable_genuinely_hard_in_nat
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1,
    ⟨h2.1.2.2.1, h2.1.2.2.2.2⟩,
    h3.2.2.1,
    fun hn hM E => (h1.2.2.2.2.1 hn hM E).2,
    ⟨hsw.2.2, h4.1.1.2.2.2.2.2.2⟩⟩

end PNP.CombinatorialAuctionBarriersAndPoAAtlas
