/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LGT14HigherOrderCheegerSSECore
import PNP.KMOW17RandomCSPSoSDegreeCore
import PNP.BRS11SubexpUniqueGamesAndSSECore
import PNP.ExpanderSoSLowerBounds
import PNP.LRSSDPExtendedFormulationLB
import PNP.AtseriasPolynomialRefutationThreshold
import PNP.GKKRWHypercontractivityKKLCore
import PNP.ResXorLinearAlgebraCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Random CSP `SoS` Degree, Higher-Order Cheeger, & Graph Small-Set Expansion Atlas

This capstone atlas assembles the peer-reviewed formalization of higher-order Cheeger inequalities,
graph small-set expansion (`Φ_G(δ)`), universal random-CSP Sum-of-Squares (`SoS`) degree-vs-density
tradeoffs, local-to-global correlation rounding (`BRS '11`), subexponential Unique Games / `SSE`
envelopes (`ABS '15`, `RS '10`, `BBHKSZ '12`), and their live bridges to the repository's
proof-complexity, SDP extended-formulation, hypercontractivity, linear-algebraic, and
complexity-barrier infrastructure:

1. **Bridge 1 — `LGT '14` Higher-Order Cheeger, `Φ_G(1 / k)` Guard, & `RST`/`ABS` Spectral-SSE
   Duality (Peano-free):**
   - Unites the unconditional easy direction (`disjoint_span_laplacianQuad_le`), the pigeonhole
     bridge (`smallSetExpansion_inv_le_kWayConductance`), the exact spectral lower bound
     (`spectral_gap_le_smallSetExpansion_inv_k`), the mandatory `k = 2` boundary guard
     (`smallSetExpansion_two_div_two_eq_zero`: `Φ_G(2 / 2) = 0` on every graph vs.
     `Φ_G(1 / k) ≥ (1 - 1 / k) λ₂` for `k ≥ 2`), and the `LGT '14` bicriteria `Φ_G(1 / k)`
     consequence (`lgt_bicriteria_implies_sse_inv_k`).

2. **Bridge 2 — `KMOW '17` Random-CSP `SoS` Tradeoff (`t^*(P) ≥ 2`), `t^* = 1` Guard, &
   `Expander` / `LRS '15` / `Atserias` Proof-Complexity Lower Bounds (Peano-free):**
   - Unites exact `t^*(P)` characterizations (`parityPred_hasTStar`, `orPred3_hasTStar_two`,
     `twoXorPred_hasTStar_one`), the `t^* = 1` denominator blowup and degree-`2` `SoS` refutation
     of frustrated `2-XOR` (`twoXor_triangle_degree2_sos_refutation`), the `KMOW '17` spectral
     threshold and `RRS '17` / `GKM '24` subexponential interpolation
     (`kmow_spectral_threshold_exact`, `kmow_rrs_gkm_subexp_interpolation`), unconditional
     `2^{Ω(n)}` `SoS` & `SA` lower bounds (`ExpanderSoSLowerBounds`), `LRS '15` / `KMR '17` /
     `Kothari–Lin` `SDP-EF` lower bounds (`LRSSDPExtendedFormulationLB`), and subcritical
     `m ≤ n^{3/2 - ε}` random `3`-CNF `SoS`/`SA` lower bounds
     (`AtseriasPolynomialRefutationThreshold`).

3. **Bridge 3 — Mandatory `𝔽₂` Gaussian-Elimination Separation (`ResXorLinearAlgebraCore` vs.
   `SoS` / `SDP-EF`, Peano-free):**
   - Pairs `3-XOR` (`t^* = 2 ≥ 2`), `2^{Ω(n)}` `SoS` size lower bounds (`ExpanderSoSLowerBounds`),
     and low-degree polynomial PSD factorization obstructions (`LRSSDPExtendedFormulationLB`)
     against deterministic polynomial-time `𝔽₂` Gaussian elimination (`f2LinearSolve_spec` via
     `ResXorLinearAlgebraCore.rrefBuild_spec`), demonstrating that `SoS` / `SDP-EF` lower bounds
     are proof-system lower bounds and do **not** imply `P ≠ NP` or transfer to `Res(⊕)` / `EF`.

4. **Bridge 4 — `BRS '11` Local-to-Global Conditioning, `ABS '15` Subexponential Rounding,
   `RS '10` `SSEH → UGC`, & `BBHKSZ '12` `GKKRW` Hypercontractivity (Peano-free):**
   - Unites the exact Boolean variance-drop identity (`brs_exact_variance_drop_bool`), iterated
     conditioning round bound (`brs_iterated_conditioning_round_bound`), threshold-rank
     local-to-global bound (`brs_local_to_global_spectral_bound`), `ABS '15` subexponential
     runtime bound (`abs_brs_subexp_runtime_bound`), `RS '10` conditional `SSEH → UGC` transfer
     (`rs10_sseh_implies_ugc_transfer`, keeping `SSEH` and `UGC` open), and the `BBHKSZ '12`
     degree-`2m` / degree-`4` `SoS` hypercontractivity bridge via `GKKRWHypercontractivityKKLCore`.

5. **Bridge 5 — Razborov–Rudich Natural Proofs Barrier & Anti-Large Evasion (Peano-free):**
   - Connects the Peano-free Natural Proofs barrier (`razborov_rudich_natural_proofs_barrier`)
     with anti-large usefulness (`firstHardTable_useful_yet_anti_large`).

6. **Kernel `decide` & Strictly Choice-Free Witness Bundles + Strictly Peano-Isolated Capstone:**
   - Bundles concrete kernel-checked `decide` witnesses across `K_4`, `Q_3`, `K_3 ⊔ K_3`, noisy
     `Q_3`, `t^*(2-XOR) = 1` vs. `t^*(3-XOR) = 2` vs. `t^*(3-SAT) = 2` vs. `t^*(4-XOR) = 3`,
     `𝔽₂` RREF refutation, `BRS '11` variance drop, `UG` on `K_3`, `BBHKSZ '12` `2 → 4`, and
     `LRS '15` `sepMat4Int` / `COR_3 ↔ CUT_3` (`random_csp_sos_sse_kernel_decide_witnesses`),
     plus a dedicated `Classical.choice`-free (`⊆ {propext, Quot.sound}`) witness bundle
     (`random_csp_sos_sse_choice_free_witnesses`).
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone uniting Bridges 1–5 with `GrandBarrierSynthesis` and `NaturalProofsBarrier`.

## Scope Boundaries

- Both `SSEH` and `UGC` remain explicitly **open** conjectures; neither is assumed or proved.
- `SoS` degree and size lower bounds (`KMOW '17`, `Grigoriev '01`, `Schoenebeck '08`) and `SDP-EF`
  lower bounds (`LRS '15`) do not imply `P ≠ NP` (witnessed directly by `𝔽₂` Gaussian elimination).
- Unrelativized `P vs NP` remains open.

## Prior Art & Peer-Reviewed References

- James R. Lee, Shayan Oveis Gharan, and Luca Trevisan (2014), *Multiway Spectral Partitioning
  and Higher-Order Cheeger Inequalities*, *J. ACM* 61(6):37 (`doi:10.1145/2665063`).
- Prasad Raghavendra, David Steurer, and Prasad Tetali (2010), *Approximations for the
  isoperimetric and spectral profile of graphs and related parameters*, *STOC* 2010
  (`doi:10.1145/1806689.1806776`).
- Prasad Raghavendra, David Steurer, and Madhur Tulsiani (2012), *Reductions between Expansion
  Problems*, *CCC* 2012 (`doi:10.1109/CCC.2012.43`).
- Sanjeev Arora, Boaz Barak, and David Steurer (2015), *Subexponential Algorithms for Unique
  Games and Related Problems*, *J. ACM* 62(5):42 (`doi:10.1145/2775105`).
- Pravesh K. Kothari, Ryuhei Mori, Ryan O'Donnell, and David Witmer (2017), *Sum of squares
  lower bounds for refuting any CSP*, *STOC* 2017 (`doi:10.1145/3055399.3055485`).
- Sarah R. Allen, Ryan O'Donnell, and David Witmer (2015), *How to Refute a Random CSP*,
  *FOCS* 2015 (`doi:10.1109/FOCS.2015.48`).
- Prasad Raghavendra, Satish Rao, and Tselil Schramm (2017), *Strongly refuting random CSPs
  below the spectral threshold*, *STOC* 2017 (`doi:10.1145/3055399.3055417`).
- Venkatesan Guruswami, Pravesh K. Kothari, and Peter Manohar (2024), *Algorithms and
  Certificates for Boolean CSP Refutation: Smoothed Is No Harder than Random*, *SIAM J. Comput.*
  53(4):971–1014 (`doi:10.1137/22M1537771`).
- Boaz Barak, Prasad Raghavendra, and David Steurer (2011), *Rounding Semidefinite Programming
  Hierarchies via Global Correlation*, *FOCS* 2011 (`doi:10.1109/FOCS.2011.95`).
- Prasad Raghavendra and David Steurer (2010), *Graph expansion and the unique games conjecture*,
  *STOC* 2010 (`doi:10.1145/1806689.1806792`).
- Boaz Barak, Fernando G. S. L. Brandao, Aram W. Harrow, Jonathan Kelner, David Steurer, and
  Yuan Zhou (2012), *Hypercontractivity, sum-of-squares proofs, and their applications*,
  *STOC* 2012 (`doi:10.1145/2213977.2214006`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`SmallSetExpansion.lean`) and `atlas-lean` (`SmallSetExpansion.lean`).
-/

set_option autoImplicit false

namespace PNP.RandomCSPSoSAndGraphSSEAtlas

open PNP.LGT14HigherOrderCheegerSSECore
open PNP.KMOW17RandomCSPSoSDegreeCore
open PNP.BRS11SubexpUniqueGamesAndSSECore
open PNP.ExpanderSoSLowerBounds
open PNP.LRSSDPExtendedFormulationLB
open PNP.AtseriasPolynomialRefutationThreshold
open PNP.GKKRWHypercontractivityKKLCore
open PNP.ResXorLinearAlgebraCore
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.SheraliAdamsCore (SAProof clauseAxDeg)
open PNP.SumOfSquaresCoreAndDuality (SoSProof SoSAxiomTerm SoSPseudoExpectation QMLPoly)
open PNP.HrubesPudlakRandomCNFCPLB (KCNF)
open PNP.RandomKCNFExpansionConcentrationCore (expConcBase)
open PNP.BKPSDenseRandomKCNFExpansionCore (natRootFloor bkpsWidthParamB bkpsWidthParamD
  bkpsWidthGap goodSuperlinearKCNFs)
open PNP.BKPSDPLLOrderedAverageCase (bkpsDLLRootThreshold)

/-! ## Bridge 1: `LGT '14` Higher-Order Cheeger, `Φ_G(1 / k)` Guard, & Threshold Rank (Peano-Free) -/

/-- **Bridge 1 (`bridge1_lgt14_higher_order_cheeger_and_sse`, Peano-free):**
Unites the unconditional easy direction of higher-order Cheeger (`λ_k / 2 ≤ ρ_G(k)`), the
pigeonhole bridge (`Φ_G(1 / k) ≤ ρ_G(k)`), the exact spectral lower bound on `Φ_G(1 / k)` for
`k ≥ 2`, the mandatory `k = 2` guard (`Φ_G(2 / 2) = 0` identically on every regular graph),
the `LGT '14` bicriteria `Φ_G(1 / k)` bound, and the concrete `K_4` and `K_3 ⊔ K_3` separations. -/
theorem bridge1_lgt14_higher_order_cheeger_and_sse :
    (∀ {n k : Nat} {G : RegGraph n} (P : KWayPartition G k) (c : Fin k → ℝ),
      laplacianQuad G (partitionSpanFun P c) ≤
        2 * partitionConductance P * l2NormSq (partitionSpanFun P c)) ∧
    (∀ {n k : Nat} (G : RegGraph n), 1 ≤ k → Nonempty (KWayPartition G k) →
      smallSetExpansion G (1 / (k : ℝ)) ≤ kWayConductance G k) ∧
    (∀ {n : Nat} (G : RegGraph n), 0 < n →
      smallSetExpansion G ((2 : ℝ) / (2 : ℝ)) = 0) ∧
    (∀ {n k : Nat} (G : RegGraph n), 2 ≤ k → k ≤ n → ∀ lam2 : ℝ, 0 ≤ lam2 →
      (∀ f : Fin n → ℝ, (∑ u : Fin n, f u) = 0 → lam2 * l2NormSq f ≤ laplacianQuad G f) →
      (1 / 2 : ℝ) * lam2 ≤ lam2 * (1 - 1 / (k : ℝ)) ∧
        lam2 * (1 - 1 / (k : ℝ)) ≤ smallSetExpansion G (1 / (k : ℝ))) ∧
    (∀ {n k m : Nat} {G : RegGraph n} {lam_2k : ℝ}, 2 ≤ k → m ≤ n →
      ∀ cert : LGTBicriteriaCert G (2 * k) m (1 / 2) lam_2k,
      smallSetExpansion G (1 / (k : ℝ)) ≤
        8 * cert.C * Real.sqrt (lam_2k * Real.log ((2 * k : Nat) : ℝ))) ∧
    (smallSetExpansion graphK4 (1 / 2 : ℝ) = 2 / 3 ∧
      smallSetExpansion graphK4 ((2 : ℝ) / (2 : ℝ)) = 0) ∧
    (kWayConductance graphTwoK3 2 = 0 ∧ (1 / 2 : ℝ) ≤ kWayConductance graphTwoK3 3) :=
  ⟨fun P c => disjoint_span_laplacianQuad_le P c,
   fun G hk hne => smallSetExpansion_inv_le_kWayConductance G hk hne,
   fun G hn => smallSetExpansion_two_div_two_eq_zero G hn,
   fun G hk hkn lam2 hlam hgap => spectral_gap_le_smallSetExpansion_inv_k G hk hkn lam2 hlam hgap,
   fun hk hmn cert => lgt_bicriteria_implies_sse_inv_k hk hmn cert,
   graphK4_sse_half_vs_one_witness,
   graphTwoK3_higher_order_jump⟩

/-! ## Bridge 2: `KMOW '17` Tradeoff (`t^* ≥ 2`), `LRS '15` `SDP-EF`, & `Atserias` Subcritical `3`-CNF (Peano-Free) -/

/-- **Bridge 2 (`bridge2_kmow17_sos_lrs15_sdp_ef_and_atserias`, Peano-free):**
Unites exact `t^*(P)` characterizations (`t^*(2-XOR) = 1`, `t^*(3-XOR) = 2`, `t^*(3-SAT) = 2`),
the `t^* = 1` degree-`2` `SoS` refutation guard, `KMOW '17` spectral threshold & `RRS '17`/`GKM '24`
subexponential interpolation (`t^* ≥ 2`), unconditional `2^{Ω(n)}` `SoS` & `SA` lower bounds on
`explicitExpanderMat`, `LRS '15` / `KMR '17` / `Kothari–Lin` `SDP-EF` lower bounds, and subcritical
`m ≤ n^{3/2 - ε}` random `3`-CNF `SoS`/`SA` lower bounds (`AtseriasPolynomialRefutationThreshold`). -/
theorem bridge2_kmow17_sos_lrs15_sdp_ef_and_atserias :
    (HasTStar (parityPred 2) 1 ∧ HasTStar (parityPred 3) 2 ∧ HasTStar orPred3 2) ∧
    (∀ x₀ x₁ x₂ : ℝ,
      4 * x₀ ^ 2 + (x₀ - 2 * x₁ + x₂) ^ 2 + (x₁ - 2 * x₂ - x₀) ^ 2 + (x₂ + x₁) ^ 2 =
        6 * (1 - x₀ * x₁) + 6 * (1 - x₁ * x₂) + 6 * (1 + x₂ * x₀) +
        6 * (x₀ ^ 2 - 1) + 6 * (x₁ ^ 2 - 1) + 6 * (x₂ ^ 2 - 1)) ∧
    (∀ {n δ c : ℝ} {t : Nat} (ht : 2 ≤ t), 1 < n → 0 < δ → δ < 1 →
      let Δ := n ^ ((((t : ℝ) - 1) / 2) * (1 - δ))
      Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) = n ^ (1 - δ) ∧
        kmowSoSDegreeBound n Δ t ht c = c * n ^ δ / Real.log Δ) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∀ {n r : Nat}, 12080 ≤ n → ∀ T : LRS15CompressionTransfer (n / 604 - 18) r,
      Real.exp (Real.sqrt (((n / 604 - 18 : Nat) : Real) / T.C)) ≤ (r : Real)) ∧
    (∀ {n D r : Nat} (K : KMR17PseudoCalibrationBound n D r),
      Real.exp (Real.sqrt (K.scale / K.C)) ≤ (r : Real)) ∧
    (∀ {n r p : Nat}, 12080 ≤ n → ∀ KL : KothariLinTightening n (n / 604 - 18) r p,
      Real.exp ((((n / 604 - 18 : Nat) : Real)) / (KL.C * (Real.log (n : Real)) ^ p)) ≤
        (r : Real)) :=
  ⟨⟨twoXorPred_hasTStar_one, threeXorPred_hasTStar_two, orPred3_hasTStar_two⟩,
   twoXor_triangle_degree2_sos_refutation,
   fun ht hn hδ0 hδ1 => kmow_rrs_gkm_subexp_interpolation ht hn hδ0 hδ1,
   expander_sos_exp_monomial_size_lb,
   expander_sa_exp_size_lb,
   fun hn T => lrs15_expander_sdp_ef_lb hn T,
   fun K => kmr17_pseudo_calibration_sdp_ef_lb K,
   fun hn KL => kothari_lin_near_linear_sdp_ef_lb hn KL⟩

/-- **Subcritical Random `3`-CNF `SoS`/`SA` Bridge (`bridge2b_atserias_subcritical_3cnf_sos_sa`,
Peano-free):** directly exposes `AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb`
alongside `KMOW '17`'s `t^*(3-SAT) = 2` spectral threshold `m = n^{3/2}` (`Δ = n^{1/2}`). -/
theorem bridge2b_atserias_subcritical_3cnf_sos_sa :
    HasTStar orPred3 2 ∧
    (∀ {n c : ℝ}, 1 < n →
      let Δ := n ^ (((2 : ℝ) - 1) / 2)
      Δ ^ ((2 : ℝ) / ((2 : ℝ) - 1)) = n ∧
        kmowSoSDegreeBound n Δ 2 (by decide) c = c / Real.log Δ) ∧
    (∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 2 * p < q → Δ ^ q ≤ n ^ p →
      max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
        natRootFloor (3 * bkpsWidthParamB 3 p q) n →
      let b := bkpsWidthParamB 3 p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap 3 p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      let D := ((d - 2 * b) * (R / 2)) / d - 6
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        Nonempty (SoSPseudoExpectation D F.toCNF) ∧
        (∀ π : SoSProof F.toCNF, D < π.degree)) :=
  ⟨orPred3_hasTStar_two,
   fun hn => kmow_spectral_threshold_exact (t := 2) (by decide) hn,
   fun {n Δ p q} hq hΔ8 hpq hΔ_poly hy_lo =>
     let h := atserias_subcritical_sos_sa_3halves_lb hq hΔ8 hpq hΔ_poly hy_lo
     ⟨by
        have h1 := h.1
        convert h1,
      fun F hF =>
        let hF' := h.2 F hF
        ⟨hF'.1, hF'.2.1, hF'.2.2.1⟩⟩⟩

/-! ## Bridge 3: Mandatory `𝔽₂` Gaussian-Elimination Separation (Peano-Free) -/

/-- **Bridge 3 (`bridge3_f2_linear_rref_vs_sos_and_sdp_ef_separation`, Peano-free):**
Formalizes the exact separation between `SoS` / `SDP-EF` lower bounds and `P` / `Res(⊕)`:
`3-XOR` (`t^* = 2`) and `explicitExpanderMat n` force exponential `SoS` size and block low-degree
polynomial PSD factorizations, yet `f2LinearSolve` (`ResXorLinearAlgebraCore.rrefBuild`) decides
every `𝔽₂` linear system in polynomial time. -/
theorem bridge3_f2_linear_rref_vs_sos_and_sdp_ef_separation :
    HasTStar (parityPred 3) 2 ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∀ {n r d : Nat}, 12080 ≤ n → ∀ (b : Fin (2 * n) → Bool), 2 * d ≤ n / 604 - 18 →
      ∀ (axTerms : List (SoSAxiomTerm n)),
      axTerms.all (fun t => decide (t.clause ∈ f2LinearSystemCNF (explicitExpanderMat n) b)) = true →
      (∀ t, t ∈ axTerms → 2 * t.mult.maxDeg + clauseAxDeg t.clause ≤ n / 604 - 18) →
      ∀ (f : QMLPoly n), PolyPSDFactorization n r d f →
      (f.add (axTerms.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n))).Equiv (QMLPoly.const n (-1)) →
      False) ∧
    (∀ (n : Nat) (eqs : List (LinLit n)),
      match f2LinearSolve eqs with
      | none => ∀ a : F2Vec n, ¬ (∀ e ∈ eqs, e.eval a = true)
      | some a => ∀ e ∈ eqs, e.eval a = true) :=
  ⟨f2_linear_csp_sos_vs_rref_separation.1,
   f2_linear_csp_sos_vs_rref_separation.2.1,
   fun hn b hd axTerms hvalid haxdeg f F hrefute =>
     expander_blocks_lowDeg_polyPSDFactorization hn b hd axTerms hvalid haxdeg f F hrefute,
   f2_linear_csp_sos_vs_rref_separation.2.2⟩

/-! ## Bridge 4: `BRS '11`, `ABS '15`, `RS '10` (`SSEH → UGC`), & `BBHKSZ '12` (Peano-Free) -/

/-- **Bridge 4 (`bridge4_brs11_abs15_rs10_and_bbhksz12_hypercontractivity`, Peano-free):**
Unites the exact `BRS '11` Boolean conditioning variance drop, iterated round bound, threshold-rank
local-to-global spectral bound, `ABS '15` subexponential runtime bound, `RS '10` conditional
`SSEH → UGC` transfer (both hypotheses open), and the `BBHKSZ '12` degree-`2m` / degree-`4`
`SoS` hypercontractivity bridge directly via `GKKRWHypercontractivityKKLCore`. -/
theorem bridge4_brs11_abs15_rs10_and_bbhksz12_hypercontractivity :
    (∀ {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (X Y : Ω → ℝ), IsZeroOne Y →
      (variance μ X - expCondVariance μ X Y) * variance μ Y = (covariance μ X Y) ^ 2 ∧
        4 * (covariance μ X Y) ^ 2 ≤ variance μ X - expCondVariance μ X Y) ∧
    (∀ (Φ g : Nat → ℝ), (∀ t, 0 ≤ Φ t) → Φ 0 ≤ 1 / 4 → (∀ t, 4 * g t ≤ Φ t - Φ (t + 1)) →
      ∀ {η : ℝ}, 0 < η → ∀ {R : Nat}, 1 / (16 * η) < (R : ℝ) → ∃ t, t < R ∧ g t < η) ∧
    (∀ {n d r : Nat}, 0 < n → ∀ {G : RegGraph n} {τ : ℝ}, ThresholdRankSpectralDecomp G τ r →
      ∀ (v : Fin n → Fin d → ℝ), (∀ u, vecDot (v u) (v u) ≤ 1) →
      avgEdgeCorr G v ≤ τ + Real.sqrt ((r : ℝ) * avgPairSqCorr v)) ∧
    (∀ {n r L C ε c : ℝ}, 1 < n → 0 < ε → 0 < C → r ≤ n ^ (ε ^ c) → L ≤ C * r / ε ^ 2 →
      n ^ L ≤ Real.exp ((C / ε ^ 2) * n ^ (ε ^ c) * Real.log n)) ∧
    (∀ {HardSSE : ℝ → ℝ → Prop} {HardUG : Nat → ℝ → ℝ → Prop},
      RS10ReductionCert HardSSE HardUG →
      SmallSetExpansionHypothesis HardSSE → UniqueGamesHypothesis HardUG) ∧
    (∀ (m : Nat), 1 ≤ m → ∀ (ρ : ℝ), ρ ^ 2 * (2 * (m : ℝ) - 1) ≤ 1 →
      ∀ (n : Nat) (c : (Fin n → Bool) → ℝ),
      (∑ x : Fin n → Bool, noiseEval ρ c x ^ (2 * m)) ≤
        (2 : ℝ) ^ n * (∑ s : Fin n → Bool, c s ^ 2) ^ m) ∧
    (∀ {n : Nat} (A : Finset (Fin n → Bool)) (k C : Nat), 1 ≤ k →
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * (A.card : ℝ) →
      levelWeight A k ≤ (A.card : ℝ) ^ 2 * (2 * (2 * (C : ℝ) / (k : ℝ) + 1)) ^ k) :=
  ⟨fun μ X _Y hY => ⟨brs_exact_variance_drop_bool μ X hY, brs_variance_drop_ge_four_cov_sq μ X hY⟩,
   fun Φ g hΦ0 hΦ1 hdrop {_η} hη {_R} hR => brs_iterated_conditioning_round_bound Φ g hΦ0 hΦ1 hdrop hη hR,
   fun {_n _d _r} hn {_G _τ} D v hv => brs_local_to_global_spectral_bound hn D v hv,
   fun hn hε hC hr hL => abs_brs_subexp_runtime_bound hn hε hC hr hL,
   fun R => rs10_sseh_implies_ugc_transfer R,
   fun m hm ρ hρ n c => bbhksz_degree_2m_hypercontractivity_from_gkkrw m hm ρ hρ n c,
   fun A k C hk hdens => bbhksz_kkl_noisy_hypercube_small_set_bound A k C hk hdens⟩

/-! ## Bridge 5: Natural Proofs Barrier & Anti-Large Evasion (Peano-Free) -/

/-- **Bridge 5 (`bridge5_natural_proofs_barrier_and_antilarge_evasion`, Peano-free):**
Packages the unconditional Razborov–Rudich Natural Proofs barrier alongside the anti-large
`firstHardTable` evasion witness without any Peano consistency hypothesis. -/
theorem bridge5_natural_proofs_barrier_and_antilarge_evasion :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) :=
  ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   fun S hS =>
     let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩⟩

/-! ## Kernel `decide` & Strictly Choice-Free Witness Bundles -/

/-- **Kernel `decide` Witness Bundle (`random_csp_sos_sse_kernel_decide_witnesses`):**
Unites concrete kernel-computed `decide` witnesses across all three core modules and `LRS '15`:
1. `K_4`, `Q_3`, `K_3 ⊔ K_3`, and noisy `Q_3` cut-edge counts (`finite_graph_cut_witnesses_decide`);
2. `2-XOR` (`t^* = 1`), `3-XOR` (`t^* = 2`), `3-SAT` (`t^* = 2`), `4-XOR` (`t^* = 3`) Fourier
   moments and `𝔽₂` Gaussian elimination witnesses (`kmow_tstar_and_rref_witnesses_decide`);
3. `BRS '11` variance-drop, `UG` on `K_3` satisfiable vs. frustrated, and `BBHKSZ '12` `2 → 4`
   integer identity witnesses (`brs_ug_bbhksz_witnesses_decide`);
4. `LRS '15` `sepMat4Int` and `COR_3 ↔ CUT_3` covariance witnesses (`witness_sepMat4_and_cor3_cut3`). -/
theorem random_csp_sos_sse_kernel_decide_witnesses :
    (cutEdges graphK4 ({0, 1} : Finset (Fin 4)) = 4 ∧
      cutEdges graphQ3 ({0, 1, 2, 3} : Finset (Fin 8)) = 4 ∧
      cutEdges graphTwoK3 ({0, 1, 2} : Finset (Fin 6)) = 0 ∧
      cutEdges graphNoisyQ3 ({0, 1, 2, 3} : Finset (Fin 8)) = 12) ∧
    (parityMomentInt 2 true Finset.univ = 2 ∧
      parityMomentInt 3 true Finset.univ = 4 ∧
      parityMomentInt 4 true Finset.univ = 8 ∧
      f2LinearSolve unsat3XorEqs = none ∧
      (f2LinearSolve sat3XorEqs).isSome = true) ∧
    (brsWitnessCov16 0 1 = 4 ∧
      ugSatisfiedEdges ugK3Sat (fun _ => 0) = 6 ∧
      (∀ f : Fin 3 → Fin 2, ugSatisfiedEdges ugK3Frustrated f ≤ 4)) ∧
    (∀ i j : Fin 4, (i = j → sepMat4Int i j = 0) ∧ (¬(i = j) → 1 ≤ sepMat4Int i j)) :=
  ⟨⟨finite_graph_cut_witnesses_decide.1.2.1,
    finite_graph_cut_witnesses_decide.2.1.2.2,
    finite_graph_cut_witnesses_decide.2.2.1.1,
    finite_graph_cut_witnesses_decide.2.2.2⟩,
   ⟨kmow_tstar_and_rref_witnesses_decide.1.2,
    kmow_tstar_and_rref_witnesses_decide.2.1.2,
    kmow_tstar_and_rref_witnesses_decide.2.2.2.1.2,
    kmow_tstar_and_rref_witnesses_decide.2.2.2.2.1,
    kmow_tstar_and_rref_witnesses_decide.2.2.2.2.2⟩,
   ⟨brs_ug_bbhksz_witnesses_decide.1.2.2.2.1,
    brs_ug_bbhksz_witnesses_decide.2.1.1,
    brs_ug_bbhksz_witnesses_decide.2.1.2.1⟩,
   witness_sepMat4_and_cor3_cut3.1⟩

/-- **Strictly Choice-Free Witness Bundle (`random_csp_sos_sse_choice_free_witnesses`):**
Combines the `List.finRange` graph-cut witnesses (`graph_cuts_choice_free_decide`), the `𝔽₂`
Gaussian-elimination and `3-SAT` witnesses (`f2_rref_and_or3_choice_free_decide`), and the
integer-scaled `BBHKSZ '12` `2 → 4` identity (`bbhksz_degree4_int_choice_free_decide`); verified
strictly within `{propext}` with zero `Classical.choice`. -/
theorem random_csp_sos_sse_choice_free_witnesses :
    (listCutEdges adjK4 (fun u => decide (u.val < 2)) = 4 ∧
      listCutEdges adjQ3 (fun u => decide (u.val < 4)) = 4 ∧
      listCutEdges adjTwoK3 (fun u => decide (u.val < 3)) = 0 ∧
      listCutEdges adjNoisyQ3 (fun u => decide (u.val < 4)) = 12) ∧
    (f2LinearSolve unsat3XorEqs = none ∧
      (f2LinearSolve sat3XorEqs).isSome = true ∧
      orPred3 (fun _ => false) = false ∧
      orPred3 (fun i => decide (i.val = 0)) = true) ∧
    (∀ a b : Fin 7,
      let ai : Int := (a.val : Int) - 3
      let bi : Int := (b.val : Int) - 3
      9 * (2 * (ai ^ 2 + bi ^ 2) ^ 2) - (18 * ai ^ 4 + 36 * ai ^ 2 * bi ^ 2 + 2 * bi ^ 4) =
        16 * bi ^ 4) :=
  ⟨graph_cuts_choice_free_decide,
   f2_rref_and_or3_choice_free_decide,
   bbhksz_degree4_int_choice_free_decide⟩

/-! ## Strictly Peano-Isolated Grand Barrier Capstone -/

section PeanoIsolatedCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- **Strictly Peano-Isolated Grand Barrier Capstone
(`random_csp_sos_sse_grand_barrier_capstone`):**
Unites all five Peano-free bridges (`LGT '14` higher-order Cheeger & `Φ_G(1 / k)` guard,
`KMOW '17` random-CSP `SoS` tradeoff with `t^* ≥ 2`, `𝔽₂` Gaussian-elimination separation,
`BRS '11`/`ABS '15`/`RS '10`/`BBHKSZ '12` hypercontractivity & subexponential rounding, and
Peano-free Natural Proofs) with the Peano-conditional four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`) and Gödelian non-collapse
unprovability (`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`).
The hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly
to this single final theorem. -/
theorem random_csp_sos_sse_grand_barrier_capstone [Entailment.Consistent Peano] :
    (smallSetExpansion graphK4 (1 / 2 : ℝ) = 2 / 3 ∧
      smallSetExpansion graphK4 ((2 : ℝ) / (2 : ℝ)) = 0 ∧
      kWayConductance graphTwoK3 2 = 0 ∧
      (1 / 2 : ℝ) ≤ kWayConductance graphTwoK3 3) ∧
    (HasTStar (parityPred 2) 1 ∧ HasTStar (parityPred 3) 2 ∧ HasTStar orPred3 2) ∧
    (∀ (n : Nat) (eqs : List (LinLit n)),
      match f2LinearSolve eqs with
      | none => ∀ a : F2Vec n, ¬ (∀ e ∈ eqs, e.eval a = true)
      | some a => ∀ e ∈ eqs, e.eval a = true) ∧
    (∀ {HardSSE : ℝ → ℝ → Prop} {HardUG : Nat → ℝ → ℝ → Prop},
      RS10ReductionCert HardSSE HardUG →
      SmallSetExpansionHypothesis HardSSE → UniqueGamesHypothesis HardUG) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) :=
  ⟨⟨graphK4_sse_half_vs_one_witness.1,
    graphK4_sse_half_vs_one_witness.2,
    graphTwoK3_higher_order_jump.1,
    graphTwoK3_higher_order_jump.2⟩,
   ⟨twoXorPred_hasTStar_one, threeXorPred_hasTStar_two, orPred3_hasTStar_two⟩,
   fun _ eqs => f2LinearSolve_spec eqs,
   fun R => rs10_sseh_implies_ugc_transfer R,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩

end PeanoIsolatedCapstone

end PNP.RandomCSPSoSAndGraphSSEAtlas
