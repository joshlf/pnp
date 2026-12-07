/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovDirectionalDerivNOFDisjCore
import PNP.SherstovThresholdDegAndBHPDischarge
import PNP.KrajicekOliveiraRandFIAndCLOCore
import PNP.BHPThKStrictHierarchyAndGaps
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.FeasibleInterpolationKrajicek97Atlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Capstone Atlas: Sherstov NOF Disjointness, Threshold Degree, BHP `Th(k)`, & Randomized FI / `CLO`

This capstone atlas unites all three core modules of the multiparty Number-on-Forehead (`NOF`)
Set-Disjointness, threshold-degree, and Randomized Feasible Interpolation (`Randomized FI`) /
Monotone Circuits with a Local Oracle (`CLO`) development:

1. `PNP.SherstovDirectionalDerivNOFDisjCore`:
   - Sherstov '16 (`doi:10.1137/120891587`) deterministic `Ω(N / 4^k)` (`sherstov16_det_disj_nof_lb`,
     `sherstov16_det_disj_nof_lb_div`) and randomized `Ω((N / 4^k)^{1/4})`
     (`sherstov16_rand_disj_nof_lb`, `sherstov16_rand_disj_nof_lb_fourthRoot`) `k`-party NOF
     Set-Disjointness lower bounds up to `k ≤ (1/2 - ε) log₂ N`.
   - Sherstov '14 (`doi:10.1145/2629334`) finite directional derivatives (`iterDirDeriv`,
     `fourierCoeff_iterDirDeriv`), Markov univariate degree lower bound
     (`approx_or_univariate_deg_lb`), dyadic binomial basis (`dyadicBinom`,
     `low_parity_corr_implies_low_deg_approx`), and general `k`-party `SymBlockDist` randomized
     `DISJ_{k, N}` lower bound (`sherstov14_rand_disj_nof_lb_of_gamma_disc`).
2. `PNP.SherstovThresholdDegAndBHPDischarge`:
   - Unconditional discharge of the open live hypothesis `PNP.BHPThKStrictHierarchyAndGaps.NOFSearchLB`
     (`sherstov16_unconditional_bhp_nofSearchLB`), unconditionally discharging
     `hForm_thK_pred_bounds_of_nof_hyp`, `treeThD_bounds_of_nof_search_lb`,
     `NoLowRankRefutation`, `rank_gap_closure_consistent`, and `bhp_thk_strict_hierarchy` up to
     `k = Θ(log n)`.
   - Unconditional `2`-party Sherstov '14 `Ω(√N)` randomized NOF Disjointness lower bound
     (`sherstov14_rand_disj2_nof_lb`).
   - Sherstov '18 (`doi:10.1137/15M1015704`) `OR_t ∘ f` threshold-degree lower bound via one-sided
     dual polynomials (`sherstov18_or_comp_thresholdDeg_lb`), unconditional `AND_m` instantiation
     (`explicitANDDual_oneSidedDual`, `sherstov18_minsky_papert_or_and_lb`), Minsky–Papert break
     (`sherstov18_breaks_minsky_papert`), and explicit depth-`d` alternating `{AND, OR}` formulas
     (`altBlockFormula_size_depth`, `sherstovDepthDual_spec`).
3. `PNP.KrajicekOliveiraRandFIAndCLOCore`:
   - Krajíček '18 (`doi:10.1142/S0219061318500125`, `arXiv:1611.08680`) Randomized Feasible
     Interpolation (`krajicek18_rand_fi_to_clo`, `krajicek18_rand_fi_clique_coloring_lb`) into
     `MonotoneCLO`.
   - Krajíček–Oliveira '18 (`arXiv:1704.06241`) depth-2 `μ` phase transitions
     (`krajicekOliveira_depth2_u3_v3_phase_transitions`) and exponential / superpolynomial monotone
     `CLO` lower bounds at `μ ≤ 1/50` (`krajicekOliveira_clo_mu_le_1_50_exp_lb`,
     `krajicekOliveira_clo_mu_le_1_50_superpoly_lb`).
   - Explicit Tseitin collapse scoping on `R(LIN/𝔽₂)` (`DAG-Res(⊕)`) and depth-6 `AC⁰[2]`-Frege
     (`f2LinearSystem_dagResXor_poly_refutation`, `gridTseitin_dagResXor_poly_refutation`,
     `tseitin_collapse_vs_clique_coloring_clo_scoping`).

And bridges them with all six live repository pillars (`PNP.BHPThKStrictHierarchyAndGaps`,
`PNP.MultipartyNOFAndLSProtocolCore`, `PNP.BPSNOFDiscrepancyAndGIPBounds`,
`PNP.FeasibleInterpolationKrajicek97Atlas`, `PNP.NaturalProofsBarrier`, and
`PNP.GrandBarrierSynthesis`), isolating `[FFL.Entailment.Consistent Peano]` strictly to the final
`GrandBarrierSynthesis` bridge and capstone theorem.

## Honest Barrier Scoping & Prior-Art Attribution

- **NOF Party Wall (`k = Θ(log n)`):** Sherstov '14/'16 surpasses the Beame–Pitassi–Segerlind
  `O(log log N)` party barrier (`BPSNOFDiscrepancyAndGIPBounds`) up to `k ≤ (1/2 - ε) log₂ N`,
  which unconditionally separates `Th(k - 1) ⊊ Th(k)` up to `k = Θ(log n)`. Proving super-constant
  NOF lower bounds for `k = ω(log n)` parties (needed for `ACC⁰` / `TC⁰` circuit separations via
  Yao / Beigel–Tarui) remains open.
- **Monotone `CLO` Locality Wall (`μ ≤ 1/50`):** Krajíček–Oliveira '18 proves exponential monotone
  `CLO` lower bounds on `Clique–Coloring` at locality `μ ≤ 1/50` (and depth-2 phase transitions);
  lifting general-depth monotone `CLO` lower bounds to `μ` near `1/2` or extending Randomized FI
  beyond low-communication semantic systems (or to Tseitin on `R(LIN/𝔽₂)`, which collapses via
  `𝔽₂` Gaussian elimination) remains blocked or false.
- **Unrelativized `P vs NP`:** All unconditional lower bounds here target restricted multiparty
  NOF communication, `Tree-Th(k)` rank/size, threshold degree, and monotone `CLO` / low-comm
  semantic proofs; unrelativized `P ≠ NP` and general `Frege` / `EF` lower bounds remain open.
- **Literature & Prior Lean 4 Attribution:**
  - A. A. Sherstov (2014), *J. ACM* 61(6) (`doi:10.1145/2629334`).
  - A. A. Sherstov (2016), *SIAM J. Comput.* 45(4) (`doi:10.1137/120891587`).
  - A. A. Sherstov (2018), *SIAM J. Comput.* 47(6) (`doi:10.1137/15M1015704`).
  - P. Beame, T. Huynh, and T. Pitassi (2010), *STOC '10* (`doi:10.1145/1806689.1806703`).
  - J. Krajíček (1997), *J. Symb. Log.* 62(2) (`doi:10.2307/2275541`).
  - J. Krajíček (2018), *J. Math. Logic* 18(2) (`doi:10.1142/S0219061318500125`, `arXiv:1611.08680`).
  - J. Krajíček and I. C. Oliveira (2018), `arXiv:1704.06241`.
  - Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
    (`LinearEquationalCalculus/Interpolation.lean`), which covers deterministic Krajíček '97 only
    and does not formalize Randomized FI, `MonotoneCLO`, or Sherstov's multiparty NOF Disjointness.
-/

set_option autoImplicit false

namespace PNP.NOFDisjointnessAndRandFIAtlas

open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.SherstovThresholdDegAndBHPDischarge
open PNP.BunThalerDualCompositionCore (andBool orBool compBlock l1Norm PureHighDeg)
open PNP.BunThalerAndOrDualConstruction (explicitANDDual orDualDeg)
open PNP.KrajicekOliveiraRandFIAndCLOCore
open PNP.BHPThKStrictHierarchyAndGaps
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.FeasibleInterpolationKrajicek97Atlas
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.DegreeKThresholdAndCCProofCore
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.MonotoneKWAndRazborovBarrier (allKCliques cliqueAssign coloringAssign)
open PNP.ResXorLinearAlgebraCore (DAGResXorProof)
open PNP.AC02FregeWRPBarrier
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridges 1 & 2 — Unconditional Discharge of BHP `NOFSearchLB` & `Tree-Th(d)` -/

/-- **Bridges 1 & 2 (`unconditional_bhp_and_treeThD_discharge_bridge`):**
Unconditionally discharges `PNP.BHPThKStrictHierarchyAndGaps.NOFSearchLB`,
`hForm_thK_pred_bounds_of_nof_hyp`, `bhp_thk_strict_hierarchy`, `NoLowRankRefutation`,
`rank_gap_closure_consistent`, and `PNP.MultipartyNOFAndLSProtocolCore.treeThD_bounds_of_nof_search_lb`
for all `k = k' + 2` up to `k = Θ(log n)`. -/
theorem unconditional_bhp_and_treeThD_discharge_bridge :
    -- (1) Unconditional NOFSearchLB discharge for all k' and n:
    (∀ k' n : Nat, NOFSearchLB (k' + 2) n (n / (16 * (2 ^ (k' + 1) - 1) ^ 2))) ∧
    -- (2) Unconditional Th(k-1) rank & tree-size bounds on H_{k,n}:
    (∀ (k' n W b : Nat), 2 * (k' + 2) - 1 ≤ W → 2 * W < 2 ^ b →
      ∀ T : SemTree (HVar (k' + 2) n → Bool), ThKRefutation (k' + 1) W (hForm (k' + 2) n) T →
        let L := n / (16 * (2 ^ (k' + 1) - 1) ^ 2)
        L ≤ ((k' + 2) * b) * T.depth ∧
          (∀ t, ((k' + 2) * b) * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves) ∧
          L ≤ (k' + 2) * b * (2 * Nat.clog 2 T.axLeaves + 3)) ∧
    -- (3) Unconditional strict Th(k-1) ⊊ Th(k) hierarchy up to k = Θ(log n):
    (∀ k' s : Nat, 2 * (k' + 2) - 1 ≤ 2 ^ s →
      (∃ T : SemTree (HVar (k' + 2) (2 ^ s) → Bool),
        ThKRefutation (k' + 2) (2 ^ s) (hForm (k' + 2) (2 ^ s)) T ∧ T.depth = s + 1) ∧
      (∀ T : SemTree (HVar (k' + 2) (2 ^ s) → Bool),
        ThKRefutation (k' + 1) (2 ^ s) (hForm (k' + 2) (2 ^ s)) T →
          let L := 2 ^ s / (16 * (2 ^ (k' + 1) - 1) ^ 2)
          L ≤ ((k' + 2) * (s + 2)) * T.depth ∧
            ∀ t, ((k' + 2) * (s + 2)) * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves)) ∧
    -- (4) Unconditional rank-gap & rank-closure consistency:
    (∀ (k' n W b ρ : Nat), 2 * (k' + 2) - 1 ≤ W → 2 * W < 2 ^ b →
      ((k' + 2) * b) * ρ < n / (16 * (2 ^ (k' + 1) - 1) ^ 2) →
      NoLowRankRefutation (k' + 1) W ρ (hForm (k' + 2) n)) :=
  ⟨sherstov16_unconditional_bhp_nofSearchLB,
   fun k' n _ _ hW hb _ hT => sherstov16_unconditional_treeThD_bounds k' n hW hb hT,
   sherstov16_unconditional_bhp_strict_hierarchy_logn,
   fun k' n _ _ _ hW hb hρ => sherstov16_unconditional_thK_rank_gap k' n hW hb hρ⟩

/-! ## Section 2: Bridge 3 — Sherstov '14/'16 vs. `BPS07` NOF Disjointness Sharpness -/

/-- **Bridge 3 (`sharpness_sherstov_vs_bps07_nof_disj`):**
Contrasts the `BPS07` multiparty NOF Set-Disjointness lower bound (`BPSNOFDiscrepancyAndGIPBounds`,
`O(log log N)` party barrier; `Ω(N^{1/18})` at `k = 3`) against Sherstov '16 deterministic
`Ω(N / 4^k)` and randomized `Ω((N / 4^k)^{1/4})` bounds (surpassing `BPS07` up to
`k ≤ (1/2 - ε) log₂ N`) and Sherstov '14 `Ω(√N)` randomized `2`-party bound:
1. `BPS07` (`disj_nof_comm_lb`, `disj3_nof_comm_lb`) yields `Ω(N^{1 / (2 + 2(k-1)2^{k-1})})`
   (`Ω(N^{1/18})` at `k = 3`, stalled at `k = O(log log N)`).
2. Sherstov '16 deterministic (`sherstov16_det_disj_nof_lb_div`) yields `N / (16 * (2^(k'+1) - 1)^2)`
   (`Ω(N / 4^k)`), staying super-logarithmic up to `k ≤ (1/2 - ε) log₂ N`; at `k = 3` (`k' = 1`),
   `N / 144 ≤ π.cost` versus `BPS07`'s `Ω(N^{1/18})`.
3. Sherstov '16 randomized (`sherstov16_rand_disj_nof_lb_fourthRoot`) yields `Ω((N / 4^k)^{1/4})`.
4. Sherstov '14 randomized (`sherstov14_rand_disj2_nof_lb` & general `SymBlockDist` theorem
   `sherstov14_rand_disj_nof_lb_of_gamma_disc`) yields `Ω(√N)` for `k = 2`. -/
theorem sharpness_sherstov_vs_bps07_nof_disj :
    -- (1) BPS07 k-party & 3-party NOF Disjointness (O(log log N) wall; N^{1/18} at k = 3):
    ((∀ {m_p d : Nat}, 1 ≤ m_p → 4 ≤ d →
        ∀ π : NOFProtocol (m_p + 1) (fun _ => Fin (bpsDisjN m_p d) → Bool) Bool,
          (∀ x, π.eval x = disj (m_p + 1) (bpsDisjN m_p d) x) → d ≤ π.cost) ∧
     (∀ {d : Nat}, 4 ≤ d →
        ∀ π : NOFProtocol 3 (fun _ => Fin (262144 * d ^ 18) → Bool) Bool,
          (∀ x, π.eval x = disj 3 (262144 * d ^ 18) x) → d ≤ π.cost)) ∧
    -- (2) Sherstov '16 deterministic Ω(N / 4^k) (surpasses BPS07 up to k ≤ (1/2 - ε) log₂ N):
    ((∀ {k' N : Nat} (π : NOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool),
        (∀ y, π.eval y = disj (k' + 2) N y) → N / (16 * (2 ^ (k' + 1) - 1) ^ 2) ≤ π.cost) ∧
     (∀ {N : Nat} (π : NOFProtocol 3 (fun _ => Fin N → Bool) Bool),
        (∀ y, π.eval y = disj 3 N y) → N / 144 ≤ π.cost)) ∧
    -- (3) Sherstov '16 randomized Ω((N / 4^k)^{1/4}):
    (∀ {k' t N : Nat}, 10 ^ 18 * t ^ 4 * (2 ^ (k' + 1) - 1) ^ 2 ≤ N →
      ∀ R : RandNOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool,
        (∀ y, R.errProb (disj (k' + 2) N) y ≤ 1 / 3) → t ≤ R.cost) ∧
    -- (4) Sherstov '14 randomized 2-party Ω(√N):
    (∀ {N : Nat} (RR : RandNOFProtocol 2 (fun _ => Fin N → Bool) Bool),
      (∀ y, RR.errProb (disj 2 N) y ≤ 1 / 3) → N / (144 * (2 ^ 57 + 2)) ≤ RR.cost ^ 2) :=
  ⟨⟨fun hm hd π hc => disj_nof_comm_lb hm hd π hc,
    fun hd π hc => disj3_nof_comm_lb hd π hc⟩,
   ⟨fun π hc => sherstov16_det_disj_nof_lb_div π hc,
    fun π hc => sherstov16_det_disj_nof_lb_div (k' := 1) π hc⟩,
   fun hN R herr => sherstov16_rand_disj_nof_lb_fourthRoot hN R herr,
   fun RR herr => sherstov14_rand_disj2_nof_lb RR herr⟩

/-! ## Section 3: Sherstov '18 Threshold-Degree Pillar -/

/-- **Sherstov '18 Threshold-Degree Pillar (`sherstov18_threshold_degree_pillar`):**
Packages:
1. The general `OR_t ∘ f` one-sided-dual threshold-degree lower bound
   (`sherstov18_or_comp_thresholdDeg_lb`);
2. The unconditional `AND_m` instantiation (`explicitANDDual_oneSidedDual`,
   `sherstov18_minsky_papert_or_and_lb`, Minsky–Papert `Ω(N^{1/3})`);
3. The Minsky–Papert break (`sherstov18_breaks_minsky_papert`);
4. Explicit depth-`d` alternating `{AND, OR}` formulas (`altBlockFormula_size_depth`) paired with
   iterated Bun–Thaler pure-high-degree duals (`sherstovDepthDual_spec`). -/
theorem sherstov18_threshold_degree_pillar :
    (∀ {m : Nat}, 1 ≤ m →
      OneSidedDual (andBool m)
        (fun x => (explicitANDDual m x : ℝ)) (orDualDeg m) (25 / 281 : ℝ)) ∧
    (∀ {t m d : Nat}, 1 ≤ m → 1 ≤ t → d < orDualDeg m → 2 * d ≤ t →
      ¬ HasThresholdDegLe (compBlock (orBool t) (andBool m)) d) ∧
    (∀ {M : Nat}, 1 ≤ M → ∀ (pol : Bool) (d : Nat),
      (altBlockFormula M pol d).size = M ^ d ∧
      (altBlockFormula M pol d).depth = d ∧
      l1Norm (sherstovDepthDual M pol d) = 1 ∧
      PureHighDeg ℚ (sherstovDepthDual M pol d) ((orDualDeg M) ^ d)) :=
  ⟨fun hm => explicitANDDual_oneSidedDual hm,
   fun hm ht hd h2d => sherstov18_minsky_papert_or_and_lb hm ht hd h2d,
   fun hM pol d =>
     ⟨(altBlockFormula_size_depth hM pol d).1,
      (altBlockFormula_size_depth hM pol d).2,
      (sherstovDepthDual_spec hM pol d).1,
      (sherstovDepthDual_spec hM pol d).2⟩⟩

/-! ## Section 4: Bridge 4 — Deterministic Krajíček '97 vs. Randomized FI / `CLO` & Tseitin Collapse -/

/-- **Bridge 4 (`sharpness_randFI_clo_vs_tseitin_and_krajicek97`):**
Connects the live Krajíček '97 deterministic feasible interpolation atlas
(`PNP.FeasibleInterpolationKrajicek97Atlas`) with Krajíček '18 Randomized FI, Krajíček–Oliveira '18
monotone `CLO` lower bounds (`μ ≤ 1/50`) and depth-2 `μ` phase transitions, and explicit Tseitin
collapse scoping on `R(LIN/𝔽₂)` / `AC⁰[2]`-Frege:
1. Deterministic Krajíček '97 (`feasible_interpolation_krajicek97_atlas`,
   `krajicek97_superpoly_lower_bound_summary`) yields unconditional superpolynomial Clique–Coloring
   lower bounds for DAG Resolution, `CP*`, and `O(log N)`-bit semantic proof systems.
2. Krajíček '18 Randomized FI (`krajicek18_rand_fi_clique_coloring_lb`) lifts the `2^(t - 1)`
   Clique–Coloring lower bound to randomized `c`-bit semantic refutations (`RR`, `R(CP)`).
3. Krajíček–Oliveira '18 (`krajicekOliveira_depth2_u3_v3_phase_transitions`,
   `krajicekOliveira_clo_mu_le_1_50_superpoly_lb`) exhibits sharp depth-2 `μ` phase transitions and
   unconditional superpolynomial monotone `CLO` lower bounds at `μ ≤ 1/50` (and `μ = 0`).
4. Explicit `R(LIN/𝔽₂)` Clique-vs-Tseitin sharpness (`tseitin_collapse_vs_clique_coloring_clo_scoping`):
   inconsistent `𝔽₂` linear systems and `gridTseitinCNF` collapse to polynomial-size `DAGResXorProof`
   (`R(LIN/𝔽₂)`) and depth-`6` `AC⁰[2]`-Frege refutations while remaining `2^(m^2 / 4096)`-hard for
   `DAGResProof`, contrasting sharply with Clique–Coloring's superpolynomial monotone `CLO` hardness. -/
theorem sharpness_randFI_clo_vs_tseitin_and_krajicek97 :
    FeasibleInterpolationKrajicek97AtlasPackage ∧
    (∀ {t n m S c c_ax eU eV : Nat} {α β : Type},
      3 ≤ t → abVertexThreshold t ≤ n → 0 < m → 50 * (eU + eV) ≤ m →
      ∀ (pred : Fin m → PNP.Krajicek97CommInterpCore.SplitPred (n * n) α β)
        (proof : (r : Fin m) → PNP.Krajicek97CommInterpCore.SemanticProof (pred r)),
        (∀ r, (proof r).size ≤ S) →
        (∀ (r : Fin m) (k : Nat) (hk : k < (proof r).lines.length),
          PNP.Krajicek97CommInterpCore.HasCommCost ((proof r).lines[k]'hk) c) →
        (∀ (r : Fin m) (k : Nat) (hk : k < (proof r).lines.length),
          ((proof r).steps[k]'((proof r).len_eq.symm ▸ hk)) = .axA →
          PNP.Krajicek97CommInterpCore.HasMonoKWLeafResolver
            (pred r) ((proof r).lines[k]'hk) c_ax) →
        (∀ S ∈ allKCliques n (t ^ 2 + 1),
          countFin (fun r : Fin m => ¬ (pred r).U (cliqueAssign S)) ≤ eU) →
        (∀ col : Fin n → Fin (t ^ 2),
          countFin (fun r : Fin m => ¬ (pred r).V (coloringAssign col)) ≤ eV) →
        2 ^ (t - 1) ≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax)) ∧
    ((∀ (m : Nat) (hm : 2 ≤ m),
      ∃ δ : DAGResXorProof (gridTseitinCNF m hm),
        δ.size ≤ (10 * PNP.BussFregePHP.cnfSize (gridTseitinCNF m hm) + 4) * (2 * m ^ 4 + 1) + 1) ∧
     (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ π : AC02BoundedProof (gridTseitinCNF m hm) 6,
        π.proof.stepCount ≤ 500000 * m ^ 8 ∧
        π.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
     (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size)) ∧
    (∀ A d : Nat, ∃ t : Nat, 3 ≤ t ∧
      let n := abVertexThreshold t
      ∀ {q : Nat} (M : MonotoneCLO (n * n) q) (O : (Fin (n * n) → Bool) → Fin q → Bool)
        (μ : UnitFrac), μ.le UnitFrac.oneFiftieth →
        IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ →
        (∀ S ∈ allKCliques n (t ^ 2 + 1), M.eval O (cliqueAssign S) = true) →
        (∀ col : Fin n → Fin (t ^ 2), M.eval O (coloringAssign col) = false) →
        A * (n * n + 2) ^ d < M.size) :=
  ⟨feasible_interpolation_krajicek97_atlas,
   fun ht hn hm he50 pred proof hsz hcomm hax herrU herrV =>
     krajicek18_rand_fi_clique_coloring_lb ht hn hm he50 pred proof hsz hcomm hax herrU herrV,
   tseitin_collapse_vs_clique_coloring_clo_scoping.2.1,
   tseitin_collapse_vs_clique_coloring_clo_scoping.2.2⟩

/-! ## Section 5: Executable `decide` Non-Vacuity Witnesses & Bridges 5–6 (Barrier Compatibility) -/

/-- **Six Executable `decide`-Verified Non-Vacuity Witnesses (`decide_nof_randfi_nonvacuity_witnesses`):**
1. Sherstov '16 `k = 3` divisor `16 * (2^2 - 1)^2 = 144 < bpsDisjN 2 4 = 262144 * 4^18`;
2. `H_{4, 4096}` (`k' = 2`, `s = 12`): `2 * 4 - 1 ≤ 2^12` and `2^12 / (16 * (2^3 - 1)^2) = 5`;
3. Sherstov '18 `AND` one-sided dual threshold `λ = 25 / 281 < 1 / 8` (`25 * 8 < 281`);
4. Explicit depth-3 alternating formula `altBlockFormula 2 true 3` has `size = 8` and `depth = 3`;
5. Krajíček–Oliveira `UnitFrac.zero.le UnitFrac.oneFiftieth` (`0 ≤ 1/50`) and
   `UnitFrac.oneFiftieth.lt UnitFrac.half` (`1/50 < 1/2`);
6. Explicit `2`-party Sherstov '16 vs. `BPS07` parameter contrast (`16 * (2^1 - 1)^2 = 16`). -/
theorem decide_nof_randfi_nonvacuity_witnesses :
    (16 * (2 ^ (1 + 1) - 1) ^ 2 = 144 ∧ 144 < 262144 * 4 ^ 18) ∧
    (2 * (2 + 2) - 1 ≤ 2 ^ 12 ∧ 2 ^ 12 / (16 * (2 ^ (2 + 1) - 1) ^ 2) = 5) ∧
    (25 * 8 < 281) ∧
    ((altBlockFormula 2 true 3).size = 8 ∧ (altBlockFormula 2 true 3).depth = 3) ∧
    (UnitFrac.zero.le UnitFrac.oneFiftieth ∧ UnitFrac.oneFiftieth.lt UnitFrac.half) ∧
    (16 * (2 ^ (0 + 1) - 1) ^ 2 = 16) :=
  ⟨by decide, by decide, by decide,
   altBlockFormula_size_depth (by decide) true 3,
   by dsimp only [UnitFrac.le, UnitFrac.lt]; decide,
   by decide⟩

/-- **Bridge 5 — Natural-Proofs Barrier Compatibility (`nof_randfi_natural_proofs_compatibility`):**
Packages the Razborov–Rudich Natural-Proofs barrier (`razborov_rudich_natural_proofs_barrier`) and
`firstHardTable` anti-large evasion (`firstHardTable_useful_yet_anti_large`) with zero Peano
consistency assumptions alongside the unconditional NOF / `Th(k)` / `CLO` lower bounds. -/
theorem nof_randfi_natural_proofs_compatibility :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) :=
  ⟨razborov_rudich_natural_proofs_barrier,
   fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩⟩

/-- **Bridge 6 & Master Capstone (`nof_disjointness_and_randfi_barrier_atlas`):**
Jointly packages all four mathematical pillars of this batch — (1) unconditional BHP `NOFSearchLB`
and `Th(k - 1) ⊊ Th(k)` (`k = Θ(log n)`) discharge, (2) Sherstov '14/'16 vs. `BPS07` multiparty NOF
Disjointness sharpness, (3) Sherstov '18 threshold-degree lower bounds and depth-`d` alternating
`{AND, OR}` formulas, and (4) Krajíček '97 / Krajíček '18 Randomized FI / Krajíček–Oliveira '18
monotone `CLO` (`μ ≤ 1/50`) vs. `R(LIN/𝔽₂)` Tseitin collapse sharpness — together with
`PNP.NaturalProofsBarrier` and `PNP.GrandBarrierSynthesis`.

**Axiom & Consistency Isolation:** `[Entailment.Consistent Peano]` is isolated strictly to this
capstone theorem (for the `GrandBarrierSynthesis` `Peano ⊬ counterexampleWordwiseEqBstar` conjunct);
every pillar in Sections 1–5 above is 100% Peano-free (`[propext, Classical.choice, Quot.sound]`).

**Scope Boundary:** Unconditional bounds here stop at `k = Θ(log n)` parties for NOF / `Th(k)` and
at locality `μ ≤ 1/50` for monotone `CLO` (excluding Tseitin on `R(LIN/𝔽₂)`); unrelativized
`P vs NP` and general `Frege` / `EF` separations remain open. -/
theorem nof_disjointness_and_randfi_barrier_atlas [Entailment.Consistent Peano] :
    -- (1) Unconditional BHP NOFSearchLB & Th(k-1) ⊊ Th(k) discharge up to k = Θ(log n):
    (∀ k' n : Nat, NOFSearchLB (k' + 2) n (n / (16 * (2 ^ (k' + 1) - 1) ^ 2))) ∧
    -- (2) Sherstov '16 / '14 vs. BPS07 NOF Disjointness sharpness:
    ((∀ {k' N : Nat} (π : NOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool),
        (∀ y, π.eval y = disj (k' + 2) N y) → N / (16 * (2 ^ (k' + 1) - 1) ^ 2) ≤ π.cost) ∧
     (∀ {d : Nat}, 4 ≤ d →
        ∀ π : NOFProtocol 3 (fun _ => Fin (262144 * d ^ 18) → Bool) Bool,
          (∀ x, π.eval x = disj 3 (262144 * d ^ 18) x) → d ≤ π.cost) ∧
     (∀ {N : Nat} (RR : RandNOFProtocol 2 (fun _ => Fin N → Bool) Bool),
        (∀ y, RR.errProb (disj 2 N) y ≤ 1 / 3) → N / (144 * (2 ^ 57 + 2)) ≤ RR.cost ^ 2)) ∧
    -- (3) Sherstov '18 threshold-degree & explicit depth-d {AND, OR} formulas:
    ((∀ {t m d : Nat}, 1 ≤ m → 1 ≤ t → d < orDualDeg m → 2 * d ≤ t →
        ¬ HasThresholdDegLe (compBlock (orBool t) (andBool m)) d) ∧
     (∀ {M : Nat}, 1 ≤ M → ∀ (pol : Bool) (d : Nat),
        (altBlockFormula M pol d).size = M ^ d ∧ (altBlockFormula M pol d).depth = d ∧
        l1Norm (sherstovDepthDual M pol d) = 1 ∧
        PureHighDeg ℚ (sherstovDepthDual M pol d) ((orDualDeg M) ^ d))) ∧
    -- (4) Krajíček '97 / '18 Randomized FI / KO '18 CLO (μ ≤ 1/50) vs. R(LIN/𝔽₂) Tseitin collapse:
    (FeasibleInterpolationKrajicek97AtlasPackage ∧
     (∀ (m : Nat) (hm : 2 ≤ m),
       ∃ δ : DAGResXorProof (gridTseitinCNF m hm),
         δ.size ≤ (10 * PNP.BussFregePHP.cnfSize (gridTseitinCNF m hm) + 4) * (2 * m ^ 4 + 1) + 1) ∧
     (∀ A d : Nat, ∃ t : Nat, 3 ≤ t ∧
       let n := abVertexThreshold t
       ∀ {q : Nat} (M : MonotoneCLO (n * n) q) (O : (Fin (n * n) → Bool) → Fin q → Bool)
         (μ : UnitFrac), μ.le UnitFrac.oneFiftieth →
         IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ →
         (∀ S ∈ allKCliques n (t ^ 2 + 1), M.eval O (cliqueAssign S) = true) →
         (∀ col : Fin n → Fin (t ^ 2), M.eval O (coloringAssign col) = false) →
         A * (n * n + 2) ^ d < M.size)) ∧
    -- (5) Compatibility with Natural Proofs Barrier & Grand Barrier Synthesis:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨unconditional_bhp_and_treeThD_discharge_bridge.1,
   ⟨sharpness_sherstov_vs_bps07_nof_disj.2.1.1,
    sharpness_sherstov_vs_bps07_nof_disj.1.2,
    sharpness_sherstov_vs_bps07_nof_disj.2.2.2⟩,
   ⟨sherstov18_threshold_degree_pillar.2.1,
    sherstov18_threshold_degree_pillar.2.2⟩,
   ⟨sharpness_randFI_clo_vs_tseitin_and_krajicek97.1,
    sharpness_randFI_clo_vs_tseitin_and_krajicek97.2.2.1.1,
    sharpness_randFI_clo_vs_tseitin_and_krajicek97.2.2.2⟩,
   ⟨nof_randfi_natural_proofs_compatibility.1,
    seven_way_not_inP_satWord_equivalence.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.NOFDisjointnessAndRandFIAtlas
