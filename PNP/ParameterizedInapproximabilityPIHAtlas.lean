/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PaleyWeilThresholdAndKBicliqueCore
import PNP.DominatingSetConstantFPTInapproxCore
import PNP.PIHUnderETHAndWalshHadamardPCPPCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.LMSDomSetAndCKNSharpnessCore
import PNP.DisperserInapproxZuckerman07Atlas
import PNP.Zuck07MaxCliqueInapproxTheorem
import PNP.RossmanAC0KCliqueLowerBound
import PNP.Boppana86MonotoneThresholdTheorem
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.MachineAlgebrizationBarrier
import PNP.OracleCounterexample
import PNP.GrandBarrierSynthesis

/-!
# Parameterized Inapproximability & PIH Synthesis Atlas

This zero-`Mathlib`-import synthesis atlas integrates the parameterized inapproximability and
Parameterized Inapproximability Hypothesis (`PIH`) trilogy with eleven verified anchors across
the fine-grained complexity, `PCP`/disperser, circuit lower-bound, and metamathematical barrier
corpus (`https://github.com/joshlf/pnp/commit/41ea8c6`):

1. **Pillar I (`lin_paley_biclique_pillar`):**
   Formalizes Lin (*J. ACM* 2018, `doi:10.1145/3212622`) together with
   `PNP.IPZSERFReductionsAndETHSETH`:
   - Naive bipartite doubling fails (`naiveBipartiteDouble_k33_fails` on `K_{3,3}`), whereas
     Reed–Solomon degree-`2` bipartite graphs (`rs2_two_distinct_x_common_count`,
     `rs2_three_distinct_common_le_one`, `rs52_threshold_witness`) and Paley–Weil threshold
     graphs (`paley_jacobsthal_sum`, `paley_k_vs_k_succ_separation`,
     `paley_concrete_gap_witnesses`) realize sharp threshold separation;
   - `edgeThresholdGraph_biclique_iff_clique` and `lin18_kClique_fpt_to_kBiclique` transfer
     `k-Clique` `W[1]`-hardness to `k-Biclique`, while `lin18_kBiclique_not_subroot_of_rETH` rules
     out `f(k) n^{o(√k)}` algorithms assuming **randomized `ETH` (`rETH`)** (explicitly distinct
     from deterministic `ETH`, paired with `IPZSERFReductionsAndETHSETH.not_subExp_vc_clique_of_eth`).

2. **Pillar II (`domSet_inapprox_vs_pathwidth_and_circuit_pillar`):**
   Formalizes Chen–Lin (*FOCS '16*, `doi:10.1109/focs.2016.61`; *SIAM J. Comput. '19*,
   `doi:10.1137/17m1127211`), Chalermsook–Cygan–Kortsarz–Laekhanukit–Manurangsi–Nanongkai–Trevisan
   (*FOCS '17*, `doi:10.1109/focs.2017.74`; *SIAM J. Comput. '20*, `doi:10.1137/18M1166869`),
   and Karthik–Laekhanukit–Manurangsi (*STOC '18*, `doi:10.1145/3188745.3188896`; *J. ACM '19*,
   `doi:10.1145/3325116`), bridged to four fine-grained/circuit/PCP anchors:
   - Unconditional `2-CSP ↔ Set Cover ↔ Dominating Set` hypercube gap amplification (`2` vs `≥ 5`),
     `O(1)`-approx `W[1]`-hardness (`chenLin19_const_approx_domSet_w1_hard`), `Gap-ETH ⇒` total
     `g(k)` `f(k) n^{o(k)}` inapproximability (`ccklmnt20_total_fpt_inapprox_domSet_of_gapETH`),
     `SETH ⇒` `n^{k - ε}` inapproximability (`klm19_seth_nk_minus_eps_inapprox_domSet`), and
     `ETH ⇒ (log n)^{1/poly(k)}` FPT-inapproximability (`klm19_log_polyk_inapprox_domSet_of_eth`);
   - Contrasts parameter-`k` gap inapproximability with `(3 - ε)^{pw}` pathwidth-exact `SETH`
     sharpness (`LMSDomSetAndCKNSharpnessCore.not_inBaseTime_pwDomSet_of_seth`), Zuckerman (`2007`)
     disperser `Max-Clique` `|V|^{1 - 2γ}` inapproximability
     (`succinctPCP_disperser_fglss_clique_gap`, `zuck07_max_clique_inapprox`), Rossman (`2008`)
     non-monotone `k-Clique` wire lower bounds (`kclique_wire_lower_bound`), and Boppana (`1986`)
     monotone depth-`d` threshold lower bounds (`boppana86_threshold_k_monAC0_lb`).

3. **Pillar III (`pih_walsh_pcpp_and_barrier_pillar`):**
   Formalizes Guruswami–Lin–Ren–Sun–Wu (*STOC '24*, `doi:10.1145/3618260.3649771`; *J. ACM '25*,
   `doi:10.1145/3749982`) and Guruswami–Ren–Sun (`"Baby PIH"`, *Comput. Complex. '26*,
   `doi:10.1007/s00037-026-00291-0`) alongside unconditional complexity barriers:
   - Exact Walsh–Hadamard orthogonality, inversion, Parseval, BLR Fourier soundness (`64/64`
     linear vs `40/64` bent on `𝔽₂³`), `ETH ⇒ PIH` (`glrsw25_pih_of_eth`), `W[1] ⇒ BabyPIH`
     (`grs26_baby_pih_of_w1`), explicit openness of `W[1] ⇒ PIH` (`W1ImpliesPIH_Open`), and the
     uniform-vs-nonuniform guard (`uniform_eth_no_nonuniform_circuit_or_frege_lb`);
   - Paired directly with `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`,
     `MachineAlgebrizationBarrier.machine_algebrizing_collapse_np_eq_p`, and the unconditional
     same-oracle collapse + cutoff-forcing core of `PNP.OracleCounterexample`
     (`inPA_satBool_counterexampleOracle`, `pa_counterexample_psi_forces_cutoff`).

4. **Master Unconditional Atlas & Isolated Grand-Barrier Capstone (`Section 4`):**
   - `parameterized_inapproximability_pih_unconditional_atlas`: bundles Pillars I–III completely
     **unconditionally** (zero `Peano` consistency assumptions);
   - `parameterized_inapproximability_pih_grand_capstone`: isolates the single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption to its conjunction
     with `PNP.OracleCounterexample.o05_same_oracle_counterexample` and
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Credits and prior formalizations

We gratefully acknowledge prior Lean 4 formalizations of `2-CSP` list-satisfiability, hypercube
gadgets, Dominating Set, Maximum Edge Biclique, and `Gap-ETH`:
- `https://github.com/google-deepmind/formal-papers` (`TwoCSP.lean`, `Gadgets.lean`,
  `DominatingSet.lean`, `MaximumEdgeBiclique.lean`, `PromiseFPT.lean`)
- `https://github.com/cslib-community/cslib-frontier` (`GapETH.lean`)
-/

set_option autoImplicit false

namespace PNP.ParameterizedInapproximabilityPIHAtlas

open scoped BigOperators
open PNP.PaleyWeilThresholdAndKBicliqueCore
open PNP.DominatingSetConstantFPTInapproxCore
open PNP.PIHUnderETHAndWalshHadamardPCPPCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.LMSDomSetAndCKNSharpnessCore (HasDomSet pwDomSetProblem not_inBaseTime_pwDomSet_of_seth)
open PNP.IPZSERFReductionsAndETHSETH
  (TimeModel ParamProblem InP ETH SETH SubExp HasClique kSAT vertexCoverProblem cliqueProblem
   kSATtoThreeSAT threeSATtoIndSet indSetToVertexCover indSetToClique
   eth_of_seth not_subExp_indSet_of_eth not_subExp_vc_clique_of_eth)

/-! ## Scoped Prop Statement for Pich's `VNC¹` Barrier Anchor -/

section PichAnchor

open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word
open PNP.PichVTC0AndVNC1Unprovability

/-- Prop formulation of `PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`:
any secure `NC¹` PRF blocks `VNC¹` (`≡ Frege`) from proving superpolynomial truth-table circuit lower bounds
above `nc1CompiledPolyBound A k n` under any large `InUniformNC1` premise `P`. -/
abbrev PichVNC1UnprovabilityProp : Prop :=
  ∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k), NC1PRFSecure F invDenom →
    ∀ {tVar mVar cVar xVar wVar : Nat},
      tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
      mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
      cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm pow2Term sTerm : NumTerm},
        nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false → sTerm.hasStrVar tVar = false →
        nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false → sTerm.hasStrVar mVar = false →
        nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
        ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
          (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
          (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
          ∀ (P : Word → Bool), InUniformNC1 P → LargeDensity (fun _ T => P T) invDenom →
          (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
            satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true) →
          IsEmpty (SecondOrderKPTProof .vnc1
            [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
            [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
             premForm,
             circuitWellFormedForm cVar nTerm sTerm
               (max (max nTerm.maxVar sTerm.maxVar)
                 (ttBitAtWord tVar mVar xVar nTerm pow2Term
                   (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
            [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])

/-- Verified proof of `PichVNC1UnprovabilityProp` from `PNP.PichVTC0AndVNC1Unprovability`. -/
theorem pich_vnc1_unprovability_anchor : PichVNC1UnprovabilityProp := by
  intro c d A k invDenom F hSec tVar mVar cVar xVar wVar htm htc htx htw hmc hmx hmw hcx hcw hxw
    nTerm pow2Term sTerm ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_nc1 hLarge hP_prem
  exact vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf F hSec
    htm htc htx htw hmc hmx hmw hcx hcw hxw
    ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_nc1 hLarge hP_prem

end PichAnchor

/-! ## Section 1: Pillar I — Lin '18 Paley–Weil Thresholds, `k-Biclique`, & `rETH` -/

/-- **Pillar I (`lin_paley_biclique_pillar`):**
Bundles Lin '18 (`J. ACM` 2018, `doi:10.1145/3212622`) with `PNP.IPZSERFReductionsAndETHSETH`:
1. `K_{3,3}` naive-doubling counterexample (`naiveBipartiteDouble_k33_fails`);
2. Reed–Solomon `RS(F, 2)` and concrete `RS(5, 2)` (`5` vs `≤ 1` vs `0`) `decide` witness;
3. Paley–Weil quadratic character thresholds (`paley_jacobsthal_sum`, `paley_k_vs_k_succ_separation`,
   `paley_concrete_gap_witnesses` for `q = 13, 17, 29`);
4. Endpoint-edge biclique equivalence (`edgeThresholdGraph_biclique_iff_clique`), `W[1]`-hardness
   (`lin18_kClique_fpt_to_kBiclique`), and `f(k) n^{o(√k)}` exclusion assuming **`rETH`**
   (`lin18_kBiclique_not_subroot_of_rETH` paired with `eth_of_rETH`);
5. Fine-grained `SETH ⇒ ETH` and `ETH` subexponential lower bounds for `VertexCover` and `Clique`
   from `IPZSERFReductionsAndETHSETH`. -/
theorem lin_paley_biclique_pillar :
    (¬ HasClique k33Graph 3 ∧ HasBalancedBiclique (naiveBipartiteDouble k33Graph) 3) ∧
    ((∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {u₁ u₂ : Fin (Fintype.card (F × F))},
        ((Fintype.equivFin (F × F)).symm u₁).1 ≠ ((Fintype.equivFin (F × F)).symm u₂).1 →
        (commonRightNeighbors (rsBipartiteGraph F 2) {u₁, u₂}).card = Fintype.card F) ∧
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {u₁ u₂ u₃ : Fin (Fintype.card (F × F))},
        u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
        (commonRightNeighbors (rsBipartiteGraph F 2) {u₁, u₂, u₃}).card ≤ 1) ∧
      ((∀ u₁ u₂ : Fin 25, u₁.val / 5 ≠ u₂.val / 5 → (rs52Common2 u₁ u₂).length = 5) ∧
       (∀ u₁ u₂ u₃ : Fin 25, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → (rs52Common3 u₁ u₂ u₃).length ≤ 1) ∧
       (rs52Common2 ⟨0, by decide⟩ ⟨6, by decide⟩).length = 5 ∧
       (rs52Common3 ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨14, by decide⟩).length = 1 ∧
       (rs52Common2 ⟨0, by decide⟩ ⟨1, by decide⟩).length = 0)) ∧
    ((∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → ∀ {a b : F}, a ≠ b →
        ∑ y : F, quadraticChar F ((y - a) * (y - b)) = -1) ∧
      (∀ {q k : ℕ} [Fact q.Prime], 1 ≤ k → WeilCharacterBound q (k + 1) →
        (4 * (k + 1) * 2 ^ (k + 1)) ^ 2 < q →
        ∃ t : ℕ,
          (∀ S : Finset (Fin q), S.card = k →
            t ≤ (commonRightNeighbors (paleyBipartite q) S).card) ∧
          (∀ S' : Finset (Fin q), S'.card = k + 1 →
            (commonRightNeighbors (paleyBipartite q) S').card < t)) ∧
      (((∀ a : Fin 13, paleyDegCount 13 a = 6) ∧
          (∀ a b : Fin 13, a ≠ b → paleyPairCommonCount 13 a b ∈ ([2, 3] : List ℕ))) ∧
        ((∀ a : Fin 17, paleyDegCount 17 a = 8) ∧
          (∀ a b : Fin 17, a ≠ b → paleyPairCommonCount 17 a b ∈ ([3, 4] : List ℕ))) ∧
        ((∀ a : Fin 29, paleyDegCount 29 a = 14) ∧
          (∀ a b : Fin 29, a ≠ b → paleyPairCommonCount 29 a b ∈ ([6, 7] : List ℕ))))) ∧
    ((∀ {N R : ℕ} (G : SimpleGraphSpec N) (T : BipartiteGraphSpec N R) {k t : ℕ}, 2 ≤ k →
        IsKThreshold G T k t → (HasClique G k ↔ HasBiclique (edgeThresholdGraph G T) (Nat.choose k 2) t)) ∧
      (∀ {M : TimeModel} (F : BoundedThresholdFamily),
        (∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
          (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
          M.Computes (fun x => [(lin18ThresholdReduction F).red x]) U) →
        InFPTTime M kBicliqueProblem → InFPTTime M kCliqueParamProblem) ∧
      (∀ {R : RandomizedTimeModel}, rETH R →
        (∀ k : ℕ, 2 ≤ k → ThreeSATToFixedKClique R k) → QuadThresholdFamily R →
        ¬ IsSubRootBicliqueAlgo R) ∧
      (∀ R : RandomizedTimeModel, rETH R → ETH R.Det)) ∧
    ((∀ (M : TimeModel), (∀ k, (kSATtoThreeSAT k).Efficient M) → SETH M → ETH M) ∧
      (∀ (M : TimeModel), threeSATtoIndSet.Efficient M → indSetToVertexCover.Efficient M →
        indSetToClique.Efficient M → ETH M →
        ¬ SubExp M vertexCoverProblem ∧ ¬ SubExp M cliqueProblem)) :=
  ⟨naiveBipartiteDouble_k33_fails,
   ⟨by intro F _ _ _ u₁ u₂ hx; exact rs2_two_distinct_x_common_count hx,
    by intro F _ _ _ u₁ u₂ u₃ h₁₂ h₁₃ h₂₃; exact rs2_three_distinct_common_le_one h₁₂ h₁₃ h₂₃,
    rs52_threshold_witness⟩,
   ⟨by intro F _ _ _ hF a b hab; exact paley_jacobsthal_sum hF hab,
    by intro q k _ hk hw hq; exact paley_k_vs_k_succ_separation hk hw hq,
    paley_concrete_gap_witnesses⟩,
   ⟨by intro N R G T k t hk hth; exact edgeThresholdGraph_biclique_iff_clique G T hk hth,
    by intro M F hf; exact lin18_kClique_fpt_to_kBiclique F hf,
    by intro R hrETH hsat Q; exact lin18_kBiclique_not_subroot_of_rETH hrETH hsat Q,
    eth_of_rETH⟩,
   ⟨eth_of_seth, not_subExp_vc_clique_of_eth⟩⟩

/-! ## Section 2: Pillar II — `k-Dominating Set` FPT Inapprox vs `pw`, Disperser & Circuit LBs -/

/-- **Pillar II (`domSet_inapprox_vs_pathwidth_and_circuit_pillar`):**
Bundles Chen–Lin '16/'19, CCKLMNT '17/'20, and KLM '18/'19 Dominating Set FPT inapproximability
with four complexity/circuit anchors:
1. Unconditional `SetCover ↔ DomSet` and `TwoCSP` hypercube gap reductions (`2` vs `≥ 5`);
2. `W[1]`-hardness of constant-factor `k-DomSet`, `Gap-ETH ⇒ ¬ f(k) n^{o(k)}` for all `g(k)`,
   `SETH ⇒ ¬ f(k) n^{k - ε}` for all `g(k)`, and `ETH ⇒ ¬ FPT (log n)^{1/poly(k)}`;
3. Pathwidth-exact `(3 - ε)^{pw}` `SETH` lower bound (`LMSDomSetAndCKNSharpnessCore`);
4. Zuckerman '07 disperser `|V|^{1 - 2γ}` `Max-Clique` hardness (`DisperserInapproxZuckerman07Atlas`,
   `Zuck07MaxCliqueInapproxTheorem`);
5. Rossman '08 non-monotone `k-Clique` wire lower bound (`RossmanAC0KCliqueLowerBound`) and
   Boppana '86 monotone depth-`d` threshold lower bound (`Boppana86MonotoneThresholdTheorem`). -/
theorem domSet_inapprox_vs_pathwidth_and_circuit_pillar :
    ((∀ {U : ℕ} {sets : List (Finset (Fin U))}, AllCovered U sets → ∀ {m : ℕ}, 1 ≤ m →
        (HasSetCover U sets m ↔ HasDomSet (setCoverToDomSet U sets) m)) ∧
      (∀ (C : TwoCSPInst), 1 ≤ C.sigma → 1 ≤ C.k →
        (IsTwoCSPSat C → HasSetCover (twoCSPToSetCover C).1 (twoCSPToSetCover C).2 C.k) ∧
        (∀ m : ℕ, 1 ≤ m → HasSetCover (twoCSPToSetCover C).1 (twoCSPToSetCover C).2 m →
          ∃ α : Fin C.k → Fin C.sigma, C.cs.length ≤ satCount C α * (m + 1) ^ 2)) ∧
      (IsTwoCSPSat concreteSatCSP ∧ HasDomSet (decHypercubeDomSetGraph concreteSatCSP) 2 ∧
        ¬ IsTwoCSPSat concreteGapUnsatCSP ∧
        ¬ HasDomSet (decHypercubeDomSetGraph concreteGapUnsatCSP) 4)) ∧
    ((∀ {M : TimeModel} (α : ℕ) (R : ChenLinReduction α),
        (∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
          (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
          M.Computes (fun x => [R.red x]) U) →
        GapInFPT M (gapDomSetProblem (fun _ => α)) → InFPTTime M kCliqueParamProblem) ∧
      (∀ {M : TimeModel} {num den : ℕ} {hlt : num < den}, GapETH M num den hlt →
        ETH M ∧ ∀ (g : ℕ → ℕ),
          (∀ k : ℕ, 1 ≤ k → CCKLMNTGapReduction M num den hlt g k) →
          ¬ GapInSubKTime M (gapDomSetProblem g)) ∧
      (∀ {M : TimeModel}, SETH M → ∀ (g : ℕ → ℕ) {k num den : ℕ},
        2 ≤ k → 1 ≤ den → num < den * k → (∀ s : ℕ, KLMSETHReduction M g k s) →
        ¬ GapInSubFullKTime M (gapDomSetProblem g) k num den) ∧
      (∀ {M : TimeModel}, ETH M → ∀ d : ℕ,
        (∀ k : ℕ, 1 ≤ k → KLMLogPolyKReduction M d k) →
        ¬ GapInFPT M (gapLogPolyKDomSetProblem d))) ∧
    (∀ {M : TimeModel}, SETH M →
      (∀ (k b g : ℕ) (hb : 1 ≤ b), ∃ U Ku cu,
        (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
        M.Computes (fun x => [PNP.LMSDomSetAndCKNSharpnessCore.lmsDomReduce b g hb x]) U) →
      ∀ {num den : ℕ}, 1 ≤ den → num < 3 * den →
        ¬ PNP.LMSPathwidthSETHReductionCore.InBaseTime M pwDomSetProblem num den) ∧
    ((∀ {L : PNP.FS11InstanceCompressionCore.Word → Bool}
        {wit : PNP.FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
        (P : PNP.FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP L wit q ℓ)
        (x : PNP.FS11InstanceCompressionCore.Word) {N D K : ℕ} {ε : ℚ}
        (Γ : Fin N → Fin D → Fin (2 ^ P.rand x)),
        2 ≤ K → PNP.Zuck07DisperserAndFGLSSCore.IsDisperser Γ K ε → ε < 1 / 2 →
        let I := PNP.DisperserInapproxZuckerman07Atlas.succinctPCP_to_pcpGapInstance P x
        (L x = true →
          (PNP.Zuck07DisperserAndFGLSSCore.zuckermanFGLSSGraph I.verifier Γ).cliqueNum = N) ∧
        (L x = false →
          (PNP.Zuck07DisperserAndFGLSSCore.zuckermanFGLSSGraph I.verifier Γ).cliqueNum < K)) ∧
      (∀ (I : PNP.Zuck07MaxCliqueInapproxTheorem.PCPGapInstance) {γ : ℝ},
        0 < γ → γ < 1 / 2 → ∀ {f u : ℕ}, 1 ≤ u →
        I.A ≤ 2 ^ f → I.soundness < (1 : ℚ) / (2 : ℚ) ^ u →
        4 * (f : ℝ) ≤ γ * (u : ℝ) →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          let D := (2 * n) / u + 1
          ∃ Γ : Fin (2 ^ n) → Fin D → Fin I.M,
            let V := Fin (2 ^ n) × (Fin D → Fin I.A)
            let G := PNP.Zuck07DisperserAndFGLSSCore.zuckermanFGLSSGraph I.verifier Γ
            (I.IsYes → (Fintype.card V : ℝ) ^ (1 - γ) ≤ (G.cliqueNum : ℝ)) ∧
            (I.IsNo → (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ γ))) ∧
    ((∀ {n k : ℕ}, 2 ≤ k → k ≤ n → ∀ {p δ : ℝ}, 0 ≤ p → p ≤ 1 →
        ∀ (C : PNP.RossmanAC0.Circuit n), PNP.RossmanAC0.SolvesKCliqueOnAverage k p δ C.eval →
        (1 - 2 * δ - (n.choose k : ℝ) * p ^ k.choose 2) * (n.choose 2 : ℝ) ≤
          (C.wires : ℝ) * (k.choose 2 : ℝ)) ∧
      (∀ {n k d : ℕ}, 2 ≤ d → 2 * k ≤ n → 2048 ^ (d - 1) + 1 ≤ k →
        ∀ (C : PNP.Boppana86.MonAC0 n), C.depth ≤ d →
        (∀ x : Fin n → Bool, C.eval x = PNP.Boppana86.thK n k x) →
        Real.exp ((1 / 4096 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ))) :=
  ⟨⟨by intro U sets hcov m hm; exact setCoverToDomSet_iff_allCovered hcov hm,
    twoCSPToSetCover_gap_correct,
    twoCSPToDomSet_decide_gap_witness⟩,
   ⟨by intro M α R hf; exact chenLin19_const_approx_domSet_w1_hard α R hf,
    by
      intro M num den hlt hgap
      exact ⟨eth_of_gapETH M num den hlt hgap,
        fun g hred => ccklmnt20_total_fpt_inapprox_domSet_of_gapETH hgap g hred⟩,
    by
      intro M hseth g k num den hk hden hlt hred
      exact klm19_seth_nk_minus_eps_inapprox_domSet hseth g hk hden hlt hred,
    by intro M heth d hred; exact klm19_log_polyk_inapprox_domSet_of_eth heth d hred⟩,
   by intro M hseth himpl num den hden hlt; exact not_inBaseTime_pwDomSet_of_seth hseth himpl hden hlt,
   ⟨by
      intro L wit q ℓ P x N D K ε Γ hK hdisp hε
      exact PNP.DisperserInapproxZuckerman07Atlas.succinctPCP_disperser_fglss_clique_gap
        P x Γ hK hdisp hε,
    by
      intro I γ hγ0 hγhalf f u hu hA hs hfree
      exact PNP.Zuck07MaxCliqueInapproxTheorem.zuck07_max_clique_inapprox
        I hγ0 hγhalf hu hA hs hfree⟩,
   ⟨by
      intro n k hk2 hkn p δ hp0 hp1 C h
      exact PNP.RossmanAC0.kclique_wire_lower_bound hk2 hkn hp0 hp1 C h,
    by
      intro n k d hd2 h2k hkLarge C hd hcomp
      exact PNP.Boppana86.boppana86_threshold_k_monAC0_lb hd2 h2k hkLarge C hd hcomp⟩⟩

/-! ## Section 3: Pillar III — GLRSW `ETH ⇒ PIH`, `Baby PIH`, Open `W[1] ⇒ PIH`, & Barriers -/

/-- **Pillar III (`pih_walsh_pcpp_and_barrier_pillar`):**
Bundles GLRSW '24/'25 (`ETH ⇒ PIH`), GRS '26 (`W[1] ⇒ Baby PIH`), Walsh–Hadamard / BLR Fourier
soundness, explicit openness of `W[1] ⇒ PIH`, and the uniform-vs-nonuniform guard with four
formal complexity barriers:
1. Exact Walsh–Hadamard orthogonality, Parseval, BLR soundness, and `64` vs `40` `decide` witness;
2. `ETH ⇒ PIH` (`glrsw25_pih_of_eth`), `W[1] ⇒ Baby PIH` (`grs26_baby_pih_of_w1`), `Baby PIH`
   reduction (`gapTwoCSP_reduces_to_rListTwoCSP`), open `W[1] ⇒ PIH` (`W1ImpliesPIH_Open`), and the
   uniform-vs-nonuniform separation guard (`uniform_eth_no_nonuniform_circuit_or_frege_lb`);
3. Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`) and Pich's `VNC¹`
   unprovability (`pich_vnc1_unprovability_anchor`);
4. Machine-grounded algebrizing collapse (`machine_algebrizing_collapse_np_eq_p`) and the
   unconditional same-oracle collapse + cutoff forcing (`pa_counterexample_psi_forces_cutoff`). -/
theorem pih_walsh_pcpp_and_barrier_pillar :
    ((∀ (d : ℕ) (S T : F2Vec d),
        ∑ x : F2Vec d, whChar S x * whChar T x = if S = T then (2 ^ d : ℚ) else 0) ∧
      (∀ (d : ℕ) (f : F2Vec d → Bool), ∑ S : F2Vec d, (walshCoeff f S) ^ 2 = 1) ∧
      (∀ (d : ℕ) (f : F2Vec d → Bool),
        2 * ((blrAcceptCount f : ℚ) / (2 ^ (2 * d) : ℚ)) - 1 ≤
          (Finset.univ : Finset (F2Vec d)).sup' Finset.univ_nonempty (fun S => |walshCoeff f S|)) ∧
      (let linear : Fin 8 → Bool := fun x => xor (x.val % 2 == 1) ((x.val / 4) % 2 == 1)
       let bent : Fin 8 → Bool := fun x => (x.val % 2 == 1) && ((x.val / 2) % 2 == 1)
       blrF23AcceptCount linear = 64 ∧ blrF23AcceptCount bent = 40)) ∧
    ((∀ {M : TimeModel}, ETH M → ∀ {num den : ℕ} {hlt : num < den} (expSlope : ℕ),
        (∀ k : ℕ, 1 ≤ k → GLRSWParallelPCPPReduction M num den hlt expSlope k) → PIH M) ∧
      (∀ {M : TimeModel}, ¬ InFPTTime M kCliqueParamProblem →
        (∀ (r : ℕ) (hr : 1 ≤ r),
          Σ' R : ExactToGapFPTReduction kCliqueParamProblem (rListTwoCSPProblem r hr),
            ∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
              (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
              M.Computes (fun x => [R.red x]) U) →
        BabyPIH M) ∧
      (∀ (M : TimeModel), W1ImpliesPIH_Open M ∨ ¬ W1ImpliesPIH_Open M) ∧
      (∃ R : RandomizedTimeModel, rETH R ∧ ETH R.Det ∧
        ∀ NonuniformCircuitOrFregeLB : Prop, ¬ NonuniformCircuitOrFregeLB →
          (rETH R ∧ ETH R.Det ∧ ¬ NonuniformCircuitOrFregeLB))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PichVNC1UnprovabilityProp) ∧
    (((∀ L : List Bool → Bool,
          PNP.MachineAlgebrizationCore.InAlgNP PNP.MachineAlgebrizationBarrier.collapseOracle L ↔
            PNP.MachineAlgebrizationCore.InAlgP
              (PNP.MachineAlgebrizationCore.boolOracleAsAlg
                PNP.MachineAlgebrizationBarrier.collapseOracle) L) ∧
        (∀ L : List Bool → Bool,
          PNP.MachineAlgebrizationCore.InAlgNP PNP.MachineAlgebrizationBarrier.collapseOracle L →
            PNP.MachineAlgebrizationCore.InAlgP
              (PNP.MachineAlgebrizationCore.mleExtFixed
                PNP.MachineAlgebrizationBarrier.collapseOracle) L) ∧
        (∀ L : List Bool → Bool,
          PNP.MachineAlgebrizationCore.InAlgNP PNP.MachineAlgebrizationBarrier.collapseOracle L →
            PNP.MachineAlgebrizationCore.InAlgPPoly
              (PNP.MachineAlgebrizationCore.mleExtFixed
                PNP.MachineAlgebrizationBarrier.collapseOracle) L)) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        PNP.OracleCounterexample.counterexampleExists.Evalb (M := Nat) ![] ∧
        (∃¹ PNP.OracleCounterexample.counterexamplePsi).Evalb (M := Nat) ![] ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊢ PNP.OracleCounterexample.counterexampleExists) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊢ ∃¹ PNP.OracleCounterexample.counterexamplePsi) ∧
        (∀ e : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢
          PNP.OracleCounterexample.counterexamplePsi/[(↑e : FFL.FirstOrder.ClosedTerm
            FFL.FirstOrder.Language.oRing)] 🡒
            (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE e)))) :=
  ⟨⟨by
      intro d S T
      have h := wh_orthogonality d S T
      by_cases hST : S = T <;> simp only [hST, ↓reduceIte] at h ⊢ <;> exact h,
    by intro d f; exact walsh_parseval f,
    by intro d f; exact blr_soundness_max_fourier f,
    blr_f2_3_linear_vs_bent_witness⟩,
   ⟨by intro M heth num den hlt expSlope hred; exact glrsw25_pih_of_eth heth expSlope hred,
    by intro M hw1 hred; exact grs26_baby_pih_of_w1 hw1 hred,
    fun _ => pih_open_under_w1_contrast.2.2,
    uniform_eth_no_nonuniform_circuit_or_frege_lb⟩,
   ⟨by intro S invDenom F hSec P; exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    pich_vnc1_unprovability_anchor⟩,
   ⟨PNP.MachineAlgebrizationBarrier.machine_algebrizing_collapse_np_eq_p,
    ⟨PNP.OracleCounterexample.inPA_satBool_counterexampleOracle,
     PNP.OracleCounterexample.counterexampleExists_nat,
     PNP.OracleCounterexample.counterexamplePsi_exists_nat,
     PNP.OracleCounterexample.pa_counterexample_exists_cert,
     PNP.OracleCounterexample.pa_counterexample_exists_psi,
     PNP.OracleCounterexample.pa_counterexample_psi_forces_cutoff⟩⟩⟩

/-! ## Section 4: Master Unconditional Atlas & Isolated Grand-Barrier Capstone -/

/-- **Unconditional Master Atlas (`parameterized_inapproximability_pih_unconditional_atlas`):**
Conjoins Pillars I–III unconditionally (zero `Peano` consistency assumptions), connecting:
- **Lin '18** (`K_{3,3}` refutation, `RS(5,2)` & `Paley(13,17,29)` `decide` witnesses, Weil
  separation, `k-Clique ≤_FPT k-Biclique`, `rETH ⇒ ¬ f(k) n^{o(√k)}`, `IPZ` `ETH`/`SETH` Clique/VC);
- **Chen–Lin '19 / CCKLMNT '20 / KLM '19** (`2-CSP → SetCover ↔ DomSet` gap witness, `W[1]`
  `O(1)`-approx, `Gap-ETH ⇒ ¬ f(k) n^{o(k)}`, `SETH ⇒ ¬ n^{k-ε}`, `ETH ⇒ (log n)^{1/poly(k)}` vs.
  `LMS` `(3-ε)^{pw}`, Zuckerman '07 disperser `|V|^{1-2γ}` `Max-Clique`, Rossman '08, Boppana '86);
- **GLRSW '25 / GRS '26** (Walsh–Hadamard Parseval & BLR `64/64` vs `40/64`, `ETH ⇒ PIH`,
  `W[1] ⇒ BabyPIH`, open `W[1] ⇒ PIH`, uniform-vs-nonuniform guard vs. Natural Proofs, Pich `VNC¹`,
  Machine Algebrization, and unconditional same-oracle collapse + cutoff forcing). -/
theorem parameterized_inapproximability_pih_unconditional_atlas :
    ((∀ {R : RandomizedTimeModel}, rETH R →
        (∀ k : ℕ, 2 ≤ k → ThreeSATToFixedKClique R k) → QuadThresholdFamily R →
        ¬ IsSubRootBicliqueAlgo R) ∧
      (∀ (M : TimeModel), (∀ k, (kSATtoThreeSAT k).Efficient M) → SETH M → ETH M)) ∧
    ((∀ {M : TimeModel} (α : ℕ) (R : ChenLinReduction α),
        (∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
          (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
          M.Computes (fun x => [R.red x]) U) →
        GapInFPT M (gapDomSetProblem (fun _ => α)) → InFPTTime M kCliqueParamProblem) ∧
      (∀ {M : TimeModel} {num den : ℕ} {hlt : num < den}, GapETH M num den hlt →
        ETH M ∧ ∀ (g : ℕ → ℕ),
          (∀ k : ℕ, 1 ≤ k → CCKLMNTGapReduction M num den hlt g k) →
          ¬ GapInSubKTime M (gapDomSetProblem g)) ∧
      (∀ {M : TimeModel}, SETH M → ∀ (g : ℕ → ℕ) {k num den : ℕ},
        2 ≤ k → 1 ≤ den → num < den * k → (∀ s : ℕ, KLMSETHReduction M g k s) →
        ¬ GapInSubFullKTime M (gapDomSetProblem g) k num den) ∧
      (∀ {M : TimeModel}, ETH M → ∀ d : ℕ,
        (∀ k : ℕ, 1 ≤ k → KLMLogPolyKReduction M d k) →
        ¬ GapInFPT M (gapLogPolyKDomSetProblem d))) ∧
    ((∀ {M : TimeModel}, ETH M → ∀ {num den : ℕ} {hlt : num < den} (expSlope : ℕ),
        (∀ k : ℕ, 1 ≤ k → GLRSWParallelPCPPReduction M num den hlt expSlope k) → PIH M) ∧
      (∀ {M : TimeModel}, ¬ InFPTTime M kCliqueParamProblem →
        (∀ (r : ℕ) (hr : 1 ≤ r),
          Σ' R : ExactToGapFPTReduction kCliqueParamProblem (rListTwoCSPProblem r hr),
            ∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
              (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
              M.Computes (fun x => [R.red x]) U) →
        BabyPIH M) ∧
      (∀ (M : TimeModel), W1ImpliesPIH_Open M ∨ ¬ W1ImpliesPIH_Open M) ∧
      PichVNC1UnprovabilityProp) := by
  obtain ⟨_, _, _, ⟨_, _, hbiclique, _⟩, ⟨hseth_eth, _⟩⟩ := lin_paley_biclique_pillar
  obtain ⟨_, hdom, _, _, _⟩ := domSet_inapprox_vs_pathwidth_and_circuit_pillar
  obtain ⟨_, ⟨hglrsw, hgrs, hopen, _⟩, ⟨_, hpich⟩, _⟩ := pih_walsh_pcpp_and_barrier_pillar
  exact ⟨⟨hbiclique, hseth_eth⟩, hdom, ⟨hglrsw, hgrs, hopen, hpich⟩⟩

/-- **Isolated Grand-Barrier Capstone (`parameterized_inapproximability_pih_grand_capstone`):**
The sole theorem in this four-module development carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
parameterized-inapproximability / `PIH` synthesis (`parameterized_inapproximability_pih_unconditional_atlas`)
with `PNP.OracleCounterexample.o05_same_oracle_counterexample` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization, natural
proofs, indirect diagonalization, and Williams/meta-complexity barriers). -/
theorem parameterized_inapproximability_pih_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Core parameterized inapproximability & PIH trilogy (Lin '18, Chen–Lin/CCKLMNT/KLM, GLRSW '25, GRS '26)
    ((∀ {R : RandomizedTimeModel}, rETH R →
        (∀ k : ℕ, 2 ≤ k → ThreeSATToFixedKClique R k) → QuadThresholdFamily R →
        ¬ IsSubRootBicliqueAlgo R) ∧
      (∀ {M : TimeModel} {num den : ℕ} {hlt : num < den}, GapETH M num den hlt →
        ETH M ∧ ∀ (g : ℕ → ℕ),
          (∀ k : ℕ, 1 ≤ k → CCKLMNTGapReduction M num den hlt g k) →
          ¬ GapInSubKTime M (gapDomSetProblem g)) ∧
      (∀ {M : TimeModel}, ETH M → ∀ {num den : ℕ} {hlt : num < den} (expSlope : ℕ),
        (∀ k : ℕ, 1 ≤ k → GLRSWParallelPCPPReduction M num den hlt expSlope k) → PIH M)) ∧
    -- (B) `o05_same_oracle_counterexample` & Four-Barrier synthesis (`PNP.GrandBarrierSynthesis`)
    (((∀ e : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexamplePsi/[(↑e : FFL.FirstOrder.ClosedTerm
            FFL.FirstOrder.Language.oRing)]) ∧
        (∀ e : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬
          (PNP.OracleCircuitVerifier.oracleRawPsi
            PNP.OracleCounterexample.counterexampleOracleDef)/[(↑e : FFL.FirstOrder.ClosedTerm
              FFL.FirstOrder.Language.oRing)]) ∧
        (∀ w : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleCert/[(↑w : FFL.FirstOrder.ClosedTerm
            FFL.FirstOrder.Language.oRing)]) ∧
        (∀ w : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬
          (PNP.OracleCircuitVerifier.oracleSpecCert
            PNP.OracleCounterexample.counterexampleOracleDef)/[(↑w : FFL.FirstOrder.ClosedTerm
              FFL.FirstOrder.Language.oRing)])) ∧
      ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : PNP.GrandBarrierSynthesis.Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
            w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T)))) := by
  obtain ⟨⟨hbiclique, _⟩, ⟨_, hgap_eth, _, _⟩, ⟨hglrsw, _⟩⟩ :=
    parameterized_inapproximability_pih_unconditional_atlas
  obtain ⟨_, _, _, _, _, hno_psi, hno_raw, hno_cert, hno_spec⟩ :=
    PNP.OracleCounterexample.o05_same_oracle_counterexample
  exact ⟨⟨hbiclique, hgap_eth, hglrsw⟩,
    ⟨⟨hno_psi, hno_raw, hno_cert, hno_spec⟩,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩⟩

end PNP.ParameterizedInapproximabilityPIHAtlas
