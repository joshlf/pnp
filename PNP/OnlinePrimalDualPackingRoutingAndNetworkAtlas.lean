/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OnlinePrimalDualPackingAndBoxCoveringCore
import PNP.OnlineThroughputRoutingAndVirtualCircuitsCore
import PNP.OnlineSetCoverDerandAndSteinerNetworkTheorem
import PNP.GoemansWilliamsonConstrainedForestCore
import PNP.JainSkewSupermodularUncrossingCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Online Primal-Dual Packing, Throughput Routing, & Steiner Network Atlas (`BN '09`–`BC '97`)

This zero-direct-Mathlib synthesis atlas unifies the online primal-dual packing/box-covering,
exponential-load virtual-circuit throughput routing, deterministic online set cover
derandomization, and online Steiner tree/forest suite (`OnlinePrimalDualPackingAndBoxCoveringCore`,
`OnlineThroughputRoutingAndVirtualCircuitsCore`, `OnlineSetCoverDerandAndSteinerNetworkTheorem`, and
this atlas) with offline network-design cores (`GoemansWilliamsonConstrainedForestCore`,
`JainSkewSupermodularUncrossingCore`) and the repository's four complexity-theoretic barriers:

1. **Online Primal-Dual Packing, Box Covering, Throughput Routing, & Steiner Triad
   (`online_primal_dual_packing_routing_network_triad`):**
   - **Online Packing & Box Covering (`BN '09`, *Math. Oper. Res.* 34(2):270–286, 2009,
     `doi:10.1287/moor.1080.0363`):**
     §3 multiplicative-update online packing LPs (`O(log(d B))` and `O(log n)` competitive with
     dual monotonicity and greedy `OPT / Greedy = M` separation), plus §4.3 box-constrained
     `0 ≤ x_j ≤ 1` covering LPs via dual-capping (`O(log n)` doubling phases and exact strong
     duality `P_box = D_box = 11` witness vs. unconstrained `x_1 = 2 > 1`).
   - **Throughput Routing (`AAP '93`, *FOCS '93*, `doi:10.1109/sfcs.1993.366884`):**
     exponential edge cost `((2 L)^{load / B} - 1)` achieves `1 + 2 B ((2 L)^{1/B} - 1) = O(log L)`
     for `B ≥ log(2 L)` (strictly separated from false linear `2 B + 1`, e.g. `< 13 < 129` at
     `L = 8, B = 64`), verified concretely on `P_8, B = 4` (`OPT = 32`, `AAP = 18`, ratio
     `16 / 9 ≤ 9` vs. greedy collapse `32 / 2 = 16`).
   - **Unknown-Duration Virtual Circuits (`AAPW '01`, *JCSS* 62(3):385–397, 2001,
     `doi:10.1006/jcss.1999.1662`):**
     known-duration `O(log(L T))` space-time reduction contrasted with `Ω(T)` non-preemptive
     throughput lower bound, `Ω(√m)` non-rerouting congestion lower bound, and doubling-age rerouting
     `O(log T · log m)` congestion upper bound.
   - **Online Set Cover & Network Design (`AAABN '09` *SICOMP* `doi:10.1137/060661946`; `AAABN '06`
     *TALG* `doi:10.1145/1198513.1198522`; `IW '91` *SIDMA* `doi:10.1137/0404033`; `BC '97` *STOC '97*
     `doi:10.1145/258533.258618`):**
     §3 deterministic pessimistic-estimator derandomization (`Φ : 9 / 16 → 0` and full `O(log n)`
     integral coverage), fractional cut-covering + `O(α_emb log m)` tree lift, `IW '91` `O(log k)`
     greedy Steiner tree UB + recursive diamond `D_{2^h}` deterministic `Ω(log k)` LB (`D_4`:
     `8 / 4 = 2`, `D_8`: `20 / 8 = 5 / 2`), and `BC '97` `O(log k)` online Steiner forest.

2. **Online `Θ(log k)` vs. Offline `O(1)` Steiner Network Dichotomy
   (`online_vs_offline_steiner_network_dichotomy`):**
   Directly contrasts online irrevocable `Ω(log k)` (`IW '91` `D_{2^h}`, `BC '97` `O(log k)`,
   `AAABN '06` `O(α_emb log m)`) against offline primal-dual `(2 - 2 / k)` (`GW '95` *SIAM J.
   Comput.* `doi:10.1137/s0097539793242618`, reverse-delete `26 > 20` vs. `10 = OPT`, parametric
   `C_k` integrality gap) and `Jain '01` skew-supermodular `1 / 2` extreme-point iterative rounding
   (`C_5` `8 / 5` gap vs. `K_5` non-skew-supermodular `1 / 3 < 1 / 2` counterexample).

3. **Complexity-Barrier Scope Fences, Unconditional Atlas, & Isolated `Peano` Capstone:**
   - `online_pd_routing_four_barrier_fences` and `online_pd_routing_unconditional_atlas` are 100%
     Peano-free and fence information-theoretic competitive lower bounds (`BN '09`, `AAPW '01`,
     `IW '91`) and LP gaps from unconditional circuit or proof-complexity lower bounds via
     `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis`.
   - `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to the
     single final theorem `online_pd_routing_grand_barrier_peano_capstone`.

## Prior-Art Credit & Scope Distinction

- Credits and builds strictly beyond `cslib-community/cslib-frontier` (`cslib-frontier #11977`,
  commit `5ccb1db8a1`,
  `https://github.com/cslib-community/cslib-frontier/tree/5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`,
  `CslibFrontier/Algorithms/Online/PrimalDualCoveringAndSetCover.lean`), which covers unconstrained
  `BN '09` covering and the fractional `H_d` lower bound while omitting §3 online packing, §4.3
  box-constrained dual-capping, `AAP '93` / `AAPW '01` routing, `AAABN '09` / `'06`, `IW '91`, and
  `BC '97`.
- Strictly distinct from online bipartite matching (`RANKING` and `AdWords` vertex-arrival models).
-/

set_option autoImplicit false

namespace PNP.OnlinePrimalDualPackingRoutingAndNetworkAtlas

open scoped BigOperators

open PNP.OnlinePrimalDualPackingAndBoxCoveringCore
open PNP.OnlineThroughputRoutingAndVirtualCircuitsCore
open PNP.OnlineSetCoverDerandAndSteinerNetworkTheorem
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Online Packing, Box Covering, Routing, & Steiner Triad -/

/-- **Online Packing, Box-Constrained Covering, Routing, & Steiner Network Triad
(`online_primal_dual_packing_routing_network_triad`):**
Consolidates all core theorems and concrete separation witnesses across `BN '09` (§3 online packing
& §4.3 box-constrained covering), `AAP '93` (`O(log L)` throughput routing + `P_8, B = 4` witness),
`AAPW '01` (known-duration `O(log(L T))`, non-preemptive `Ω(T)`, non-rerouting `Ω(√m)`,
doubling-age rerouting `O(log T · log m)`), `AAABN '09` (§3 deterministic pessimistic
derandomization), `AAABN '06` (cut-covering + tree lift), `IW '91` (`O(log k)` UB + `D_{2^h}`
deterministic `Ω(log k)` LB), and `BC '97` (`O(log k)` online Steiner forest) in one Peano-free
theorem. -/
theorem online_primal_dual_packing_routing_network_triad :
    -- (1) `BN '09` §3 online packing (`O(log(d B))` / `O(log n)` + dual monotonicity + witness):
    ((∀ {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp) {δ : ℝ}, 0 < δ →
        IsPackingDualFeasible lp (bn09PackDual lp env δ) ∧
          IsPackingFeasible lp (bn09PackPrimal lp env δ) ∧
          ∀ y_opt : Fin k → ℝ, IsPackingFeasible lp y_opt →
            packingObj lp y_opt ≤
              2 * ((Real.exp δ - 1) / δ) * (δ + Real.log (2 * (env.d : ℝ) * env.B)) *
                packingObj lp (bn09PackPrimal lp env δ)) ∧
      (∀ {n k : ℕ}, 1 ≤ n → ∀ (lp : PackingLP n k) (env : PackingEnvelope lp), env.d ≤ n →
        IsPackingFeasible lp (bn09PackPrimal lp env (1 / 2)) ∧
          ∀ y_opt : Fin k → ℝ, IsPackingFeasible lp y_opt →
            packingObj lp y_opt ≤
              4 * (1 / 2 + Real.log (2 * (n : ℝ) * env.B)) *
                packingObj lp (bn09PackPrimal lp env (1 / 2))) ∧
      (∀ {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp) {δ : ℝ}, 0 < δ →
        ∀ {s t : ℕ}, s ≤ t → ∀ j : Fin n,
          (bn09PackPrefix lp env δ s).u j / lp.b j ≤
            (bn09PackPrefix lp env δ t).u j / lp.b j) ∧
      (∀ (M : ℝ), 1 ≤ M →
        ∃ (lp : PackingLP 1 2) (yGreedy yOpt : Fin 2 → ℝ),
          IsPackingFeasible lp yGreedy ∧ IsPackingFeasible lp yOpt ∧
          packingObj lp yGreedy = 1 ∧ packingObj lp yOpt = M ∧
          ∃ env : PackingEnvelope lp,
            env.d = 1 ∧ env.B = M ∧
            IsPackingFeasible lp (bn09PackPrimal lp env (1 / 2)) ∧
            packingObj lp yOpt ≤
              4 * (1 / 2 + Real.log (2 * M)) * packingObj lp (bn09PackPrimal lp env (1 / 2)))) ∧
    -- (2) `BN '09` §4.3 box-constrained `0 ≤ x_j ≤ 1` covering (`O(log n)` + `11` vs `2` witness):
    ((∀ {m n P : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n) {M₀ : ℝ}, 0 < M₀ →
        ∀ {x_opt : Fin n → ℝ}, IsBoxCoverPrimalFeasible lp x_opt →
        boxCoverObj lp x_opt ≤ M₀ * (2 : ℝ) ^ P →
        M₀ * (2 : ℝ) ^ P ≤ 2 * boxCoverObj lp x_opt →
        IsBoxCoverPrimalFeasible lp (bn09BoxPhaseRun hn lp (M₀ * (2 : ℝ) ^ P) (1 / 2)).x ∧
          ∑ p ∈ Finset.range (P + 1),
            (M₀ * (2 : ℝ) ^ p / 2 +
              2 * (1 / 2 + Real.log (2 * (n : ℝ))) * (M₀ * (2 : ℝ) ^ p)) ≤
            8 * (1 / 2 + Real.log (2 * (n : ℝ)) + 1 / 4) * boxCoverObj lp x_opt) ∧
      (∃ (lp : BoxCoveringLP 1 2) (xUnc : Fin 2 → ℝ) (yUnc : Fin 1 → ℝ)
          (xBox : Fin 2 → ℝ) (yBox : Fin 1 → ℝ) (zBox : Fin 2 → ℝ),
        (IsUnconstrainedCoverFeasible lp xUnc ∧ IsUnconstrainedCoverDualFeasible lp yUnc ∧
          boxCoverObj lp xUnc = 2 ∧ ∑ i : Fin 1, lp.b i * yUnc i = 2 ∧
          1 < xUnc 0 ∧ ¬ IsBoxCoverPrimalFeasible lp xUnc) ∧
        (IsBoxCoverPrimalFeasible lp xBox ∧ IsBoxCoverDualFeasible lp yBox zBox ∧
          boxCoverObj lp xBox = 11 ∧ boxCoverDualObj lp yBox zBox = 11 ∧
          ∀ x' : Fin 2 → ℝ, IsBoxCoverPrimalFeasible lp x' → 11 ≤ boxCoverObj lp x'))) ∧
    -- (3) `AAP '93` (`O(log L)` vs `2 B + 1` + `P_8, B = 4` `16 / 9 ≤ 9` vs `16`) & `AAPW '01`:
    (((∀ {B L : ℝ}, 1 ≤ L → Real.log (2 * L) ≤ B → aapBound B L ≤ 1 + 4 * Real.log (2 * L)) ∧
        ((aapBound 4 8 = 9 ∧ (2 : ℝ) * 4 + 1 = 9) ∧
          (aapBound 64 8 < 13 ∧ (129 : ℝ) = 2 * 64 + 1))) ∧
      (∀ {m k : ℕ} (inst : ThroughputRoutingInst m k), inst.T = 1 →
        IsThroughputFeasible inst (aap93Run inst).acc ∧
          ∀ opt : Finset (Fin k), IsThroughputFeasible inst opt →
            throughputProfit inst opt ≤ aapBound (inst.B : ℝ) (inst.L : ℝ) *
              throughputProfit inst (aap93Run inst).acc) ∧
      (∃ (instUnw : ThroughputRoutingInst 8 36) (optSet : Finset (Fin 36)),
        (IsThroughputFeasible instUnw optSet ∧ throughputProfit instUnw optSet = 32) ∧
        (throughputProfit instUnw (aap93Run instUnw).acc = 18 ∧
          (32 : ℝ) / 18 = 16 / 9 ∧ (16 : ℝ) / 9 ≤ aapBound 4 8 ∧ aapBound 4 8 = 9) ∧
        ((4 * (1 / 2) : ℝ) = 2 ∧ (32 : ℝ) / (4 * (1 / 2)) = 16)) ∧
      (∀ {m k : ℕ} (vc : VirtualCircuitInst m k),
        IsVCTimeFeasible vc (aap93Run (timeExpandInst vc)).acc ∧
          (∀ opt : Finset (Fin k), IsVCTimeFeasible vc opt →
            (opt.card : ℝ) ≤ aapBound (vc.B : ℝ) ((vc.L * vc.T : ℕ) : ℝ) *
              ((aap93Run (timeExpandInst vc)).acc.card : ℝ)) ∧
          (Real.log (2 * ((vc.L * vc.T : ℕ) : ℝ)) ≤ (vc.B : ℝ) →
            aapBound (vc.B : ℝ) ((vc.L * vc.T : ℕ) : ℝ) ≤
              1 + 4 * Real.log (2 * ((vc.L * vc.T : ℕ) : ℝ)))) ∧
      (∀ (T : ℕ), 1 ≤ T → ∀ (acceptFirst : Bool),
        (acceptFirst = false →
          ∃ vc : VirtualCircuitInst 1 1,
            vc.B = 1 ∧ vc.T = T ∧
            IsVCTimeFeasible vc (Finset.univ : Finset (Fin 1)) ∧
            (Finset.univ : Finset (Fin 1)).card = 1) ∧
        (acceptFirst = true →
          ∃ vc : VirtualCircuitInst 1 (1 + T),
            vc.B = 1 ∧ vc.T = T ∧
            ∃ opt : Finset (Fin (1 + T)),
              IsVCTimeFeasible vc opt ∧ opt.card = T ∧
              ∀ alg : Finset (Fin (1 + T)),
                (0 : Fin (1 + T)) ∈ alg → IsVCTimeFeasible vc alg →
                alg.card ≤ 1 ∧ (T : ℝ) * (alg.card : ℝ) ≤ (opt.card : ℝ))) ∧
      (∀ (K : ℕ), 1 ≤ K →
        ∀ (algChoice : Fin (2 * K * K) → Fin (2 * K + 1) → Fin (2 * K * (K + 1))),
        (∀ t r, (algChoice t r).1 < 2 * K ∨ (algChoice t r).1 = 2 * K + t.1) →
        ∃ surv : Finset (Fin (2 * K * K) × Fin (2 * K + 1)),
          (∃ optRoute : Fin (2 * K * K) × Fin (2 * K + 1) → Fin (2 * K * (K + 1)),
            (∀ x ∈ surv, (optRoute x).1 < 2 * K ∨ (optRoute x).1 = 2 * K + x.1.1) ∧
            (∀ e : Fin (2 * K * (K + 1)), (surv.filter fun x => optRoute x = e).card ≤ 1)) ∧
          (∃ e : Fin (2 * K * (K + 1)),
            K ≤ (surv.filter fun x => algChoice x.1 x.2 = e).card) ∧
          2 * K * (K + 1) ≤ 4 * K * K) ∧
      (∀ (m T C_opt : ℕ), 1 ≤ m → 1 ≤ T → 1 ≤ C_opt →
        ∀ (classPhaseLoad : Fin (Nat.clog 2 (T + 1) + 1) → Fin 2 → Fin m → ℝ),
        (∀ j : Fin (Nat.clog 2 (T + 1) + 1), ∀ p : Fin 2, ∀ e : Fin m,
          classPhaseLoad j p e ≤ 4 * (C_opt : ℝ) * Real.log (2 * (m : ℝ))) →
        (∀ d : ℕ, 1 ≤ d → d ≤ T → ∃ j : Fin (Nat.clog 2 (T + 1) + 1), d ≤ 2 ^ j.1) ∧
        (∀ e : Fin m,
          ∑ j : Fin (Nat.clog 2 (T + 1) + 1), (classPhaseLoad j 0 e + classPhaseLoad j 1 e) ≤
            8 * ((Nat.clog 2 (T + 1) + 1 : ℕ) : ℝ) * (C_opt : ℝ) * Real.log (2 * (m : ℝ))))) ∧
    -- (4) `AAABN '09` (`9 / 16 → 0` + `O(log n)` derand), `AAABN '06`, `IW '91`, & `BC '97`:
    ((∃ (sets : Fin 2 → Finset (Fin 1)) (p : Fin 2 → ℝ),
        let p' := Function.update p 0 0
        scFailPot sets Finset.univ ∅ p = 9 / 16 ∧
          scFailPot sets Finset.univ {0} p' = 0 ∧
          scFailPot sets Finset.univ ∅ p' = 3 / 4 ∧
          p 0 * scFailPot sets Finset.univ {0} p' +
            (1 - p 0) * scFailPot sets Finset.univ ∅ p' = 9 / 16) ∧
      (∀ {m n T : ℕ}, 1 ≤ n → ∀ (inst : SetCoverInst m n) {M : ℝ}, 0 < M →
        ∀ (inc : Fin T → Fin m × ℝ), (∀ t : Fin T, 0 ≤ (inc t).2) →
        Real.log (3 * (n : ℝ)) *
          ∑ j : Fin m, inst.c j * (aaabn09OnlinePrefix inst M inc T).2 j ≤ M →
        (∀ s ≤ T, (aaabn09OnlinePrefix inst M inc s).1 ⊆
          (aaabn09OnlinePrefix inst M inc T).1) ∧
        (∀ e : Fin n,
          1 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ∈ inst.sets j),
            (aaabn09OnlinePrefix inst M inc T).2 j →
          isElementCovered inst.sets (aaabn09OnlinePrefix inst M inc T).1 e) ∧
        (∑ j ∈ (aaabn09OnlinePrefix inst M inc T).1, inst.c j ≤ (5 / 3) * M)) ∧
      (∀ {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k),
        let st := aaabn06Run hm inst
        let fracFactor := 3 * (1 / 2 + Real.log (2 * (m : ℝ) + 1))
        IsCutLPFeasible inst st.x ∧
          (∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
            cutLPCost inst st.x ≤ fracFactor * cutLPCost inst x_opt) ∧
          (∀ {α_emb γ_tree expectedTreeCost algCost : ℝ},
            0 ≤ α_emb → 0 ≤ γ_tree →
            expectedTreeCost ≤ α_emb * cutLPCost inst st.x →
            algCost ≤ γ_tree * expectedTreeCost →
            ∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
              algCost ≤ γ_tree * α_emb * fracFactor * cutLPCost inst x_opt)) ∧
      ((∀ h : ℕ, ∀ alg : OnlineSteinerStrategy (diamondGraph h) false,
          ∃ (l : List (diamondGraph h).V) (optS : Finset (diamondGraph h).E),
            optS.card ≤ 2 ^ h ∧
            (∀ x ∈ l, tpReach (diamondGraph h) optS false (diamondGraph h).u x) ∧
            iwFullCost h ≤ (alg.pick l).card ∧
            (1 ≤ h → ((iwFullCost h : ℝ) / ((2 ^ h : ℕ) : ℝ)) = 1 + (h : ℝ) / 2)) ∧
        ((iwFullCost 2 : ℝ) / 4 = 2 ∧ (iwFullCost 3 : ℝ) / 8 = 5 / 2)) ∧
      (∀ {m n k : ℕ}, 1 ≤ k → ∀ (G : WeightedSteinerGraph m n)
        (F_opt : Finset (Fin m)) {W_opt tinyCost : ℝ}, 0 < W_opt →
        (∑ e ∈ F_opt, G.w e = W_opt) → tinyCost ≤ W_opt →
        ∀ (scaleCost : Fin (Nat.clog 2 (4 * k) + 1) → ℝ),
        (∀ j : Fin (Nat.clog 2 (4 * k) + 1),
          ∃ (I : Finset (Fin k)) (anc part : Fin k → Fin n),
            let r := W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1
            (∀ i ∈ I, r ≤ G.dist (anc i) (part i)) ∧
            (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → r ≤ G.dist (anc i) (anc i')) ∧
            (∀ i ∈ I, ∃ l : List (Fin m), l.Nodup ∧ IsEdgeWalk G F_opt l (anc i) (part i)) ∧
            scaleCost j ≤ 2 * r * (I.card : ℝ)) →
        tinyCost + ∑ j : Fin (Nat.clog 2 (4 * k) + 1), scaleCost j ≤
          (1 + 4 * ((Nat.clog 2 (4 * k) + 1 : ℕ) : ℝ)) * W_opt)) := by
  have hBN_packW := bn09_packing_witness
  have hBN_boxW := bn09_box_eleven_vs_unconstrained_two_witness
  have hAAP_w := aap93_p8_b4_witness
  have hDer_w := aaabn09_pessimistic_nine_sixteenths_witness
  refine ⟨⟨fun {_ _} lp env {_} hδ => bn09_online_packing_log_dB_competitive lp env hδ,
      fun {_ _} hn lp env hdn => bn09_online_packing_log_n_specialization hn lp env hdn,
      fun {_ _} lp env {_} hδ {_ _} hst j => bn09PackRun_dual_monotone lp env hδ hst j,
      fun M hM => ⟨_, _, _, (hBN_packW M hM).1, (hBN_packW M hM).2.1, (hBN_packW M hM).2.2.1,
        (hBN_packW M hM).2.2.2.1, (hBN_packW M hM).2.2.2.2⟩⟩,
    ⟨fun {_ _ _} hn lp {_} hM₀ {_} hx_opt hreach hupper =>
        bn09_box_doubling_competitive hn lp hM₀ hx_opt hreach hupper,
      ⟨_, _, _, _, _, _, hBN_boxW.1, hBN_boxW.2⟩⟩,
    ⟨⟨fun {_ _} hL hB => aapBound_le_log hL hB, aapBound_p8_and_largeB_sep⟩,
      fun {_ _} inst hT => aap93_throughput_competitive inst hT,
      ⟨_, _, hAAP_w.1, hAAP_w.2.1, hAAP_w.2.2⟩,
      fun {_ _} vc => aapw01_known_duration_throughput vc,
      fun T hT b => aapw01_unknown_duration_nonpreemptive_lb T hT b,
      fun K hK alg hval =>
        match aapw01_non_rerouting_sqrt_m_congestion_lb K hK alg hval with
        | ⟨surv, ⟨optRoute, hor, hcard⟩, hcong, hm⟩ =>
          ⟨surv, ⟨optRoute, fun x hx => match hor x hx with
            | Or.inl h => Or.inl h
            | Or.inr heq => Or.inr (congrArg Fin.val heq), hcard⟩, hcong, hm⟩,
      fun m T C hm hT hC cls hcls => aapw01_rerouting_log_congestion m T C hm hT hC cls hcls⟩,
    ⟨⟨_, _, hDer_w⟩,
      fun {_ _ _} hn inst {_} hM inc hinc hbud =>
        aaabn09_online_pessimistic_derand hn inst hM inc hinc hbud,
      fun {_ _} hm inst => aaabn06_fractional_cut_covering_and_tree_lift hm inst,
      ⟨fun h alg => iw91_diamond_lower_bound h alg, iw91_d4_d8_witness.2.2⟩,
      fun {_ _ _} hk G F_opt {_ _} hW hF ht sc hs =>
        bc97_online_steiner_forest_log_k hk G F_opt hW hF ht sc hs⟩⟩

/-! ## Section 2: Online `Θ(log k)` vs. Offline `O(1)` Steiner Network Dichotomy -/

/-- **Online `Θ(log k)` vs. Offline `(2 - 2 / k)` / `1 / 2`-BFS Steiner Network Dichotomy
(`online_vs_offline_steiner_network_dichotomy`):**
Directly bridges the new online primal-dual / network-design suite with
`PNP.GoemansWilliamsonConstrainedForestCore` and `PNP.JainSkewSupermodularUncrossingCore`:
1. **Offline Synchronized Primal-Dual & Reverse-Delete (`GW '95`):**
   Every `0–1` proper cut requirement achieves `(2 - 2 / k) · OPT` (`cycle_integrality_gap_parametric`
   attaining `2 - 2 / k`, plus `gw_reverse_delete_necessity_witness` collapsing raw `26 > 2 · 10`
   to `10 = OPT`);
2. **Offline Skew-Supermodular Iterative Rounding (`Jain '01`):**
   Every strictly fractional BFS satisfies `∃ e, x*_e ≥ 1 / 2` (`C_5`: `LP = 5 / 2, OPT = 4`,
   exact `8 / 5 = 2 - 2 / 5` non-TU gap; `K_5` balanced-2-cut counterexample proves necessity of
   skew-supermodularity with `∀ e, x*_e = 1 / 3 < 1 / 2`);
3. **Irrevocable Online `Θ(log k)` Threshold (`IW '91` & `BC '97`):**
   Online terminal arrival breaks offline `2`-approximation cleanly (`IW '91` `D_{2^h}` forces
   `1 + h / 2 = Ω(log k)`, witnessed at `D_4` ratio `2` and `D_8` ratio `5 / 2 > 2`, matched by
   `IW '91` greedy `O(log k)` and `BC '97` `O(log k)` online Steiner forest). -/
theorem online_vs_offline_steiner_network_dichotomy :
    -- (1) Offline `GW '95` `(2 - 2 / k)` primal-dual + reverse-delete + `C_k` gap:
    ((∀ {n : ℕ} {G : PNP.GoemansWilliamsonConstrainedForestCore.GWGraph n}
        {f : Finset (Fin n) → Bool},
        PNP.GoemansWilliamsonConstrainedForestCore.IsProperCutReq f →
        ∀ {F' : Finset (Fin G.edges.length)},
        PNP.GoemansWilliamsonConstrainedForestCore.IsMinimalCutCover G f F' →
        ∀ (R : PNP.GoemansWilliamsonConstrainedForestCore.GWMoatRun G f F') {k : ℕ}, 2 ≤ k →
        (∀ t : Fin R.numStages,
          ((R.stagePart t).filter fun C => f C = true).card ≤ k) →
        (PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost G F' : ℚ) ≤
          (2 - 2 / (k : ℚ)) * R.dual.val ∧
        (∀ F_opt : Finset (Fin G.edges.length),
          PNP.GoemansWilliamsonConstrainedForestCore.IsCutCoverFeasible G f F_opt →
          (PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost G F' : ℚ) ≤
            (2 - 2 / (k : ℚ)) *
              (PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost G F_opt : ℚ))) ∧
      (2 * 10 < PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost
          PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
          PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelRawOrder.toFinset ∧
        PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost
          PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
          (PNP.GoemansWilliamsonConstrainedForestCore.reverseDelete
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelReq
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelRawOrder) = 10) ∧
      (∀ (k : ℕ), 3 ≤ k →
        (((k - 1 : ℕ) : ℚ) / ((k : ℚ) / 2) = 2 - 2 / (k : ℚ)))) ∧
    -- (2) Offline `Jain '01` skew-supermodular `1 / 2`-BFS + `C_5` (`8 / 5`) vs `K_5` (`1 / 3 < 1 / 2`):
    ((∀ {n m : Nat} (_hm : 1 ≤ m) {G : PNP.JainSkewSupermodularUncrossingCore.UndirEdgeSet n m}
        {f : Finset (Fin n) → ℤ},
        PNP.JainSkewSupermodularUncrossingCore.IsSkewSupermodular f →
        ∀ {x : Fin m → ℚ},
        PNP.JainSkewSupermodularUncrossingCore.IsCutCoverLPFeasible G f x →
        (∀ e : Fin m, 0 < x e) →
        Submodule.span ℚ
          {v : Fin m → ℚ | ∃ S : Finset (Fin n),
            PNP.JainSkewSupermodularUncrossingCore.IsTightCut G f x S ∧
              PNP.JainSkewSupermodularUncrossingCore.cutRowVec G S = v} = ⊤ →
        ∃ e : Fin m, (1 / 2 : ℚ) ≤ x e) ∧
      ((PNP.JainSkewSupermodularUncrossingCore.c5SingletonMat.det = 2 ∧
          ¬PNP.JainSkewSupermodularUncrossingCore.c5SingletonMat.IsTotallyUnimodular) ∧
        ((4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (8 / 5 : ℚ) = 2 - 2 / 5)) ∧
      (¬PNP.JainSkewSupermodularUncrossingCore.IsSkewSupermodular
          PNP.JainSkewSupermodularUncrossingCore.k5BalancedTwoCutReq ∧
        ∀ e : Fin 10, PNP.JainSkewSupermodularUncrossingCore.k5ThirdVec e < (1 / 2 : ℚ))) ∧
    -- (3) Online irrevocable `Θ(log k)` threshold (`IW '91` UB & `D_4`/`D_8` LB + `BC '97` forest):
    ((∀ {k : ℕ} (hk : 2 ≤ k) {W_opt : ℝ}, 0 ≤ W_opt →
        ∀ (costs : Fin (k - 1) → ℝ) (σ : Equiv.Perm (Fin (k - 1))),
        costs (σ ⟨0, Nat.sub_pos_of_lt hk⟩) ≤ W_opt →
        (∀ r : Fin (k - 1), ((r.1 + 1 : ℕ) : ℝ) * costs (σ r) ≤ 2 * W_opt) →
        ∑ i : Fin (k - 1), costs i ≤ (2 * harmonicReal (k - 1) - 1) * W_opt ∧
          (2 * harmonicReal (k - 1) - 1) * W_opt ≤ (2 * Real.log (k : ℝ) + 1) * W_opt) ∧
      ((iwFullCost 2 : ℝ) / 4 = 2 ∧ (iwFullCost 3 : ℝ) / 8 = 5 / 2) ∧
      (∀ {m n k : ℕ}, 1 ≤ k → ∀ (G : WeightedSteinerGraph m n)
        (F_opt : Finset (Fin m)) {W_opt tinyCost : ℝ}, 0 < W_opt →
        (∑ e ∈ F_opt, G.w e = W_opt) → tinyCost ≤ W_opt →
        ∀ (scaleCost : Fin (Nat.clog 2 (4 * k) + 1) → ℝ),
        (∀ j : Fin (Nat.clog 2 (4 * k) + 1),
          ∃ (I : Finset (Fin k)) (anc part : Fin k → Fin n),
            let r := W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1
            (∀ i ∈ I, r ≤ G.dist (anc i) (part i)) ∧
            (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → r ≤ G.dist (anc i) (anc i')) ∧
            (∀ i ∈ I, ∃ l : List (Fin m), l.Nodup ∧ IsEdgeWalk G F_opt l (anc i) (part i)) ∧
            scaleCost j ≤ 2 * r * (I.card : ℝ)) →
        tinyCost + ∑ j : Fin (Nat.clog 2 (4 * k) + 1), scaleCost j ≤
          (1 + 4 * ((Nat.clog 2 (4 * k) + 1 : ℕ) : ℝ)) * W_opt)) := by
  have hrev := PNP.GoemansWilliamsonConstrainedForestCore.gw_reverse_delete_necessity_witness
  have hc5 := PNP.JainSkewSupermodularUncrossingCore.c5_half_bfs_and_eight_fifths_gap
  have hk5 := PNP.JainSkewSupermodularUncrossingCore.k5_non_skew_supermodular_one_third_counterexample
  refine ⟨⟨fun {_ _ _} hf {_} hmin R {_} hk hb =>
        let hgw :=
          PNP.GoemansWilliamsonConstrainedForestCore.gw95_primal_dual_approximation_theorem
            hf hmin R hk hb
        ⟨hgw.2.1, hgw.2.2⟩,
      ⟨hrev.2.2.2.2.1, hrev.2.2.2.2.2.2⟩,
      fun k hk => (PNP.GoemansWilliamsonConstrainedForestCore.cycle_integrality_gap_parametric k
        hk).2.2.2.2.2⟩,
    ⟨fun {_ _} hm {_ _} hf {_} hx hpos hspan =>
        PNP.JainSkewSupermodularUncrossingCore.jain01_fractional_bfs_exists_ge_half
          hm hf hx hpos hspan,
      ⟨hc5.2.2.2.2.1, hc5.2.2.2.2.2.2.2.2⟩,
      ⟨hk5.1.2.2, hk5.2.1.2.2⟩⟩,
    ⟨fun {_} hk {_} hW costs σ hf hg => iw91_greedy_log_k_upper_bound hk hW costs σ hf hg,
      iw91_d4_d8_witness.2.2,
      fun {_ _ _} hk G F_opt {_ _} hW hF ht sc hs =>
        bc97_online_steiner_forest_log_k hk G F_opt hW hF ht sc hs⟩⟩

/-! ## Section 3: Four Complexity-Barrier Scope Fences & Unconditional Atlas -/

/-- **Four Peano-Free Complexity-Barrier Fences (`online_pd_routing_four_barrier_fences`):**
Bridges online packing, throughput routing, and online Steiner network design with the repository's
four Peano-free complexity-theoretic barriers:
1. Relativization & Algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`);
2. Razborov–Rudich Natural Proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`);
3. Bounded-arithmetic `VTC⁰` KPT unprovability
   (`PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`);
4. Strict `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing hierarchy
   (`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem online_pd_routing_four_barrier_fences :
    -- (1) Relativization & Algebrization (`AlgebrizationBarrier`):
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      ((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (2) Natural Proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`):
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) `VTC⁰` KPT unprovability (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`):
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : Word → Bool) (fBit : SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
        TC0RefutationResistant f s →
        IsEmpty (SecondOrderKPTProof .vtc0
          [(cVar, circuitEncLenTerm nTerm sTerm)]
          [circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- (4) `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast:
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hW := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨⟨h3.1.1, h3.1.2.1⟩, ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩,
    fun {_ _} F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw
        ρ s hPoly hn hs hspos hf hRes =>
      PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
        hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hspos hf hRes,
    ⟨hW.1.1, hW.1.2.1, hW.1.2.2.1, hW.1.2.2.2.1, hW.1.2.2.2.2.2⟩⟩

/-- **Complete Unconditional Online Packing, Routing, & Steiner Network Atlas (100% Peano-Free):**
Combines all concrete witnesses and general theorems across `BN '09` (§3 packing & §4.3 box
covering), `AAP '93` (`O(log L)` vs. `2 B + 1` & `P_8, B = 4`), `AAPW '01` (known/unknown
durations & rerouting), `AAABN '09`/`'06`, `IW '91`, `BC '97`, offline `GW '95` / `Jain '01`
dichotomies, all four Peano-free complexity-barrier fences (`Algebrization`, `NaturalProofs`,
`VTC⁰` KPT, `V⁰ ⊊ VTC⁰`), and `GrandBarrierSynthesis` constructive separations & 7-way
`¬InP satWord` equivalence. -/
theorem online_pd_routing_unconditional_atlas :
    -- (1) Concrete separation witnesses (`AAP '93`, `IW '91`, `GW '95`, `Jain '01`):
    (((aapBound 4 8 = 9 ∧ (2 : ℝ) * 4 + 1 = 9) ∧
        (aapBound 64 8 < 13 ∧ (129 : ℝ) = 2 * 64 + 1)) ∧
      ((iwFullCost 2 : ℝ) / 4 = 2 ∧ (iwFullCost 3 : ℝ) / 8 = 5 / 2) ∧
      (2 * 10 < PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost
          PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
          PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelRawOrder.toFinset ∧
        PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost
          PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
          (PNP.GoemansWilliamsonConstrainedForestCore.reverseDelete
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelReq
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelRawOrder) = 10) ∧
      ((PNP.JainSkewSupermodularUncrossingCore.c5SingletonMat.det = 2 ∧
          ¬PNP.JainSkewSupermodularUncrossingCore.c5SingletonMat.IsTotallyUnimodular) ∧
        ((4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (8 / 5 : ℚ) = 2 - 2 / 5)) ∧
      (¬PNP.JainSkewSupermodularUncrossingCore.IsSkewSupermodular
          PNP.JainSkewSupermodularUncrossingCore.k5BalancedTwoCutReq ∧
        ∀ e : Fin 10, PNP.JainSkewSupermodularUncrossingCore.k5ThirdVec e < (1 / 2 : ℚ))) ∧
    -- (2) Core online primal-dual, throughput, derandomization, & Steiner bounds:
    ((∀ {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp) {δ : ℝ}, 0 < δ →
        IsPackingDualFeasible lp (bn09PackDual lp env δ) ∧
          IsPackingFeasible lp (bn09PackPrimal lp env δ) ∧
          ∀ y_opt : Fin k → ℝ, IsPackingFeasible lp y_opt →
            packingObj lp y_opt ≤
              2 * ((Real.exp δ - 1) / δ) * (δ + Real.log (2 * (env.d : ℝ) * env.B)) *
                packingObj lp (bn09PackPrimal lp env δ)) ∧
      (∀ {m n P : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n) {M₀ : ℝ}, 0 < M₀ →
        ∀ {x_opt : Fin n → ℝ}, IsBoxCoverPrimalFeasible lp x_opt →
        boxCoverObj lp x_opt ≤ M₀ * (2 : ℝ) ^ P →
        M₀ * (2 : ℝ) ^ P ≤ 2 * boxCoverObj lp x_opt →
        IsBoxCoverPrimalFeasible lp (bn09BoxPhaseRun hn lp (M₀ * (2 : ℝ) ^ P) (1 / 2)).x ∧
          ∑ p ∈ Finset.range (P + 1),
            (M₀ * (2 : ℝ) ^ p / 2 +
              2 * (1 / 2 + Real.log (2 * (n : ℝ))) * (M₀ * (2 : ℝ) ^ p)) ≤
            8 * (1 / 2 + Real.log (2 * (n : ℝ)) + 1 / 4) * boxCoverObj lp x_opt) ∧
      (∀ {m k : ℕ} (inst : ThroughputRoutingInst m k), inst.T = 1 →
        IsThroughputFeasible inst (aap93Run inst).acc ∧
          ∀ opt : Finset (Fin k), IsThroughputFeasible inst opt →
            throughputProfit inst opt ≤ aapBound (inst.B : ℝ) (inst.L : ℝ) *
              throughputProfit inst (aap93Run inst).acc) ∧
      (∀ {m n T : ℕ}, 1 ≤ n → ∀ (inst : SetCoverInst m n) {M : ℝ}, 0 < M →
        ∀ (inc : Fin T → Fin m × ℝ), (∀ t : Fin T, 0 ≤ (inc t).2) →
        Real.log (3 * (n : ℝ)) *
          ∑ j : Fin m, inst.c j * (aaabn09OnlinePrefix inst M inc T).2 j ≤ M →
        (∀ s ≤ T, (aaabn09OnlinePrefix inst M inc s).1 ⊆
          (aaabn09OnlinePrefix inst M inc T).1) ∧
        (∀ e : Fin n,
          1 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ∈ inst.sets j),
            (aaabn09OnlinePrefix inst M inc T).2 j →
          isElementCovered inst.sets (aaabn09OnlinePrefix inst M inc T).1 e) ∧
        (∑ j ∈ (aaabn09OnlinePrefix inst M inc T).1, inst.c j ≤ (5 / 3) * M)) ∧
      (∀ {m k : ℕ} (hm : 1 ≤ m) (inst : CutCoveringNetInst m k),
        let st := aaabn06Run hm inst
        let fracFactor := 3 * (1 / 2 + Real.log (2 * (m : ℝ) + 1))
        IsCutLPFeasible inst st.x ∧
          (∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
            cutLPCost inst st.x ≤ fracFactor * cutLPCost inst x_opt) ∧
          (∀ {α_emb γ_tree expectedTreeCost algCost : ℝ},
            0 ≤ α_emb → 0 ≤ γ_tree →
            expectedTreeCost ≤ α_emb * cutLPCost inst st.x →
            algCost ≤ γ_tree * expectedTreeCost →
            ∀ x_opt : Fin m → ℝ, IsCutLPFeasible inst x_opt →
              algCost ≤ γ_tree * α_emb * fracFactor * cutLPCost inst x_opt))) ∧
    -- (3) Four Peano-free barriers & choice-free constructive separations (`GrandBarrierSynthesis`):
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
          (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) := by
  have hTri := online_primal_dual_packing_routing_network_triad
  have hDic := online_vs_offline_steiner_network_dichotomy
  have hBar := online_pd_routing_four_barrier_fences
  have hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨⟨hTri.2.2.1.1.2, hDic.2.2.2.1, hDic.1.2.1, hDic.2.1.2.1, hDic.2.1.2.2⟩,
    ⟨hTri.1.1, hTri.2.1.1, hTri.2.2.1.2.1, hTri.2.2.2.2.1, hTri.2.2.2.2.2.1⟩,
    ⟨⟨hBar.1.1.1, hBar.1.2.2⟩, hBar.2.1, ⟨hBar.2.2.2.2.2.2.1, hBar.2.2.2.2.2.2.2⟩,
      ⟨hc.2.1, h7.1⟩⟩⟩

/-! ## Section 4: Isolated Peano-Conditional Grand Barrier Capstone -/

section PeanoCapstone

/-- **Grand Online Primal-Dual, Routing, Steiner, & Four-Barrier Capstone (Isolated Peano
Hypothesis):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
final capstone uniting the Peano-free `online_pd_routing_unconditional_atlas` and
`online_vs_offline_steiner_network_dichotomy` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping unrelativized
`P vs NP` honestly open. -/
theorem online_pd_routing_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Online primal-dual, routing, derandomization, & Steiner separation bounds:
    (((aapBound 4 8 = 9 ∧ aapBound 64 8 < 13) ∧
        ((iwFullCost 2 : ℝ) / 4 = 2 ∧ (iwFullCost 3 : ℝ) / 8 = 5 / 2) ∧
        (2 * 10 < PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelRawOrder.toFinset ∧
          PNP.GoemansWilliamsonConstrainedForestCore.edgeSetCost
            PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
            (PNP.GoemansWilliamsonConstrainedForestCore.reverseDelete
              PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelGraph
              PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelReq
              PNP.GoemansWilliamsonConstrainedForestCore.gwRevDelRawOrder) = 10) ∧
        (PNP.JainSkewSupermodularUncrossingCore.c5SingletonMat.det = 2 ∧
          ¬PNP.JainSkewSupermodularUncrossingCore.IsSkewSupermodular
            PNP.JainSkewSupermodularUncrossingCore.k5BalancedTwoCutReq)) ∧
      (∀ {m n k : ℕ}, 1 ≤ k → ∀ (G : WeightedSteinerGraph m n)
        (F_opt : Finset (Fin m)) {W_opt tinyCost : ℝ}, 0 < W_opt →
        (∑ e ∈ F_opt, G.w e = W_opt) → tinyCost ≤ W_opt →
        ∀ (scaleCost : Fin (Nat.clog 2 (4 * k) + 1) → ℝ),
        (∀ j : Fin (Nat.clog 2 (4 * k) + 1),
          ∃ (I : Finset (Fin k)) (anc part : Fin k → Fin n),
            let r := W_opt / (2 * (k : ℝ)) * (2 : ℝ) ^ j.1
            (∀ i ∈ I, r ≤ G.dist (anc i) (part i)) ∧
            (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → r ≤ G.dist (anc i) (anc i')) ∧
            (∀ i ∈ I, ∃ l : List (Fin m), l.Nodup ∧ IsEdgeWalk G F_opt l (anc i) (part i)) ∧
            scaleCost j ≤ 2 * r * (I.card : ℝ)) →
        tinyCost + ∑ j : Fin (Nat.clog 2 (4 * k) + 1), scaleCost j ≤
          (1 + 4 * ((Nat.clog 2 (4 * k) + 1 : ℕ) : ℝ)) * W_opt)) ∧
    -- (2) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  have hAtl := online_pd_routing_unconditional_atlas
  have hDic := online_vs_offline_steiner_network_dichotomy
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨⟨⟨hAtl.1.1.1.1, hAtl.1.1.2.1⟩,
        hAtl.1.2.1,
        hAtl.1.2.2.1,
        ⟨hAtl.1.2.2.2.1.1.1, hAtl.1.2.2.2.2.1⟩⟩,
      hDic.2.2.2.2⟩,
    ⟨hfour.1.1.2.2.2.2.2.2, hfour.1.2⟩⟩

end PeanoCapstone

end PNP.OnlinePrimalDualPackingRoutingAndNetworkAtlas
