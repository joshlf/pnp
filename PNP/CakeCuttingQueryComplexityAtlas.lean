/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.CakeCuttingCommAndMonotonePPAD
import PNP.CakeCuttingQueryLBsCore
import PNP.CommunicationLandscapeGPWAtlas
import PNP.GPWQueryToCommClassLiftingCore
import PNP.GrandBarrierSynthesis
import PNP.NaturalProofsBarrier
import PNP.QueryTFNPAndProofDualityCore
import PNP.StromquistImpossibilityAndBoundedEF
import PNP.TFNPCommClassesAndLiftingCore
import PNP.TFNPCommComplexityAndQuantumAtlas
import PNP.TFNPSubclassesCore

/-!
# Cake-Cutting Query, Communication, & `TFNP`/`PPAD` Complexity Atlas

Master zero-direct-Mathlib-import synthesis uniting the three core cake-cutting modules
(`PNP.CakeCuttingQueryLBsCore`, `PNP.StromquistImpossibilityAndBoundedEF`, and
`PNP.CakeCuttingCommAndMonotonePPAD`) with the repository's query-`TFNP` / proof-complexity duality,
two-party communication complexity and GPW lifting landscape, `PV₁` bounded-arithmetic `EndOfLine`
totality, Razborov–Rudich Natural Proofs anti-largeness barrier, and Grand Barrier synthesis.

## Main Pillars
1. **Pillar I — Robertson–Webb Query Lower Bounds & Contiguous vs. Non-Contiguous Dichotomy
   (`pillar_i_robertson_webb_query_lbs_and_dichotomy`):**
   - Exact `n = 2` Cut-and-Choose (`2` RW queries, exact envy-freeness) vs. the `0`-query
     free-disposal negative control without completeness;
   - Edmonds–Pruhs (*SODA* 2006 / *ACM TALG* 2011) `Ω(n log n)` proportional RW query lower bound
     (`3 * n * log_4 n ≤ 4 * q` for all `n ≥ 4`, plus concrete `n = 4` `≥ 3`-query witness);
   - Procaccia (*Commun. ACM* 2013 / *Handbook of Computational Social Choice* 2016) `Ω(n²)`
     complete envy-free RW query lower bound (`n * (n - 1) ≤ 2 * q` on the uniform profile for all
     `n ≥ 2`, plus concrete `n = 3` threshold and split-cell boost witness), stated strictly as
     Procaccia's classical theorem without claiming optimality or absence of subsequent lower-bound
     improvements;
   - Stromquist (*EJC* 2008) exact contiguous envy-free impossibility for all `n ≥ 3` and
     quantitative depth-`d` envy lower bound `(1/800) * (1/256)^d`;
   - Selfridge–Conway depth-`≤ 14` complete non-contiguous envy-free protocol, sharp `n = 3`
     contiguous vs. non-contiguous separation, Aziz–Mackenzie (*FOCS* 2016) domination group
     reduction, and the classical tower-vs-quadratic inequality `n² < n ^ (n ^ (n ^ (n ^ (n ^ n))))`
     (stated strictly as the classical Aziz–Mackenzie '16 theorem without claiming optimality or
     absence of subsequent upper-bound improvements).
2. **Pillar II — Two-Party Communication Complexity, Equitability vs. Envy-Freeness, & GPW Lifting
   (`pillar_ii_comm_equitability_hierarchy_and_gpw_lifting`):**
   - Exact anti-aligned separation showing that `x = 1/2` is exact `0`-equitable yet induces `4/5`
     envy for both agents while Cut-and-Choose achieves exact envy-freeness in `2` RW queries;
   - Brânzei–Nisan (*EC* 2019 / *NeurIPS* 2022) `n = 2` `ε`-equitable communication membership
     `InFPcc ∩ InSOPLcc ∩ InPPADcc ∩ InPLScc` (`O(log²(1/ε))` bits) matched against the
     unconditional `2`-Lipschitz `Ω(log(1/ε))` leaf and bit lower bound;
   - `n = 3` contiguous `ε`-EF Robertson–Webb depth lower bound guard (`ε < (1/800) * (1/256)^d`);
   - Direct bridge to `CommunicationLandscapeGPWAtlas` (`P^{cc} = UP^{cc} ∩ coUP^{cc}`, total-function
     `D^{cc}(F) = Ω((U¹(F))^{5/4})`, partial-function GPW lifting, and Razborov's linear `BPP`
     lower bound for `DISJ`).
3. **Pillar III — `2D-Sperner`, `n = 4` Monotone vs. Non-Monotone `PPAD`-Completeness, & `TFNP`
   (`pillar_iii_sperner_monotone_ppad_and_tfnp_synthesis`):**
   - Deng–Qi–Saberi (*Oper. Res.* 2012) / Goldberg–Hollender–Suksompong (*JAIR* 2020) choice-free
     2D Sperner's lemma, kernel-checked odd panchromatic triangle counts (`1` at `N = 2`, `3` at
     `N = 4`), `sperner2DFamily ∈ InPPAD`, and `n = 3` non-monotone hungry cake cutting in `InPPAD`;
   - Hollender–Rubinstein (*FOCS* 2023 / *J. ACM* 2025) strictly non-additive quadratic-synergy
     valuation witness and full `n = 4` complexity phase transition: monotone `2`-Lipschitz
     valuations lie in `InFP` and `InFPcc ∩ InSOPLcc`, whereas general non-monotone 4-agent hungry
     cake cutting is `PPAD`-complete, characterizes `InPPADcc` under polylog communication
     reductions, lies outside `InFP ∪ InPLS`, and receives an `Ind_{M^5}`-lifted witness outside
     `InFPcc`;
   - Direct bridge to `GKRSQueryTFNPDuality` (`FP^{dt}` ↔ `TreeRes` depth, `TFNP^{dt}` inclusions),
     `TFNPSubclassesCore` (choice-free `PV₁` `EndOfLine` totality), `BCEIPTFNP` (black-box `TFNP`
     pentagram separations), and `TFNPCommComplexityAndQuantumAtlas` (`TFNP^{cc}` lattice,
     `liftedPHPCommFamily ∉ InPLScc`, and GPW relational lifting).
4. **Pillar IV — Unconditional Natural Proofs / Anti-Largeness & Single Isolated Peano Capstone:**
   - Unconditional Razborov–Rudich Natural Proofs barrier, `firstHardTable` anti-largeness escape,
     and Cook–Levin tableau non-extensionality (zero consistency assumptions);
   - A single isolated theorem (`cake_cutting_tfnp_comm_grand_barrier_capstone`) inside
     `section IsolatedPeanoConsistencyCapstone` carrying the sole
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption in the four-module
     series, uniting the unconditional cake-cutting atlas with `GrandBarrierSynthesis` and
     `TFNPCommComplexityAndQuantumAtlas`.

## Verified Peer-Reviewed Literature (`15` DOIs, `0` Preprints)
- Shimon Even & Azaria Paz, "A note on cake cutting," *Discrete Appl. Math.* 7(3):285–296 (1984),
  `doi:10.1016/0166-218x(84)90005-2`.
- Steven J. Brams & Alan D. Taylor, "An envy-free cake division protocol," *Amer. Math. Monthly*
  102(1):9–18 (1995), `doi:10.1080/00029890.1995.11990526`.
- Jack Robertson & William Webb, *Cake-Cutting Algorithms: Be Fair If You Can*, A K Peters (1998),
  `doi:10.1201/9781439863855`.
- Jeff Edmonds & Kirk Pruhs, "Cake cutting really is not a piece of cake," *SODA* 2006,
  `doi:10.1145/1109557.1109588`, and *ACM Trans. Algorithms* 7(4):51 (2011),
  `doi:10.1145/2000807.2000819`.
- Walter Stromquist, "Envy-free cake divisions cannot be found by finite protocols,"
  *Electron. J. Combin.* 15(1):R11 (2008), `doi:10.37236/735`.
- Xiaotie Deng, Qi Qi, & Amin Saberi, "Algorithmic solutions for envy-free cake cutting,"
  *Oper. Res.* 60(6):1461–1476 (2012), `doi:10.1287/opre.1120.1116`.
- Ariel D. Procaccia, "Cake cutting: not just child's play," *Commun. ACM* 56(7):78–87 (2013),
  `doi:10.1145/2483852.2483870`, and "Cake cutting algorithms," in *Handbook of Computational Social
  Choice*, Cambridge Univ. Press (2016), `doi:10.1017/CBO9781107446984.014`.
- Haris Aziz & Simon Mackenzie, "A discrete and bounded envy-free cake cutting protocol for any
  number of agents," *FOCS* 2016, `doi:10.1109/FOCS.2016.52`.
- Simina Brânzei & Noam Nisan, "Communication complexity of cake cutting," *EC* 2019,
  `doi:10.1145/3328526.3329644`, and "The query complexity of cake cutting," *NeurIPS* 2022,
  `doi:10.52202/068431-2747`.
- Paul W. Goldberg, Alexandros Hollender, & Warut Suksompong, "Contiguous cake cutting: hardness
  results and approximation algorithms," *J. Artif. Intell. Res.* 69:109–141 (2020),
  `doi:10.1613/jair.1.12222`.
- Alexandros Hollender & Aviad Rubinstein, "Envy-free cake-cutting for four agents," *FOCS* 2023,
  `doi:10.1109/FOCS57990.2023.00015`, and *J. ACM* 72(6):41 (2025), `doi:10.1145/3765615`.

## External Lean 4 Prior-Art Credits
This four-module formalization complements and extends beyond prior public Lean 4 developments:
- `https://github.com/cslib-community/cslib-frontier` (`GameTheory/FairDivision/{Basic,Proportional,
  SelfridgeConway}.lean` classical upper bounds and `TFNP/Subclasses/SpernerHardness.lean`);
- `https://github.com/facebookresearch/atlas-lean` (`FairDivision/{RobertsonWebb,RentalHarmony}.lean`
  existence and model interfaces);
- `https://github.com/nikhgarg/EconCSLib` (`LMMS04FairDivision/MainTheorems.lean` indivisible-goods
  fair division);
- `https://github.com/Shreyas4991/Algolean` (`Algolean/Models/RobertsonWebb.lean` Robertson–Webb
  model definitions);
- `https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop` (`CakeCutting.DetLB`, `Cake.Cubic`,
  and `Cake.SingleLog` formalizing cubic deterministic and randomized envy-free Robertson–Webb query
  bounds).
-/

set_option autoImplicit false

namespace PNP.CakeCuttingQueryComplexityAtlas

/-! ## Pillar I: Robertson–Webb Query Lower Bounds & Contiguous vs. Non-Contiguous Dichotomy -/

/-- **Pillar I Unconditional Synthesis (`pillar_i_robertson_webb_query_lbs_and_dichotomy`):**
Unites the exact `n = 2` Cut-and-Choose upper bound and free-disposal negative control, the
Edmonds–Pruhs ('06/'11) `Ω(n log n)` proportional query lower bound, the Procaccia ('09/'13/'16)
`Ω(n²)` complete envy-free query lower bound, the Stromquist ('08) `n ≥ 3` contiguous impossibility
and quantitative depth-`d` envy lower bound, the Selfridge–Conway depth-`≤ 14` non-contiguous
protocol and `n = 3` contiguous-vs-non-contiguous separation, and the Aziz–Mackenzie ('16)
domination group reduction and classical tower-vs-quadratic separation. -/
theorem pillar_i_robertson_webb_query_lbs_and_dichotomy :
    -- (1) Exact `n = 2` Cut-and-Choose (`2` RW queries, exact EF) & `0`-query free-disposal control:
    ((∀ v : Fin 2 → PNP.CakeCuttingQueryLBsCore.CakeVal,
        PNP.CakeCuttingQueryLBsCore.cutAndChooseRWProtocol.queriesUsed v = 2 ∧
        PNP.CakeCuttingQueryLBsCore.IsEnvyFree v
          (PNP.CakeCuttingQueryLBsCore.cutAndChooseRWProtocol.run v).toAllocation) ∧
      (∀ (n : Nat) (v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal),
        (PNP.CakeCuttingQueryLBsCore.freeDisposalEmptyProtocol n).queriesUsed v = 0 ∧
        PNP.CakeCuttingQueryLBsCore.IsEnvyFree v
          ((PNP.CakeCuttingQueryLBsCore.freeDisposalEmptyProtocol n).run v))) ∧
    -- (2) Edmonds–Pruhs ('06/'11) `Ω(n log n)` proportional RW query lower bound & `n = 4` witness:
    ((∀ {n : Nat}, 4 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
          (∀ v, PNP.CakeCuttingQueryLBsCore.IsProportional v (p.run v)) →
          ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
            3 * n * Nat.log 4 n ≤ 4 * p.queriesUsed v) ∧
      (∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 4 (PNP.CakeCuttingQueryLBsCore.Allocation 4),
        (∀ v, PNP.CakeCuttingQueryLBsCore.IsProportional v (p.run v)) →
        ∃ v : Fin 4 → PNP.CakeCuttingQueryLBsCore.CakeVal, 3 ≤ p.queriesUsed v)) ∧
    -- (3) Procaccia ('09/'13/'16) `Ω(n²)` complete EF RW query lower bound & `n = 3` witness:
    ((∀ {n : Nat}, 2 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
          (p.run (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)).IsComplete →
          (∀ v, PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)) →
          n * (n - 1) ≤
            2 * p.queriesUsed (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)) ∧
      (∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3 (PNP.CakeCuttingQueryLBsCore.Allocation 3),
        (p.run (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)).IsComplete →
        (∀ v, PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)) →
        3 ≤ p.queriesUsed (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal))) ∧
    -- (4) Stromquist ('08) `n ≥ 3` contiguous impossibility & quantitative depth-`d` envy LB:
    ((∀ {n : Nat}, 3 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n
            (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation n),
          ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
            ¬ ((p.run v).toAllocation.IsComplete ∧
               PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v).toAllocation)) ∧
      (∀ {d : Nat}
          (p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3
            (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation 3)),
        p.DepthLe d →
        ∃ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
          PNP.StromquistImpossibilityAndBoundedEF.IsStromquistRigid v ∧
          ((p.run v).toAllocation.IsComplete →
            ∃ i j : Fin 3,
              (v i).allocVal ((p.run v).toAllocation.pieces i) +
                (1 / 800 : ℚ) * (1 / 256 : ℚ) ^ d ≤
              (v i).allocVal ((p.run v).toAllocation.pieces j)))) ∧
    -- (5) Selfridge–Conway `n = 3` separation & Aziz–Mackenzie ('16) domination / tower bound:
    (((∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3
            (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation 3),
          ∃ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
            ¬ ((p.run v).toAllocation.IsComplete ∧
               PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v).toAllocation)) ∧
        (∃ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3
            (PNP.CakeCuttingQueryLBsCore.Allocation 3),
          p.DepthLe 14 ∧
          ∀ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
            (p.run v).IsComplete ∧ PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v))) ∧
      (∀ {n : Nat} {v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal}
          (P : PNP.StromquistImpossibilityAndBoundedEF.PartialEFAllocation n v)
          (D : Fin n → Bool),
        (∀ i j, D i = true → D j = false →
          PNP.StromquistImpossibilityAndBoundedEF.Dominates v P.alloc P.residue i j) →
        ∀ R : Fin n → List PNP.CakeCuttingQueryLBsCore.CakeInterval,
          (∀ i, D i = true → R i = []) →
          (∀ i j, 0 ≤ (v i).allocVal (R j)) →
          (∀ i j, (v i).allocVal (R j) ≤ (v i).allocVal P.residue) →
          (∀ i j, D i = false → (v i).allocVal (R j) ≤ (v i).allocVal (R i)) →
          ∀ i j : Fin n,
            (v i).allocVal (P.alloc.pieces j ++ R j) ≤
              (v i).allocVal (P.alloc.pieces i ++ R i)) ∧
      (∀ {n : Nat}, 2 ≤ n →
        n * n < PNP.StromquistImpossibilityAndBoundedEF.azizMackenzieBound n)) :=
  ⟨⟨fun v => ⟨PNP.CakeCuttingQueryLBsCore.cutAndChoose_queries_eq_two v,
      PNP.CakeCuttingQueryLBsCore.cutAndChoose_envyFree v⟩,
    fun n v => PNP.CakeCuttingQueryLBsCore.freeDisposalEmptyProtocol_zero_queries_envyFree n v⟩,
   ⟨fun hn p hprop => PNP.CakeCuttingQueryLBsCore.edmonds_pruhs_proportional_rw_lb hn p hprop,
    fun p hprop => PNP.CakeCuttingQueryLBsCore.edmonds_pruhs_n4_concrete_threshold p hprop⟩,
   ⟨fun hn p hcomp hef => PNP.CakeCuttingQueryLBsCore.procaccia_envy_free_rw_lb hn p hcomp hef,
    fun p hcomp hef => PNP.CakeCuttingQueryLBsCore.procaccia_n3_concrete_threshold p hcomp hef⟩,
   ⟨fun hn p => PNP.StromquistImpossibilityAndBoundedEF.stromquist_impossibility_ge3 hn p,
    fun p hd => PNP.StromquistImpossibilityAndBoundedEF.stromquist_quantitative_envy_lb p hd⟩,
   ⟨PNP.StromquistImpossibilityAndBoundedEF.contiguous_vs_noncontiguous_separation_n3,
    fun P D hdom R hRD hRnn hRle hRef =>
      PNP.StromquistImpossibilityAndBoundedEF.domination_group_reduction
        P D hdom R hRD hRnn hRle hRef,
    fun hn => PNP.StromquistImpossibilityAndBoundedEF.azizMackenzieBound_gt_sq hn⟩⟩

/-! ## Pillar II: Communication Complexity, Equitability vs. Envy-Freeness, & GPW Lifting -/

/-- **Pillar II Unconditional Synthesis (`pillar_ii_comm_equitability_hierarchy_and_gpw_lifting`):**
Connects the Brânzei–Nisan ('19/'22) equitability-vs-envy-freeness separation, `n = 2` `ε`-equitable
`InFPcc ∩ InSOPLcc ∩ InPPADcc ∩ InPLScc` communication upper bound, `Ω(log(1/ε))` `2`-Lipschitz
communication lower bound, and `n = 3` contiguous `ε`-EF depth guard directly with the repository's
BFS/GPW communication landscape (`P^{cc} = UP^{cc} ∩ coUP^{cc}`, total-function `D^{cc}` vs `U¹`
polynomial separation, partial-function GPW lifting, and Razborov's linear `DISJ` `BPP` lower
bound). -/
theorem pillar_ii_comm_equitability_hierarchy_and_gpw_lifting :
    -- (1) Equitability-vs-envy-freeness separation on `antiAlignedProfile`:
    (let A := (PNP.CakeCuttingCommAndMonotonePPAD.twoAgentContigAlloc (1 / 2)
        (by norm_num) (by norm_num)).toAllocation;
      A.IsComplete ∧
      PNP.CakeCuttingCommAndMonotonePPAD.IsExactEquitable
        PNP.CakeCuttingCommAndMonotonePPAD.antiAlignedProfile A ∧
      (∀ ε : ℚ, ε < 4 / 5 →
        ¬ PNP.StromquistImpossibilityAndBoundedEF.IsEpsEnvyFree ε
            PNP.CakeCuttingCommAndMonotonePPAD.antiAlignedProfile A) ∧
      (PNP.CakeCuttingQueryLBsCore.cutAndChooseRWProtocol.queriesUsed
          PNP.CakeCuttingCommAndMonotonePPAD.antiAlignedProfile = 2 ∧
        PNP.CakeCuttingQueryLBsCore.IsEnvyFree
          PNP.CakeCuttingCommAndMonotonePPAD.antiAlignedProfile
          (PNP.CakeCuttingQueryLBsCore.cutAndChooseRWProtocol.run
            PNP.CakeCuttingCommAndMonotonePPAD.antiAlignedProfile).toAllocation)) ∧
    -- (2) Brânzei–Nisan `n = 2` `ε`-equitable `InFPcc` upper bound & `Ω(log(1/ε))` lower bound:
    ((PNP.TFNPCommClassesAndLiftingCore.InFPcc
          PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily ∧
        PNP.TFNPCommClassesAndLiftingCore.InSOPLcc
          PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily ∧
        PNP.TFNPCommClassesAndLiftingCore.InPPADcc
          PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily ∧
        PNP.TFNPCommClassesAndLiftingCore.InPLScc
          PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily) ∧
      (∀ {M : Nat}, 1 ≤ M → ∀ {ε : ℚ}, 0 ≤ ε → ε < 1 / (M : ℚ) →
        ∀ π : PNP.DeterministicQueryLiftingCore.DetCommProtocol
            (PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2)
            (PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2) ℚ,
          (∀ x y : PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2,
            |x.1.cdf (π.eval x y) - (1 - y.1.cdf (π.eval x y))| ≤ ε) →
          M ≤ π.leafCount ∧ M ≤ 2 ^ π.ccCost ∧ Nat.log 2 M ≤ π.ccCost)) ∧
    -- (3) `n = 3` contiguous `ε`-EF Robertson–Webb depth lower bound guard:
    (∀ (d : Nat) (ε : ℚ), ε < (1 / 800 : ℚ) * (1 / 256 : ℚ) ^ d →
      ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3
          (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation 3),
        p.DepthLe d →
        ∃ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
          ¬ ((p.run v).toAllocation.IsComplete ∧
             PNP.StromquistImpossibilityAndBoundedEF.IsEpsEnvyFree ε v
               (p.run v).toAllocation)) ∧
    -- (4) Bridge to `CommunicationLandscapeGPWAtlas` & `GPWQueryToCommClassLiftingCore`:
    ((∀ F : PNP.CommunicationComplexityClassesCore.CommFamily,
        PNP.CommunicationComplexityClassesCore.InPcc F ↔
          PNP.CommunicationComplexityClassesCore.InUPcc F ∧
          PNP.CommunicationComplexityClassesCore.InCoUPcc F) ∧
      (∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : PNP.FiniteSearch.Assignment N → Bool,
          let m := M ^ 5
          ∃ U : PNP.CommunicationComplexityClassesCore.UnambigRectPartition
              (PNP.DeterministicQueryLiftingCore.liftedFn f m) true,
            ∀ π : PNP.DeterministicQueryLiftingCore.DetCommProtocol
                (PNP.TreeCPDensityCore.XDom N m)
                (PNP.TreeCPDensityCore.YDom N m) Bool,
              π.ComputesFn (PNP.DeterministicQueryLiftingCore.liftedFn f m) →
              (C * (Nat.log 2 U.size + 1)) ^ 5 < π.ccCost ^ 4) ∧
      (∀ {n M c : Nat} {f : PNP.FiniteSearch.Assignment n → Option Bool},
        1 ≤ n → 256 * n ≤ M →
        PNP.CommunicationComplexityClassesCore.HasPartialCCCost
          (PNP.GPWQueryToCommClassLiftingCore.liftedPartialFn f (M ^ 5)) c →
        ∃ d : Nat,
          PNP.GPWQueryToCommClassLiftingCore.HasPartialDTDepth f d ∧
          d * Nat.log 2 (M ^ 5) ≤ 12 * c) ∧
      (∀ {r c : Nat}, 1 ≤ r →
        PNP.CommunicationComplexityClassesCore.HasBPPCost
          (PNP.GPWQueryToCommClassLiftingCore.disjFn (192 * r - 1)) c →
        r ≤ 120 * c + 6)) := by
  have hanti := PNP.CakeCuttingCommAndMonotonePPAD.antiAligned_midCut_exactEquitable_yet_envious
  have hsopl := PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily_in_soplcc
  have hgpw := PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas
  exact ⟨⟨hanti.1, hanti.2.1, hanti.2.2.2.2.2.2.1, hanti.2.2.2.2.2.2.2⟩,
    ⟨⟨PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily_in_fpcc,
      hsopl.1, hsopl.2.1, hsopl.2.2⟩,
     fun hM _ hε0 hεM π hsol =>
       PNP.CakeCuttingCommAndMonotonePPAD.branzei_nisan_n2_equitable_comm_lb hM hε0 hεM π hsol⟩,
    fun d ε hε p hd =>
      PNP.CakeCuttingCommAndMonotonePPAD.n3_contiguous_eps_ef_rw_depth_lb d ε hε p hd,
    ⟨hgpw.pcc_up_coup, hgpw.total_det_vs_u1_poly_sep, hgpw.partial_gpw_lifting,
     hgpw.razborov_klauck_disj_lb.2⟩⟩

/-! ## Pillar III: `2D-Sperner`, `n = 4` Monotone vs. `PPAD`, & `TFNP^{dt}` / `TFNP^{cc}` / `PV₁` -/

/-- **Pillar III Unconditional Synthesis (`pillar_iii_sperner_monotone_ppad_and_tfnp_synthesis`):**
Unites Deng–Qi–Saberi ('12) / GHS ('20) 2D-Sperner and `n = 3` hungry cake cutting in `InPPAD`,
the Hollender–Rubinstein ('23/'25) `n = 4` monotone `InFP`/`InFPcc` vs. non-monotone `PPAD`-complete
phase transition, `GKRS` query-`TFNP` ↔ proof-complexity duality (`FP^{dt}` ↔ `TreeRes` depth),
choice-free `PV₁` `EndOfLine` totality, the `BCEIP` black-box `TFNP` pentagram separations, and the
`TFNP^{cc}` inclusion lattice, `liftedPHPCommFamily ∉ InPLScc`, and GPW relational lifting. -/
theorem pillar_iii_sperner_monotone_ppad_and_tfnp_synthesis :
    -- (1) `2D-Sperner` totality, concrete odd counts (`1, 3`), & `n = 3` hungry cake in `InPPAD`:
    ((∀ {N : Nat}, 1 ≤ N →
        ∀ {L : Fin (N + 1) × Fin (N + 1) → Fin 3},
          PNP.CakeCuttingCommAndMonotonePPAD.IsValidSperner2D N L →
          ∃ t : PNP.CakeCuttingCommAndMonotonePPAD.Simplex2DTri N,
            PNP.CakeCuttingCommAndMonotonePPAD.isPanchromatic2D N L t = true) ∧
      PNP.CakeCuttingCommAndMonotonePPAD.panchromatic2DCount 2
        (PNP.CakeCuttingCommAndMonotonePPAD.oscSpernerLabel 2) = 1 ∧
      PNP.CakeCuttingCommAndMonotonePPAD.panchromatic2DCount 4
        (PNP.CakeCuttingCommAndMonotonePPAD.oscSpernerLabel 4) = 3 ∧
      PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.sperner2DFamily ∧
      PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.hungry3CakeFamily) ∧
    -- (2) Hollender–Rubinstein ('23/'25) non-additive synergy witness & `n = 4` phase transition:
    ((PNP.CakeCuttingCommAndMonotonePPAD.quadraticSynergyIntervalVal.val 0 (1 / 2) +
        PNP.CakeCuttingCommAndMonotonePPAD.quadraticSynergyIntervalVal.val (1 / 2) 1 = 1 / 2 ∧
      PNP.CakeCuttingCommAndMonotonePPAD.quadraticSynergyIntervalVal.val 0 1 = 1) ∧
      (PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneQueryFamily ∧
       PNP.TFNPCommClassesAndLiftingCore.InFPcc
         PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneCommFamily ∧
       PNP.TFNPCommClassesAndLiftingCore.InSOPLcc
         PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneCommFamily) ∧
      (PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
       PNP.QueryTFNP.PolylogReduces PNP.QueryTFNP.endOfLineProblem
         PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
       ¬ PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
       ¬ PNP.QueryTFNP.InPLS PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
       (∀ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
         PNP.TFNPCommClassesAndLiftingCore.CommPolylogReduces F
           PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ↔
           PNP.TFNPCommClassesAndLiftingCore.InPPADcc F) ∧
       (PNP.TFNPCommClassesAndLiftingCore.CommPolylogReduces
           PNP.TFNPCommClassesAndLiftingCore.endOfLineLifted.toComm
           PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
         ¬ PNP.TFNPCommClassesAndLiftingCore.InFPcc
           PNP.TFNPCommClassesAndLiftingCore.endOfLineLifted.toComm))) ∧
    -- (3) `GKRS` Query-`TFNP` ↔ `TreeRes` depth duality & choice-free `PV₁` `EndOfLine` totality:
    (((∀ F, PNP.GKRSQueryTFNPDuality.InFP F → PNP.QueryTFNP.InPLS F ∧ PNP.QueryTFNP.InPPAD F) ∧
        (∀ F, PNP.QueryTFNP.InPPAD F → PNP.QueryTFNP.InPPA F ∧ PNP.QueryTFNP.InPPP F)) ∧
      (∀ {n d : Nat} {F : PNP.PigeonholeTreeResolution.CNF n} (hunsat : F.Unsatisfiable),
        PNP.QueryTFNP.SolvesDT d (PNP.GKRSQueryTFNPDuality.cnfSearchProb F hunsat) ↔
          ∃ p : PNP.PigeonholeTreeResolution.TreeResProof F,
            PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) ∧
      (∀ {ctx : Nat} (I : PNP.TFNPBoundedArithLattice.PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat),
        ∃ u : Nat, I.IsSolution ρ u)) ∧
    -- (4) `BCEIP` black-box `TFNP` pentagram & `TFNP^{cc}` / GPW lifting atlas bridge:
    ((PNP.BCEIPTFNP.QueryClassStrictSubset PNP.QueryTFNP.InPPAD PNP.QueryTFNP.InPPADS ∧
        PNP.BCEIPTFNP.QueryClassStrictSubset PNP.QueryTFNP.InPPADS PNP.QueryTFNP.InPPP ∧
        PNP.BCEIPTFNP.QueryClassStrictSubset PNP.QueryTFNP.InPPAD PNP.QueryTFNP.InPPA ∧
        PNP.BCEIPTFNP.QueryClassIncomparable PNP.QueryTFNP.InPLS PNP.QueryTFNP.InPPAD) ∧
      (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
          PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily) ∧
      (PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
          PNP.TFNPCommClassesAndLiftingCore.InPPADccFact
          PNP.TFNPCommClassesAndLiftingCore.InPPADSccFact ∧
        PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
          PNP.TFNPCommClassesAndLiftingCore.InPPADccFact
          PNP.TFNPCommClassesAndLiftingCore.InPPAccFact ∧
        PNP.TFNPCommClassesAndLiftingCore.FactClassIncomparable
          PNP.TFNPCommClassesAndLiftingCore.InPLSccFact
          PNP.TFNPCommClassesAndLiftingCore.InPPADccFact) ∧
      (∀ {n M c : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M →
        ∀ {R : PNP.FiniteSearch.Assignment n → α → Prop},
          PNP.DeterministicQueryLiftingCore.HasRelCCCost
            (PNP.DeterministicQueryLiftingCore.liftedRel R (M ^ 5)) c →
          ∃ d : Nat, PNP.DeterministicQueryLiftingCore.HasRelDTDepth R d ∧
            d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)) := by
  have hsyn := PNP.CakeCuttingCommAndMonotonePPAD.quadraticSynergy_strictly_nonadditive
  have hhr := PNP.CakeCuttingCommAndMonotonePPAD.hollender_rubinstein_n4_phase_transition
  have hgkrs := PNP.GKRSQueryTFNPDuality.gkrs_query_tfnp_proof_duality_summary
  have hbc := PNP.BCEIPTFNP.tfnp_blackbox_pentagram_separations
  have hp1 := PNP.TFNPCommComplexityAndQuantumAtlas.pillar_i_tfnpcc_and_gpw_lifting_synthesis
  exact ⟨⟨fun hN _ hL => PNP.CakeCuttingCommAndMonotonePPAD.sperner2D_exists_panchromatic hN hL,
      PNP.CakeCuttingCommAndMonotonePPAD.oscSpernerLabel_panchromatic_count_2,
      PNP.CakeCuttingCommAndMonotonePPAD.oscSpernerLabel_panchromatic_count_4,
      PNP.CakeCuttingCommAndMonotonePPAD.sperner2DFamily_in_ppad,
      PNP.CakeCuttingCommAndMonotonePPAD.hungry3CakeFamily_in_ppad⟩,
    ⟨⟨hsyn.1, hsyn.2.1⟩, hhr.1, hhr.2⟩,
    ⟨hgkrs.1, hgkrs.2.1, fun I ρ => PNP.TFNPBoundedArithLattice.endOfLine_total I ρ⟩,
    ⟨⟨hbc.1.1, hbc.1.2.1, hbc.2.1.1, hbc.2.2.2.2.1⟩,
     hp1.2.1,
     ⟨hp1.2.2.1.1, hp1.2.2.1.2.2.1, hp1.2.2.1.2.2.2.1⟩,
     hp1.2.2.2.1.1⟩⟩

/-! ## Pillar IV: Unconditional Natural Proofs & Anti-Largeness Barrier Bridge -/

/-- **Pillar IV Unconditional Synthesis (`pillar_iv_unconditional_natural_proofs_and_anti_largeness`):**
Bridges the cake-cutting query/communication/TFNP landscape with the repository's unconditional,
`Classical.choice`-free Razborov–Rudich Natural Proofs barrier, `firstHardTable` anti-largeness
evasion, and Cook–Levin tableau non-extensionality (requiring zero arithmetic consistency
hypotheses). -/
theorem pillar_iv_unconditional_natural_proofs_and_anti_largeness :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat,
        (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ PNP.NaturalProofsBarrier.LargeDensity
            (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.OracleCircuit.Word) (m T : Nat) (w : PNP.OracleCircuit.Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
          PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.OracleCircuit.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) := by
  obtain ⟨p₁, p₂, heq, _, hne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  exact ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS,
    ⟨p₁, p₂, heq, hne⟩⟩

/-! ## Master Unconditional Atlas & Structured Package -/

/-- **Master Unconditional Cake-Cutting, Communication, & `TFNP` Atlas
(`unconditional_cake_cutting_tfnp_comm_atlas`):**
Single unconditional headline theorem combining all four pillars (Robertson–Webb query lower bounds
and Stromquist/Selfridge–Conway/Aziz–Mackenzie dichotomy, Brânzei–Nisan communication hierarchy and
GPW lifting, Deng–Qi–Saberi `2D-Sperner` and Hollender–Rubinstein `n = 4` monotone-vs-`PPAD` phase
transition, and Razborov–Rudich Natural Proofs anti-largeness) with **zero** arithmetic consistency
assumptions. -/
theorem unconditional_cake_cutting_tfnp_comm_atlas :
    -- (1) Edmonds–Pruhs `Ω(n log n)` proportional & Procaccia `Ω(n²)` complete EF RW lower bounds:
    ((∀ {n : Nat}, 4 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
          (∀ v, PNP.CakeCuttingQueryLBsCore.IsProportional v (p.run v)) →
          ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
            3 * n * Nat.log 4 n ≤ 4 * p.queriesUsed v) ∧
      (∀ {n : Nat}, 2 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
          (p.run (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)).IsComplete →
          (∀ v, PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)) →
          n * (n - 1) ≤
            2 * p.queriesUsed (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal))) ∧
    -- (2) Stromquist `n ≥ 3` contiguous impossibility vs. Selfridge–Conway `n = 3` & AM tower:
    ((∀ {n : Nat}, 3 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n
            (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation n),
          ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
            ¬ ((p.run v).toAllocation.IsComplete ∧
               PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v).toAllocation)) ∧
      (∃ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3
          (PNP.CakeCuttingQueryLBsCore.Allocation 3),
        p.DepthLe 14 ∧
        ∀ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
          (p.run v).IsComplete ∧ PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)) ∧
      (∀ {n : Nat}, 2 ≤ n →
        n * n < PNP.StromquistImpossibilityAndBoundedEF.azizMackenzieBound n)) ∧
    -- (3) Brânzei–Nisan `n = 2` `ε`-equitable `InFPcc` + `Ω(log(1/ε))` LB + `n = 3` `ε`-EF guard:
    (PNP.TFNPCommClassesAndLiftingCore.InFPcc
        PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily ∧
      (∀ {M : Nat}, 1 ≤ M → ∀ {ε : ℚ}, 0 ≤ ε → ε < 1 / (M : ℚ) →
        ∀ π : PNP.DeterministicQueryLiftingCore.DetCommProtocol
            (PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2)
            (PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2) ℚ,
          (∀ x y : PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2,
            |x.1.cdf (π.eval x y) - (1 - y.1.cdf (π.eval x y))| ≤ ε) →
          M ≤ π.leafCount ∧ M ≤ 2 ^ π.ccCost ∧ Nat.log 2 M ≤ π.ccCost) ∧
      (∀ (d : Nat) (ε : ℚ), ε < (1 / 800 : ℚ) * (1 / 256 : ℚ) ^ d →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3
            (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation 3),
          p.DepthLe d →
          ∃ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
            ¬ ((p.run v).toAllocation.IsComplete ∧
               PNP.StromquistImpossibilityAndBoundedEF.IsEpsEnvyFree ε v
                 (p.run v).toAllocation))) ∧
    -- (4) `2D-Sperner` & `n = 3` hungry cake in `InPPAD` + Hollender–Rubinstein `n = 4` dichotomy:
    (PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.sperner2DFamily ∧
      PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.hungry3CakeFamily ∧
      PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneQueryFamily ∧
      PNP.TFNPCommClassesAndLiftingCore.InFPcc
        PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneCommFamily ∧
      PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      PNP.QueryTFNP.PolylogReduces PNP.QueryTFNP.endOfLineProblem
        PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      ¬ PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      ¬ PNP.QueryTFNP.InPLS PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      (∀ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
        PNP.TFNPCommClassesAndLiftingCore.CommPolylogReduces F
          PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ↔
          PNP.TFNPCommClassesAndLiftingCore.InPPADcc F) ∧
      ¬ PNP.TFNPCommClassesAndLiftingCore.InFPcc
        PNP.TFNPCommClassesAndLiftingCore.endOfLineLifted.toComm) ∧
    -- (5) Unconditional `TFNP^{cc}`, GPW lifting, `PV₁` `EndOfLine`, & Natural Proofs bridge:
    (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
        PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily ∧
      (∀ {ctx : Nat} (I : PNP.TFNPBoundedArithLattice.PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat),
        ∃ u : Nat, I.IsSolution ρ u) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hp1 := pillar_i_robertson_webb_query_lbs_and_dichotomy
  have hp2 := pillar_ii_comm_equitability_hierarchy_and_gpw_lifting
  have hp3 := pillar_iii_sperner_monotone_ppad_and_tfnp_synthesis
  have hp4 := pillar_iv_unconditional_natural_proofs_and_anti_largeness
  exact ⟨⟨hp1.2.1.1, hp1.2.2.1.1⟩,
    ⟨hp1.2.2.2.1.1, hp1.2.2.2.2.1.2, hp1.2.2.2.2.2.2⟩,
    ⟨hp2.2.1.1.1, hp2.2.1.2, hp2.2.2.1⟩,
    ⟨hp3.1.2.2.2.1, hp3.1.2.2.2.2, hp3.2.1.2.1.1, hp3.2.1.2.1.2.1,
     hp3.2.1.2.2.1, hp3.2.1.2.2.2.1, hp3.2.1.2.2.2.2.1, hp3.2.1.2.2.2.2.2.1,
     hp3.2.1.2.2.2.2.2.2.1, hp3.2.1.2.2.2.2.2.2.2.2⟩,
    ⟨hp3.2.2.2.2.1, hp3.2.2.1.2.2, hp4.1⟩⟩

/-- Named record packaging the unconditional cake-cutting, communication, and `TFNP` atlas theorems
for direct projection by downstream complexity syntheses. -/
structure CakeCuttingQueryComplexityAtlasPackage : Prop where
  -- Edmonds–Pruhs ('06/'11) `Ω(n log n)` proportional Robertson–Webb query lower bound (`n ≥ 4`).
  edmonds_pruhs_lb :
    ∀ {n : Nat}, 4 ≤ n →
      ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
        (∀ v, PNP.CakeCuttingQueryLBsCore.IsProportional v (p.run v)) →
        ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
          3 * n * Nat.log 4 n ≤ 4 * p.queriesUsed v
  -- Procaccia ('09/'13/'16) `Ω(n²)` complete envy-free Robertson–Webb query lower bound (`n ≥ 2`).
  procaccia_lb :
    ∀ {n : Nat}, 2 ≤ n →
      ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
        (p.run (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)).IsComplete →
        (∀ v, PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)) →
        n * (n - 1) ≤
          2 * p.queriesUsed (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)
  -- Stromquist ('08) contiguous exact envy-free impossibility (`n ≥ 3`).
  stromquist_impossibility :
    ∀ {n : Nat}, 3 ≤ n →
      ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n
          (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation n),
        ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
          ¬ ((p.run v).toAllocation.IsComplete ∧
             PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v).toAllocation)
  -- Selfridge–Conway depth-`≤ 14` complete non-contiguous envy-free protocol (`n = 3`).
  selfridge_conway_upper :
    ∃ p : PNP.CakeCuttingQueryLBsCore.RWProtocol 3 (PNP.CakeCuttingQueryLBsCore.Allocation 3),
      p.DepthLe 14 ∧
      ∀ v : Fin 3 → PNP.CakeCuttingQueryLBsCore.CakeVal,
        (p.run v).IsComplete ∧ PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)
  -- Brânzei–Nisan ('19/'22) `n = 2` `ε`-equitable communication membership in `InFPcc`.
  bn22_equitable_fpcc :
    PNP.TFNPCommClassesAndLiftingCore.InFPcc
      PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily
  -- Brânzei–Nisan ('19/'22) `n = 2` `2`-Lipschitz `Ω(log(1/ε))` communication lower bound.
  bn22_equitable_comm_lb :
    ∀ {M : Nat}, 1 ≤ M → ∀ {ε : ℚ}, 0 ≤ ε → ε < 1 / (M : ℚ) →
      ∀ π : PNP.DeterministicQueryLiftingCore.DetCommProtocol
          (PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2)
          (PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2) ℚ,
        (∀ x y : PNP.CakeCuttingCommAndMonotonePPAD.LipschitzCakeVal 2,
          |x.1.cdf (π.eval x y) - (1 - y.1.cdf (π.eval x y))| ≤ ε) →
        M ≤ π.leafCount ∧ M ≤ 2 ^ π.ccCost ∧ Nat.log 2 M ≤ π.ccCost
  -- Deng–Qi–Saberi ('12) / GHS ('20) `2D-Sperner` and `n = 3` hungry cake membership in `InPPAD`.
  dqs12_sperner_and_cake3_ppad :
    PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.sperner2DFamily ∧
    PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.hungry3CakeFamily
  -- Hollender–Rubinstein ('23/'25) `n = 4` monotone `InFP`/`InFPcc` vs. non-monotone `PPAD`-complete.
  hr25_n4_phase_transition :
    (PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneQueryFamily ∧
     PNP.TFNPCommClassesAndLiftingCore.InFPcc
       PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneCommFamily ∧
     PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
     PNP.QueryTFNP.PolylogReduces PNP.QueryTFNP.endOfLineProblem
       PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
     ¬ PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
     ¬ PNP.QueryTFNP.InPLS PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
     (∀ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
       PNP.TFNPCommClassesAndLiftingCore.CommPolylogReduces F
         PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ↔
         PNP.TFNPCommClassesAndLiftingCore.InPPADcc F))
  -- Communication landscape `GPW` total-function `D^{cc}` vs `U¹` polynomial separation.
  gpw18_comm_landscape : PNP.CommunicationLandscapeGPWAtlas.CommunicationLandscapeGPW18Package
  -- `PV₁` choice-free `EndOfLine` totality (`TFNPSubclassesCore`).
  pv1_eol_totality :
    ∀ {ctx : Nat} (I : PNP.TFNPBoundedArithLattice.PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat),
      ∃ u : Nat, I.IsSolution ρ u

/-- Canonical inhabitant of `CakeCuttingQueryComplexityAtlasPackage` (zero consistency hypotheses). -/
theorem cake_cutting_query_complexity_atlas_package :
    CakeCuttingQueryComplexityAtlasPackage where
  edmonds_pruhs_lb := unconditional_cake_cutting_tfnp_comm_atlas.1.1
  procaccia_lb := unconditional_cake_cutting_tfnp_comm_atlas.1.2
  stromquist_impossibility := unconditional_cake_cutting_tfnp_comm_atlas.2.1.1
  selfridge_conway_upper := unconditional_cake_cutting_tfnp_comm_atlas.2.1.2.1
  bn22_equitable_fpcc := unconditional_cake_cutting_tfnp_comm_atlas.2.2.1.1
  bn22_equitable_comm_lb := unconditional_cake_cutting_tfnp_comm_atlas.2.2.1.2.1
  dqs12_sperner_and_cake3_ppad :=
    ⟨unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.1⟩
  hr25_n4_phase_transition :=
    ⟨unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.2.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.2.2.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.2.2.2.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.2.2.2.2.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.2.2.2.2.2.1,
     unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.1.2.2.2.2.2.2.2.2.1⟩
  gpw18_comm_landscape :=
    PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas
  pv1_eol_totality := unconditional_cake_cutting_tfnp_comm_atlas.2.2.2.2.2.1

/-! ## Isolated Peano Consistency Grand-Barrier Capstone -/

section IsolatedPeanoConsistencyCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Single Final Grand-Barrier Capstone (`cake_cutting_tfnp_comm_grand_barrier_capstone`):**
The **sole** theorem across the four-module cake-cutting series taking
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. Unites the full unconditional
cake-cutting, communication, and `TFNP`/`PPAD` atlas (`unconditional_cake_cutting_tfnp_comm_atlas`)
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (Relativization,
Razborov–Rudich Natural Proofs, Indirect Diagonalization, and Williams/Meta-Complexity barriers) and
`TFNPCommComplexityAndQuantumAtlas.tfnp_comm_ramsey_quantum_barrier_capstone`. -/
theorem cake_cutting_tfnp_comm_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional cake-cutting Robertson–Webb & Stromquist / Selfridge–Conway core:
    ((∀ {n : Nat}, 4 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
          (∀ v, PNP.CakeCuttingQueryLBsCore.IsProportional v (p.run v)) →
          ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
            3 * n * Nat.log 4 n ≤ 4 * p.queriesUsed v) ∧
      (∀ {n : Nat}, 2 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n (PNP.CakeCuttingQueryLBsCore.Allocation n),
          (p.run (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)).IsComplete →
          (∀ v, PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v)) →
          n * (n - 1) ≤
            2 * p.queriesUsed (fun _ => PNP.CakeCuttingQueryLBsCore.uniformCakeVal)) ∧
      (∀ {n : Nat}, 3 ≤ n →
        ∀ p : PNP.CakeCuttingQueryLBsCore.RWProtocol n
            (PNP.CakeCuttingQueryLBsCore.ContiguousAllocation n),
          ∃ v : Fin n → PNP.CakeCuttingQueryLBsCore.CakeVal,
            ¬ ((p.run v).toAllocation.IsComplete ∧
               PNP.CakeCuttingQueryLBsCore.IsEnvyFree v (p.run v).toAllocation))) ∧
    -- (2) Brânzei–Nisan `n = 2` `ε`-equitable `InFPcc` & Hollender–Rubinstein `n = 4` dichotomy:
    (PNP.TFNPCommClassesAndLiftingCore.InFPcc
        PNP.CakeCuttingCommAndMonotonePPAD.n2EquitableCommFamily ∧
      PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneQueryFamily ∧
      PNP.TFNPCommClassesAndLiftingCore.InFPcc
        PNP.CakeCuttingCommAndMonotonePPAD.hr4MonotoneCommFamily ∧
      PNP.QueryTFNP.InPPAD PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      PNP.QueryTFNP.PolylogReduces PNP.QueryTFNP.endOfLineProblem
        PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      ¬ PNP.GKRSQueryTFNPDuality.InFP PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      ¬ PNP.QueryTFNP.InPLS PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ∧
      (∀ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
        PNP.TFNPCommClassesAndLiftingCore.CommPolylogReduces F
          PNP.CakeCuttingCommAndMonotonePPAD.nonMonotoneCake4Family ↔
          PNP.TFNPCommClassesAndLiftingCore.InPPADcc F)) ∧
    -- (3) `TFNP^{cc}` / Ramsey / Quantum barrier capstone (`TFNPCommComplexityAndQuantumAtlas`):
    (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
        PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
      (PNP.TFNPUniversalQ4.TFNP_Q4 PNP.TFNPUniversalQ4.switchedOracleDef
          PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
        ¬ PNP.TFNPUniversalQ4.TFNP_Q1 PNP.TFNPUniversalQ4.switchedOracleDef
          PNP.TFNPUniversalQ4.vCodePPP 25 1)) ∧
    -- (4) Four-barrier synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
        False)) := by
  have hat := unconditional_cake_cutting_tfnp_comm_atlas
  have htfnp := PNP.TFNPCommComplexityAndQuantumAtlas.tfnp_comm_ramsey_quantum_barrier_capstone
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hat.1.1, hat.1.2, hat.2.1.1⟩,
    ⟨hat.2.2.1.1,
     hat.2.2.2.1.2.2.1,
     hat.2.2.2.1.2.2.2.1,
     hat.2.2.2.1.2.2.2.2.1,
     hat.2.2.2.1.2.2.2.2.2.1,
     hat.2.2.2.1.2.2.2.2.2.2.1,
     hat.2.2.2.1.2.2.2.2.2.2.2.1,
     hat.2.2.2.1.2.2.2.2.2.2.2.2.1⟩,
    ⟨htfnp.1, htfnp.2.2.2.2.1, htfnp.2.2.2.2.2.1.2, htfnp.2.2.2.2.2.2.1⟩,
    ⟨⟨hgb.1.1.1, hgb.1.1.2.2.2.2.2.2⟩, hgb.2.2.2.1⟩⟩

end IsolatedPeanoConsistencyCapstone

end PNP.CakeCuttingQueryComplexityAtlas
