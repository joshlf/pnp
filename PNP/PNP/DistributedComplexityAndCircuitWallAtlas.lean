/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CONGESTAliceBobCutSimulationCore
import PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore
import PNP.DistributedInteractiveProofsAndMPCWallCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.RW92DisjointnessToMatchingRedCore
import PNP.WilliamsACC0Bridge
import PNP.TC0SizeHierarchyCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Distributed Complexity, Communication Lifting, & the `MPC` Circuit-Lower-Bound Wall Atlas

This capstone atlas unifies our formalization of synchronous `CONGEST` round lower bounds,
proof-labeling schemes (`PLS`), locally checkable proofs (`LCP`), distributed interactive proofs
(`dMA` / `DIP`), and the `MPC` / Congested Clique circuit-lower-bound wall, bridging them directly
to the repository's live two-party communication, circuit-complexity, fine-grained (`ETH`/`SETH`),
Natural Proofs, and proof-theoretic barrier anchors (with **zero** direct `Mathlib.*` imports):

1. **`CONGEST` Cut Simulation & Two-Party Disjointness Bridge
   (`congest_cut_simulation_and_disjointness_bridge`):**
   Unites `PNP.CONGESTAliceBobCutSimulationCore` (`r` rounds across a cut of capacity `c` exchange
   `≤ 2 * r * c * B` bits) with live `RW92DisjointnessToMatchingRedCore.razborov_disj_linear` and
   `GPWQueryToCommClassLiftingCore.{disj_n1_lb, disj_bpp_lb, disj_ma_lb}` (Razborov 1992, Klauck
   2003).
2. **`SHKKNPPW` / `FHW` / `ACHK` / `CKP` / `ACHKP` `CONGEST` Round-Complexity Hierarchy
   (`shk_achk_ckp_congest_hierarchy_bridge`):**
   Unites the unconditional `Ω(√n / (B log n))` low-diameter lower bound (`shkGraph`), the sparse
   `Ω(n / (B log n))` diameter lower bound (`achkDiamGraph`), and the quadratic `Ω(n² / (B log n))`
   lower bounds strictly scoped to `MaxIS`, `MVC`, `3`-coloring, and `CKP '17`'s explicit `in-P`
   weighted exact-target `8`-cycle problem, paired with the explicit unweighted-`C_8` scope guard
   (`ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint`).
3. **Proof-Labeling Schemes, `dMA`, & `NPY '20` Regime Separation Bridge
   (`pls_dip_and_npy20_regime_bridge`):**
   Unites `PLS` / `LCP` `1`-round equivalence, the constructive `O(log n)`-bit spanning-tree PLS
   (`KKP '05/'10`), the universal `O(n²)`-bit connected-graph PLS upper bound, the matching
   unconditional `Ω(n / log n)` / `Ω(n² / log n)` / tight `Ω(n²)` PLS cut lower bounds, the
   unconditional `dMA` lower bounds via Klauck's `disj_ma_lb`, and the strict separation between
   `NPY '20`'s `3`-round `O(log n)` linear-time regime and `polylog(n)` uniform-`NC` regime.
4. **Congested Clique / `MPC` Circuit Wall, Williams `SYM⁺`, & `[conditional: SETH]` `ARW '17`
   Bridge (`mpc_circuit_wall_and_williams_seth_bridge`):**
   Unites the unconditional inclusions `InNC1 ⊆ InConstRoundMPC t`, `InTC0Wires ⊆ InConstRoundMPC t`,
   and `InACC0 m ⊆ InConstRoundMPC t` (`DKO '14`, `RVW '18`), the contrapositive circuit-lower-bound
   wall (`¬ InConstRoundMPC t L → ¬ InNC1 L ∧ ¬ InTC0Wires L ∧ (∀ m, ¬ InACC0 m L) ∧
   DepthIndependentTC0WiresLB L`), live `TC0SizeHierarchyCore.inACC0_implies_inTC0`, live
   `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound`, and the conditional `SETH`
   distributed-PCP bridge (`ARW '17`, `IPZSERFReductionsAndETHSETH.{eth_of_seth, p_ne_np_of_seth}`).
5. **Natural Proofs & Constructive Separations Bridge
   (`distributed_complexity_and_natural_proofs_bridge`):**
   Connects the distributed complexity walls to live `NaturalProofsBarrier`
   (`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`) and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.
6. **Choice-Free `decide` Witness Atlas (`distributed_complexity_choice_free_witness_atlas`):**
   Bundles all `6` concrete `decide` witnesses across Modules 1–3 with zero `Classical.choice`.
7. **Peano-Isolated Grand Capstone (`grand_distributed_complexity_circuit_wall_peano_synthesis`):**
   Isolates `[FFL.Entailment.Consistent Peano]` strictly to this final capstone unifying Bridges
   1–5, the choice-free witness atlas, `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`,
   and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Literature References

- **Alexander A. Razborov (1992):** *On the Distributional Complexity of Disjointness*, *Theor.
  Comput. Sci.* 106(2):385–390 (`doi:10.1016/0304-3975(92)90260-M`).
- **Hartmut Klauck (2003):** *Rectangle Size Bounds and Threshold Covers in Communication
  Complexity*, *CCC 2003*, pp. 118–134 (`doi:10.1109/CCC.2003.1214415`).
- **Amos Korman, Shay Kutten, and David Peleg (2005 / 2010):** *Proof Labeling Schemes*, *PODC
  2005*, pp. 9–18 (`doi:10.1145/1073814.1073817`); *Distrib. Comput.* 22(4):215–233, 2010
  (`doi:10.1007/s00446-010-0095-3`).
- **Mika Göös and Jukka Suomela (2011 / 2016):** *Locally Checkable Proofs in Distributed
  Computing*, *PODC 2011*, pp. 159–168 (`doi:10.1145/1993806.1993829`); *Theory of Computing*
  12(19):1–33, 2016 (`doi:10.4086/toc.2016.v012a019`).
- **Atish Das Sarma et al. (2011 / 2012):** *Distributed Verification and Hardness of Distributed
  Approximation*, *STOC 2011*, pp. 363–372 (`doi:10.1145/1993636.1993686`); *SIAM J. Comput.*
  41(5):1235–1265, 2012 (`doi:10.1137/11085178X`).
- **Silvio Frischknecht, Stephan Holzer, and Roger Wattenhofer (2012):** *Networks Cannot Compute
  Their Diameter in Sublinear Time*, *SODA 2012*, pp. 1150–1162
  (`doi:10.1137/1.9781611973099.91`).
- **Andrew Drucker, Fabian Kuhn, and Rotem Oshman (2014):** *On the Power of the Congested Clique
  Model*, *PODC 2014*, pp. 367–376 (`doi:10.1145/2611462.2611493`).
- **Amir Abboud, Keren Censor-Hillel, and Seri Khoury (2016):** *Near-Linear Lower Bounds for
  Distributed Distance Computations, Even in Sparse Networks*, *DISC 2016*, LNCS 9888, pp. 29–42
  (`doi:10.1007/978-3-662-53426-7_3`).
- **Keren Censor-Hillel, Seri Khoury, and Ami Paz (2017):** *Quadratic and Near-Quadratic Lower
  Bounds for the CONGEST Model*, *DISC 2017*, LIPIcs 91:10:1–10:16
  (`doi:10.4230/LIPIcs.DISC.2017.10`).
- **Amir Abboud, Aviad Rubinstein, and Ryan Williams (2017):** *Distributed PCP Theorems for
  Hardness of Approximation in P*, *FOCS 2017*, pp. 25–36 (`doi:10.1109/FOCS.2017.12`).
- **Tim Roughgarden, Sergei Vassilvitskii, and Joshua R. Wang (2018):** *Shuffles and Circuits
  (On Lower Bounds for Modern Parallel Computation)*, *J. ACM* 65(6):Article 41, 1–24
  (`doi:10.1145/3232536`).
- **Gillat Kol, Rotem Oshman, and Raghuvansh R. Saxena (2018):** *Interactive Distributed Proofs*,
  *PODC 2018*, pp. 255–264 (`doi:10.1145/3212734.3212771`).
- **Pierluigi Crescenzi, Pierre Fraigniaud, and Ami Paz (2019):** *Trade-Offs in Distributed
  Interactive Proofs*, *DISC 2019*, LIPIcs 146:13:1–13:17 (`doi:10.4230/LIPIcs.DISC.2019.13`).
- **Moni Naor, Merav Parter, and Eylon Yogev (2020):** *The Power of Distributed Verifiers in
  Interactive Proofs*, *SODA 2020*, pp. 1096–1115 (`doi:10.1137/1.9781611975994.67`).
- **Amir Abboud, Keren Censor-Hillel, Seri Khoury, and Ami Paz (2021):** *Smaller Cuts, Higher
  Lower Bounds*, *ACM Trans. Algorithms* 17(4):Article 30, 1–40 (`doi:10.1145/3469834`).
-/

namespace PNP.DistributedComplexityAndCircuitWallAtlas

open PNP.OracleCircuit (Word)
open PNP.CommunicationComplexityClassesCore (HasN1Cost HasBPPCost HasMACost countFin)
open PNP.GPWQueryToCommClassLiftingCore (disjFn intersectFn disj_n1_lb disj_bpp_lb disj_ma_lb)
open PNP.RW92DisjointnessToMatchingRedCore (razborov_disj_linear)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (IsKColorable)
open PNP.IndependentSetAndVertexCoverCNFCore (HasIndSet HasVertexCover)
open PNP.AllenderKouckySelfReducibility (Perm5 barA barB barSigma)
open PNP.CONGESTAliceBobCutSimulationCore
open PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore
open PNP.DistributedInteractiveProofsAndMPCWallCore
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.AllenderKouckyTC0Amplification (InTC0Wires InACC0)
open PNP.TC0SizeHierarchyAndBarrierBridge (inACC0_implies_inTC0 inACC0_implies_inTC0Wires
  DepthIndependentTC0WiresLB)
open PNP.EasyWitnessWilliamsBridge (WilliamsComplexitySystem SuccinctTableVerifier HasEasyWitnesses
  DefectCircuitSpec)
open PNP.WilliamsACC0Bridge (AdmitsSymPlusBatchSAT symPlusSatTime
  williams_symPlus_implies_nexp_lower_bound)
open PNP.IPZSERFReductionsAndETHSETH (TimeModel ParamProblem kSAT ETH SETH InP
  kSATtoThreeSAT eth_of_seth p_ne_np_of_seth)
open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize LargeDensity
  ConstructiveProperty PRFEnsemble PRFSecure isFirstHardProp uniformHits
  razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large
  pa_cannot_prove_no_contradiction_trigger)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  unconditional_proved_separations_and_conservativity_panorama
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Bridge 1: `CONGEST` Cut Simulation & Two-Party Disjointness (`Peano`-Free) -/

/-- **Bridge 1 (`congest_cut_simulation_and_disjointness_bridge`):**
Unites the Alice–Bob `s`-`t` cut-simulation lemmas (`≤ 2 * r * c * B` bits across cut capacity `c`)
with live `RW92DisjointnessToMatchingRedCore.razborov_disj_linear` and
`GPWQueryToCommClassLiftingCore.{disj_n1_lb, disj_bpp_lb, disj_ma_lb}`. -/
theorem congest_cut_simulation_and_disjointness_bridge :
    (∀ {m c : Nat}, HasBPPCost (disjFn m) c → m ≤ 23040 * c + 1342) ∧
    (∀ {n c : Nat}, HasN1Cost (disjFn n) c → n ≤ c) ∧
    (∀ {r m c : Nat}, 1 ≤ r → HasMACost (disjFn (192 * r - 1)) m c →
      r ≤ 12 * (m + 10) * c + m + 6) ∧
    (∀ {r c : Nat}, 1 ≤ r → HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6) ∧
    (∀ {N n B r : Nat} {State Inp : Fin n → Type}
      (inst : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
      (P : PubRandCONGESTProtocol n B r State Inp (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (inst.graph x y) (inst.inp x y) r != disjFn N x y) ≤ P.R) →
      N ≤ 46080 * r * inst.cutCap * B + 47422) ∧
    (∀ {N n B r m : Nat} {State Inp : Fin n → Type}
      (inst : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
      (P : DMACONGESTProtocol n B r m State Inp),
        (∀ x y, disjFn N x y = true →
          ∃ w : Fin (2 ^ m),
            2 * P.R ≤ 3 * countFin (fun ω =>
              (P.prot w ω).runAllAccept (inst.graph x y) (inst.inp x y) r)) →
        (∀ x y, disjFn N x y = false →
          ∀ w : Fin (2 ^ m),
            3 * countFin (fun ω =>
              (P.prot w ω).runAllAccept (inst.graph x y) (inst.inp x y) r) ≤ P.R) →
        N ≤ 2304 * (m + 10) * (2 * r * inst.cutCap * B + 2) + 192 * m + 1342) :=
  ⟨fun h => razborov_disj_linear h,
   fun h => disj_n1_lb _ _ h,
   fun hr h => disj_ma_lb hr h,
   fun hr h => disj_bpp_lb hr h,
   fun inst P hsol => congest_cut_disj_bpp_allAccept_lb inst P hsol,
   fun inst P h1 h0 => congest_cut_disj_ma_lb inst P h1 h0⟩

/-! ## Bridge 2: `SHKKNPPW` / `ACHK` / `CKP` `CONGEST` Round-Complexity Hierarchy (`Peano`-Free) -/

/-- **Bridge 2 (`shk_achk_ckp_congest_hierarchy_bridge`):**
Unites the full unconditional `CONGEST` round-complexity hierarchy:
1. `SHKKNPPW '11/'12` low-diameter `Ω(√n / (B log n))` (`shkGraph (2^d) d`),
2. `FHW '12` / `ACHK '16` sparse diameter `Ω(n / (B log n))` (`achkDiamGraph b`),
3. `CKP '17` / `ACHKP '21` quadratic `Ω(n² / (B log n))` strictly for `MaxIS`, `MVC`, `3`-coloring,
   and `CKP '17`'s explicit `in-P` weighted exact-target `8`-cycle problem, plus
4. the explicit unweighted-`C_8` scope guard (`ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint`). -/
theorem shk_achk_ckp_congest_hierarchy_bridge :
    (∀ {d B r : Nat} {State : Fin (shkVerts (2 ^ d) d) → Type} (_ : 2 ≤ d)
      (P : PubRandCONGESTProtocol (shkVerts (2 ^ d) d) B r State (fun _ => Bool) (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runOut (shkGraph (2 ^ d) d) (shkInp (2 ^ d) d x y) r
          (shkPathVert (2 ^ d) d ⟨0, Nat.two_pow_pos d⟩ ⟨0, Nat.two_pow_pos d⟩) !=
          intersectFn (2 ^ d) x y) ≤ P.R) →
      GraphDiamLe (shkGraph (2 ^ d) d) (2 * d + 2) ∧
        2 ^ d ≤ max (2 * r) (46080 * r * d * B + 24382)) ∧
    (∀ {b B r : Nat} {State : Fin (achkVerts b) → Type} (_ : 1 ≤ b)
      (P : PubRandCONGESTProtocol (achkVerts b) B r State (fun _ => Unit) (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (achkDiamGraph b x y) (fun _ => ()) r !=
          graphDiamLeBool (achkDiamGraph b x y) 3) ≤ P.R) →
      2 ^ b ≤ 46080 * r * (2 * b + 2) * B + 47422) ∧
    (∀ {b B r : Nat} {State : Fin (ckpSplitVerts b) → Type}
      (P : PubRandCONGESTProtocol (ckpSplitVerts b) B r State (fun _ => Unit) (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckpSplitGraph b x y) (fun _ => ()) r !=
          hasIndSetBool (ckpSplitGraph b x y) (4 + 4 * b)) ≤ P.R) →
      2 ^ b * 2 ^ b ≤ 46080 * r * (4 * b) * B + 47422) ∧
    (∀ {b B r : Nat} {State : Fin (ckpSplitVerts b) → Type}
      (P : PubRandCONGESTProtocol (ckpSplitVerts b) B r State (fun _ => Unit) (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckpSplitGraph b x y) (fun _ => ()) r !=
          hasVertexCoverBool (ckpSplitGraph b x y) (4 * (2 ^ b - 1) + 4 * b)) ≤ P.R) →
      2 ^ b * 2 ^ b ≤ 46080 * r * (4 * b) * B + 47422) ∧
    (∀ {b B r : Nat} {State : Fin (ckpColorVerts b) → Type} (_ : 1 ≤ b)
      (P : PubRandCONGESTProtocol (ckpColorVerts b) B r State (fun _ => Unit) (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckp3ColorGraph b x y) (fun _ => ()) r !=
          isKColorableBool (ckp3ColorGraph b x y) 3) ≤ P.R) →
      2 ^ b * 2 ^ b ≤ 46080 * r * (2 * b + 4) * B + 47422) ∧
    (∀ {k B r : Nat} {State : Fin (ckpW8Verts k) → Type} (_ : 1 ≤ k)
      (P : PubRandCONGESTProtocol (ckpW8Verts k) B r State (fun _ => Unit) (fun _ => Bool)),
      (∀ x y, 3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckpWeighted8CycleGraph k x y) (fun _ => ()) r !=
          hasWeighted8CycleBool (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k)) ≤ P.R) →
      k * k ≤ 46080 * r * 2 * B + 47422) ∧
    (∀ {k : Nat} (hk : 2 ≤ k),
      let e0 : Fin (k * k) := pairIdx ⟨0, by omega⟩ ⟨0, by omega⟩
      let e1 : Fin (k * k) := pairIdx ⟨1, by omega⟩ ⟨1, by omega⟩
      let x : Fin (k * k) → Bool := fun idx => decide (idx = e0)
      let y : Fin (k * k) → Bool := fun idx => decide (idx = e1)
      disjFn (k * k) x y = true ∧
      HasUnweighted8Cycle (ckpWeighted8CycleGraph k x y) ∧
      ¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k)) :=
  ⟨fun hd P h => shkknppw_balanced_sqrt_lb hd P h,
   fun hb P h => achk16_sparse_diameter_congest_lb hb P h,
   fun P h => ckp17_maxIS_congest_quadratic_lb P h,
   fun P h => ckp17_mvc_congest_quadratic_lb P h,
   fun hb P h => ckp17_coloring_congest_quadratic_lb hb P h,
   fun hk P h => ckp17_inP_weighted8Cycle_congest_lb hk P h,
   fun hk => ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint hk⟩

/-! ## Bridge 3: Proof-Labeling Schemes, `dMA`, & `NPY '20` Regime Separation (`Peano`-Free) -/

/-- **Bridge 3 (`pls_dip_and_npy20_regime_bridge`):**
Unites `KKP '05/'10` spanning-tree `O(log n)`-bit PLS, universal `O(n²)`-bit connected-graph PLS,
matching unconditional `Ω(n / log n)` / `Ω(n² / log n)` / tight `Ω(n²)` PLS lower bounds,
unconditional `dMA` lower bounds via Klauck's `disj_ma_lb`, and strict `NPY '20` separation
between `3`-round `O(log n)` linear-time proofs and `polylog(n)` uniform-`NC` proofs. -/
theorem pls_dip_and_npy20_regime_bridge :
    (∀ {n L : Nat} {Inp : Fin n → Type} (P : PLSProtocol n L Inp) (G : SimpleGraphSpec n)
      (inp : ∀ v, Inp v) (cert : Fin n → Fin L → Bool),
      (plsToLCP1 P).accepts G inp cert = P.accepts G inp cert) ∧
    (∀ {n : Nat} (G : SimpleGraphSpec n) (r : Fin n),
      (∃ cert : SpanningTreeCert n, spanningTreePLSCheck G r cert = true) ↔
        IsConnectedFromRoot G r) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ (G : SimpleGraphSpec n),
      (∀ u v : Fin n, ∃ k : Nat, GraphDistLe G k u v) →
      ∀ Φ : (Fin n → Fin n → Bool) → Bool,
        (universalMatrixPLS n Φ).Decides G (fun _ => ()) (Φ G.adj = true)) ∧
    (∀ {b L : Nat}, 1 ≤ b → ∀ (P : PLSProtocol (achkVerts b) L (fun _ => Unit)),
      (∀ x y, P.Decides (achkDiamGraph b x y) (fun _ => ())
        (GraphDiamLe (achkDiamGraph b x y) 3)) →
      2 ^ b ≤ 2 * (2 * b + 2) * L) ∧
    (∀ {b L : Nat} (P : PLSProtocol (ckpSplitVerts b) L (fun _ => Unit)),
      (∀ x y, P.Decides (ckpSplitGraph b x y) (fun _ => ())
        (¬ HasIndSet (ckpSplitGraph b x y) (4 + 4 * b))) →
      2 ^ b * 2 ^ b ≤ 2 * (4 * b) * L) ∧
    (∀ {b L : Nat}, 1 ≤ b → ∀ (P : PLSProtocol (ckpColorVerts b) L (fun _ => Unit)),
      (∀ x y, P.Decides (ckp3ColorGraph b x y) (fun _ => ())
        (¬ IsKColorable (ckp3ColorGraph b x y) 3)) →
      2 ^ b * 2 ^ b ≤ 2 * (2 * b + 4) * L) ∧
    (∀ {k L : Nat}, 1 ≤ k → ∀ (P : PLSProtocol (ckpW8Verts k) L (fun _ => Unit)),
      (∀ x y, P.Decides (ckpWeighted8CycleGraph k x y) (fun _ => ())
        (¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k))) →
      k * k ≤ 4 * L) ∧
    (∀ {k B r m : Nat} {State : Fin (ckpW8Verts k) → Type}, 1 ≤ k →
      ∀ (P : DMACONGESTProtocol (ckpW8Verts k) B r m State (fun _ => Unit)),
        (∀ x y, ¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) →
          ∃ w : Fin (2 ^ m),
            2 * P.R ≤ 3 * countFin (fun ω =>
              (P.prot w ω).runAllAccept (ckpWeighted8CycleGraph k x y) (fun _ => ()) r)) →
        (∀ x y, HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) →
          ∀ w : Fin (2 ^ m),
            3 * countFin (fun ω =>
              (P.prot w ω).runAllAccept (ckpWeighted8CycleGraph k x y) (fun _ => ()) r) ≤ P.R) →
        k * k ≤ 2304 * (m + 10) * (2 * r * 2 * B + 2) + 192 * m + 1342) ∧
    ((∀ p : DIPComplexityProfile, IsThreeRoundLogDIP p → IsPolylogDIP p) ∧
      ∃ pNC : DIPComplexityProfile, IsPolylogDIP pNC ∧ ¬ IsThreeRoundLogDIP pNC) :=
  ⟨fun P G inp cert => pls_equiv_lcp_one_round P G inp cert,
   fun G r => kkp_spanning_tree_pls_sound_and_complete G r,
   fun hn G hc Φ => universal_connected_pls_upper_bound hn G hc Φ,
   fun hb P h => achk_diam_pls_lb hb P h,
   fun P h => ckp17_noMaxIS_pls_lb P h,
   fun hb P h => ckp17_non3Color_pls_lb hb P h,
   fun hk P h => ckp17_noWeighted8Cycle_pls_lb hk P h,
   fun hk P h1 h0 => ckp17_noWeighted8Cycle_dma_lb hk P h1 h0,
   threeRoundLog_strictly_stronger_than_polylog⟩

/-! ## Bridge 4: `MPC` Circuit Wall, Williams `SYM⁺`, & `[conditional: SETH]` `ARW '17` (`Peano`-Free) -/

/-- **Bridge 4 (`mpc_circuit_wall_and_williams_seth_bridge`):**
Unites the unconditional `DKO '14` / `RVW '18` inclusions `InACC0 m ⊆ InTC0Wires ⊆ InConstRoundMPC t`
and `InNC1 ⊆ InConstRoundMPC t`, the contrapositive circuit-lower-bound wall, live
`TC0SizeHierarchyCore.inACC0_implies_inTC0`, live `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound`,
and the `[conditional: SETH]` `ARW '17` distributed-PCP bridge. -/
theorem mpc_circuit_wall_and_williams_seth_bridge :
    (∀ {t : Nat} (_ : 1 ≤ t) {L : Word → Bool}, InNC1 L → InConstRoundMPC t L) ∧
    (∀ {t : Nat} (_ : 1 ≤ t) {L : Word → Bool}, InTC0Wires L → InConstRoundMPC t L) ∧
    (∀ {t m : Nat} (_ : 1 ≤ t) {L : Word → Bool}, InACC0 m L → InConstRoundMPC t L) ∧
    (∀ {m : Nat} {L : Word → Bool}, InACC0 m L → InTC0 L) ∧
    (∀ {t : Nat} (_ : 1 ≤ t) {L : Word → Bool},
      ¬ InConstRoundMPC t L →
      ¬ InNC1 L ∧ ¬ InTC0Wires L ∧ (∀ m : Nat, ¬ InACC0 m L) ∧ DepthIndependentTC0WiresLB L) ∧
    (WilliamsComplexitySystem →
      ∀ {S D_bound splitK M_bound T_compile : Nat → Nat},
      (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
      (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
      AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) → False) ∧
    (∀ (M : TimeModel), (∀ k, (kSATtoThreeSAT k).Efficient M) → SETH M →
      ∀ (NP : ParamProblem → Prop), NP (kSAT 3) →
        ∀ {H : Prop}, ARW17DistributedPCPPrinciple M H →
          ETH M ∧ (¬ ∀ A, NP A → InP M A) ∧ H) :=
  ⟨fun {_} ht {_} hL => inNC1_implies_inConstRoundMPC ht hL,
   fun {_} ht {_} hL => inTC0Wires_implies_inConstRoundMPC ht hL,
   fun {_ _} ht {_} hL => inACC0_implies_inConstRoundMPC ht hL,
   fun {_ _} hL => inACC0_implies_inTC0 hL,
   fun {_} ht {_} hlb => mpc_superconst_lb_implies_circuit_wall ht hlb,
   fun sys {_ _ _ _ _} hE hD hB hF => williams_symPlus_implies_nexp_lower_bound sys hE hD hB hF,
   fun M hR hS NP h3 {_} hA => arw17_seth_distributed_pcp_bridge M hR hS NP h3 hA⟩

/-! ## Bridge 5: Natural Proofs Barrier & Constructive Separations (`Peano`-Free) -/

/-- **Bridge 5 (`distributed_complexity_and_natural_proofs_bridge`):**
Connects the unconditional `MPC` circuit wall directly to live
`NaturalProofsBarrier.{razborov_rudich_natural_proofs_barrier, firstHardTable_useful_yet_anti_large}`
and the `Classical.choice`-free constructive core
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem distributed_complexity_and_natural_proofs_bridge :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ LargeDensity (isFirstHardProp S) invDenom)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {t : Nat} (_ : 1 ≤ t) {L : Word → Bool},
      ¬ InConstRoundMPC t L → ¬ InNC1 L ∧ ¬ InTC0Wires L) :=
  ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => firstHardTable_useful_yet_anti_large S hS,
   unconditional_constructive_separations_choice_free.2.1,
   fun {_} ht {_} hlb => let h := mpc_superconst_lb_implies_circuit_wall ht hlb; ⟨h.1, h.2.1⟩⟩

/-! ## Choice-Free `decide` Witness Atlas (Zero `Classical.choice`) -/

/-- **Choice-Free `decide` Witness Atlas (`distributed_complexity_choice_free_witness_atlas`):**
Bundles all `6` concrete `decide` witnesses across Modules 1–3 (`k2EqProtocol` cut simulation,
`shkGraph 2 2` diameter, `achkDiamGraph 2` diameter separation, `ckpWeighted8CycleGraph 2` exact
weight `132 / 126 / 132`, `path3Graph` vs `disc3Graph` `KKP` spanning-tree PLS, and `MPC` 2-round
`S_5` commutator tree evaluation), verified strictly in `[propext, Quot.sound]` without
`Classical.choice`. -/
theorem distributed_complexity_choice_free_witness_atlas :
    ((cutSimDeciderSharp k2CutInstance k2EqProtocol 1 0).ccCost ≤ 2 ∧
      ∀ x y : Bool, (cutSimDeciderSharp k2CutInstance k2EqProtocol 1 0).eval x y = (x == y)) ∧
    (graphDiamLeBool (shkGraph 2 2) 6 = true) ∧
    (graphDiamLeBool (achkDiamGraph 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 1))) 3 = true ∧
      graphDiamLeBool (achkDiamGraph 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0))) 3 = false) ∧
    (ckpW8Target 2 = 132 ∧
      cycle8Weight (ckpW8Weight 2) (fun t => ckpW8Equiv 2 (match t.val with
        | 0 => .u1 | 1 => .a1 0 | 2 => .a2 0 | 3 => .u2
        | 4 => .v2 | 5 => .b2 1 | 6 => .b1 1 | _ => .v1)) = 126 ∧
      cycle8Weight (ckpW8Weight 2) (fun t => ckpW8Equiv 2 (match t.val with
        | 0 => .u1 | 1 => .a1 0 | 2 => .a2 0 | 3 => .u2
        | 4 => .v2 | 5 => .b2 0 | 6 => .b1 0 | _ => .v1)) = 132) ∧
    (spanningTreePLSCheck path3Graph ⟨0, by decide⟩ path3Cert = true ∧
      ∀ (p0 p1 p2 d0 d1 d2 : Fin 3),
        spanningTreePLSCheck disc3Graph ⟨0, by decide⟩
          ⟨fun i => match i.val with | 0 => p0 | 1 => p1 | _ => p2,
           fun i => match i.val with | 0 => d0 | 1 => d1 | _ => d2⟩ = false) ∧
    (let arr : Fin 4 → Int := fun i =>
        match i.val with
        | 0 => intOfPerm5CF barA | 1 => intOfPerm5CF barB
        | 2 => intOfPerm5CF barA⁻¹ | _ => intOfPerm5CF barB⁻¹
      let r1 := (mpcReduceRound 2 (by decide) intPerm5MulCF intPerm5IdCF 4).eval arr
      let r2 := (mpcReduceRound 2 (by decide) intPerm5MulCF intPerm5IdCF 2).eval
        (fun j => r1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by decide)⟩)
      (∀ i : Fin 5, (perm5OfInt (r2 ⟨0, by decide⟩)).toFun i = barSigma.toFun i) ∧
      (∃ i : Fin 5, (perm5OfInt (r2 ⟨0, by decide⟩)).toFun i ≠ Perm5.id.toFun i)) :=
  ⟨witness_k2_cut_sim_eq,
   witness_shk_diam_2_2,
   witness_achk_diam_b2,
   witness_ckp_w8_target_arith,
   witness_kkp_spanning_tree_3node,
   witness_mpc_s5_tree_eval⟩

/-! ## Final `Peano`-Isolated Grand Capstone -/

/-- **Peano-Isolated Grand Capstone (`grand_distributed_complexity_circuit_wall_peano_synthesis`):**
Isolates `[FFL.Entailment.Consistent Peano]` strictly to this final capstone unifying the `CONGEST`
cut-simulation & `SHKKNPPW`/`ACHK`/`CKP` hierarchy, `PLS`/`dMA`/`NPY '20` separation, `MPC`
circuit-lower-bound wall, all `6` choice-free `decide` witnesses,
`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem grand_distributed_complexity_circuit_wall_peano_synthesis
    [FFL.Entailment.Consistent Peano] :
    (∀ {t : Nat} (_ : 1 ≤ t) {L : Word → Bool},
      ¬ InConstRoundMPC t L →
      ¬ InNC1 L ∧ ¬ InTC0Wires L ∧ (∀ m : Nat, ¬ InACC0 m L) ∧ DepthIndependentTC0WiresLB L) ∧
    ((∀ p : DIPComplexityProfile, IsThreeRoundLogDIP p → IsPolylogDIP p) ∧
      ∃ pNC : DIPComplexityProfile, IsPolylogDIP pNC ∧ ¬ IsThreeRoundLogDIP pNC) ∧
    (∀ {k : Nat} (hk : 2 ≤ k),
      let e0 : Fin (k * k) := pairIdx ⟨0, by omega⟩ ⟨0, by omega⟩
      let e1 : Fin (k * k) := pairIdx ⟨1, by omega⟩ ⟨1, by omega⟩
      let x : Fin (k * k) → Bool := fun idx => decide (idx = e0)
      let y : Fin (k * k) → Bool := fun idx => decide (idx = e1)
      disjFn (k * k) x y = true ∧
      HasUnweighted8Cycle (ckpWeighted8CycleGraph k x y) ∧
      ¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k)) ∧
    (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence ∧
      Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence ∧
      Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun {_} ht {_} hlb => mpc_superconst_lb_implies_circuit_wall ht hlb,
   threeRoundLog_strictly_stronger_than_polylog,
   fun hk => ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint hk,
   ⟨pa_cannot_prove_no_contradiction_trigger.2.1,
    pa_cannot_prove_no_contradiction_trigger.2.2.1,
    pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩,
   ⟨four_barrier_and_escape_route_synthesis.1.1.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.1⟩,
   unconditional_proved_separations_and_conservativity_panorama.1.1.1⟩

end PNP.DistributedComplexityAndCircuitWallAtlas
