/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPWCommunicationSeparations
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.LovaszSchrijverNOFLowerBoundsAtlas
import PNP.MonotoneKWAndRazborovBarrier
import PNP.OracleComplexityClasses

/-!
# Communication Complexity Classes & Separation Atlas (BFS 1986 & GPW 2018)

This capstone atlas unifies the four-module formalization of the communication complexity class
landscape from Babai–Frankl–Simon (*FOCS 1986*), Razborov (*Theor. Comput. Sci.* 1992),
Klauck (*CCC 2003*), and Göös–Pitassi–Watson (*Computational Complexity* **27**(2):245–304, 2018,
`doi:10.1007/s00037-018-0166-6`) and bridges it to published communication-lifting, NOF, monotone
circuit, and relativized oracle-complexity modules:

1. **Pillar 1 (`PNP.CommunicationComplexityClassesCore`):**
   - Complete two-party communication complexity class hierarchy (`P^{cc}`, `UP^{cc}`, `coUP^{cc}`,
     `NP^{cc}`, `coNP^{cc}`, `ZPP^{cc}`, `RP^{cc}`, `coRP^{cc}`, `BPP^{cc}`, `MA^{cc}`, `AM^{cc}`,
     `Σ₂^{cc}`, `Π₂^{cc}`) for total and partial problem families.
   - Constructive Aho–Ullman–Yannakakis (1983) collapse `D^{cc}(f) ≤ (N⁰(f) + 1)(N¹(f) + 2)` and
     exact class identities `P^{cc} = NP^{cc} ∩ coNP^{cc} = UP^{cc} ∩ coUP^{cc}`.
   - Full randomized and Arthur–Merlin inclusion chain (`P^{cc} ⊆ ZPP^{cc} ⊆ RP^{cc} ⊆ BPP^{cc} ⊆
     MA^{cc} ⊆ AM^{cc} ⊆ Π₂^{cc}` and `MA^{cc} ⊆ Σ₂^{cc}`) via constructive Chernoff/majority
     amplification, Newman's private-to-public coin reduction, and Sipser–Gács–Lautemann shifting.
2. **Pillar 2 (`PNP.GPWQueryToCommClassLiftingCore`):**
   - Universal query-to-communication upper-bound lifting along the indexing gadget `Ind_m^n` for
     every class in the hierarchy (`C¹`/`C⁰`, `U¹`/`U⁰`, partial `U¹`, `ZPP`, `RP`, `coRP`, `BPP`,
     `MA`, `AM`, `Σ₂`, `Π₂`).
   - Partial-function deterministic GPW lifting (`gpw_partial_lifting_lb`) via
     `PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel`.
   - Four unconditional communication lower-bound engines:
     (i) fooling-set lower bounds (`EQ ∉ NP^{cc}`, `NEQ ∉ coNP^{cc}`),
     (ii) rational matrix-rank left-invertibility lower bound (`NEQ ∉ UP^{cc}`),
     (iii) 2-party Lindsey's lemma from `BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound`
     (`IP_n ∉ MA^{cc}`), and
     (iv) elementary pure-`Nat` Razborov (1992) rectangle corruption + Klauck (2003) amplification
     (`DISJ ∉ MA^{cc}`, `DISJ ∉ BPP^{cc}`).
3. **Pillar 3 (`PNP.GPWCommunicationSeparations`):**
   - Unconditional partial-function strict chain `P^{cc}_{partial} ⊊ UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`
     witnessed by lifted `promiseOR` and `NEQ`.
   - Unconditional total-function polynomial separation `D^{cc}(F) = Ω((U¹(F))^{5/4})`
     (`total_det_vs_unambig_poly_sep`).
   - Full unconditional total-function separation lattice: `UP^{cc} ⊊ NP^{cc}`,
     `coUP^{cc} ⊊ coNP^{cc}`, `P^{cc} ⊊ RP^{cc}`, `P^{cc} ⊊ coRP^{cc}`, `P^{cc} ⊊ NP^{cc}`,
     `P^{cc} ⊊ coNP^{cc}`, `NP^{cc} ≠ coNP^{cc}`, `RP^{cc} ≠ coRP^{cc}`, `BPP^{cc} ⊊ MA^{cc}`,
     `NP^{cc} ⊊ MA^{cc}`, `coNP^{cc} ⊈ MA^{cc}`, `MA^{cc} ⊊ Σ₂^{cc} ∩ Π₂^{cc}`, and
     `IP_n ∉ MA^{cc} ∪ BPP^{cc} ∪ NP^{cc} ∪ coNP^{cc}`.
4. **Published Bridges:**
   - Deterministic lifting & partition-number atlas (`PNP.DeterministicLiftingAndPartitionAtlas`).
   - Multiparty NOF `GIP`/`DISJ` and Lovász–Schrijver proof complexity lower bounds
     (`PNP.LovaszSchrijverNOFLowerBoundsAtlas`).
   - Karchmer–Wigderson monotone depth equivalence and Razborov monotone barrier
     (`PNP.MonotoneKWAndRazborovBarrier`).
   - Relativized Turing-machine oracle complexity (`PNP.OracleComplexityClasses`).

## Genuine Open Frontiers (Honest Scope Boundary)

The following total-function questions remain famously open in communication complexity and are
deliberately not claimed here:
- **`P^{cc}` vs. `UP^{cc}` for total functions:** whether `P^{cc} = UP^{cc}` on total Boolean
  functions is open and tightly linked to the Log-Rank Conjecture (here we prove the unconditional
  partial separation `P^{cc}_{partial} ⊊ UP^{cc}_{partial}` and the unconditional total-function
  polynomial separation `D^{cc}(F) = Ω((U¹(F))^{5/4})`).
- **`AM^{cc}` vs. `PH^{cc}`:** proving explicit super-polylogarithmic lower bounds against
  `AM^{cc}` (or separating `AM^{cc}` from `Σ₂^{cc}` / `Π₂^{cc}` / `PH^{cc}`) is a major open
  problem (a lower bound against `AM^{cc}` would yield new circuit lower bounds via the
  communication-to-circuit bridge).
- **`BPP^{cc}` vs. `UP^{cc}` for total functions:** whether `UP^{cc} ⊆ BPP^{cc}` holds for all
  total Boolean functions remains open.

## References

- Alfred V. Aho, Jeffrey D. Ullman, and Mihalis Yannakakis (1983), *On notions of information
  transfer in VLSI circuits*, 15th ACM STOC, pp. 133–139, `doi:10.1145/800061.808742`.
- László Babai, Peter Frankl, and Janos Simon (1986), *Complexity classes in communication
  complexity theory*, 27th IEEE FOCS, pp. 337–347, `doi:10.1109/SFCS.1986.15`.
- Ilan Newman (1991), *Private vs. common random bits in communication complexity*, Information
  Processing Letters 39(2):67–71, `doi:10.1016/0020-0190(91)90157-D`.
- Alexander A. Razborov (1992), *On the distributional complexity of disjointness*, Theoretical
  Computer Science 106(2):385–390, `doi:10.1016/0304-3975(92)90260-M`.
- Hartmut Klauck (2003), *Rectangle size bounds and threshold covers in communication complexity*,
  18th IEEE CCC, pp. 118–134, `doi:10.1109/CCC.2003.1214415`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *The Landscape of Communication Complexity
  Classes*, Computational Complexity 27(2):245–304, `doi:10.1007/s00037-018-0166-6`.
-/

namespace PNP.CommunicationLandscapeGPWAtlas

open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost liftedFn)
open PNP.DegreeKThresholdAndCCProofCore (NOFProtocol)
open PNP.OracleCircuit (Word)
open PNP.CommunicationComplexityClassesCore
open PNP.GPWQueryToCommClassLiftingCore
open PNP.GPWCommunicationSeparations
open PNP.DeterministicLiftingAndPartitionAtlas
open PNP.LovaszSchrijverNOFLowerBoundsAtlas
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OracleComplexityClasses

/-- **Grand Package for the BFS (1986) / GPW (2018) Communication Complexity Landscape
(`CommunicationLandscapeGPW18Package`):**
Bundles all core inclusions, collapses, query-to-communication lifting theorems, four lower-bound
engines, unconditional class separations, and bridges to existing repository atlases. -/
structure CommunicationLandscapeGPW18Package : Prop where
  -- Pillar 1: Master BFS inclusion hierarchy and exact `P^{cc} = NP^{cc} ∩ coNP^{cc}` collapse.
  bfs_hierarchy : ∀ F : CommFamily,
    (InPcc F → InZPPcc F) ∧ (InZPPcc F → InRPcc F) ∧ (InZPPcc F → InCoRPcc F) ∧
    (InRPcc F → InBPPcc F) ∧ (InCoRPcc F → InBPPcc F) ∧ (InBPPcc F → InMAcc F) ∧
    (InMAcc F → InAMcc F) ∧ (InAMcc F → InPi2cc F) ∧ (InMAcc F → InSigma2cc F) ∧
    (InPcc F → InUPcc F) ∧ (InUPcc F → InNPcc F) ∧ (InNPcc F → InMAcc F) ∧
    (InNPcc F → InSigma2cc F) ∧ (InCoNPcc F → InPi2cc F) ∧ (InCoNPcc F → InSigma2cc F) ∧
    (InPcc F ↔ InNPcc F ∧ InCoNPcc F)
  -- Pillar 1: Unambiguous intersection collapse `P^{cc} = UP^{cc} ∩ coUP^{cc}`.
  pcc_up_coup : ∀ F : CommFamily, InPcc F ↔ InUPcc F ∧ InCoUPcc F
  -- Pillar 1: Quantitative Aho–Ullman–Yannakakis bound `D^{cc}(f) ≤ (N⁰(f) + 1) * (N¹(f) + 2)`.
  auy_collapse : ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {c₁ c₀ : Nat},
    HasN1Cost f c₁ → HasN0Cost f c₀ → HasCCCost f ((c₀ + 1) * (c₁ + 2))
  -- Pillar 1: Quantitative Babai–Moran `MA ⊆ AM` simulation.
  ma_to_am : ∀ {X Y : Type} {f : X → Y → Bool} {m c : Nat},
    HasMACost f m c → HasAMCost f m (12 * (m + 2) * c)
  -- Pillar 2: Universal query-to-communication lifting for `C¹`, `U¹`, `BPP`, `MA`, `AM`.
  query_lift_upper :
    (∀ {n m s d : Nat} {f : Assignment n → Bool},
      0 < m → HasC1Query f s d → HasN1Cost (liftedFn f m) (Nat.clog 2 (s * m ^ d))) ∧
    (∀ {n m s d : Nat} {f : Assignment n → Bool},
      0 < m → HasU1Query f s d → HasU1Cost (liftedFn f m) (Nat.clog 2 (s * m ^ d))) ∧
    (∀ {n m d : Nat} {f : Assignment n → Bool},
      0 < m → HasBPPQuery f d → HasBPPCost (liftedFn f m) (d * (Nat.log 2 m + 2))) ∧
    (∀ {n m d mw : Nat} {f : Assignment n → Bool},
      0 < m → HasMAQuery f mw d → HasMACost (liftedFn f m) mw (d * (Nat.log 2 m + 2))) ∧
    (∀ {n m d mw : Nat} {f : Assignment n → Bool},
      0 < m → HasAMQuery f mw d → HasAMCost (liftedFn f m) mw (d * (Nat.log 2 m + 2)))
  -- Pillar 2: Partial-function deterministic GPW lifting lower bound.
  partial_gpw_lifting : ∀ {n M c : Nat} {f : Assignment n → Option Bool},
    1 ≤ n → 256 * n ≤ M →
    HasPartialCCCost (liftedPartialFn f (M ^ 5)) c →
    ∃ d : Nat, HasPartialDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c
  -- Pillar 2: Rational matrix-rank unambiguous lower bound (`NEQ_n` requires `U¹ ≥ n`).
  neq_rank_lb : ∀ {n c : Nat}, 1 ≤ n → HasU1Cost (neqFn n) c → n ≤ c
  -- Pillar 2: 2-party Lindsey's lemma and unconditional `MA` lower bound for `IP_n`.
  ip_lindsey_and_ma_lb :
    (∀ (n : Nat) (R : BoolRect (Fin n → Bool) (Fin n → Bool)),
      (rectCorr (ipFn n) R).natAbs ^ 2 ≤ 2 ^ (3 * n)) ∧
    (∀ {n m c : Nat}, 1 ≤ n → HasMACost (ipFn n) m c → n ≤ 2 * m + 24 * (m + 4) * c + 8)
  -- Pillar 2: Razborov (1992) corruption + Klauck (2003) `MA` and `BPP` lower bounds for `DISJ`.
  razborov_klauck_disj_lb :
    (∀ {r m c : Nat}, 1 ≤ r → HasMACost (disjFn (192 * r - 1)) m c →
      r ≤ 12 * (m + 10) * c + m + 6) ∧
    (∀ {r c : Nat}, 1 ≤ r → HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6)
  -- Pillar 3: Partial-function strict chain `P^{cc}_{partial} ⊊ UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`.
  partial_p_up_np_chain :
    (∃ F : PartialCommFamily, InPartialUPcc F ∧ ¬ InPartialPcc F) ∧
    (∃ F : PartialCommFamily, InPartialNPcc F ∧ ¬ InPartialUPcc F)
  -- Pillar 3: Total-function polynomial separation `D^{cc}(F) = Ω((U¹(F))^{5/4})`.
  total_det_vs_u1_poly_sep :
    ∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∃ U : UnambigRectPartition (liftedFn f m) true,
          ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
            π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 U.size + 1)) ^ 5 < π.ccCost ^ 4
  -- Pillar 3: Total-function strict separation lattice (`UP ⊊ NP`, `BPP ⊊ MA ⊊ Σ₂ ∩ Π₂`, `IP ∉ MA`).
  total_separation_lattice :
    (∃ F, InNPcc F ∧ ¬ InUPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InCoUPcc F) ∧
    (∃ F, InRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InCoRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InMAcc F) ∧
    (∃ F, InSigma2cc F ∧ InPi2cc F ∧ ¬ InMAcc F) ∧
    (¬ InMAcc ipFamily ∧ ¬ InBPPcc ipFamily ∧ ¬ InNPcc ipFamily ∧ ¬ InCoNPcc ipFamily)
  -- Bridge 1: GPW deterministic lifting & partition-number atlas.
  det_lifting_atlas : GPWDeterministicLiftingAtlasPackage
  -- Bridge 2: Multiparty NOF `GIP`/`DISJ` and Lovász–Schrijver proof complexity lower bounds.
  nof_ls_bridge : ∀ (m n : Nat), 1 ≤ m →
    ∀ π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool,
      (∀ x, π.eval x = PNP.BPSNOFDiscrepancyAndGIPBounds.gip (m + 1) n x) →
      n < 4 ^ m * (π.cost + 1)
  -- Bridge 3: Karchmer–Wigderson monotone depth equivalence.
  kw_monotone_bridge : ∀ (n : Nat), 0 < n → ∀ (f : Assignment n → Bool) (d : Nat),
    (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
    (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x)
  -- Bridge 4: Relativized oracle complexity inclusion & circuit reduction bridge (`P^A ⊆ NP^A`).
  oracle_complexity_bridge :
    (∀ {A L : Word → Bool}, InPA A L → InNPA A L) ∧
    (∀ {A L : Word → Bool}, InNPA A L → PolyCircuitReduces A L)

/-- **Grand Atlas Theorem for the Communication Complexity Landscape
(`communication_landscape_gpw18_grand_atlas`):**
Instantiates `CommunicationLandscapeGPW18Package` using exclusively kernel-checked theorems from
the four-module chain and published repository atlases. -/
theorem communication_landscape_gpw18_grand_atlas : CommunicationLandscapeGPW18Package where
  bfs_hierarchy := bfs_inclusion_chain
  pcc_up_coup := pcc_eq_upcc_inter_coupcc
  auy_collapse := fun h1 h0 => aho_ullman_yannakakis_collapse h1 h0
  ma_to_am := fun h => hasMA_to_hasAM h
  query_lift_upper :=
    ⟨fun hm h => lift_hasC1_to_hasN1 hm h,
     fun hm h => lift_hasU1_to_hasU1 hm h,
     fun hm h => lift_hasBPP hm h,
     fun hm h => lift_hasMA hm h,
     fun hm h => lift_hasAM hm h⟩
  partial_gpw_lifting := fun hn hM hcc => gpw_partial_lifting_lb hn hM hcc
  neq_rank_lb := fun hn h => neq_u1_lb hn h
  ip_lindsey_and_ma_lb := ⟨ip_rect_corr_sq_le, fun hn h => ip_ma_lb hn h⟩
  razborov_klauck_disj_lb := ⟨fun hr h => disj_ma_lb hr h, fun hr h => disj_bpp_lb hr h⟩
  partial_p_up_np_chain := ⟨partial_pcc_strict_subset_upcc, partial_upcc_strict_subset_npcc⟩
  total_det_vs_u1_poly_sep := total_det_vs_unambig_poly_sep
  total_separation_lattice :=
    ⟨upcc_strict_subset_npcc.2,
     coupcc_strict_subset_conpcc.2,
     pcc_strict_subset_rpcc_and_corpcc.1,
     pcc_strict_subset_rpcc_and_corpcc.2.1,
     bppcc_and_npcc_strict_subset_macc.2.1,
     bppcc_and_npcc_strict_subset_macc.2.2.2,
     conpcc_not_subset_macc_and_bppcc.1,
     ⟨disjFamily, conpcc_subset_sigma2cc disjFamily_in_conpcc,
       conpcc_subset_pi2cc disjFamily_in_conpcc, disjFamily_not_in_macc⟩,
     ip_outside_macc_bppcc_npcc_conpcc⟩
  det_lifting_atlas := gpw_deterministic_lifting_grand_atlas
  nof_ls_bridge := bps_lovasz_schrijver_nof_headline.1.1
  kw_monotone_bridge := fun n hn f d => monotone_kw_razborov_barrier_synthesis.2.2.1 n hn f d
  oracle_complexity_bridge := ⟨inPA_imp_inNPA, inNPA_imp_polyCircuitReduces⟩

/-- **Headline Theorem (`communication_landscape_gpw18_headline`):**
Single-statement summary of the flagship results of the BFS (1986) and GPW (2018) communication
complexity landscape:
1. Exact collapse `P^{cc} = NP^{cc} ∩ coNP^{cc} = UP^{cc} ∩ coUP^{cc}`;
2. Unconditional partial-function strict chain `P^{cc}_{partial} ⊊ UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`;
3. Unconditional total-function polynomial separation `D^{cc}(F) = Ω((U¹(F))^{5/4})`;
4. Unconditional total-function strict separations `UP^{cc} ⊊ NP^{cc}`, `BPP^{cc} ⊊ MA^{cc}`,
   `NP^{cc} ⊊ MA^{cc}`, `coNP^{cc} ⊈ MA^{cc}`, `MA^{cc} ⊊ Σ₂^{cc} ∩ Π₂^{cc}`;
5. Unconditional `IP_n ∉ MA^{cc} ∪ BPP^{cc} ∪ NP^{cc} ∪ coNP^{cc}`. -/
theorem communication_landscape_gpw18_headline :
    (∀ F, InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    (∀ F, InPcc F ↔ InUPcc F ∧ InCoUPcc F) ∧
    (∃ F : PartialCommFamily, InPartialUPcc F ∧ ¬ InPartialPcc F) ∧
    (∃ F : PartialCommFamily, InPartialNPcc F ∧ ¬ InPartialUPcc F) ∧
    (∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∃ U : UnambigRectPartition (liftedFn f m) true,
          ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
            π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 U.size + 1)) ^ 5 < π.ccCost ^ 4) ∧
    (∃ F, InNPcc F ∧ ¬ InUPcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InMAcc F) ∧
    (∃ F, InSigma2cc F ∧ InPi2cc F ∧ ¬ InMAcc F) ∧
    (¬ InMAcc ipFamily ∧ ¬ InBPPcc ipFamily ∧ ¬ InNPcc ipFamily ∧ ¬ InCoNPcc ipFamily) :=
  let pkg := communication_landscape_gpw18_grand_atlas
  ⟨fun F => (pkg.bfs_hierarchy F).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   pkg.pcc_up_coup,
   pkg.partial_p_up_np_chain.1,
   pkg.partial_p_up_np_chain.2,
   pkg.total_det_vs_u1_poly_sep,
   pkg.total_separation_lattice.1,
   pkg.total_separation_lattice.2.2.2.2.1,
   pkg.total_separation_lattice.2.2.2.2.2.1,
   pkg.total_separation_lattice.2.2.2.2.2.2.1,
   pkg.total_separation_lattice.2.2.2.2.2.2.2.1,
   pkg.total_separation_lattice.2.2.2.2.2.2.2.2⟩

end PNP.CommunicationLandscapeGPWAtlas
