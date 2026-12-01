/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSPlusExponentialSizeLowerBounds
import PNP.LiftAndProjectGrandAtlas
import PNP.SoSAndSheraliAdamsAtlas
import PNP.BonetPitassiRazFregeBarrier

/-!
# Semidefinite & Lovász–Schrijver Feasible-Interpolation Horizon Atlas

This synthesis module unifies the Lovász–Schrijver (`LS₀`, `LS`, `LS₊`) DAG proof hierarchy,
Pudlák (1999) and Dash (2002 / 2005; 2010) monotone real / LP / SDP feasible interpolation,
unconditional `2^{n^{Ω(1)}}` DAG proof-size lower bounds, and the exact semidefinite
interpolation horizon separating monotone real circuits from monotone SDP circuits and from
the cryptographic non-interpolation frontier of `NC¹`-Frege, `TreeFrege`, `DAGFrege`, and
`EF / TFNP`:

1. **Dynamic Lift-and-Project Hierarchy & `PHP_n` / `Clique_n` / Expander-Tseitin Regimes
   (`ls_lsplus_dag_hierarchy_and_round_atlas`):**
   - Full simulation chain `CP ≤_p LS₀ + Split`, `DAGRes ≤_p Pure-LS₀ ≤_p LS ≤_p LS₊`,
     linear round-preserving `LSPlusDAGProof → LSPlusCNFProof` compilation, `DAGRes ≤_p SA ≤_p SoS`,
     `O(n³)` `Pure-LS₀` and `1`-round `LS₊` refutations of `PHP_n` vs `n - 1` `LS` rounds,
     degree-`n` `SA`, `2^(n - 1)` `TreeSA`, and `Ω(n)`-round `LS₊` / `2^Ω(n)` `SA`/`SoS` lower
     bounds on explicit expander `𝔽₂`-Tseitin formulas.

2. **Monotone Real Interpolation & Unconditional `2^{n^{Ω(1)}}` DAG Size Lower Bounds
   (`ls_lsplus_monotone_real_interpolation_atlas`):**
   - Constructive fan-in-`2` `AllBinaryMRC` monotone real feasible interpolation under
     `S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S` for unrestricted `PureLS0DAGProof`, split-local
     `LS0SplitDAGProof`, and split-local semidefinite `LSPlusDAGProof`, plus partitioned
     `IsRealUnsatCertificate` extraction.
   - Unconditional `2^{Ω((n / log² n)^{1/6})}` lower bounds on `Clique–Coloring`,
     `2^{Ω(m^{1/6})}` lower bounds on Broken Mosquito Screen (`BMS_m`), and high-probability
     `2^{Ω(n₀^{1/8})}` lower bounds on Hrubeš–Pudlák random `Θ(log n)`-CNFs.

3. **Unrestricted `0`- and `1`-Round `LS`/`LS₊` LP & SDP Interpolation, Lovász `ϑ` Separation,
   and the Cryptographic Non-Interpolation Frontier
   (`ls_lsplus_sdp_and_frege_horizon_atlas`):**
   - Dash's Product-Matrix Gluing and polynomial-size `MonotoneLPCircuit` / `MonotoneSDPCircuit`
     interpolation for unrestricted `0`- and `1`-round `LS` and `1`-round `LS₊` proofs
     (including instantiations on `Clique–Coloring` and `BMS_m`).
   - Explicit `O(n²)` Lovász `ϑ` `MonotoneSDPCircuit` (`lovaszThetaMSDP`) separating
     `(t² + 1)`-cliques from `t²`-colorings against the tight `≥ 2^t`
     (`2^{Ω((n / log² n)^{1/6})}`) `MonotoneRealCircuit` lower bound.
   - Contrast with `DAGRes` Boolean feasible interpolation, `Cutting Planes` monotone real
     interpolation, `SoS` / `SA` size–degree trade-offs & O'Donnell degree-`2` bit-complexity
     barriers, `EF ≡_p ER`, and Bonet–Pitassi–Raz / Krajíček–Pudlák Diffie–Hellman
     non-interpolation barriers for `NC¹`-Frege, `TreeFrege`, `DAGFrege`, and `EF / TFNP`.

4. **Master Grand Atlas (`ls_lsplus_dag_interpolation_grand_atlas`):**
   - Single theorem-level projection combining all four pillars above with zero unverified axioms.

## Verified Literature Venues

- **László Lovász & Alexander Schrijver (1991):** *Cones of matrices and set-functions and
  0–1 optimization*, *SIAM Journal on Optimization* 1(2):166–190, 1991.
- **Pavel Pudlák (1999):** *On the complexity of the propositional calculus*, in *Sets and Proofs*
  (London Mathematical Society Lecture Note Series 258), Cambridge University Press, 1999,
  pp. 197–218.
- **Sanjeeb Dash (2002 / 2005):** *An exponential lower bound on the length of some classes of
  branch-and-cut proofs*, *IPCO 2002* / *Mathematics of Operations Research* 30(3):678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
- **Sanjeeb Dash (2010):** *Exponential lower bounds for cutting-plane proofs on restricted
  branching rules*, *Operations Research Letters* 38(2):109–114, 2010.
- **Maria Luisa Bonet, Toniann Pitassi, & Ran Raz (2000):** *On interpolation and automatization
  for Frege systems*, *SIAM Journal on Computing* 29(6):1939–1967, 2000.
- **Pavel Hrubeš & Pavel Pudlák (2017):** *Random formulas, monotone circuits, and interpolation*,
  *FOCS 2017*, pp. 121–131.
- **Albert Atserias & Tuomas Hakoniemi (2021):** *Size–degree trade-offs for sums-of-squares and
  Positivstellensatz proofs*, *SIAM Journal on Computing* 50(4):1345–1382, 2021.
-/

namespace PNP.SemiDefiniteInterpolationHorizonAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.CuttingPlanesRealInterpolationCore
open PNP.BrokenMosquitoScreenRealLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.SumOfSquaresCoreAndDuality
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube IntSol cnfToPolySystem HasCGRefutation
  CGRankAtLeast CGClosure cpDivisionDepth)
open PNP.ChvatalGomoryRankBounds
open PNP.BinaryRatPolyWordCore
open PNP.ODonnellSoSBitComplexity
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.LovaszSchrijverPSDCore
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.LSAndLSPlusDAGProofCore
open PNP.LSPlusSemidefiniteCore
open PNP.PudlakDashLSFeasibleInterpolation
open PNP.DashLSPlusSDPInterpolation
open PNP.LovaszThetaSDPInterpolation
open PNP.LSPlusExponentialSizeLowerBounds
open PNP.LiftAndProjectGrandAtlas
open PNP.SoSAndSheraliAdamsAtlas
open PNP.BonetPitassiRazFregeBarrier

/-! ## Section 1: Dynamic `LS₀` / `LS` / `LS₊` Hierarchy & Lift-and-Project Round Atlas -/

/-- **Dynamic Lift-and-Project Hierarchy & Round-Complexity Atlas
(`ls_lsplus_dag_hierarchy_and_round_atlas`):**
Unites the dynamic `LS₀`/`LS`/`LS₊` DAG simulation chain (`CP ≤_p LS₀ + Split`,
`DAGRes ≤_p Pure-LS₀ ≤_p LS ≤_p LS₊`), round-preserving `LSPlusDAGProof → LSPlusCNFProof`
compilation, polynomial `O(n³)` `Pure-LS₀` and `1`-round `LS₊` `PHP_n` refutations, the
`Clique_n` and `PHP_n` multi-system separations against `LS`, `TreeSA`, `SA`, and `CG`/`CP`,
and linear `Ω(n)`-round `LS₊` / `2^Ω(n)` `SoS` & `SA` lower bounds on explicit expander
`𝔽₂`-Tseitin instances. -/
theorem ls_lsplus_dag_hierarchy_and_round_atlas :
    (PSimulates ls0SplitDAGSystem cuttingPlanesSystem ∧
      PSimulates pureLS0DAGSystem dagResSystem ∧
      PSimulates lsDAGSystem pureLS0DAGSystem ∧
      PSimulates lsPlusDAGSystem lsDAGSystem ∧
      (∀ {m : Nat} {cnf : CNF m} (π : LSPlusDAGProof cnf),
        (lsPlusDAG_to_lsPlusCNF π).size ≤ 4 * π.wireSize + 3 ∧
        (lsPlusDAG_to_lsPlusCNF π).rounds ≤ π.rounds)) ∧
    (∀ n : Nat,
      (∃ π0 : PureLS0DAGProof (phpCNF n), π0.size ≤ 4 * (n + 1) ^ 3 + 10) ∧
      (∃ πp : LSPlusDAGProof (phpCNF n),
        πp.rounds ≤ 1 ∧ πp.size ≤ 4 * (n + 1) ^ 3 + 10 ∧ πp.wireSize ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ πf : FregeRefutation (phpCNF n), πf.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19)) ∧
    (∀ n : Nat,
      (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n)) ∧
      (∀ r : Nat, 2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n))) ∧
    ((∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
        (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          n / 1208 - 9 ≤ π.rounds)) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size))) := by
  have hdag0 := ls_dag_hierarchy_synthesis 0
  have hmat := lsPlus_grand_separation_matrix
  have hga := lift_and_project_semidefinite_grand_atlas
  have hsos := sos_sherali_adams_tradeoff_and_bit_complexity_atlas
  refine ⟨⟨hdag0.1, hdag0.2.1, hdag0.2.2.1, hdag0.2.2.2.1, hdag0.2.2.2.2.1⟩,
    fun n => ?_, hmat.1, ⟨fun n hn b hunsat => ?_, ?_⟩⟩
  · have hm := hmat.2.1 n
    exact ⟨php_pureLS0DAG_poly_size n, php_lsPlusDAG_poly_size n,
      hm.2.1, hm.2.2.1, hm.2.2.2.1, buss_frege_php_poly_proof n⟩
  · have he := hga.2.2.2.2.2 n hn b hunsat
    exact ⟨he.1, fun π => (he.2 π).2⟩
  · obtain ⟨C, hC, hbd⟩ := hsos.2.2.1.2.2
    exact ⟨C, hC, fun n hn b hunsat => ⟨(hbd n hn b hunsat).2.1, (hbd n hn b hunsat).2.2⟩⟩

/-! ## Section 2: Monotone Real Interpolation & Unconditional `2^{n^{Ω(1)}}` Lower-Bound Atlas -/

/-- **Monotone Real Feasible Interpolation & Unconditional `2^{n^{Ω(1)}}` DAG Size Lower-Bound
Atlas (`ls_lsplus_monotone_real_interpolation_atlas`):**
Unites constructive `AllBinaryMRC` monotone real interpolation for unrestricted `PureLS0DAGProof`,
split-local `LS0SplitDAGProof`, and split-local semidefinite `LSPlusDAGProof`, together with
unconditional exponential DAG size lower bounds on `Clique–Coloring` (tight
`2^{Ω((n / log² n)^{1/6})}`), Broken Mosquito Screen (`BMS_m`, `2^{Ω(m^{1/6})}`), and
high-probability Hrubeš–Pudlák random `Θ(log n)`-CNFs (`2^{Ω(n₀^{1/8})}`). -/
theorem ls_lsplus_monotone_real_interpolation_atlas :
    ((∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
        S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S →
        ∀ π : PureLS0DAGProof S.toCNF,
          ∃ I : MonotoneRealCircuit nZ,
            I.WellFormed ∧ AllBinaryMRC I ∧
            I.size ≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1 ∧
            SeparatesMRC I
              (fun z => ∃ x : Assignment nA, S.evalA x z = true)
              (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
      (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
        S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S →
        ∀ π : LSPlusDAGProof S.toCNF, IsSplitLocalLSPlusProof S π →
          ∃ I : MonotoneRealCircuit nZ,
            I.WellFormed ∧ AllBinaryMRC I ∧
            I.size ≤
              max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.wireSize + 1 ∧
            SeparatesMRC I
              (fun z => ∃ x : Assignment nA, S.evalA x z = true)
              (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
      (∀ {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : PureLS0DAGProof cnf),
        ∃ C : MonotoneRealCircuit cnf.length,
          C.WellFormed ∧ AllBinaryMRC C ∧ C.size ≤ 6 * π.size + 1 ∧
          IsRealUnsatCertificate cnf C)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      (∀ π : PureLS0DAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (t - 1) ≤ π.size) ∧
      (∀ π : LS0SplitDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitLocalProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π →
        2 ^ (t - 1) ≤ π.size) ∧
      (∀ π : LSPlusDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitLocalLSPlusProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π →
        2 ^ (t - 1) ≤ π.wireSize)) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      (∀ π : PureLS0DAGProof (bmsSplitCNF m).toCNF, 2 ^ (r - 1) ≤ π.size) ∧
      (∀ π : LS0SplitDAGProof (bmsSplitCNF m).toCNF,
        IsSplitLocalProof (bmsSplitCNF m) π → 2 ^ (r - 1) ≤ π.size) ∧
      (∀ π : LSPlusDAGProof (bmsSplitCNF m).toCNF,
        IsSplitLocalLSPlusProof (bmsSplitCNF m) π → 2 ^ (r - 1) ≤ π.wireSize)) ∧
    (∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      let badAndSat := @Finset.filter _
        (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
          ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
        (Classical.decPred _) Finset.univ
      2 ^ hpParamL n₀ * badAndSat.card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), F ∉ badAndSat →
        F.toCNF.Unsatisfiable ∧
        (∀ π : PureLS0DAGProof F.toCNF, 2 ^ (hpParamT n₀ - 3) ≤ π.size) ∧
        (∀ π : LS0SplitDAGProof F.toCNF,
          IsNonSplitLocalProof (n₀ := n₀) (n₁ := n₀) π →
          2 ^ (hpParamT n₀ - 3) ≤ π.size)) := by
  have hsyn := ls_lsplus_exponential_lb_and_separation_synthesis
  exact ⟨⟨fun S hm π => pureLS0DAG_to_monotone_real_interpolant S hm π,
      fun S hm π hl => lsPlusSplitLocal_to_monotone_real_interpolant S hm π hl,
      fun cnf π => pureLS0DAG_to_monotone_real_unsatCert cnf π⟩,
    hsyn.1, hsyn.2.1, hsyn.2.2.1⟩

/-! ## Section 3: Unrestricted `LS` / `LS₊` LP/SDP Interpolation & Frege Horizon Atlas -/

/-- **Semidefinite LP/SDP Interpolation, Lovász `ϑ` Separation, & Cryptographic Frege Horizon
Atlas (`ls_lsplus_sdp_and_frege_horizon_atlas`):**
Maps the exact boundary between monotone real interpolation, monotone LP/SDP interpolation for
unrestricted `0`- and `1`-round `LS` / `LS₊`, and cryptographic non-interpolation barriers:
1. Unrestricted `0`- and `1`-round `LS` → polynomial `MonotoneLPCircuit` interpolation;
2. Unrestricted `1`-round `LS₊` → polynomial `MonotoneSDPCircuit` interpolation (general and
   instantiated on `Clique–Coloring` and `BMS_m`);
3. Tight Lovász `ϑ` separation: `O(n²)` `MonotoneSDPCircuit` (`lovaszThetaMSDP`) vs
   `2^{Ω((n / log² n)^{1/6})}` `MonotoneRealCircuit` lower bound on `Clique–Coloring`;
4. Full proof-complexity interpolation horizon: `DAGRes` Boolean interpolation, `CP` monotone
   real interpolation, `EF ≡_p ER`, and Bonet–Pitassi–Raz / Krajíček–Pudlák Diffie–Hellman
   non-interpolation barriers for `NC¹`-Frege, `TreeFrege`, `DAGFrege`, and `EF / TFNP`. -/
theorem ls_lsplus_sdp_and_frege_horizon_atlas :
    ((∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
        SplitCNF.zNegOnlyInB S →
        ∀ π : LSDAGProof S.toCNF, π.rounds ≤ 1 →
          let C := extractRound1MLP S
          C.size = 2 * (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
            (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ ∧
          SeparatesMLP C
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
      (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
        SplitCNF.zNegOnlyInB S →
        ∀ π : LSPlusDAGProof S.toCNF, π.rounds ≤ 1 →
          let C := extractRound1MSDP S
          C.size = 2 * (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
            (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ ∧
          SeparatesMSDP C
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true))) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
      SeparatesMSDP (lovaszThetaMSDP n (t ^ 2 + 1))
        (fun z => ∃ S : Finset (Fin n), S.card = t ^ 2 + 1 ∧ z = cliqueAssign S)
        (fun z => ∃ col : Fin n → Fin (t ^ 2), z = coloringAssign col) ∧
      ∀ C : MonotoneRealCircuit (n * n),
        SeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
      (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem) ∧
      (∃ C₁ C₂ : Nat,
        (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
        (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem) ∧
        (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) ∧
      (Nonempty (PNP.ExtendedFregeTFNPWitnessing.IsCanonicalPairForEFTFNP
          PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
            PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP)) ∧
        (AdmitsPolyFeasibleInterpolation
          (PNP.ExtendedFregeTFNPWitnessing.efTFNPSystem
            PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP) ↔
          PNP.ExtendedFregeTFNPWitnessing.PolySeparableDisjointPair
            (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
              PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP)))) := by
  have hhor := feasible_interpolation_horizon_grand_synthesis
  exact ⟨⟨fun S hneg π hr => lsDAG_round1_to_mlp_interpolant S hneg π hr,
      fun S hneg π hr => lsPlusDAG_round1_to_msdp_interpolant S hneg π hr⟩,
    fun ht hn => lsPlus_msdp_vs_monotone_real_tight_separation ht hn,
    ⟨hhor.1, er_p_equiv_ef, hhor.2.2.2.1, hhor.2.2.2.2⟩⟩

/-! ## Section 4: Master Semidefinite & Lift-and-Project Interpolation Grand Atlas -/

/-- **Master Lovász–Schrijver & Semidefinite Feasible-Interpolation Grand Atlas
(`ls_lsplus_dag_interpolation_grand_atlas`):**
Top-level theorem combining all four pillars:
1. Dynamic `LS₀`/`LS`/`LS₊` hierarchy, `PHP_n`/`Clique_n` separations, and expander-Tseitin
   linear-round `LS₊` / `2^Ω(n)` `SoS` & `SA` bounds (`ls_lsplus_dag_hierarchy_and_round_atlas`);
2. Monotone real interpolation (`Pure-LS₀`, split-local `LS₀` + Split, split-local `LS₊`) and
   unconditional `2^{n^{Ω(1)}}` DAG size lower bounds on `Clique–Coloring`, `BMS_m`, and
   Hrubeš–Pudlák random `Θ(log n)`-CNFs (`ls_lsplus_monotone_real_interpolation_atlas`);
3. Unrestricted `1`-round `LS`/`LS₊` `MonotoneLPCircuit` / `MonotoneSDPCircuit` interpolation,
   explicit `O(n²)` Lovász `ϑ` vs `2^{Ω((n / log² n)^{1/6})}` `MonotoneRealCircuit` separation,
   `EF ≡_p ER`, and Bonet–Pitassi–Raz / `EF-TFNP` non-interpolation barriers
   (`ls_lsplus_sdp_and_frege_horizon_atlas`);
4. `DAGRes ≤_p SA ≤_p SoS` simulation chain and O'Donnell degree-`2` `SoS` bit-complexity
   barrier (`sos_sherali_adams_tradeoff_and_bit_complexity_atlas`). -/
theorem ls_lsplus_dag_interpolation_grand_atlas :
    ((PSimulates ls0SplitDAGSystem cuttingPlanesSystem ∧
        PSimulates pureLS0DAGSystem dagResSystem ∧
        PSimulates lsDAGSystem pureLS0DAGSystem ∧
        PSimulates lsPlusDAGSystem lsDAGSystem) ∧
      (∀ n : Nat,
        (∃ π0 : PureLS0DAGProof (phpCNF n), π0.size ≤ 4 * (n + 1) ^ 3 + 10) ∧
        (∃ πp : LSPlusDAGProof (phpCNF n),
          πp.rounds ≤ 1 ∧ πp.size ≤ 4 * (n + 1) ^ 3 + 10 ∧ πp.wireSize ≤ 6 * (n + 1) ^ 3 + 20) ∧
        (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
        (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size))) ∧
    ((∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
        (∀ π : PureLS0DAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ (t - 1) ≤ π.size) ∧
        (∀ π : LSPlusDAGProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          IsSplitLocalLSPlusProof (cliqueColoringSplitCNF n (t ^ 2 + 1)) π →
          2 ^ (t - 1) ≤ π.wireSize)) ∧
      (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
        (∀ π : PureLS0DAGProof (bmsSplitCNF m).toCNF, 2 ^ (r - 1) ≤ π.size) ∧
        (∀ π : LSPlusDAGProof (bmsSplitCNF m).toCNF,
          IsSplitLocalLSPlusProof (bmsSplitCNF m) π → 2 ^ (r - 1) ≤ π.wireSize)) ∧
      (∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
        let badAndSat := @Finset.filter _
          (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
            ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
          (Classical.decPred _) Finset.univ
        2 ^ hpParamL n₀ * badAndSat.card ≤
          Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
        ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), F ∉ badAndSat →
          F.toCNF.Unsatisfiable ∧
          ∀ π : PureLS0DAGProof F.toCNF, 2 ^ (hpParamT n₀ - 3) ≤ π.size)) ∧
    ((∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
        SplitCNF.zNegOnlyInB S →
        ∀ π : LSPlusDAGProof S.toCNF, π.rounds ≤ 1 →
          SeparatesMSDP (extractRound1MSDP S)
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
      (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
        (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
        SeparatesMSDP (lovaszThetaMSDP n (t ^ 2 + 1))
          (fun z => ∃ S : Finset (Fin n), S.card = t ^ 2 + 1 ∧ z = cliqueAssign S)
          (fun z => ∃ col : Fin n → Fin (t ^ 2), z = coloringAssign col) ∧
        ∀ C : MonotoneRealCircuit (n * n),
          SeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size)) ∧
    ((∃ C₁ C₂ : Nat,
        (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
        (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem) ∧
        (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ (P : RealSoSRefutation n) {ε : ℚ},
        ε ≤ 1 / 2 → P.certConst ≤ -(1 - ε) →
        ∀ (enc : List (List (BinaryRatTerm n))),
          enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth →
          2 ^ (n - 1) ≤ 2 * binaryPolyListBitLen enc + 1)) := by
  have h1 := ls_lsplus_dag_hierarchy_and_round_atlas
  have h2 := ls_lsplus_monotone_real_interpolation_atlas
  have h3 := ls_lsplus_sdp_and_frege_horizon_atlas
  have h4 := sos_sherali_adams_tradeoff_and_bit_complexity_atlas
  refine ⟨⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.1⟩, fun n => ?_⟩,
    ⟨fun ht hn => ⟨(h2.2.1 ht hn).1, (h2.2.1 ht hn).2.2⟩,
      fun hr hm => ⟨(h2.2.2.1 hr hm).1, (h2.2.2.1 hr hm).2.2⟩,
      fun hln => ?_⟩,
    ⟨fun S hneg π hr => (h3.1.2 S hneg π hr).2, h3.2.1⟩,
    ⟨h3.2.2.2.2.1, h4.2.2.2.2.1.2⟩⟩
  · have hn := h1.2.1 n
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩
  · obtain ⟨hcard, hfor⟩ := h2.2.2.2 hln
    exact ⟨hcard, fun F hF => ⟨(hfor F hF).1, (hfor F hF).2.1⟩⟩

end PNP.SemiDefiniteInterpolationHorizonAtlas
