/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeyersdorffGalesiLauriaCliqueDPLLLB
import PNP.ProofAutomatabilityAlgorithmsAtlas

/-!
# Parameterized Proof Complexity Atlas

This module assembles the foundational theorems of Parameterized Proof Complexity into a unified
machine-checked atlas (`parameterized_proof_complexity_grand_atlas`) bridging parameterized
refutation systems with propositional proof automatability and parameterized intractability:

1. **Parameterized Cook–Reckhow Characterization (`PNP.ParameterizedProofSystemsCore`):**
   Following Dantchev–Martin–Szeider (*FOCS 2007*, `doi:10.1109/FOCS.2007.53`), weight-bounded
   unsatisfiability `WeightBoundedUnsat F k` coincides both with the `(k + 1)`-variable blocking
   augmentation `F ++ weightAtMostKAxioms n k` and with the compact `O(k · n)` sequential-counter
   encoding `liftCounterCNF n k F ++ weightCounterCNF n k`. For every parameterized language
   `P : ParamLang`, `InParaNP P` holds iff `P` admits an `FPT`-bounded proof system
   (`inParaNP_iff_exists_fptProofSystem`), instantiated for both `co-W[SAT]`
   (`exists_fptProofSystem_for_weightedUnsat_iff`) and `co-W[P]`
   (`exists_fptProofSystem_for_wmcUnsat_iff`), together with the leaf-preserving equivalence between
   weight-`k` tree-like resolution and DPLL search (`weightedTreeRes_dpll_equivalence`).

2. **Strict Parameterized Proof-System Hierarchy and Non-Optimality:**
   Formalizes the simulation chain `FPTTreeRes ≤_fpt FPTDAGRes ≤_fpt FPTCP`
   (`fpt_simulation_chain`) and the unconditional strict separations established by
   Dantchev–Martin–Szeider (*FOCS 2007* / *Comput. Complex.* 20(1):51–85, 2011,
   `doi:10.1007/s00037-011-0005-5`) and Beyersdorff–Galesi–Lauria (*ICALP 2010* /
   *ACM Trans. Comput. Logic* 14(3):Article 20, 2013):
   - `FPTTreeRes ⊊_fpt FPTCP` via weight-bounded block totality (`blockTotalFam`), the
     parameterized pigeonhole principle (`paramPHPFam`), and Turán `(k - 1)`-partite `k`-clique
     (`turanCliqueFam`).
   - `FPTTreeRes ⊊_fpt FPTDAGRes` via `turanCliqueFam`
     (`fptDAGRes_strictlyDominates_fptTreeRes`).
   - Non-`FPT`-optimality (`fptTreeRes_not_fptOptimal` and `not_fptOptimal_fptTreeRes`), matching
     the parameterized optimality framework of Beyersdorff–Galesi–Lauria–Razborov
     (*ACM Trans. Comput. Logic* 13(4):Article 30, 2012).

3. **Quantitative `n ^ {Ω(k)}` Tree/DPLL Barriers vs. `FPTDAGRes` / `FPTCP` Upper Bounds:**
   - `blockTotalCNF k m`: weight-`k` `WeightedTreeResProof` size `≥ m ^ k` vs. `WeightCPProof`
     size `≤ 2 * k + 3`.
   - `paramPHP n k` (`1 ≤ k`): `TreeResProof` and `WeightedTreeResProof` size `≥ (n / k) ^ (k / 2)`
     vs. `CPProof` and `WeightCPProof` size `≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4`.
   - `paramCliqueCNF (turanGraph n (k - 1)) k` (`2 ≤ k`): `TreeResProof`, `WeightedTreeResProof`,
     and `WeightedDPLLRefutation` leaves `≥ (n / (k - 1)) ^ (k - 1)` (and `(n / k) ^ (k / 2)`) vs.
     `DAGResProof` / `WeightedDAGResProof` size `≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k)
     + 3` and `CPProof` / `WeightCPProof` size `≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4`, plus the
     `emptyGraph` `2`-clique lower bound `≥ n`.

4. **Automatability & `W[P]`-Transfer Bridges (`PNP.ProofAutomatabilityAlgorithmsAtlas`):**
   Composes these lower and upper bounds directly with Beame–Pitassi (*FOCS 1996*),
   Ben-Sasson–Wigderson (*J. ACM* 2001), and Alekhnovich–Razborov (*FOCS 2001* / *SIAM J. Comput.*
   2008): any successful run of `beamePitassiAutomate` on `paramPHP` or `paramCliqueCNF` forces
   budget `(n / k) ^ (k / 2) ≤ (2 * vars + 2) ^ b`, `bswWidthAutomate` succeeds on the Turán
   `k`-clique `DAGResProof`, and polynomial automatability with an Alekhnovich–Razborov gap
   reduction places both `W[P]` and `co-W[P]` in `FPT`, yielding an `FPT`-bounded proof system for
   `co-W[P]`.

## References

- Stefan Dantchev, Barnaby Martin, and Stefan Szeider (2007), *Parameterized proof complexity*,
  *FOCS 2007*, pp. 150–160, `doi:10.1109/FOCS.2007.53`.
- Stefan Dantchev, Barnaby Martin, and Stefan Szeider (2011), *Parameterized proof complexity*,
  *Comput. Complex.* 20(1):51–85, `doi:10.1007/s00037-011-0005-5` (journal version of *FOCS 2007*).
- Stefan Dantchev, Barnaby Martin, and Mark Rhodes (2009), *Tight rank lower bounds for the
  Sherali–Adams proof system*, *Theoret. Comput. Sci.* 410(21–23):2054–2066,
  `doi:10.1016/j.tcs.2009.01.002`.
- Olaf Beyersdorff, Nicola Galesi, and Massimo Lauria (2010/2013), *Parameterized complexity of
  DPLL search procedures*, *ICALP 2010* / *ACM Trans. Comput. Logic* 14(3):Article 20, 2013.
- Olaf Beyersdorff, Nicola Galesi, Massimo Lauria, and Alexander A. Razborov (2012),
  *Parameterized bounded-depth Frege is not optimal*, *ACM Trans. Comput. Logic* 13(4):30, 2012.
- Paul Beame and Toniann Pitassi (1996), *Simplified and improved resolution lower bounds*,
  *FOCS 1996*.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  *J. ACM* 48(2):149–169, 2001.
- Michael Alekhnovich and Alexander A. Razborov (2001/2008), *Resolution is not automatizable
  unless `W[P]` is tractable*, *FOCS 2001* / *SIAM J. Comput.* 38(4):1347–1363, 2008.
-/

set_option autoImplicit false

namespace PNP.ParameterizedProofComplexityAtlas

open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.TreeResBeamePitassiAutomator
open PNP.BSWWidthBoundedResAutomator
open PNP.AlekhnovichRazborovWPHardness
open PNP.ProofAutomatabilityAlgorithmsAtlas
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.ParameterizedProofSystemsCore
open PNP.DantchevMartinRhodesWeightedGameLB
open PNP.BeyersdorffGalesiLauriaCliqueDPLLLB

/-! ## Section 1: Parameterized Cook–Reckhow and Weight-Bounded Equational Basis -/

/-- **Parameterized Cook–Reckhow Synthesis:** combines the syntactic `(k + 1)`-blocking and
`O(k · n)` sequential-counter characterizations of `WeightBoundedUnsat`, the verifier and proof
system forms of the Parameterized Cook–Reckhow Theorem (`InParaNP P ↔ ∃ S : FPTProofSystem P,
S.IsFPTBounded`), canonical instantiations for `co-W[SAT]` (`weightedUnsatParamLang`) and
`co-W[P]` (`wmcUnsatParamLang`), `FPT` complement closures for `W[SAT]` and `W[P]`, and the
leaf-preserving equivalence between `WeightedTreeResProof` and `WeightedDPLLRefutation`. -/
theorem param_cook_reckhow_synthesis :
    (∀ {n : Nat} (F : CNF n) (k : Nat),
      WeightBoundedUnsat F k ↔ (F ++ weightAtMostKAxioms n k).Unsatisfiable) ∧
    (∀ {n : Nat} (F : CNF n) (k : Nat),
      WeightBoundedUnsat F k ↔ (liftCounterCNF n k F ++ weightCounterCNF n k).Unsatisfiable) ∧
    (∀ P : ParamLang,
      InParaNP P ↔ ∃ V : ClockedVerifierFor P.lang, FPTBoundedFor P.param V) ∧
    (∀ P : ParamLang,
      InParaNP P ↔ ∃ S : FPTProofSystem P, S.IsFPTBounded) ∧
    ((∃ S : FPTProofSystem weightedUnsatParamLang, S.IsFPTBounded) ↔
      InParaNP weightedUnsatParamLang) ∧
    ((∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded) ↔
      InParaNP wmcUnsatParamLang) ∧
    (InFPT weightedSatParamLang ↔ InFPT coWSatParamLang) ∧
    (InFPT wmcUnsatParamLang ↔ InFPT wmcsatParamLang) ∧
    (∀ {n : Nat} (F : CNF n) (k : Nat),
      (∀ p : WeightedTreeResProof F k,
        ∃ d : WeightedDPLLRefutation F k, d.leaves ≤ p.leaves ∧ d.leaves ≤ p.size) ∧
      (∀ d : WeightedDPLLRefutation F k,
        ∃ p : WeightedTreeResProof F k, p.leaves ≤ d.leaves)) :=
  ⟨fun F k => weightBoundedUnsat_iff_augmented_unsat F k,
    fun F k => weightBoundedUnsat_iff_counter_unsat F k,
    inParaNP_iff_exists_fptBounded_verifier,
    inParaNP_iff_exists_fptProofSystem,
    exists_fptProofSystem_for_weightedUnsat_iff,
    exists_fptProofSystem_for_wmcUnsat_iff,
    inFPT_weightedSat_iff_coWSat.symm,
    inFPT_wmcUnsat_iff_wmcsat,
    fun F k => weightedTreeRes_dpll_equivalence F k⟩

/-! ## Section 2: Parameterized Proof-System Hierarchy and Non-`FPT`-Optimality -/

/-- **Non-`FPT`-optimality of any system simulated by `FPTTreeRes`:** no parameterized CNF proof
system simulated by `fptTreeResSystem` can `FPT`-simulate either `fptDAGResSystem` or
`fptCPSystem`. -/
theorem fptTreeRes_not_fptOptimal (S : FPTCNFProofSystem)
    (hSub : FPTPSimulates fptTreeResSystem S) :
    ¬ FPTPSimulates S fptDAGResSystem ∧ ¬ FPTPSimulates S fptCPSystem :=
  ⟨fun hSim => fptDAGRes_strictlyDominates_fptTreeRes.2 (fptPSimulates_trans hSub hSim),
    fun hSim => fptCP_strictlyDominates_fptTreeRes.2 (fptPSimulates_trans hSub hSim)⟩

/-- Direct corollary: `fptTreeResSystem` is not `FPT`-optimal relative to `FPTDAGRes` or
`FPTCP`. -/
theorem not_fptOptimal_fptTreeRes :
    ¬ FPTPSimulates fptTreeResSystem fptDAGResSystem ∧
    ¬ FPTPSimulates fptTreeResSystem fptCPSystem :=
  fptTreeRes_not_fptOptimal fptTreeResSystem (fptPSimulates_refl fptTreeResSystem)

/-- **Strict Parameterized Proof-System Hierarchy (`FPTTreeRes ⊊_fpt FPTDAGRes ≤_fpt FPTCP`):**
packages the simulation chain, strict dominance of `FPTDAGRes` over `FPTTreeRes` (via
`turanCliqueFam`), strict dominance of `FPTCP` over `FPTTreeRes` (via `blockTotalFam`,
`paramPHPFam`, and `turanCliqueFam`), and the separating family inclusions/exclusions. -/
theorem parameterized_proof_system_hierarchy :
    FPTPSimulates fptDAGResSystem fptTreeResSystem ∧
    FPTPSimulates fptCPSystem fptDAGResSystem ∧
    FPTPSimulates fptCPSystem fptTreeResSystem ∧
    StrictlyFPTDominates fptDAGResSystem fptTreeResSystem ∧
    StrictlyFPTDominates fptCPSystem fptTreeResSystem ∧
    (InFPTCP blockTotalFam ∧ ¬ InFPTTreeRes blockTotalFam) ∧
    (InFPTCP paramPHPFam ∧ ¬ InFPTTreeRes paramPHPFam) ∧
    (InFPTDAGRes turanCliqueFam ∧ InFPTCP turanCliqueFam ∧ ¬ InFPTTreeRes turanCliqueFam) ∧
    (∀ S : FPTCNFProofSystem, FPTPSimulates fptTreeResSystem S →
      ¬ FPTPSimulates S fptDAGResSystem ∧ ¬ FPTPSimulates S fptCPSystem) :=
  ⟨fpt_simulation_chain.1,
    fpt_simulation_chain.2.1,
    fpt_simulation_chain.2.2.1,
    fptDAGRes_strictlyDominates_fptTreeRes,
    fptCP_strictlyDominates_fptTreeRes_via_turanClique,
    ⟨blockTotalFam_inFPTCP, blockTotalFam_not_inFPTTreeRes⟩,
    ⟨paramPHPFam_inFPTCP, paramPHPFam_not_inFPTTreeRes⟩,
    ⟨turanCliqueFam_inFPTDAGRes, turanCliqueFam_inFPTCP, turanCliqueFam_not_inFPTTreeRes⟩,
    fptTreeRes_not_fptOptimal⟩

/-- **Quantitative Parameterized Lower vs. Upper Bounds:** records all explicit unconditional
tree/DPLL `n ^ {Ω(k)}` lower bounds alongside matching polynomial `DAGRes` / `CP` refutation
size bounds across `blockTotalCNF`, `paramPHP`, `paramCliqueCNF (turanGraph n (k - 1)) k`, and
`emptyGraph n`. -/
theorem dmr_bgl_quantitative_bounds :
    (∀ k m : Nat,
      WeightBoundedUnsat (blockTotalCNF k m) k ∧
      (∀ t : WeightedTreeResProof (blockTotalCNF k m) k, m ^ k ≤ t.tree.size) ∧
      (∃ π : WeightCPProof (blockTotalCNF k m) k, π.size ≤ 2 * k + 3)) ∧
    (∀ n k : Nat, 1 ≤ k →
      (paramPHP n k).Unsatisfiable ∧
      (∀ t : TreeResProof (paramPHP n k), (n / k) ^ (k / 2) ≤ t.tree.size) ∧
      (∀ t : WeightedTreeResProof (paramPHP n k) k, (n / k) ^ (k / 2) ≤ t.tree.size) ∧
      (∃ π : CPProof (paramPHP n k), π.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4) ∧
      (∃ π : WeightCPProof (paramPHP n k) k, π.size ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4)) ∧
    (∀ n k : Nat, 2 ≤ k →
      (paramCliqueCNF (turanGraph n (k - 1)) k).Unsatisfiable ∧
      (∀ t : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
      (∀ t : WeightedTreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k,
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size ∧ (n / k) ^ (k / 2) ≤ t.tree.size) ∧
      (∀ d : WeightedDPLLRefutation (paramCliqueCNF (turanGraph n (k - 1)) k) k,
        (n / (k - 1)) ^ (k - 1) ≤ d.leaves) ∧
      (∃ π : DAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3) ∧
      (∃ π : WeightedDAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k,
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3) ∧
      (∃ π : CPProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        π.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4) ∧
      (∃ π : WeightCPProof (paramCliqueCNF (turanGraph n (k - 1)) k) k,
        π.size ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4)) ∧
    (∀ n : Nat,
      (∀ t : TreeResProof (paramCliqueCNF (emptyGraph n) 2), n ≤ t.tree.size) ∧
      (∀ t : WeightedTreeResProof (paramCliqueCNF (emptyGraph n) 2) 2, n ≤ t.tree.size)) := by
  refine ⟨?_, ?_, ?_, emptyGraph_twoClique_treeRes_lower_bound⟩
  · intro k m
    exact ⟨blockTotalCNF_weightBoundedUnsat k m,
      blockTotalCNF_weightedTreeRes_lower_bound k m,
      let ⟨π, hsz⟩ := blockTotalCNF_weightCPProof k m; ⟨π, hsz⟩⟩
  · intro n k hk
    exact ⟨paramPHP_unsat n k hk,
      paramPHP_treeRes_lower_bound n k hk,
      paramPHP_weightedTreeRes_lower_bound n k hk,
      let ⟨π1, h1⟩ := paramPHP_cpProof n k hk; ⟨π1, h1⟩,
      let ⟨π2, h2⟩ := paramPHP_weightCPProof n k hk; ⟨π2, h2⟩⟩
  · intro n k hk
    exact ⟨turanClique_unsat n k hk,
      turanClique_treeRes_lower_bound n k hk,
      fun t => ⟨turanClique_weightedTreeRes_strong_lb n k hk t,
        turanClique_weightedTreeRes_lower_bound n k hk t⟩,
      turanClique_weightedDPLL_lower_bound n k hk,
      let ⟨π1, h1⟩ := turanClique_dagResProof n k hk; ⟨π1, h1⟩,
      let ⟨π2, h2⟩ := turanClique_weightedDAGResProof n k hk; ⟨π2, h2⟩,
      let ⟨π3, h3⟩ := turanClique_cpProof n k hk; ⟨π3, h3⟩,
      let ⟨π4, h4⟩ := turanClique_weightCPProof n k hk; ⟨π4, h4⟩⟩

/-! ## Section 3: Automatability and `W[P]`-Transfer Bridges -/

/-- **Beame–Pitassi Budget Lower Bound on `paramPHP`:** if `beamePitassiAutomate (paramPHP n k)
b` succeeds (`1 ≤ k`), then `(n / k) ^ (k / 2) ≤ (2 * phpVars n k + 2) ^ b`. -/
theorem beamePitassi_paramPHP_budget_lb (n k b : Nat) (hk : 1 ≤ k)
    (π : TreeResProof (paramPHP n k))
    (h : beamePitassiAutomate (paramPHP n k) b = some π) :
    (n / k) ^ (k / 2) ≤ (2 * phpVars n k + 2) ^ b :=
  Nat.le_trans (paramPHP_treeRes_lower_bound n k hk π)
    ((beamePitassi_quasipoly_automates_treeRes (paramPHP n k)).1 b π h).1

/-- **Beame–Pitassi Budget Lower Bound on Turán `k`-Clique:** if `beamePitassiAutomate`
succeeds with budget `b` on `paramCliqueCNF (turanGraph n (k - 1)) k` (`2 ≤ k`), then
`(n / (k - 1)) ^ (k - 1) ≤ (2 * cliqueVars n k + 2) ^ b`. -/
theorem beamePitassi_turanClique_budget_lb (n k b : Nat) (hk : 2 ≤ k)
    (π : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k))
    (h : beamePitassiAutomate (paramCliqueCNF (turanGraph n (k - 1)) k) b = some π) :
    (n / (k - 1)) ^ (k - 1) ≤ (2 * cliqueVars n k + 2) ^ b :=
  Nat.le_trans (turanClique_treeRes_lower_bound n k hk π)
    ((beamePitassi_quasipoly_automates_treeRes
      (paramCliqueCNF (turanGraph n (k - 1)) k)).1 b π h).1

/-- **Beame–Pitassi Budget Lower Bound on `emptyGraph` `2`-Clique:** any successful
Beame–Pitassi run on `paramCliqueCNF (emptyGraph n) 2` satisfies `n ≤ (2 * cliqueVars n 2 + 2) ^
b`. -/
theorem beamePitassi_emptyTwoClique_budget_lb (n b : Nat)
    (π : TreeResProof (paramCliqueCNF (emptyGraph n) 2))
    (h : beamePitassiAutomate (paramCliqueCNF (emptyGraph n) 2) b = some π) :
    n ≤ (2 * cliqueVars n 2 + 2) ^ b :=
  Nat.le_trans ((emptyGraph_twoClique_treeRes_lower_bound n).1 π)
    ((beamePitassi_quasipoly_automates_treeRes (paramCliqueCNF (emptyGraph n) 2)).1 b π h).1

/-- **Ben-Sasson–Wigderson Automation on Turán `k`-Clique:** pairing the constructive
`turanClique_dagResProof` upper bound with `dagRes_subexp_automation` yields a width-bounded
automated `DAGResProof` within BSW's width and step guarantees. -/
theorem bsw_turanClique_dagRes_automation (n k : Nat) (hk : 2 ≤ k) :
    let F := paramCliqueCNF (turanGraph n (k - 1)) k
    ∃ π : DAGResProof F,
      π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3 ∧
      let wStar := min (cnfWidth F + Nat.sqrt (8 * cliqueVars n k * (Nat.log2 π.size + 1)))
        (2 * cliqueVars n k)
      ∃ π' : DAGResProof F,
        bswWidthAutomate F wStar = some π' ∧
        π'.width ≤ wStar ∧
        π'.size ≤ (2 * cliqueVars n k + 1) ^ (wStar + 1) ∧
        bswWidthAutomateSteps F wStar ≤ (F.length + 1) * (2 * cliqueVars n k + 2) ^ (2 * wStar + 4) := by
  intro F
  rcases turanClique_dagResProof n k hk with ⟨π, hsz⟩
  refine ⟨π, hsz, ?_⟩
  exact dagRes_subexp_automation F π

/-- **Alekhnovich–Razborov + Parameterized Cook–Reckhow Transfer:** polynomial automatability of
a Cook–Reckhow verifier `V` equipped with a polynomial gap reduction for `wmcsatParamLang` puts
both `W[P]` (`wmcsatParamLang`) and `co-W[P]` (`wmcUnsatParamLang`) in `FPT`, places `co-W[P]` in
`InParaNP`, and yields an `FPT`-bounded proof system for `co-W[P]`. -/
theorem automatable_wp_implies_coWP_fpt_and_proofSystem (V : CookReckhowVerifier)
    (hAuto : Automatable V)
    (hRed : PolyGapReducible V (fun x => wmcsatParamLang.lang x = true)
      (fun x => wmcsatParamLang.lang x = false)) :
    InFPT wmcsatParamLang ∧
    InFPT wmcUnsatParamLang ∧
    InParaNP wmcUnsatParamLang ∧
    ∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded := by
  have hWP : InFPT wmcsatParamLang := automating_treeRes_poly_implies_wp_in_fpt V hAuto hRed
  have hcoWP : InFPT wmcUnsatParamLang := inFPT_wmcUnsat_iff_wmcsat.mpr hWP
  have hPara : InParaNP wmcUnsatParamLang := inParaNP_of_inFPT hcoWP
  have hSys : ∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded :=
    exists_fptProofSystem_for_wmcUnsat_iff.mpr hPara
  exact ⟨hWP, hcoWP, hPara, hSys⟩

/-- **Parameterized Automatability Bridge:** collects Beame–Pitassi budget lower bounds on
`paramPHP` and `paramCliqueCNF`, BSW `DAGRes` automation on Turán `k`-clique, the `W[P]` /
`co-W[P]` transfer into `FPTProofSystem`, and the full `ProofAutomatabilityAlgorithmsAtlas`
synthesis (including `NP`-hardness of automating `DAGRes`, `Res(k)`, `CP`, `NS`, and `PCR`, plus
semi-algebraic and cryptographic barriers). -/
theorem parameterized_automatability_wall :
    (∀ (n k b : Nat), 1 ≤ k → ∀ π : TreeResProof (paramPHP n k),
      beamePitassiAutomate (paramPHP n k) b = some π →
      (n / k) ^ (k / 2) ≤ (2 * phpVars n k + 2) ^ b) ∧
    (∀ (n k b : Nat), 2 ≤ k → ∀ π : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
      beamePitassiAutomate (paramCliqueCNF (turanGraph n (k - 1)) k) b = some π →
      (n / (k - 1)) ^ (k - 1) ≤ (2 * cliqueVars n k + 2) ^ b) ∧
    (∀ (n b : Nat) (π : TreeResProof (paramCliqueCNF (emptyGraph n) 2)),
      beamePitassiAutomate (paramCliqueCNF (emptyGraph n) 2) b = some π →
      n ≤ (2 * cliqueVars n 2 + 2) ^ b) ∧
    (∀ n k : Nat, 2 ≤ k →
      let F := paramCliqueCNF (turanGraph n (k - 1)) k
      ∃ π : DAGResProof F,
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3 ∧
        let wStar := min (cnfWidth F + Nat.sqrt (8 * cliqueVars n k * (Nat.log2 π.size + 1)))
          (2 * cliqueVars n k)
        ∃ π' : DAGResProof F,
          bswWidthAutomate F wStar = some π' ∧
          π'.width ≤ wStar ∧
          π'.size ≤ (2 * cliqueVars n k + 1) ^ (wStar + 1) ∧
          bswWidthAutomateSteps F wStar ≤
            (F.length + 1) * (2 * cliqueVars n k + 2) ^ (2 * wStar + 4)) ∧
    (∀ V : CookReckhowVerifier, Automatable V →
      PolyGapReducible V (fun x => wmcsatParamLang.lang x = true)
        (fun x => wmcsatParamLang.lang x = false) →
      InFPT wmcsatParamLang ∧ InFPT wmcUnsatParamLang ∧ InParaNP wmcUnsatParamLang ∧
      ∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded) ∧
    (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
    (∀ k : Nat, 1 ≤ k → Automatable (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) ∧
    (Automatable PNP.CuttingPlanesVerifierCore.cpVerifier → InP satWord) ∧
    (Automatable PNP.AlgebraicProofVerifiers.nsF2Verifier → InP satWord) ∧
    (Automatable PNP.AlgebraicProofVerifiers.pcrF2Verifier → InP satWord) := by
  obtain ⟨hDAG, hResK, hCP, hNS, hPCR⟩ := automatability_np_hardness_wall
  exact ⟨beamePitassi_paramPHP_budget_lb,
    beamePitassi_turanClique_budget_lb,
    beamePitassi_emptyTwoClique_budget_lb,
    bsw_turanClique_dagRes_automation,
    automatable_wp_implies_coWP_fpt_and_proofSystem,
    hDAG, hResK, hCP, hNS, hPCR⟩

/-! ## Section 4: Grand Unified Atlas -/

/-- **Grand Parameterized Proof Complexity Atlas:** combines:
1. Parameterized Cook–Reckhow (`InParaNP P ↔ ∃ S : FPTProofSystem P, S.IsFPTBounded`),
   canonical `co-W[SAT]` and `co-W[P]` proof-system characterizations, and syntactic weight-`k`
   augmentations plus `WeightedTreeResProof ↔ WeightedDPLLRefutation`;
2. Strict parameterized proof-system hierarchy `FPTTreeRes ⊊_fpt FPTDAGRes ≤_fpt FPTCP`,
   non-`FPT`-optimality of `FPTTreeRes` and its dominated systems, and separating families
   (`blockTotalFam`, `paramPHPFam`, `turanCliqueFam`);
3. Quantitative `n ^ {Ω(k)}` Dantchev–Martin–Rhodes and Beyersdorff–Galesi–Lauria lower bounds vs.
   matching polynomial-in-`n` `FPTDAGRes` / `FPTCP` upper bounds;
4. Automatability bridges to Beame–Pitassi, Ben-Sasson–Wigderson, and Alekhnovich–Razborov
   (`co-W[P]` transfer and propositional `NP`-hardness wall). -/
theorem parameterized_proof_complexity_grand_atlas :
    ((∀ P : ParamLang, InParaNP P ↔ ∃ S : FPTProofSystem P, S.IsFPTBounded) ∧
      ((∃ S : FPTProofSystem weightedUnsatParamLang, S.IsFPTBounded) ↔
        InParaNP weightedUnsatParamLang) ∧
      ((∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded) ↔
        InParaNP wmcUnsatParamLang)) ∧
    (FPTPSimulates fptDAGResSystem fptTreeResSystem ∧
      FPTPSimulates fptCPSystem fptDAGResSystem ∧
      StrictlyFPTDominates fptDAGResSystem fptTreeResSystem ∧
      StrictlyFPTDominates fptCPSystem fptTreeResSystem ∧
      (¬ FPTPSimulates fptTreeResSystem fptDAGResSystem ∧
        ¬ FPTPSimulates fptTreeResSystem fptCPSystem)) ∧
    ((∀ k m : Nat,
        (∀ t : WeightedTreeResProof (blockTotalCNF k m) k, m ^ k ≤ t.tree.size) ∧
        (∃ π : WeightCPProof (blockTotalCNF k m) k, π.size ≤ 2 * k + 3)) ∧
      (∀ n k : Nat, 1 ≤ k →
        (∀ t : TreeResProof (paramPHP n k), (n / k) ^ (k / 2) ≤ t.tree.size) ∧
        (∀ t : WeightedTreeResProof (paramPHP n k) k, (n / k) ^ (k / 2) ≤ t.tree.size) ∧
        (∃ π : WeightCPProof (paramPHP n k) k, π.size ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4)) ∧
      (∀ n k : Nat, 2 ≤ k →
        (∀ t : WeightedTreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k,
          (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
        (∀ d : WeightedDPLLRefutation (paramCliqueCNF (turanGraph n (k - 1)) k) k,
          (n / (k - 1)) ^ (k - 1) ≤ d.leaves) ∧
        (∃ π : WeightedDAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k,
          π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3) ∧
        (∃ π : WeightCPProof (paramCliqueCNF (turanGraph n (k - 1)) k) k,
          π.size ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4))) ∧
    ((∀ (n k b : Nat), 1 ≤ k → ∀ π : TreeResProof (paramPHP n k),
        beamePitassiAutomate (paramPHP n k) b = some π →
        (n / k) ^ (k / 2) ≤ (2 * phpVars n k + 2) ^ b) ∧
      (∀ (n k b : Nat), 2 ≤ k → ∀ π : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        beamePitassiAutomate (paramCliqueCNF (turanGraph n (k - 1)) k) b = some π →
        (n / (k - 1)) ^ (k - 1) ≤ (2 * cliqueVars n k + 2) ^ b) ∧
      (∀ V : CookReckhowVerifier, Automatable V →
        PolyGapReducible V (fun x => wmcsatParamLang.lang x = true)
          (fun x => wmcsatParamLang.lang x = false) →
        InFPT wmcsatParamLang ∧ InFPT wmcUnsatParamLang ∧ InParaNP wmcUnsatParamLang ∧
        ∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded)) := by
  obtain ⟨_, _, _, hCR, hWS, hWP, _, _, _⟩ := param_cook_reckhow_synthesis
  obtain ⟨hS1, hS2, _, hD1, hD2, _, _, _, _⟩ := parameterized_proof_system_hierarchy
  obtain ⟨hBT, hPHP, hTur, _⟩ := dmr_bgl_quantitative_bounds
  obtain ⟨hBP1, hBP2, _, _, hAR, _, _, _, _, _⟩ := parameterized_automatability_wall
  refine ⟨⟨hCR, hWS, hWP⟩, ⟨hS1, hS2, hD1, hD2, not_fptOptimal_fptTreeRes⟩, ⟨?_, ?_, ?_⟩,
    ⟨hBP1, hBP2, hAR⟩⟩
  · intro k m
    exact ⟨(hBT k m).2.1, (hBT k m).2.2⟩
  · intro n k hk
    exact ⟨(hPHP n k hk).2.1, (hPHP n k hk).2.2.1, (hPHP n k hk).2.2.2.2⟩
  · intro n k hk
    exact ⟨fun t => (hTur n k hk).2.2.1 t |>.1,
      (hTur n k hk).2.2.2.1,
      (hTur n k hk).2.2.2.2.2.1,
      (hTur n k hk).2.2.2.2.2.2.2⟩

end PNP.ParameterizedProofComplexityAtlas
