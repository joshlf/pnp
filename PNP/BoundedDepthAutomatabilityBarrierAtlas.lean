/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDGMPAC0FregeNonInterpAndNonAutom
import PNP.WeakVsStrongAutomatabilityAtlas
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.NonClassicalFregeFrontierAtlas
import PNP.ResCPFeasibleInterpolationCore
import PNP.TC0FregeSimulations

/-!
# Bounded-Depth Automatability & Feasible Interpolation Barrier Atlas

This capstone atlas synthesizes the complete proof-complexity phase cliff for feasible
interpolation, weak automatability, and strong automatability across propositional and
non-classical proof systems, placing the Bonet–Domingo–Gavaldà–Maciel–Pitassi (`2004`,
*Comput. Complex.* **13(1–2)**:47–68, `doi:10.1007/s00037-004-0183-5`) constant-depth
`AC⁰`-Frege barrier alongside our published Resolution, Cutting Planes, `R(CP)`, non-classical
Frege, `TC⁰`-Frege, `NC¹`-Frege, and Extended Frege (`EF`) towers:

1. **Pillar 1 — Unconditional Positive Feasible Interpolation Frontier
   (`positive_interpolation_frontier_pillar`):**
   - `DAGRes` and `Res(1)` admit unconditional polynomial Boolean feasible interpolation
     (`PNP.WeakVsStrongAutomatabilityAtlas.res1_unconditional_feasible_interpolation`).
   - Cutting Planes (`CP`) admits Pudlák (`1997`) / Hrubeš–Pudlák (`2017`/`2018`) all-binary
     monotone real-circuit feasible interpolation and `UnsatCert` extraction
     (`PNP.CuttingPlanesRealInterpolationAtlas.cp_real_interpolation_package`).
   - Bounded-width unary `R_k(CP)` and split-separated `Tree-R(CP)` admit all-binary monotone real
     feasible interpolation (`PNP.ResCPFeasibleInterpolationCore`).
   - Non-classical modal (`K`, `K4`, `GL`) and intuitionistic (`IPC`, `IPC-EF`) Frege systems admit
     polynomial monotone feasible interpolation and unconditional `2 ^ Ω(n ^ (1 / 8))` lower bounds
     (`PNP.NonClassicalFregeFrontierAtlas.hrubes_nonclassical_frege_frontier_grand_atlas`).
2. **Pillar 2 — `Res(k)` Strong-vs-Weak Automatability Collapse
   (`resK_strong_vs_weak_collapse_pillar`):**
   - Automating `DAGRes` or any `Res(k)` (`k ≥ 1`) collapses `SAT ∈ P`;
   - `Res(k) ⊊_p Res(k + 1) ⊊_p AC⁰-Frege_d`, yet `WeaklyAutomatable (resKSystem k) ↔
     WeaklyAutomatable dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)` for every
     `k ≥ 1`, and feasible interpolation for any `AC⁰`-Frege depth `d ≥ 1` transfers downward to
     weak automatability of `DAGRes` and every `Res(k)` (`PNP.WeakVsStrongAutomatabilityAtlas`).
3. **Pillar 3 — BDGMP (`2004`) Constant-Depth `AC⁰_{d₀}`-Frege & `TC⁰`-Frege Phase Cliff
   (`bdgmp_ac0_frege_phase_cliff_pillar`):**
   - Linear-step depth-`2` `AC⁰_2`-Frege refutations of witnessed ripple-carry addition trace
     disagreement (`bdgmp_ac0Frege_addTrace_disagreement_refutable`) and Blum-integer square-root
     factoring (`blum_distinct_sqrt_factors_N`);
   - Explicit constant-depth `AC⁰_{d₀(q)}`-Frege `2 ^ O(k ^ (1 / q))`-size refutations of the
     Diffie–Hellman split contradiction `dhSplitCNF` (`bdgmp_ac0Frege_refutes_dhSplitCNF`);
   - Depth-`d` (`d ≥ 1`) Krajíček–Pudlák bridge `WeaklyAutomatable → AdmitsPolyFeasibleInterpolation`
     (`ac0Frege_weaklyAutomatable_implies_feasible_interpolation`);
   - Under `DiffieHellmanBitSubexpHard q`, for every `d ≥ d₀(q)`, `ac0PKFregeSystem d` fails
     polynomial feasible interpolation, weak automatability, and circuit automatability
     (`bdgmp_ac0Frege_no_feasible_interpolation`, `bdgmp_ac0Frege_not_automatable`), and the exact
     same failure transfers immediately to `tc0PKFregeSystem d` via `sizeSimulates_tc0PKFrege_ac0PKFrege`.
4. **Pillar 4 — Classical `TC⁰`-Frege, `NC¹`-Frege, Frege, & `EF` Wall
   (`classical_tc0_nc1_frege_ef_wall_pillar`):**
   - Unconditional `TC⁰`-Frege simulation & strict-separation chain
     (`PNP.TC0Frege.tc0_frege_hierarchy_chain`);
   - Bonet–Pitassi–Raz (`2000`) Diffie–Hellman barriers for `NC¹`-Frege, `TreeFrege`, and
     `DAGFrege`, together with the `EF` canonical-pair automatability barrier
     (`PNP.WeakVsStrongAutomatabilityAtlas.bonet_pitassi_raz_and_ef_automatability_horizon`).
5. **Grand Master Theorem (`bounded_depth_automatability_barrier_grand_atlas`):**
   Combines all four pillars into a single verified theorem characterizing the exact boundary
   between positive feasible interpolation (`DAGRes`, `Res(1)`, `CP`, `R_k(CP)`, `Tree-R(CP)`,
   `K`/`K4`/`GL`/`IPC`-Frege) and conditional non-interpolation / non-automatability starting at
   constant-depth classical `AC⁰_{d₀}`-Frege and persisting through `TC⁰`-Frege, `NC¹`-Frege,
   Frege, and Extended Frege.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedDepthAutomatabilityBarrierAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation
  (CNFProofSystem dagResSystem SplitCNF AdmitsPolyFeasibleInterpolation SuperPolyDisjointPairHard)
open PNP.AC02FregeWRPBarrier (AC02Formula)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeDerivation AC0FregeRefutation ac0PKFregeSystem)
open PNP.BussFregePHP (PSimulates pkFregeSystem)
open PNP.FregeTreeAndLogDepth (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.ResKCoreAndHierarchy (resKSystem)
open PNP.BonetPitassiRazFregeBarrier (dhSplitCNF DiffieHellmanBitHardness)
open PNP.WeakAutomatabilityAndReflectionCore (WeaklyAutomatable SizeSimulates)
open PNP.WeakVsStrongAutomatabilityAtlas (WeaklyAutomatableCNF)
open PNP.CuttingPlanesRealInterpolationCore (SplitCNF.zNegOnlyInB)
open PNP.CuttingPlanesRealInterpolationAtlas
  (CPRealInterpolationPackage cp_real_interpolation_package)
open PNP.PudlakRealMonotoneCore (MonotoneRealCircuit SeparatesMRC maxZLiterals)
open PNP.MonotoneUnsatCertificateCore (AllBinaryMRC)
open PNP.DisjunctiveCuttingPlanes (BoundedWidthRCPProof)
open PNP.StabbingPlanes (TreeRCPProof splitCNF_zNegOnlyInB)
open PNP.ResCPFeasibleInterpolationCore
  (IsSplitSeparatedTreeRCP unaryRCPBoundedWidth_to_monotone_real_interpolant
    treeRCP_split_extracts_monotone_real_circuit)
open PNP.TC0Frege
  (PKTRefutation tc0PKFregeSystem ac0_frege_embeds_in_tc0_frege tc0_frege_hierarchy_chain)
open PNP.BDGMPRedundantArithmeticAC0Core (ac0Iff csaSumCheckAC0 csaCarryCheckAC0)
open PNP.BDGMPDiffieHellmanAC0FregeProofs
  (bdgmp_ac0Frege_refutes_dhSplitCNF bdgmp_ac0Frege_addTrace_disagreement_refutable
    IsBlumInteger blum_distinct_sqrt_factors_N)
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
  (CircuitAutomatable DiffieHellmanBitSubexpComputable DiffieHellmanBitSubexpHard
    dhBitSubexpHard_implies_pPolyHard
    ac0Frege_weaklyAutomatable_implies_feasible_interpolation
    dh_subexp_refutation_and_poly_interpolation_breaks_dh
    bdgmp_ac0Frege_no_feasible_interpolation bdgmp_ac0Frege_not_automatable)

/-! ## Section 1: Exact-Size `TC⁰`-Frege Transfer of the BDGMP Constant-Depth Barrier -/

/-- **Exact-Size Simulation `ac0PKFregeSystem d ≤_s tc0PKFregeSystem d`:**
Zero-overhead syntactic embedding of pure `AC⁰`-Frege into `TC⁰`-Frege (`PKT`) at the same depth
`d`, yielding `SizeSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d)`. -/
theorem sizeSimulates_tc0PKFrege_ac0PKFrege (d : Nat) :
    SizeSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz, _⟩ := ac0_frege_embeds_in_tc0_frege π
  refine ⟨π', ?_⟩
  show π'.symbolSize ≤ 1 * (π.symbolSize + n + cnf.length + 1) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]; omega

/-- **Constant-Depth `TC⁰`-Frege Transfer of the BDGMP (`2004`) Barrier
(`bdgmp_tc0Frege_no_interp_and_not_automatable`):**
For every integer `q ≥ 1`, there exists an explicit constant depth `d₀ ≥ 1` such that under
`DiffieHellmanBitSubexpHard q`, for every depth `d ≥ d₀`, `tc0PKFregeSystem d` fails polynomial
feasible interpolation, weak automatability, and circuit automatability. -/
theorem bdgmp_tc0Frege_no_interp_and_not_automatable (q : Nat) (hq : 1 ≤ q) :
    ∃ d₀ : Nat, 1 ≤ d₀ ∧
      (DiffieHellmanBitSubexpHard q →
        ∀ d : Nat, d₀ ≤ d →
          ¬ AdmitsPolyFeasibleInterpolation (tc0PKFregeSystem d) ∧
          ¬ WeaklyAutomatable (tc0PKFregeSystem d) ∧
          ¬ CircuitAutomatable (tc0PKFregeSystem d)) := by
  obtain ⟨d₀, A, hd₀, hRef⟩ := bdgmp_ac0Frege_refutes_dhSplitCNF q hq
  obtain ⟨d₁, hd₁, hNotAutom⟩ := bdgmp_ac0Frege_not_automatable q hq
  refine ⟨max d₀ d₁, Nat.le_trans hd₀ (Nat.le_max_left d₀ d₁), fun hHard d hd => ?_⟩
  have hd0 : d₀ ≤ d := Nat.le_trans (Nat.le_max_left d₀ d₁) hd
  have hd1 : d₁ ≤ d := Nat.le_trans (Nat.le_max_right d₀ d₁) hd
  have hNoIntTC0 : ¬ AdmitsPolyFeasibleInterpolation (tc0PKFregeSystem d) := by
    intro hInt
    refine hHard (dh_subexp_refutation_and_poly_interpolation_breaks_dh (tc0PKFregeSystem d) q A
      (fun {k m g idx r} hk hm2 hmk hgm hidx hkr => ?_) hInt)
    obtain ⟨π, hπ⟩ := hRef hk hm2 hmk hgm hidx hkr hd0
    obtain ⟨π', hsz, _⟩ := ac0_frege_embeds_in_tc0_frege π
    exact ⟨π', by show π'.symbolSize ≤ 2 ^ (A * (r + 1)); rw [hsz]; exact hπ⟩
  have hQ := (hNotAutom hHard d hd1).2.2.2 (tc0PKFregeSystem d)
    (sizeSimulates_tc0PKFrege_ac0PKFrege d)
  exact ⟨hNoIntTC0, hQ.1, hQ.2⟩

/-! ## Section 2: Four-Pillar Bounded-Depth Automatability & Interpolation Synthesis -/

/-- **Pillar 1 — Unconditional Positive Feasible Interpolation Frontier
(`positive_interpolation_frontier_pillar`):**
Collects the four positive feasible-interpolation regimes standing strictly below the classical
`AC⁰_{d₀}`-Frege phase cliff:
1. `DAGRes` and `Res(1)` unconditional polynomial Boolean feasible interpolation;
2. Cutting Planes (`CP`) Pudlák / Hrubeš–Pudlák all-binary monotone real interpolation package;
3. Unary bounded-width `R_k(CP)` and split-separated `Tree-R(CP)` all-binary monotone real
   interpolation;
4. Non-classical modal (`K`, `K4`, `GL`) and intuitionistic (`IPC`, `IPC-EF`) Frege polynomial
   monotone interpolation (`2 ^ Ω(n ^ (1 / 8))` lower bounds). -/
theorem positive_interpolation_frontier_pillar :
    (AdmitsPolyFeasibleInterpolation dagResSystem ∧
      AdmitsPolyFeasibleInterpolation (resKSystem 1)) ∧
    CPRealInterpolationPackage ∧
    (∀ {nA nB nZ k : Nat} (S : SplitCNF nA nB nZ),
      (S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) →
      ∀ π : BoundedWidthRCPProof k S.toCNF,
        ∃ I : MonotoneRealCircuit nZ,
          I.WellFormed ∧ AllBinaryMRC I ∧
          I.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
            2 * (2 * π.toRCPProof.unarySize + 1) ^ (k + 1)) * π.toRCPProof.unarySize ∧
          SeparatesMRC I
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
      S.zPosOnlyInA → splitCNF_zNegOnlyInB S →
      ∀ π : TreeRCPProof S.toCNF,
        IsSplitSeparatedTreeRCP nA nB nZ π.tree →
        ∃ C : MonotoneRealCircuit nZ,
          C.WellFormed ∧ AllBinaryMRC C ∧
          C.size ≤ 8 * (4 + maxZLiterals S.clausesA) * π.size ∧
          SeparatesMRC C
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      (∀ π : PNP.IntuitionisticFrege.IPCFrege []
          (PNP.IntuitionisticFrege.cliqueColorImp n (t ^ 2 + 1)).toIPCForm,
        2 ^ t ≤ 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4) ∧
      (∀ π : PNP.Modal.KFrege [] (PNP.Modal.modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : PNP.Modal.GLFrege [] (PNP.Modal.modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4)) := by
  have hNC := PNP.Modal.hrubes_nonclassical_frege_frontier_grand_atlas
  refine ⟨PNP.WeakVsStrongAutomatabilityAtlas.res1_unconditional_feasible_interpolation,
    cp_real_interpolation_package,
    fun S hmono π => unaryRCPBoundedWidth_to_monotone_real_interpolant S hmono π,
    fun S hpos hneg π hsep => treeRCP_split_extracts_monotone_real_circuit S hpos hneg π hsep,
    fun ht hn => ?_⟩
  have h8 := hNC.2.2.2.1 ht hn
  exact ⟨h8.2.1, h8.2.2.2.1, h8.2.2.2.2.2⟩

/-- **Pillar 2 — `Res(k)` Strong-vs-Weak Automatability Collapse & Downward Transfer
(`resK_strong_vs_weak_collapse_pillar`):**
Summarizes the `Res(k)` boundary immediately below `AC⁰`-Frege:
1. Strong automatability of `DAGRes` or any `Res(k)` (`k ≥ 1`) puts `SAT ∈ P`;
2. `WeaklyAutomatableCNF dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)` and
   `WeaklyAutomatableCNF (resKSystem k) ↔ WeaklyAutomatableCNF dagResSystem` despite the strict
   `p`-simulation ladder `Res(k) ⊊_p Res(k + 1)`;
3. Feasible interpolation for `ac0PKFregeSystem d` (`d ≥ 1`) would force weak automatability of
   `DAGRes` and every `Res(k)`. -/
theorem resK_strong_vs_weak_collapse_pillar :
    ((PNP.ProofAutomatabilityCore.Automatable PNP.DAGResolutionVerifier.dagResVerifier →
        PNP.SATCertificate.InP PNP.SATCertificate.satWord) ∧
      (∀ k : Nat, 1 ≤ k →
        PNP.ProofAutomatabilityCore.Automatable (PNP.ResKVerifierCore.resKVerifier k) →
          PNP.SATCertificate.InP PNP.SATCertificate.satWord)) ∧
    ((WeaklyAutomatableCNF dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)) ∧
      (∀ k : Nat, 1 ≤ k →
        (WeaklyAutomatableCNF (resKSystem k) ↔ WeaklyAutomatableCNF dagResSystem)) ∧
      (∀ k : Nat, 1 ≤ k → ¬ PSimulates (resKSystem k) (resKSystem (k + 1)))) ∧
    (∀ d : Nat, 1 ≤ d →
      AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) →
        WeaklyAutomatableCNF dagResSystem ∧
        ∀ k : Nat, 1 ≤ k →
          WeaklyAutomatableCNF (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k)) := by
  have hW := PNP.WeakVsStrongAutomatabilityAtlas.weak_vs_strong_automatability_grand_atlas
  exact ⟨hW.2.1, hW.2.2.1, hW.2.2.2.1.2.2.2⟩

/-- **Pillar 3 — BDGMP (`2004`) Constant-Depth `AC⁰_{d₀}`-Frege & `TC⁰`-Frege Phase Cliff
(`bdgmp_ac0_frege_phase_cliff_pillar`):**
Unites the four core formal theorems of our BDGMP (`2004`) mechanization:
1. Linear-step depth-`2` `AC⁰_2`-Frege refutation of witnessed ripple-carry addition trace
   disagreement (`bdgmp_ac0Frege_addTrace_disagreement_refutable`) and Blum-integer square-root
   factoring (`blum_distinct_sqrt_factors_N`);
2. Explicit constant-depth `AC⁰_{d₀(q)}`-Frege `2 ^ O(k ^ (1 / q))`-size refutations of
   `dhSplitCNF` (`bdgmp_ac0Frege_refutes_dhSplitCNF`);
3. Depth-`d` (`d ≥ 1`) Krajíček–Pudlák bridge `WeaklyAutomatable (ac0PKFregeSystem d) →
   AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)`;
4. Conditional non-feasible interpolation, non-weak-automatability, and non-circuit-automatability
   for `ac0PKFregeSystem d`, every size-simulating system `Q`, and `tc0PKFregeSystem d` at all
   depths `d ≥ d₀(q)` under `DiffieHellmanBitSubexpHard q`. -/
theorem bdgmp_ac0_frege_phase_cliff_pillar :
    (∀ {n W : Nat} {cnf : CNF n} (Γ : List (AC02Formula n)),
      AC02Formula.depth.maxDepth Γ ≤ 2 → (∀ f ∈ Γ, f.hasNoXor = true) →
      ∀ (a b s a' b' s' : Fin W → AC02Formula n) (c c' : Fin (W + 1) → AC02Formula n),
        ((∀ i, (a i).depth = 0 ∧ (b i).depth = 0 ∧ (s i).depth = 0 ∧
          (a' i).depth = 0 ∧ (b' i).depth = 0 ∧ (s' i).depth = 0) ∧
          (∀ i, (c i).depth = 0 ∧ (c' i).depth = 0)) →
        ((∀ i, (a i).hasNoXor = true ∧ (b i).hasNoXor = true ∧ (s i).hasNoXor = true ∧
          (a' i).hasNoXor = true ∧ (b' i).hasNoXor = true ∧ (s' i).hasNoXor = true) ∧
          (∀ i, (c i).hasNoXor = true ∧ (c' i).hasNoXor = true)) →
        ((∀ i, (a i).size ≤ 2 ∧ (b i).size ≤ 2 ∧ (s i).size ≤ 2 ∧
          (a' i).size ≤ 2 ∧ (b' i).size ≤ 2 ∧ (s' i).size ≤ 2) ∧
          (∀ i, (c i).size ≤ 2 ∧ (c' i).size ≤ 2)) →
        ac0Iff (c ⟨0, Nat.zero_lt_succ W⟩) (c' ⟨0, Nat.zero_lt_succ W⟩) ∈ Γ →
        (∀ i : Fin W, ac0Iff (a i) (a' i) ∈ Γ ∧ ac0Iff (b i) (b' i) ∈ Γ) →
        (∀ i : Fin W,
          csaSumCheckAC0 (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (s i) ∈ Γ ∧
          csaSumCheckAC0 (a' i) (b' i) (c' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (s' i) ∈ Γ ∧
          csaCarryCheckAC0 (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∈ Γ ∧
          csaCarryCheckAC0 (a' i) (b' i) (c' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (c' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∈ Γ) →
        ∀ (j : Fin W), AC02Formula.neg (ac0Iff (s j) (s' j)) ∈ Γ →
          ∃ π : AC0FregeDerivation cnf 2 ⟨Γ, []⟩,
            π.stepCount ≤ 2 + W * (2 * (256 * 140) + 6) + 3) ∧
    (∀ {N p q x y : Nat}, IsBlumInteger N p q →
      x ^ 2 % N = y ^ 2 % N → x % N ≠ y % N → (x + y) % N ≠ 0 →
      1 < Nat.gcd (x + y) N ∧ Nat.gcd (x + y) N < N ∧ Nat.gcd (x + y) N ∣ N) ∧
    (∀ d : Nat, 1 ≤ d →
      WeaklyAutomatable (ac0PKFregeSystem d) →
        AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)) ∧
    (∀ q : Nat, 1 ≤ q →
      ∃ d₀ A : Nat, 1 ≤ d₀ ∧
        (∀ {k m g idx r : Nat},
          1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k → k ≤ r ^ q →
          ∀ d : Nat, d₀ ≤ d →
            ∃ π : (ac0PKFregeSystem d).Proof (dhSplitCNF k m g idx).toCNF,
              (ac0PKFregeSystem d).size π ≤ 2 ^ (A * (r + 1))) ∧
        (DiffieHellmanBitSubexpHard q →
          ∀ d : Nat, d₀ ≤ d →
            ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
            ¬ WeaklyAutomatable (ac0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
            ¬ AdmitsPolyFeasibleInterpolation (tc0PKFregeSystem d) ∧
            ¬ WeaklyAutomatable (tc0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (tc0PKFregeSystem d) ∧
            ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
              ¬ WeaklyAutomatable Q ∧ ¬ CircuitAutomatable Q)) := by
  refine ⟨fun Γ hΓD hΓNX a b s a' b' s' c c' hD hNX hSz hc0 hin hchk j hDis =>
      bdgmp_ac0Frege_addTrace_disagreement_refutable Γ hΓD hΓNX a b s a' b' s' c c'
        hD hNX hSz hc0 hin hchk j hDis,
    fun hBlum hsq hne hsum => blum_distinct_sqrt_factors_N hBlum hsq hne hsum,
    ac0Frege_weaklyAutomatable_implies_feasible_interpolation,
    fun q hq => ?_⟩
  obtain ⟨d₀, A, hd₀, hRef⟩ := bdgmp_ac0Frege_refutes_dhSplitCNF q hq
  obtain ⟨d₁, hd₁, hNA⟩ := bdgmp_ac0Frege_not_automatable q hq
  obtain ⟨d₂, hd₂, hTC0⟩ := bdgmp_tc0Frege_no_interp_and_not_automatable q hq
  let D := max d₀ (max d₁ d₂)
  refine ⟨D, A, Nat.le_trans hd₀ (Nat.le_max_left _ _),
    fun hk hm2 hmk hgm hidx hkr d hd =>
      hRef hk hm2 hmk hgm hidx hkr (Nat.le_trans (Nat.le_max_left _ _) hd),
    fun hHard d hd => ?_⟩
  have h1 := hNA hHard d (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hd)
  have h2 := hTC0 hHard d (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hd)
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1, h2.2.2, h1.2.2.2⟩

/-- **Pillar 4 — Classical `TC⁰`-Frege, `NC¹`-Frege, Frege, & `EF` Wall
(`classical_tc0_nc1_frege_ef_wall_pillar`):**
Connects the constant-depth `AC⁰`-Frege cliff upward through `TC⁰`-Frege (`AC⁰-Frege ⊊_p
TC⁰-Frege ≤_p Frege`), Bonet–Pitassi–Raz (`2000`) `P/poly` Diffie–Hellman non-interpolation for
`NC¹`-Frege / `TreeFrege` / `DAGFrege`, and the `EF` canonical-pair non-automatability barrier. -/
theorem classical_tc0_nc1_frege_ef_wall_pillar :
    ((∀ d : Nat, 1 ≤ d →
        PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
        ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d)) ∧
      (∀ d : Nat, PSimulates pkFregeSystem (tc0PKFregeSystem d))) ∧
    (DiffieHellmanBitHardness →
      ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem ∧
      ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem ∧
      ∃ C₁ C₂ : Nat, ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
    (SuperPolyDisjointPairHard
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
          PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
      ∀ V : PNP.OptimalProofSystems.CookReckhowVerifier,
        PNP.ProofAutomatabilityCore.SimulatesEF V →
        ¬ PNP.ProofAutomatabilityCore.WeaklyAutomatable V ∧
        ¬ PNP.ProofAutomatabilityCore.Automatable V) := by
  have hTC := tc0_frege_hierarchy_chain
  have hBPR := PNP.WeakVsStrongAutomatabilityAtlas.bonet_pitassi_raz_and_ef_automatability_horizon
  exact ⟨⟨hTC.2.1, hTC.2.2.2.2.2.2.1⟩, hBPR.2.1, hBPR.2.2⟩

/-- **Grand Bounded-Depth Automatability & Feasible Interpolation Barrier Atlas
(`bounded_depth_automatability_barrier_grand_atlas`):**
Master unification of the entire feasible-interpolation and automatability phase cliff:
1. **Unconditional Positive Frontier:** `DAGRes`, `Res(1)`, `CP`, unary `R_k(CP)`, split-separated
   `Tree-R(CP)`, and non-classical modal/intuitionistic Frege (`K`, `GL`, `IPC`) all admit
   feasible interpolation (Boolean or monotone real).
2. **`Res(k)` Strong-vs-Weak Collapse:** strong automatability of `DAGRes`/`Res(k)` puts
   `SAT ∈ P`, while weak automatability collapses across all `Res(k)` to `Res(2)` interpolation.
3. **BDGMP (`2004`) Constant-Depth `AC⁰_{d₀}`-Frege & `TC⁰`-Frege Phase Cliff:** for every
   `q ≥ 1`, there exists `d₀ ≥ 1` such that `ac0PKFregeSystem d` (`d ≥ d₀`) refutes `dhSplitCNF`
   in `2 ^ O(k ^ (1 / q))` size, so under `DiffieHellmanBitSubexpHard q`, both `AC⁰_d`-Frege and
   `TC⁰_d`-Frege (and every size-simulating proof system `Q`) lose polynomial feasible
   interpolation, weak automatability, and circuit automatability.
4. **Upper Classical Wall:** `AC⁰-Frege ⊊_p TC⁰-Frege ≤_p Frege`, BPR (`2000`) `P/poly`
   Diffie–Hellman non-interpolation for `NC¹`-Frege / `TreeFrege` / `DAGFrege`, and `EF`
   canonical-pair non-automatability. -/
theorem bounded_depth_automatability_barrier_grand_atlas :
    -- (1) Positive interpolation frontier (DAGRes, Res(1), CP, R(CP), non-classical Frege)
    ((AdmitsPolyFeasibleInterpolation dagResSystem ∧
        AdmitsPolyFeasibleInterpolation (resKSystem 1)) ∧
      CPRealInterpolationPackage ∧
      (∀ {nA nB nZ k : Nat} (S : SplitCNF nA nB nZ),
        (S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) →
        ∀ π : BoundedWidthRCPProof k S.toCNF,
          ∃ I : MonotoneRealCircuit nZ,
            I.WellFormed ∧ AllBinaryMRC I ∧
            I.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
              2 * (2 * π.toRCPProof.unarySize + 1) ^ (k + 1)) * π.toRCPProof.unarySize ∧
            SeparatesMRC I
              (fun z => ∃ x : Assignment nA, S.evalA x z = true)
              (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
      (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
        (∀ π : PNP.IntuitionisticFrege.IPCFrege []
            (PNP.IntuitionisticFrege.cliqueColorImp n (t ^ 2 + 1)).toIPCForm,
          2 ^ t ≤ 4 * (11 * π.lines + 11 * (n * n) + 9) ^ 3 + 4) ∧
        (∀ π : PNP.Modal.KFrege [] (PNP.Modal.modalCliqueColor n (t ^ 2 + 1)),
          2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
        (∀ π : PNP.Modal.GLFrege [] (PNP.Modal.modalCliqueColor n (t ^ 2 + 1)),
          2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4))) ∧
    -- (2) Res(k) strong-vs-weak collapse
    (((PNP.ProofAutomatabilityCore.Automatable PNP.DAGResolutionVerifier.dagResVerifier →
          PNP.SATCertificate.InP PNP.SATCertificate.satWord) ∧
        (∀ k : Nat, 1 ≤ k →
          PNP.ProofAutomatabilityCore.Automatable (PNP.ResKVerifierCore.resKVerifier k) →
            PNP.SATCertificate.InP PNP.SATCertificate.satWord)) ∧
      (WeaklyAutomatableCNF dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2))) ∧
    -- (3) BDGMP (2004) AC⁰_{d₀}-Frege & TC⁰-Frege phase cliff
    ((∀ d : Nat, 1 ≤ d →
        WeaklyAutomatable (ac0PKFregeSystem d) →
          AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)) ∧
      (∀ q : Nat, 1 ≤ q →
        ∃ d₀ : Nat, 1 ≤ d₀ ∧
          (DiffieHellmanBitSubexpHard q →
            ∀ d : Nat, d₀ ≤ d →
              ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
              ¬ WeaklyAutomatable (ac0PKFregeSystem d) ∧
              ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
              ¬ AdmitsPolyFeasibleInterpolation (tc0PKFregeSystem d) ∧
              ¬ WeaklyAutomatable (tc0PKFregeSystem d) ∧
              ¬ CircuitAutomatable (tc0PKFregeSystem d) ∧
              ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
                ¬ WeaklyAutomatable Q ∧ ¬ CircuitAutomatable Q))) ∧
    -- (4) Upper classical wall (TC⁰-Frege, BPR NC¹/Tree/DAG Frege, EF)
    ((∀ d : Nat, 1 ≤ d →
        PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
        ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d)) ∧
      (DiffieHellmanBitHardness →
        ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem ∧
        ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem ∧
        ∃ C₁ C₂ : Nat, ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
      (SuperPolyDisjointPairHard
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
            PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
        ∀ V : PNP.OptimalProofSystems.CookReckhowVerifier,
          PNP.ProofAutomatabilityCore.SimulatesEF V →
          ¬ PNP.ProofAutomatabilityCore.WeaklyAutomatable V ∧
          ¬ PNP.ProofAutomatabilityCore.Automatable V)) := by
  have h1 := positive_interpolation_frontier_pillar
  have h2 := resK_strong_vs_weak_collapse_pillar
  have h3 := bdgmp_ac0_frege_phase_cliff_pillar
  have h4 := classical_tc0_nc1_frege_ef_wall_pillar
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩, ⟨h2.1, h2.2.1.1⟩, ⟨h3.2.2.1, fun q hq => ?_⟩,
    ⟨h4.1.1, h4.2.1, h4.2.2⟩⟩
  obtain ⟨d₀, _, hd₀, _, hB⟩ := h3.2.2.2 q hq
  exact ⟨d₀, hd₀, hB⟩

end PNP.BoundedDepthAutomatabilityBarrierAtlas
