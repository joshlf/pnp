/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CEIResWidthToPCDegreeAndAutom
import PNP.ProofAutomatabilityAlgorithmsAtlas
import PNP.StaticVsDynamicAlgebraicAtlas
import PNP.ExpanderCNFProofComplexityAtlas
import PNP.WeakVsStrongAutomatabilityAtlas

/-!
# Algebraic Proof Automation Atlas: CEI Gröbner Search, Resolution, Static vs. Dynamic & Barriers

This capstone atlas unifies the Clegg–Edmonds–Impagliazzo (*STOC '96*) degree-bounded Gröbner
basis proof-search algorithm with Resolution automation, the static-versus-dynamic algebraic proof
hierarchy, boundary-expander `k`-CNF degree lower bounds, and the strong/weak automatability
hardness landscape:

1. **Positive Algebraic & Resolution Automation (`Section 1`):**
   - Exact degree-`d` truncated Gröbner automation for `PC_F` and `PCR_F` over every
     `[Field F] [DecidableEq F]` (`cei_degree_bounded_automates_pc_and_pcr`), with multilinear
     basis size `≤ ∑_{i ≤ d} C(m, i) ≤ (m + 1) ^ d` and `n^{O(d)}` operation count.
   - Constructive width-to-degree compilation `DAGRes` (width `w`) → `PCR_F` / `PC_F` (degree
     `≤ max (w + 1) (cnfMaxLen cnf)`, and exact `≤ w + 1` for `Nodup` CNFs) yielding CEI
     quasi-polynomial `TreeRes` (`n^{O(log S + k)}`) and sub-exponential `DAGRes` / `PCR_F`
     (`n^{O(√(n log S) + k)}`) automation alongside Beame–Pitassi and Ben-Sasson–Wigderson.
2. **Dynamic CEI Automation versus Static `AlgNS_F` (`Section 2`):**
   - On `chainIndCNF n` (`n ≥ 1`), degree-`2` CEI Gröbner search succeeds in polynomial time over
     every field `F`, while every static `AlgNS_F` refutation requires degree `≥ Nat.log 2 n + 1`.
   - On lifted pyramid pebbling `pyrLiftCNF h` (`h ≥ 1`), degree-`6` CEI Gröbner search succeeds
     in polynomial time over every field `F`, while every static `AlgNS_F` refutation requires
     linear degree `≥ h` and exponential size `≥ 2 ^ ((h - 3) / 3)`.
3. **Why Boundary-Expander `k`-CNFs Defeat Low-Degree CEI (`Section 3`):**
   - On `universalExpanderKCNF n` (constant width `≤ 17`, linear size `O(n)`), both single-degree
     `ceiGroebnerSearchPCR` and iterative `ceiPCRSizeAutomate` return `none` for EVERY field `F`
     and EVERY degree bound `d ≤ n / C` (`expander_kcnf_defeats_cei_groebner`).
   - On `expanderMod2CNF n` (resp. `expanderMod3CNF n`), CEI fails for all
     `d < (n / 604) / 3 - 1` whenever `(2 : F) ≠ 0` (resp. `(3 : F) ≠ 0`), contrasting with
     polynomial-size `PCR` refutations over `ZMod 2` (resp. `ZMod 3`)
     (`cei_characteristic_sensitivity_on_expanders`).
4. **Automatability `NP`-Hardness Wall & Weak-Automatability Horizon (`Section 4`):**
   - Pairs the positive `n^{O(d)}` / `n^{O(√(n log S))}` CEI & BSW algorithms with the `NP`-hardness
     of polynomial strong automatability for `PCR_{𝔽₂}`, `AlgNS_{𝔽₂}`, `DAGRes`, `Res(k)`, and
     Cutting Planes, the Atserias–Bonet weak-automatability collapse onto `Res(2)` feasible
     interpolation, and cryptographic barriers for Frege / Extended Frege
     (`algebraic_proof_automation_grand_atlas`).

## Prior Art & Attribution

- Matthew Clegg, Jeffery Edmonds, and Russell Impagliazzo (1996), *Using the Groebner Basis
  Algorithm to Find Proofs of Unsatisfiability*, *STOC '96*, pp. 174–183.
- Sam Buss and Toniann Pitassi (1998), *Good degree bounds on Nullstellensatz refutations of the
  induction principle*, *J. Comput. Syst. Sci.* 57(2):162–171.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower bounds for using the polynomial
  calculus to prove the pigeonhole principle*, *Comput. Complex.* 8(2):127–144.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  *J. ACM* 48(2):149–169; Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi
  (2001), *Linear gaps between degrees for the polynomial calculus modulo distinct primes*,
  *J. Comput. Syst. Sci.* 62(2):267–289.
- Joshua Buresh-Oppenheim, Matthew Clegg, Russell Impagliazzo, and Toniann Pitassi (2002),
  *Homogenization and the polynomial calculus*, *Comput. Complex.* 11(3–4):91–108.
- Albert Atserias and Maria Luisa Bonet (2004), *On the automatizability of resolution and related
  propositional proof systems*; Susanna F. de Rezende, Mika Göös, Jakob Nordström, Toniann Pitassi,
  Robert Robere, and Dmitry Sokolov (2021), *Automating algebraic proof systems is NP-hard*.
-/

set_option autoImplicit false

namespace PNP.AlgebraicProofAutomationAtlas

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.GroebnerMonomialOrderCore
open PNP.CEIDegreeBoundedGroebnerAlg
open PNP.CEIResWidthToPCDegreeAndAutom
open PNP.ProofAutomatabilityAlgorithmsAtlas
open PNP.StaticVsDynamicAlgebraicAtlas
open PNP.ExpanderCNFProofComplexityAtlas
open PNP.WeakVsStrongAutomatabilityAtlas
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF expanderMod3CNF universalExpanderKCNF)
open PNP.TreeCPDensityCore (tri)
open PNP.NullstellensatzInductionBoundsCore (chainIndCNF)
open PNP.BCIPPebblingNSVsPCExponentialSep (pyrLiftCNF)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.BoundedDepthFregeAndInterpolation (AdmitsPolyFeasibleInterpolation dagResSystem)
open PNP.ResKCoreAndHierarchy (resKSystem)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.SATCertificate (InP satWord)
open PNP.ProofAutomatabilityCore (Automatable WeaklyAutomatable SimulatesEF)
open PNP.OptimalProofSystems (CookReckhowVerifier)

/-! ## Section 1: Positive Algebraic & Resolution Automation Atlas -/

section PositiveAutomation

/-- **Unified Positive Algebraic & Resolution Proof-Automation Atlas
(`cei_and_resolution_positive_automation_atlas`):**
Collects all four unconditional constructive automation pillars:
1. **Exact Degree-`d` CEI Automation (`PC_F` & `PCR_F`):** Over every `[Field F] [DecidableEq F]`,
   `ceiGroebnerSearch` decides degree-`≤ d` refutability with multilinear basis size
   `≤ mlMonoCount m d ≤ (m + 1) ^ d` and explicit `n^{O(d)}` operation count.
2. **Exact CEI Width-to-Degree Compilation:** Every width-`w` `DAGResProof` compiles into `PCR_F`
   and `PC_F` of degree `≤ max (w + 1) (cnfMaxLen cnf)` (and exact `≤ w + 1` for `Nodup` CNFs).
3. **CEI Sub-Exponential `PCR_F` & Resolution-Driven `PC_F` Automation:** `ceiPCRSizeAutomate`
   automates `PCR_F` in `(|cnf| + n) · (2n + 1)^{O(√(n log S) + k)}` operations via IPS99, while
   `ceiPCSizeAutomate` automates `TreeRes` in `n^{O(log S + k)}` and `DAGRes` in
   `n^{O(√(n log S) + k)}`.
4. **Pure Resolution Automation:** Beame–Pitassi quasi-polynomial `TreeRes` search and
   Ben-Sasson–Wigderson sub-exponential `DAGRes` width-bounded saturation. -/
theorem cei_and_resolution_positive_automation_atlas :
    -- (1) Exact degree-d CEI automation for PC_F and PCR_F over every field
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) (d : Nat),
      ((∀ π : PCProof F (cnf.map (clausePoly F)),
          ceiGroebnerSearchCNF F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
        (∀ π : PCProof F (cnf.map (clausePoly F)), π.deg ≤ d →
          ∃ π' : PCProof F (cnf.map (clausePoly F)),
            ceiGroebnerSearchCNF F cnf d = some π' ∧ π'.deg ≤ d)) ∧
      ((∀ π : PCRProof F cnf,
          ceiGroebnerSearchPCR F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
        (∀ π : PCRProof F cnf, π.deg ≤ d →
          ∃ π' : PCRProof F cnf,
            ceiGroebnerSearchPCR F cnf d = some π' ∧ π'.deg ≤ d))) ∧
    -- (2) Exact CEI width-to-degree simulation
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ max (π.width + 1) (cnfMaxLen cnf)) ∧
      (∃ π_pc : PCProof F (cnf.map (clausePoly F)),
        π_pc.deg ≤ max (π.width + 1) (cnfMaxLen cnf)) ∧
      ((∀ c ∈ cnf, c.Nodup) →
        (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ π.width + 1) ∧
        (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ π.width + 1))) ∧
    -- (3) CEI sub-exponential PCR_F & Resolution-driven PC_F automation
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n),
      (∀ π : PCRProof F cnf,
        let dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
        ∃ π' : PCRProof F cnf,
          ceiPCRSizeAutomate F cnf dStar = some π' ∧
          π'.deg ≤ dStar ∧
          ceiPCRSizeAutomateSteps F cnf dStar ≤
            (dStar + 1) * ceiSingleDegOpBound (2 * n) (cnf.length + n) dStar) ∧
      (∀ t : TreeResProof cnf,
        let dTree := max (cnfWidth cnf + Nat.log2 t.tree.size + 1) (cnfMaxLen cnf)
        ∃ π' : PCProof F (cnf.map (clausePoly F)),
          ceiPCSizeAutomate F cnf dTree = some π' ∧
          π'.deg ≤ dTree ∧
          ceiPCSizeAutomateSteps F cnf dTree ≤
            (dTree + 1) * ceiSingleDegOpBound n cnf.length dTree) ∧
      (∀ π : DAGResProof cnf,
        let wStar := min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
        let dDag := max (wStar + 1) (cnfMaxLen cnf)
        ∃ π' : PCProof F (cnf.map (clausePoly F)),
          ceiPCSizeAutomate F cnf dDag = some π' ∧
          π'.deg ≤ dDag ∧
          ceiPCSizeAutomateSteps F cnf dDag ≤
            (dDag + 1) * ceiSingleDegOpBound n cnf.length dDag)) ∧
    -- (4) Pure Resolution automation (Beame-Pitassi & Ben-Sasson-Wigderson)
    ((∀ {n : Nat} (F : CNF n) (t : TreeResProof F),
        ∃ π : TreeResProof F,
          PNP.TreeResBeamePitassiAutomator.beamePitassiAutomate F (Nat.clog 2 t.tree.size) =
            some π ∧
          π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
          PNP.TreeResBeamePitassiAutomator.beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
            (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1)) ∧
      (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
        let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
        ∃ π' : DAGResProof F,
          PNP.BSWWidthBoundedResAutomator.bswWidthAutomate F wStar = some π' ∧
          π'.width ≤ wStar ∧
          π'.size ≤ (2 * n + 1) ^ (wStar + 1) ∧
          PNP.BSWWidthBoundedResAutomator.bswWidthAutomateSteps F wStar ≤
            (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ cnf d
    obtain ⟨hpc_s, hpc_c, hpcr_s, hpcr_c⟩ := cei_degree_bounded_automates_pc_and_pcr F cnf d
    exact ⟨⟨hpc_s, hpc_c⟩, ⟨hpcr_s, hpcr_c⟩⟩
  · intro F _ _ _ π
    obtain ⟨⟨π_pcr, hdeg_pcr, _⟩, hpc, hnd⟩ := dagRes_width_to_pcr_and_pc_degree F π
    exact ⟨⟨π_pcr, hdeg_pcr⟩, hpc, hnd⟩
  · intro F _ _ _ cnf
    exact ⟨(cei_subexp_automates_pcr F cnf).2,
      (cei_automates_pc_from_res F cnf).2.1,
      (cei_automates_pc_from_res F cnf).2.2⟩
  · exact ⟨fun F t => treeRes_quasipoly_automation F t,
      fun F π => dagRes_subexp_automation F π⟩

end PositiveAutomation

/-! ## Section 2: Dynamic CEI Automation vs. Static Nullstellensatz (`AlgNS_F`) -/

section DynamicVsStaticContrast

/-- **Dynamic CEI Automation Beats Static `AlgNS_F` (`cei_dynamic_vs_static_ns_automation_atlas`):**
Over every `[Field F] [DecidableEq F]`:
1. On `chainIndCNF n` (`1 ≤ n`), degree-`2` CEI Gröbner search finds a `PC_F` refutation in
   polynomial time (`mlEntries.length ≤ (n + 2) ^ 2`), whereas static `AlgNS_F` requires tight
   logarithmic degree `Nat.log 2 n + 1 ≤ π_ns.deg`.
2. On lifted pyramid pebbling `pyrLiftCNF h hh` (`1 ≤ h`), degree-`6` CEI Gröbner search finds a
   `PC_F` refutation in polynomial time (`mlEntries.length ≤ (2 * tri h + tri h + 1) ^ 6`), whereas
   static `AlgNS_F` requires linear degree `h ≤ π_ns.deg` and exponential monomial size
   `2 ^ ((h - 3) / 3) ≤ π_ns.size`.
3. Globally, `AlgNS_F ⊊_p PC_F ≤_p PCR_F` across every `[Field F]`. -/
theorem cei_dynamic_vs_static_ns_automation_atlas :
    (∀ (F : Type) [Field F] [DecidableEq F] (n : Nat), 1 ≤ n →
      (∃ π : PCProof F ((chainIndCNF n).map (clausePoly F)),
        ceiGroebnerSearchCNF F (chainIndCNF n) 2 = some π ∧
        π.deg ≤ 2 ∧
        (ceiFinalState ((chainIndCNF n).map (clausePoly F)) 2).mlEntries.length ≤ (n + 2) ^ 2 ∧
        ceiGroebnerSteps ((chainIndCNF n).map (clausePoly F)) 2 ≤
          ceiSingleDegOpBound (n + 1) (chainIndCNF n).length 2) ∧
      (∀ π_ns : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
        Nat.log 2 n + 1 ≤ π_ns.deg)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (h : Nat) (hh : 1 ≤ h),
      (∃ π : PCProof F ((pyrLiftCNF h hh).map (clausePoly F)),
        ceiGroebnerSearchCNF F (pyrLiftCNF h hh) 6 = some π ∧
        π.deg ≤ 6 ∧
        (ceiFinalState ((pyrLiftCNF h hh).map (clausePoly F)) 6).mlEntries.length ≤
          (2 * tri h + tri h + 1) ^ 6 ∧
        ceiGroebnerSteps ((pyrLiftCNF h hh).map (clausePoly F)) 6 ≤
          ceiSingleDegOpBound (2 * tri h + tri h) (pyrLiftCNF h hh).length 6) ∧
      (∀ π_ns : AlgNSRefutation F ((pyrLiftCNF h hh).map (clausePoly F)),
        h ≤ π_ns.deg ∧ 2 ^ ((h - 3) / 3) ≤ π_ns.size)) ∧
    (∀ (F : Type) [Field F],
      PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
      PSimulates (pcrCNFSystem F) (pcCNFSystem F) ∧
      PSimulates (pcrCNFSystem F) (algNSCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F)) :=
  ⟨fun F _ _ n hn => cei_const_deg2_beats_static_ns_on_chainInd F n hn,
   fun F _ _ h hh => cei_const_deg6_beats_static_ns_on_pyrLift F h hh,
   master_static_vs_dynamic_algebraic_atlas.1⟩

end DynamicVsStaticContrast

/-! ## Section 3: Why Boundary-Expander `k`-CNFs Defeat Low-Degree CEI -/

section ExpanderDefeatOfCEI

/-- **Universal Expander `17`-CNF Defeats Low-Degree CEI Over Every Field
(`expander_kcnf_defeats_cei_groebner`):**
There exists a single explicit constant `C ≥ 1` such that for all `n ≥ C`, the constant-width
(`≤ 17`), linear-size (`≤ 245500 * (n + 2)`) unsatisfiable CNF `universalExpanderKCNF n` defeats
both single-degree and iterative degree-deepening CEI Gröbner search across **every**
`[Field F] [DecidableEq F]` and every degree bound `d ≤ n / C`:
- `ceiGroebnerSearchPCR F (universalExpanderKCNF n) d = none`,
- `ceiPCRSizeAutomate F (universalExpanderKCNF n) d = none`,
- every `PCRProof F` requires degree `> n / C` and monomial size `≥ 2 ^ (n / C)` (while `DAGRes`,
  `SA`, and `SoS` simultaneously require width/degree `> n / C` and size `≥ 2 ^ (n / C)`). -/
theorem expander_kcnf_defeats_cei_groebner :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      (universalExpanderKCNF n).Unsatisfiable ∧
      cnfWidth (universalExpanderKCNF n) ≤ 17 ∧
      (universalExpanderKCNF n).length ≤ 13635 * n + 2 ∧
      cnfSize (universalExpanderKCNF n) ≤ 245500 * (n + 2) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (d : Nat), d ≤ n / C →
        ceiGroebnerSearchPCR F (universalExpanderKCNF n) d = none ∧
        ceiPCRSizeAutomate F (universalExpanderKCNF n) d = none) ∧
      (∀ (F : Type) [Field F] (π : PCRProof F (universalExpanderKCNF n)),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : DAGResProof (universalExpanderKCNF n),
        n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) := by
  obtain ⟨⟨C, hC, hAll⟩, _⟩ := universalExpanderKCNF_all_systems_exp_lb
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨hunsat, hcw, hlen, hsz, hres, _, _, hpcr⟩ := hAll n hn
  refine ⟨hunsat, hcw, hlen, hsz, fun F _ _ d hd => ?_, hpcr, hres⟩
  constructor
  · cases hs : ceiGroebnerSearchPCR F (universalExpanderKCNF n) d with
    | none => rfl
    | some π =>
        have hdeg : π.deg ≤ d := ceiGroebnerSearch_sound hs
        have hlb : n / C < π.deg := (hpcr F π).1
        omega
  · cases ha : ceiPCRSizeAutomate F (universalExpanderKCNF n) d with
    | none => rfl
    | some π =>
        have hdeg : π.deg ≤ d := ((cei_subexp_automates_pcr F (universalExpanderKCNF n)).1 d π ha).1
        have hlb : n / C < π.deg := (hpcr F π).1
        omega

/-- **Characteristic Sensitivity of CEI Gröbner Search on `Mod_2` / `Mod_3` Expanders
(`cei_characteristic_sensitivity_on_expanders`):**
For every `n ≥ 240500000`:
1. Over any field `F` with `(2 : F) ≠ 0`, both `ceiGroebnerSearchPCR F (expanderMod2CNF n) d` and
   `ceiPCRSizeAutomate F (expanderMod2CNF n) d` return `none` for all `d < (n / 604) / 3 - 1`; yet
   over `ZMod 2`, `expanderMod2CNF n` admits polynomial-size `PCR` proofs.
2. Symmetrically, over any field `F` with `(3 : F) ≠ 0`, both
   `ceiGroebnerSearchPCR F (expanderMod3CNF n) d` and `ceiPCRSizeAutomate F (expanderMod3CNF n) d`
   return `none` for all `d < (n / 604) / 3 - 1`; yet over `ZMod 3`, `expanderMod3CNF n` admits
   polynomial-size `PCR` proofs.
3. Consequently `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`, `PC_{𝔽₂} ⋈_p PC_{𝔽₃}`, and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}`. -/
theorem cei_characteristic_sensitivity_on_expanders :
    (∀ {n : Nat}, 240500000 ≤ n →
      (∀ (F : Type) [Field F] [DecidableEq F], (2 : F) ≠ 0 →
        ∀ d : Nat, d < (n / 604) / 3 - 1 →
          ceiGroebnerSearchPCR F (expanderMod2CNF n) d = none ∧
          ceiPCRSizeAutomate F (expanderMod2CNF n) d = none) ∧
      (∀ (F : Type) [Field F] [DecidableEq F], (3 : F) ≠ 0 →
        ∀ d : Nat, d < (n / 604) / 3 - 1 →
          ceiGroebnerSearchPCR F (expanderMod3CNF n) d = none ∧
          ceiPCRSizeAutomate F (expanderMod3CNF n) d = none)) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : PCRProof (ZMod 2) (expanderMod2CNF n), π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : PCRProof (ZMod 3) (expanderMod3CNF n), π.size ≤ C * (n + 2) ^ d) ∧
    (PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
      PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
      PIncomparable (algNSCNFSystem (ZMod 2)) (algNSCNFSystem (ZMod 3))) := by
  obtain ⟨_, ⟨_, hmod_lb, hmod2_ub, hmod3_ub⟩, hincomp, _⟩ :=
    expander_cnf_proof_complexity_grand_atlas
  refine ⟨fun {n} hn => ?_, hmod2_ub, hmod3_ub, hincomp⟩
  obtain ⟨hlb2, hlb3⟩ := hmod_lb hn
  refine ⟨fun F _ _ h2 d hd => ?_, fun F _ _ h3 d hd => ?_⟩
  · constructor
    · cases hs : ceiGroebnerSearchPCR F (expanderMod2CNF n) d with
      | none => rfl
      | some π =>
          have hdeg : π.deg ≤ d := ceiGroebnerSearch_sound hs
          have hlb := (hlb2 F h2 π).1
          omega
    · cases ha : ceiPCRSizeAutomate F (expanderMod2CNF n) d with
      | none => rfl
      | some π =>
          have hdeg : π.deg ≤ d := ((cei_subexp_automates_pcr F (expanderMod2CNF n)).1 d π ha).1
          have hlb := (hlb2 F h2 π).1
          omega
  · constructor
    · cases hs : ceiGroebnerSearchPCR F (expanderMod3CNF n) d with
      | none => rfl
      | some π =>
          have hdeg : π.deg ≤ d := ceiGroebnerSearch_sound hs
          have hlb := (hlb3 F h3 π).1
          omega
    · cases ha : ceiPCRSizeAutomate F (expanderMod3CNF n) d with
      | none => rfl
      | some π =>
          have hdeg : π.deg ≤ d := ((cei_subexp_automates_pcr F (expanderMod3CNF n)).1 d π ha).1
          have hlb := (hlb3 F h3 π).1
          omega

end ExpanderDefeatOfCEI

/-! ## Section 4: Grand Algebraic Proof-Automation Atlas -/

section GrandAtlas

/-- **Grand Algebraic Proof-Automation Atlas (`algebraic_proof_automation_grand_atlas`):**
Master theorem uniting positive algebraic and resolution proof automation, static-versus-dynamic
separations, boundary-expander degree defeats, and strong/weak automatability barriers across six
pillars:

1. **Exact CEI Degree-`d` Gröbner Automation (`STOC '96`):** Complete, sound, `n^{O(d)}`
   degree-bounded automation of both `PC_F` and `PCR_F` over every `[Field F] [DecidableEq F]`.
2. **Width-to-Degree Simulation & Sub-Exponential `PCR_F` / Resolution Automation:** Constructive
   `DAGRes` width-`w` → `PCR_F`/`PC_F` degree `≤ max (w + 1) (cnfMaxLen cnf)` (`≤ w + 1` for
   `Nodup` CNFs), `n^{O(√(n log S) + k)}` CEI automation for `PCR_F` and `DAGRes`,
   `n^{O(log S + k)}` CEI automation for `TreeRes`, paired with Beame–Pitassi and BSW.
3. **Dynamic CEI (`d = 2`, `d = 6`) vs. Static `AlgNS_F`:** Constant-degree CEI refutes
   `chainIndCNF n` (`d = 2`) and `pyrLiftCNF h` (`d = 6`) in polynomial time over every field,
   whereas static `AlgNS_F` requires `Ω(log n)` degree on `chainIndCNF` and linear degree `h` plus
   exponential size `2 ^ ((h - 3) / 3)` on `pyrLiftCNF`, witnessing `AlgNS_F ⊊_p PC_F ≤_p PCR_F`.
4. **Expander `k`-CNF Defeat & Characteristic Sensitivity:** `universalExpanderKCNF n` defeats CEI
   for all `d ≤ n / C` over every field `F`, while `expanderMod2CNF` and `expanderMod3CNF` defeat
   wrong-characteristic CEI below `(n / 604) / 3 - 1` yet admit poly-size `PCR` proofs over
   `ZMod 2` / `ZMod 3`.
5. **Strong Automatability `NP`-Hardness Wall:** Polynomial strong automatability of `DAGRes`,
   `Res(k)` (`k ≥ 1`), Cutting Planes, `AlgNS_{𝔽₂}`, or `PCR_{𝔽₂}` implies `SAT ∈ P`.
6. **Weak Automatability Collapse & Cryptographic Barriers:** Unconditional polynomial feasible
   interpolation for `DAGRes` and `Res(1)`, Atserias–Bonet collapse of `WeaklyAutomatable` across
   all `Res(k)` onto `Res(2)` interpolation, `TreeSA` exponential PHP lower bound, and Extended
   Frege non-automatability under hardness of the canonical disjoint `NP`-pair. -/
theorem algebraic_proof_automation_grand_atlas :
    -- Pillar 1: Exact degree-d CEI automation over every field
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) (d : Nat),
      ((∀ π : PCProof F (cnf.map (clausePoly F)),
          ceiGroebnerSearchCNF F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
        (∀ π : PCProof F (cnf.map (clausePoly F)), π.deg ≤ d →
          ∃ π' : PCProof F (cnf.map (clausePoly F)),
            ceiGroebnerSearchCNF F cnf d = some π' ∧ π'.deg ≤ d)) ∧
      ((∀ π : PCRProof F cnf,
          ceiGroebnerSearchPCR F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
        (∀ π : PCRProof F cnf, π.deg ≤ d →
          ∃ π' : PCRProof F cnf,
            ceiGroebnerSearchPCR F cnf d = some π' ∧ π'.deg ≤ d))) ∧
    -- Pillar 2: Width-to-degree simulation + CEI / Beame-Pitassi / BSW automation
    ((∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
        (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ max (π.width + 1) (cnfMaxLen cnf)) ∧
        (∃ π_pc : PCProof F (cnf.map (clausePoly F)),
          π_pc.deg ≤ max (π.width + 1) (cnfMaxLen cnf)) ∧
        ((∀ c ∈ cnf, c.Nodup) →
          (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ π.width + 1) ∧
          (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ π.width + 1))) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) (π : PCRProof F cnf),
        let dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
        ∃ π' : PCRProof F cnf,
          ceiPCRSizeAutomate F cnf dStar = some π' ∧
          π'.deg ≤ dStar ∧
          ceiPCRSizeAutomateSteps F cnf dStar ≤
            (dStar + 1) * ceiSingleDegOpBound (2 * n) (cnf.length + n) dStar) ∧
      (∀ {n : Nat} (F : CNF n) (t : TreeResProof F),
        ∃ π : TreeResProof F,
          PNP.TreeResBeamePitassiAutomator.beamePitassiAutomate F (Nat.clog 2 t.tree.size) =
            some π ∧
          π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
          PNP.TreeResBeamePitassiAutomator.beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
            (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1)) ∧
      (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
        let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
        ∃ π' : DAGResProof F,
          PNP.BSWWidthBoundedResAutomator.bswWidthAutomate F wStar = some π' ∧
          π'.width ≤ wStar ∧
          π'.size ≤ (2 * n + 1) ^ (wStar + 1) ∧
          PNP.BSWWidthBoundedResAutomator.bswWidthAutomateSteps F wStar ≤
            (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4))) ∧
    -- Pillar 3: Dynamic CEI vs. static AlgNS_F & AlgNS_F ⊊_p PC_F ≤_p PCR_F
    ((∀ (F : Type) [Field F] [DecidableEq F] (n : Nat), 1 ≤ n →
        (∃ π : PCProof F ((chainIndCNF n).map (clausePoly F)),
          ceiGroebnerSearchCNF F (chainIndCNF n) 2 = some π ∧ π.deg ≤ 2) ∧
        (∀ π_ns : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
          Nat.log 2 n + 1 ≤ π_ns.deg)) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (h : Nat) (hh : 1 ≤ h),
        (∃ π : PCProof F ((pyrLiftCNF h hh).map (clausePoly F)),
          ceiGroebnerSearchCNF F (pyrLiftCNF h hh) 6 = some π ∧ π.deg ≤ 6) ∧
        (∀ π_ns : AlgNSRefutation F ((pyrLiftCNF h hh).map (clausePoly F)),
          h ≤ π_ns.deg ∧ 2 ^ ((h - 3) / 3) ≤ π_ns.size)) ∧
      (∀ (F : Type) [Field F],
        PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
        ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
        ¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F))) ∧
    -- Pillar 4: Universal expander defeat of CEI & prime-characteristic dichotomy
    ((∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
        (universalExpanderKCNF n).Unsatisfiable ∧
        cnfWidth (universalExpanderKCNF n) ≤ 17 ∧
        (∀ (F : Type) [Field F] [DecidableEq F] (d : Nat), d ≤ n / C →
          ceiGroebnerSearchPCR F (universalExpanderKCNF n) d = none ∧
          ceiPCRSizeAutomate F (universalExpanderKCNF n) d = none) ∧
        (∀ (F : Type) [Field F] (π : PCRProof F (universalExpanderKCNF n)),
          n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
      (∀ {n : Nat}, 240500000 ≤ n →
        (∀ (F : Type) [Field F] [DecidableEq F], (2 : F) ≠ 0 →
          ∀ d : Nat, d < (n / 604) / 3 - 1 →
            ceiGroebnerSearchPCR F (expanderMod2CNF n) d = none ∧
            ceiPCRSizeAutomate F (expanderMod2CNF n) d = none) ∧
        (∀ (F : Type) [Field F] [DecidableEq F], (3 : F) ≠ 0 →
          ∀ d : Nat, d < (n / 604) / 3 - 1 →
            ceiGroebnerSearchPCR F (expanderMod3CNF n) d = none ∧
            ceiPCRSizeAutomate F (expanderMod3CNF n) d = none)) ∧
      PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3))) ∧
    -- Pillar 5: Strong automatability NP-hardness wall
    ((Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
      (∀ k : Nat, 1 ≤ k → Automatable (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) ∧
      (Automatable PNP.CuttingPlanesVerifierCore.cpVerifier → InP satWord) ∧
      (Automatable PNP.AlgebraicProofVerifiers.nsF2Verifier → InP satWord) ∧
      (Automatable PNP.AlgebraicProofVerifiers.pcrF2Verifier → InP satWord)) ∧
    -- Pillar 6: Weak automatability collapse, TreeSA PHP LB, & EF cryptographic barrier
    ((AdmitsPolyFeasibleInterpolation dagResSystem ∧
        AdmitsPolyFeasibleInterpolation (resKSystem 1)) ∧
      (WeaklyAutomatableCNF dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)) ∧
      (∀ k : Nat, 1 ≤ k →
        (WeaklyAutomatableCNF (resKSystem k) ↔ WeaklyAutomatableCNF dagResSystem)) ∧
      (∀ (n : Nat) (T : PNP.SheraliAdamsPHPLowerBound.TreeSAProof (phpCNF n)),
        2 ^ (n - 1) ≤ T.size) ∧
      (PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
            PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
        ∀ V : CookReckhowVerifier, SimulatesEF V →
          ¬ WeaklyAutomatable V ∧ ¬ Automatable V)) := by
  obtain ⟨hP1, hP2_sim, hP2_cei, hP2_res⟩ := cei_and_resolution_positive_automation_atlas
  obtain ⟨hDyn_ci, hDyn_pyr, hDyn_hier⟩ := cei_dynamic_vs_static_ns_automation_atlas
  obtain ⟨C, hC, hExp⟩ := expander_kcnf_defeats_cei_groebner
  obtain ⟨hChar, _, _, hIncomp⟩ := cei_characteristic_sensitivity_on_expanders
  obtain ⟨hW_interp, _, hW_ab, _, _⟩ := weak_vs_strong_automatability_grand_atlas
  obtain ⟨hSA_lb, hEF_lb⟩ := semialgebraic_and_cryptographic_barriers
  refine ⟨hP1,
    ⟨hP2_sim, fun F _ _ _ cnf => (hP2_cei F cnf).1, hP2_res.1, hP2_res.2⟩,
    ⟨fun F _ _ n hn =>
        let ⟨⟨π, hs, hd, _, _⟩, hlb⟩ := hDyn_ci F n hn
        ⟨⟨π, hs, hd⟩, hlb⟩,
      fun F _ _ h hh =>
        let ⟨⟨π, hs, hd, _, _⟩, hlb⟩ := hDyn_pyr F h hh
        ⟨⟨π, hs, hd⟩, hlb⟩,
      fun F _ =>
        let ⟨h1, _, _, h4, h5⟩ := hDyn_hier F
        ⟨h1, h4, h5⟩⟩,
    ⟨⟨C, hC, fun n hn =>
        let ⟨hu, hcw, _, _, hnone, hpcr, _⟩ := hExp n hn
        ⟨hu, hcw, hnone, hpcr⟩⟩,
      hChar, hIncomp.1⟩,
    automatability_np_hardness_wall,
    ⟨hW_interp, hW_ab.1, hW_ab.2.1, hSA_lb, hEF_lb⟩⟩

end GrandAtlas

end PNP.AlgebraicProofAutomationAtlas
