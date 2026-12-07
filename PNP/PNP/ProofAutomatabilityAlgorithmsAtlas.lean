/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeResBeamePitassiAutomator
import PNP.BSWWidthBoundedResAutomator
import PNP.AlekhnovichRazborovWPHardness
import PNP.ResolutionAutomatabilityHardness
import PNP.ResKAutomatabilityHardness
import PNP.CuttingPlanesAutomatabilityHardness
import PNP.AlgebraicAutomatabilityHardness
import PNP.SoSAndSheraliAdamsAtlas
import PNP.EFAutomatabilityBarrier

/-!
# Proof Automatability: Algorithms versus Hardness Atlas

This module assembles the positive automation algorithms and the hardness theorems for proof
search across the propositional proof-system hierarchy into a single machine-checked atlas,
`proof_automatability_algorithms_vs_hardness_atlas`:

1. **Positive algorithms.**
   - Beame–Pitassi (*FOCS 1996*): tree-like resolution is automatable in quasi-polynomial time
     `n ^ {O(log S)}` (`PNP.TreeResBeamePitassiAutomator`).
   - Ben-Sasson–Wigderson (*J. ACM* 2001): DAG-like resolution on `k`-CNFs is automatable in time
     `|F| · n ^ {O(\sqrt{n \log S} + k)}` by width-bounded saturation
     (`PNP.BSWWidthBoundedResAutomator`).
2. **Parameterized hardness.** Alekhnovich–Razborov (*FOCS 2001* / *SIAM J. Comput.* 2008):
   polynomial automatability together with a gap reduction from weighted monotone circuit
   satisfiability places that `W[P]`-complete problem in `FPT`; selector formulas force tree-like
   refutations of size `≥ m ^ k`, and the polynomial-size blown-up pigeonhole formula forces size
   `≥ m ^ ⌊k / 2⌋` (`PNP.AlekhnovichRazborovWPHardness`, `PNP.AlekhnovichRazborovReductionCore`).
   The gap reduction itself is an explicit hypothesis (`PolyGapReducible`). Combined with the
   Beame–Pitassi soundness bound, this forces the Beame–Pitassi budget on selector formulas to
   satisfy `m ^ k ≤ (2n + 2) ^ b` (`beamePitassi_budget_lower_bound_selector`).
3. **`NP`-hardness wall.** Polynomial automatability of DAG-like resolution (Atserias–Müller),
   `Res(k)` (Garlík), Cutting Planes (Göös–Koroth–Mertz–Pitassi), Nullstellensatz and Polynomial
   Calculus with Resolution over `𝔽₂` (de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov) each
   implies `SAT ∈ P`.
4. **Semi-algebraic and cryptographic barriers.** Tree-like Sherali–Adams requires size
   `2 ^ (n - 1)` on the pigeonhole principle, and Extended Frege (and any system simulating it) is
   neither weakly automatable nor automatable under hardness of the canonical disjoint `NP`-pair.

## Prior Art & Attribution

- Paul Beame and Toniann Pitassi (1996), *Simplified and improved resolution lower bounds*.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*.
- Michael Alekhnovich and Alexander A. Razborov (2001/2008), *Resolution is not automatizable
  unless `W[P]` is tractable*.
- Albert Atserias and Moritz Müller (2020), *Automating resolution is `NP`-hard*.
- Michal Garlík (2019), Mika Göös, Sajin Koroth, Ian Mertz and Toniann Pitassi (2020), and
  Susanna F. de Rezende, Mika Göös, Jakob Nordström, Toniann Pitassi, Robert Robere and Dmitry
  Sokolov (2021) for the `Res(k)`, Cutting Planes and algebraic `NP`-hardness results.
- Complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/SizeWidth.lean`)
  and `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`).
-/

set_option autoImplicit false

namespace PNP.ProofAutomatabilityAlgorithmsAtlas

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.TreeResBeamePitassiAutomator
open PNP.BSWWidthBoundedResAutomator
open PNP.AlekhnovichRazborovWPHardness

/-! ## Section 1: Positive Automation Algorithms -/

/-- **Beame–Pitassi quasi-polynomial tree-like automation:** whenever `F` has a tree-like
refutation of size `S`, the automator with budget `b = ⌈log₂ S⌉` returns a tree-like refutation
of size `≤ (2n + 2) ^ b` within `(2n + 2) ^ (2b + 2) · (|F| + 1)` steps. -/
theorem treeRes_quasipoly_automation {n : Nat} (F : CNF n) (t : TreeResProof F) :
    ∃ π : TreeResProof F,
      beamePitassiAutomate F (Nat.clog 2 t.tree.size) = some π ∧
      π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
      beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
        (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1) :=
  (beamePitassi_quasipoly_automates_treeRes F).2 t

/-- **Ben-Sasson–Wigderson sub-exponential DAG-like automation:** whenever `F` has a DAG-like
refutation of size `S`, width-bounded saturation at width
`w⋆ = min (width F + ⌊√(8 n (log₂ S + 1))⌋) (2n)` returns a refutation of width `≤ w⋆` within
`(|F| + 1) · (2n + 2) ^ (2 w⋆ + 4)` steps. -/
theorem dagRes_subexp_automation {n : Nat} (F : CNF n) (π : DAGResProof F) :
    let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
    ∃ π' : DAGResProof F,
      bswWidthAutomate F wStar = some π' ∧
      π'.width ≤ wStar ∧
      π'.size ≤ (2 * n + 1) ^ (wStar + 1) ∧
      bswWidthAutomateSteps F wStar ≤ (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4) :=
  (bsw_subexp_automates_dagRes F).2 π

/-- Every output of either automator certifies unsatisfiability. -/
theorem automator_outputs_certify_unsat {n : Nat} (F : CNF n) :
    (∀ (b : Nat) (π : TreeResProof F), beamePitassiAutomate F b = some π → F.Unsatisfiable) ∧
    (∀ (w : Nat) (π : DAGResProof F), bswWidthAutomate F w = some π → F.Unsatisfiable) :=
  ⟨fun b π h => ((beamePitassi_quasipoly_automates_treeRes F).1 b π h).2.1,
    fun w π h => ((bsw_subexp_automates_dagRes F).1 w π h).2.2.1⟩

/-! ## Section 2: Selector Formulas versus the Beame–Pitassi Budget -/

/-- **Budget lower bound on selector formulas:** if the Beame–Pitassi automator succeeds on the
selector formula `selectorCNF k m` with budget `b`, then `m ^ k ≤ (2 (k m) + 2) ^ b`; hence the
budget must be `Ω(k log m / log (k m))`, matching the `m ^ {Ω(k)}` tree-like size growth used in
the Alekhnovich–Razborov reduction. -/
theorem beamePitassi_budget_lower_bound_selector (k m b : Nat) (π : TreeResProof (selectorCNF k m))
    (h : beamePitassiAutomate (selectorCNF k m) b = some π) :
    m ^ k ≤ (2 * (k * m) + 2) ^ b :=
  Nat.le_trans (selectorCNF_treeRes_size_ge k m π)
    ((beamePitassi_quasipoly_automates_treeRes (selectorCNF k m)).1 b π h).1

/-! ## Section 3: The `NP`-Hardness Wall and Cryptographic Barriers -/

/-- **`NP`-hardness wall:** polynomial automatability of DAG-like resolution, of `Res(k)` for any
`k ≥ 1`, of Cutting Planes, of Nullstellensatz over `𝔽₂`, or of Polynomial Calculus with
Resolution over `𝔽₂` each implies `SAT ∈ P`. -/
theorem automatability_np_hardness_wall :
    (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
    (∀ k : Nat, 1 ≤ k → Automatable (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) ∧
    (Automatable PNP.CuttingPlanesVerifierCore.cpVerifier → InP satWord) ∧
    (Automatable PNP.AlgebraicProofVerifiers.nsF2Verifier → InP satWord) ∧
    (Automatable PNP.AlgebraicProofVerifiers.pcrF2Verifier → InP satWord) :=
  ⟨PNP.ResolutionAutomatabilityHardness.automating_resolution_is_np_hard,
    PNP.ResKAutomatabilityHardness.automating_resK_is_np_hard,
    PNP.CuttingPlanesAutomatabilityHardness.automating_cp_is_np_hard,
    PNP.AlgebraicAutomatabilityHardness.automating_ns_is_np_hard,
    PNP.AlgebraicAutomatabilityHardness.automating_pcr_is_np_hard⟩

/-- **Semi-algebraic and cryptographic barriers:** tree-like Sherali–Adams refutations of the
pigeonhole principle have size `≥ 2 ^ (n - 1)`, and under super-polynomial hardness of the
canonical disjoint `NP`-pair every verifier simulating Extended Frege is neither weakly
automatable nor automatable. -/
theorem semialgebraic_and_cryptographic_barriers :
    (∀ (n : Nat) (T : PNP.SheraliAdamsPHPLowerBound.TreeSAProof (phpCNF n)), 2 ^ (n - 1) ≤ T.size) ∧
    (PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
          PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
      ∀ V : CookReckhowVerifier, SimulatesEF V → ¬ WeaklyAutomatable V ∧ ¬ Automatable V) :=
  ⟨fun n T => ((PNP.SoSAndSheraliAdamsAtlas.treesa_strictly_weaker_than_sa n).2.1 T).2,
    fun hHard _ hSim =>
      PNP.EFAutomatabilityBarrier.ef_not_weaklyAutomatable_of_hard_disjoint_np_pair hHard hSim⟩

/-! ## Section 4: The Atlas -/

/-- **Proof automatability: algorithms versus hardness.**
1. Tree-like resolution is automatable in quasi-polynomial time (Beame–Pitassi).
2. DAG-like resolution is automatable in time `|F| · n ^ {O(\sqrt{n \log S} + k)}`
   (Ben-Sasson–Wigderson).
3. Polynomial automatability plus an Alekhnovich–Razborov gap reduction puts weighted monotone
   circuit satisfiability in `FPT`, and selector formulas force tree-like size `≥ m ^ k`, bounding
   the Beame–Pitassi budget from below; the polynomial-size blown-up pigeonhole formula forces
   tree-like size `≥ m ^ ⌊k / 2⌋`.
4. Polynomial automatability of DAG-like resolution, `Res(k)`, Cutting Planes, Nullstellensatz or
   Polynomial Calculus with Resolution implies `SAT ∈ P`.
5. Tree-like Sherali–Adams is exponentially weak on the pigeonhole principle, and Extended Frege is
   not (weakly) automatable under hardness of the canonical disjoint `NP`-pair. -/
theorem proof_automatability_algorithms_vs_hardness_atlas :
    (∀ {n : Nat} (F : CNF n) (t : TreeResProof F),
      ∃ π : TreeResProof F,
        beamePitassiAutomate F (Nat.clog 2 t.tree.size) = some π ∧
        π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
        beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
          (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1)) ∧
    (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
      let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
      ∃ π' : DAGResProof F,
        bswWidthAutomate F wStar = some π' ∧
        π'.width ≤ wStar ∧
        π'.size ≤ (2 * n + 1) ^ (wStar + 1) ∧
        bswWidthAutomateSteps F wStar ≤ (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4)) ∧
    (∀ V : CookReckhowVerifier, Automatable V →
      PolyGapReducible V (fun x => wmcsatParamLang.lang x = true)
        (fun x => wmcsatParamLang.lang x = false) → InFPT wmcsatParamLang) ∧
    (∀ (k m : Nat) (π : TreeResProof (selectorCNF k m)), m ^ k ≤ π.tree.size) ∧
    (∀ (k m b : Nat) (π : TreeResProof (selectorCNF k m)),
      beamePitassiAutomate (selectorCNF k m) b = some π → m ^ k ≤ (2 * (k * m) + 2) ^ b) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      (AlekhnovichRazborovReductionCore.bphpCNF k m).length ≤
        (k + 1) + (k + 1) * ((k + 1) * (k * (m * m))) ∧
      ∀ t : TreeResProof (AlekhnovichRazborovReductionCore.bphpCNF k m),
        m ^ (k / 2) ≤ t.tree.size) ∧
    (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
    (∀ k : Nat, 1 ≤ k → Automatable (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) ∧
    (Automatable PNP.CuttingPlanesVerifierCore.cpVerifier → InP satWord) ∧
    (Automatable PNP.AlgebraicProofVerifiers.nsF2Verifier → InP satWord) ∧
    (Automatable PNP.AlgebraicProofVerifiers.pcrF2Verifier → InP satWord) ∧
    (∀ (n : Nat) (T : PNP.SheraliAdamsPHPLowerBound.TreeSAProof (phpCNF n)), 2 ^ (n - 1) ≤ T.size) ∧
    (PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
          PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
      ∀ V : CookReckhowVerifier, SimulatesEF V → ¬ WeaklyAutomatable V ∧ ¬ Automatable V) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := automatability_np_hardness_wall
  obtain ⟨h6, h7⟩ := semialgebraic_and_cryptographic_barriers
  exact ⟨fun F t => treeRes_quasipoly_automation F t, fun F π => dagRes_subexp_automation F π,
    fun V hA hR => automating_treeRes_poly_implies_wp_in_fpt V hA hR, selectorCNF_treeRes_size_ge,
    beamePitassi_budget_lower_bound_selector,
    fun k m hk hm => ⟨(ar_amplification_poly_size_superpoly k m hk hm).1,
      (ar_amplification_poly_size_superpoly k m hk hm).2.2⟩, h1, h2, h3, h4, h5, h6, h7⟩

end PNP.ProofAutomatabilityAlgorithmsAtlas
