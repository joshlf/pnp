/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CLV18SpikedBlockTreeCore
import PNP.CLV18VPCompleteHomomTheorem
import PNP.CLV18VBPAndVNPCompleteHomomTheorem
import PNP.KPRHomomorphismSeparationsCore
import PNP.KPRTernaryTreeSeparationCore
import PNP.BCC25BoundedDepthHierarchyAtlas
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis

/-!
# Algebraic Homomorphism Polynomial Completeness Atlas (`CLV18`)

This top-level atlas integrates the three `CLV18` mechanization modules—with zero direct
Mathlib imports and zero dependence on `OracleRAM`—for Prasad Chaugule, Nutan Limaye,
and Aditya Varre (*Variants of Homomorphism Polynomials Complete for Algebraic Complexity Classes*,
*ECCC TR18-135*, `https://eccc.weizmann.ac.il/report/2018/135/`; *COCOON 2019*,
`doi:10.1007/978-3-030-26176-4_8`; *ACM ToCT* 13(4) `doi:10.1145/3470858`), bridging them to
monotone homomorphism separations (`KPR`, `BCC25`), physical clocked `BinaryMachine` search
complexity (`HeytingFPBinaryBridge`), and all four meta-mathematical complexity barriers:

1. **Complete `CLV18` Algebraic Completeness Suite
   (`clv18_complete_homomorphism_atlas`, Peano-Free):**
   Establishes Theorems 11 & 21 (`VP`-completeness of undirected `IH` and directed `DH = IDH`),
   Theorems 25 & 26 (`VNP`-membership, `p`-projection bi-equivalence `≡_p permanentFamily R`,
   and conditional `VNP`-completeness of `IH` and `DH = IDH`), Theorems 28 & 29
   (`VBP`-completeness and `≡_p immFamily R` of undirected `IH` with `k₁ ≠ k₂ ≥ 3` and directed
   `DH = IDH`), and Remark 31 (`VF`-completeness of width-3 `IH`, `DH`, and `IDH`) over every
   commutative ring `[CommRing R]` (`[CLV18-E2]`, zero black-box assumptions, zero Baur–Strassen).
2. **Concrete Finite Witnesses & `[CLV18-E1, E7, E8]` Repairs
   (`clv18_errata_and_concrete_witnesses`, Peano-Free):**
   Packages kernel-checked finite witnesses for the `(3,9,15)` and `(5,9,9)` naive odd-cycle
   collisions (`45 = 45`) vs. global injectivity of `repairedCycleLen` (`[CLV18-E1]`), exact
   multi-layer `MAT`/`MBT`/`MATd`/`MBTd` vertex counts (`h = 0, 1`, `s = 1, 2`), the
   `MATd 0 → MBTd 0 1` rotation refutation of naive `m = 1` directed patterns (`[CLV18-E7]`),
   and Footnote-4 layer sizes `atLayerSize` alongside general polynomial bounds (`[CLV18-E8]`).
3. **Monotone Homomorphism Separations, Physical Clocked `FP`, & Peano-Free Four Barriers
   (`clv18_monotone_barriers_and_heyting_bridge`, Peano-Free):**
   Contrasts non-monotone `CLV18` algebraic completeness against the strict KPR monotone
   hierarchy (`mVF ⊊ mVBP ⊊ mVP ⊆ VP`), BCC '25 bounded-depth monotone repairs (`[BCC25-E1..E3]`),
   the Peano-free four barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
   `PichVTC0AndVNC1Unprovability`), and the clocked `Type 0` `BMPolyTimeFn ↔ CorePolyTimeFn`
   Heyting refutation lattice (`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`).
4. **Isolated Arithmetic-Consistency Capstone
   (`clv18_homomorphism_completeness_and_barrier_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the final
   synthesis theorem uniting `CLV18`, `KPR`, `BCC25`, physical clocked `BinaryMachine` search, and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.CLV18HomomorphismCompletenessAtlas

open PNP.CLV18SpikedBlockTreeCore
open PNP.CLV18VPCompleteHomomTheorem
open PNP.CLV18VBPAndVNPCompleteHomomTheorem

/-! ## Section 1: Complete `CLV18` Algebraic Completeness Atlas (Peano-Free) -/

/-- **Complete `CLV18` Homomorphism Completeness Suite Over Arbitrary `[CommRing R]` (Peano-Free):**
Bundles Theorems 11, 21 (`VP`), 25, 26 (`VNP` / `Perm`), 28, 29 (`VBP` / `IMM`), and Remark 31
(`VF`) across undirected `IH` and directed `DH = IDH` homomorphism polynomial families over every
commutative ring `R`. -/
theorem clv18_complete_homomorphism_atlas (R : Type) [CommRing R] :
    -- (1) Theorems 11 & 21 (`VP`-completeness of undirected `IH` and directed `DH = IDH`):
    (IsVPComplete R (clv18VPIHFamily R) ∧
      clv18VPDHFamily R = clv18VPIDHFamily R ∧
      IsVPComplete R (clv18VPDHFamily R) ∧
      IsVPComplete R (clv18VPIDHFamily R)) ∧
    -- (2) Theorem 25 (`VNP`-membership, scaffolded `Perm` identity, & `≡_p Perm` for undirected `IH`):
    ((∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (y : Fin ((clv18VNPIHFamily R).numVars n) → S),
        ∃ (α : S) (z : Fin ((PNP.IdealProofSystem.permanentFamily R).numVars n) → S),
          (clv18VNPIHFamily R).evalHom ι n y =
            α * (PNP.IdealProofSystem.permanentFamily R).evalHom ι n z) ∧
      PNP.IdealProofSystem.InVNP R (clv18VNPIHFamily R) ∧
      IsPPolyEquiv R (clv18VNPIHFamily R) (PNP.IdealProofSystem.permanentFamily R) ∧
      (IsVNPHard R (PNP.IdealProofSystem.permanentFamily R) →
        IsVNPComplete R (clv18VNPIHFamily R))) ∧
    -- (3) Theorem 26 (`VNP` directed `DH = IDH`, scaffolded `Perm` identity, & `≡_p Perm`):
    (clv18VNPDHFamily R = clv18VNPIDHFamily R ∧
      (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (y : Fin ((clv18VNPDHFamily R).numVars n) → S),
        ∃ (α : S) (z : Fin ((PNP.IdealProofSystem.permanentFamily R).numVars n) → S),
          (clv18VNPDHFamily R).evalHom ι n y =
            α * (PNP.IdealProofSystem.permanentFamily R).evalHom ι n z) ∧
      PNP.IdealProofSystem.InVNP R (clv18VNPDHFamily R) ∧
      IsPPolyEquiv R (clv18VNPDHFamily R) (PNP.IdealProofSystem.permanentFamily R) ∧
      (IsVNPHard R (PNP.IdealProofSystem.permanentFamily R) →
        IsVNPComplete R (clv18VNPDHFamily R))) ∧
    -- (4) Theorems 28 & 29 (`VBP`-completeness & `≡_p IMM` for undirected `IH` and directed `DH = IDH`):
    ((∀ {k₁ k₂ : Nat}, 3 ≤ k₁ → k₁ % 2 = 1 → 3 ≤ k₂ → k₂ % 2 = 1 → k₁ ≠ k₂ →
        IsPPolyEquiv R (clv18VBPIHFamily R k₁ k₂) (PNP.CM14Depth3IMMNWLowerBound.immFamily R) ∧
        IsVBPComplete R (clv18VBPIHFamily R k₁ k₂)) ∧
      clv18VBPDHFamily R = clv18VBPIDHFamily R ∧
      IsPPolyEquiv R (clv18VBPDHFamily R) (PNP.CM14Depth3IMMNWLowerBound.immFamily R) ∧
      IsVBPComplete R (clv18VBPDHFamily R) ∧
      IsVBPComplete R (clv18VBPIDHFamily R)) ∧
    -- (5) Remark 31 (`VF`-completeness of width-3 `IH`, `DH`, and `IDH`):
    (∀ {k₁ k₂ : Nat}, 3 ≤ k₁ → k₁ % 2 = 1 → 3 ≤ k₂ → k₂ % 2 = 1 → k₁ ≠ k₂ →
      clv18VFDHFamily R = clv18VFIDHFamily R ∧
      IsVFComplete R (clv18VFDHFamily R) ∧
      IsVFComplete R (clv18VFIDHFamily R) ∧
      IsVFComplete R (clv18VFIHFamily R k₁ k₂)) := by
  have h11 := clv18_theorem11_vp_complete_ih R
  have h21 := clv18_theorem21_vp_complete_dh_idh R
  have h25 := clv18_theorem25_vnp_ih R
  have h26 := clv18_theorem26_vnp_dh_idh R
  have h29 := clv18_theorem29_vbp_complete_dh_idh R
  refine ⟨⟨h11, h21⟩, ⟨fun ι n y => ⟨_, _, h25.1 ι n y⟩, h25.2⟩,
    ⟨h26.1, fun ι n y => ⟨_, _, h26.2.2.1 ι n y⟩, h26.2.2.2⟩,
    ⟨fun hk1_3 hk1_odd hk2_3 hk2_odd hk_ne =>
        clv18_theorem28_vbp_complete_ih R hk1_3 hk1_odd hk2_3 hk2_odd hk_ne, h29⟩,
    fun hk1_3 hk1_odd hk2_3 hk2_odd hk_ne =>
      clv18_remark31_vf_complete_ih_dh_idh R hk1_3 hk1_odd hk2_3 hk2_odd hk_ne⟩

/-! ## Section 2: Concrete Finite Witnesses & `[CLV18-E1, E7, E8]` Repairs (Peano-Free) -/

/-- **Concrete Finite Witnesses & Published-Proof Errata Repairs (`[CLV18-E1, E7, E8]`, Peano-Free):**
Verifies kernel-checked finite values and general structural repairs:
1. `[CLV18-E1]` Concrete `(3,9,15)` and `(5,9,9)` naive cycle-length collisions (`45 = 45`),
   global odd-cycle injectivity (`repairedCycleLen_inj`), and small-cycle `decide` values;
2. `[CLV18-E7]` Concrete directed `m = 1` rotation refutation on `MATd 0 → MBTd 0 1` (`≥ 5`
   distinct injective directed homomorphisms) alongside concrete `MAT`/`MBT`/`MATd`/`MBTd` vertex
   counts across `(h = 0, 1)` and `(s = 1, 2)`;
3. `[CLV18-E8]` Footnote-4 layer sizes `atLayerSize` via `decide` and general polynomial vertex
   upper bounds for arbitrary `(h, s)`. -/
theorem clv18_errata_and_concrete_witnesses :
    -- (1) [CLV18-E1] Concrete odd-cycle collisions & global injectivity of `repairedCycleLen`:
    ((naiveCLV18CycleLen 9 15 3 true = 45 ∧ naiveCLV18CycleLen 9 15 5 false = 45) ∧
      (naiveCLV18CycleLen 5 9 5 true = 45 ∧ naiveCLV18CycleLen 5 9 9 false = 45) ∧
      (∀ {j₁ j₂ : Nat}, j₁ % 2 = 0 → j₂ % 2 = 0 → ∀ {r₁ r₂ : Bool},
        (j₁ = 0 → r₁ = false) → (j₂ = 0 → r₂ = false) →
        repairedCycleLen j₁ r₁ = repairedCycleLen j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂) ∧
      repairedCycleLen 0 false = 3 ∧ repairedCycleLen 2 false = 5 ∧ repairedCycleLen 2 true = 7 ∧
      repairedCycleLen 4 false = 9 ∧ repairedCycleLen 4 true = 11) ∧
    -- (2) [CLV18-E7] Directed `m = 1` rotation refutation & multi-layer block-tree vertex counts:
    ((5 ≤ (injDirHomList (MATd 0) (MBTd 0 1)).length ∧
        5 ≤ (dirHomList (MATd 0) (MBTd 0 1)).length) ∧
      (MAT 0).numV = 4 ∧ (MBT 1 1).numV = 19 ∧ (MBT 1 2).numV = 34 ∧
      (MATd 0).numV = 5 ∧ (MBTd 1 1).numV = 36 ∧ (MBTd 1 2).numV = 67) ∧
    -- (3) [CLV18-E8] Footnote-4 layer sizes & general polynomial vertex bounds:
    ((atLayerSize 0 = 1 ∧ atLayerSize 1 = 1 ∧ atLayerSize 2 = 2 ∧
        atLayerSize 3 = 2 ∧ atLayerSize 4 = 4 ∧ atLayerSize 5 = 4) ∧
      (∀ h s : Nat, (MBT h s).numV ≤ (2 * h + 1) * 2 ^ h * max 1 s * (4 * h + 4)) ∧
      (∀ h s : Nat, (MBTd h s).numV ≤ (2 * h + 1) * 2 ^ h * max 1 s * 13)) := by
  have he1 := clv18_e1_odd_cycle_3_9_15_collision
  have he7 := clv18_e7_m1_directed_rotation_refutation
  refine ⟨⟨he1.1, he1.2.1, he1.2.2, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨he7, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
      mbtVertList_length_le, mbtdVertList_length_le⟩⟩

/-! ## Section 3: Monotone Hierarchy, Physical Clocked `FP`, & Peano-Free Barriers -/

/-- **Monotone Homomorphism Separations, Physical Clocked `FP`, & Peano-Free Four Barriers:**
Bridges `CLV18` directly (with zero `Peano` consistency hypothesis and zero `OracleRAM`) to:
1. `KPR` strict monotone hierarchy `mVF ⊊ mVBP ⊊ mVP ⊆ VP` (`kpr_monotone_hierarchy_separations`);
2. `BCC25` published proof repairs `[BCC25-E1..E3]` (`85` vs `53`, `121` vs `94`, `364` vs `283`)
   and the Peano-free relativization, algebrization, natural-proofs, constructive-separation,
   and `V⁰` unprovability barriers (`bcc25_peano_free_homomorphism_and_four_barriers_bridge`);
3. Clocked `Type 0` `BinaryMachine` `BMPolyTimeFn ↔ CorePolyTimeFn` equivalence and the physical
   Heyting refutation lattice (`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`). -/
theorem clv18_monotone_barriers_and_heyting_bridge :
    -- (1) KPR strict monotone homomorphism hierarchy (`mVF ⊊ mVBP ⊊ mVP ⊆ VP`):
    ((∀ F : PNP.MonotoneAlgebraicCore.PolyFamily,
        PNP.MonotoneHomomorphismHierarchyCore.InMVF F →
          PNP.MonotoneHomomorphismHierarchyCore.InMVBP F) ∧
      (∀ F : PNP.MonotoneAlgebraicCore.PolyFamily,
        PNP.MonotoneHomomorphismHierarchyCore.InMVBP F →
          PNP.MonotoneAlgebraicCore.InMVP F) ∧
      (∀ F : PNP.MonotoneAlgebraicCore.PolyFamily,
        PNP.MonotoneAlgebraicCore.InMVP F →
          PNP.MonotoneAlgebraicCore.InVP F) ∧
      (PNP.MonotoneHomomorphismHierarchyCore.InMVBP
          PNP.KPRHomomorphismSeparationsCore.lhomPathFamily ∧
        ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVF
            PNP.KPRHomomorphismSeparationsCore.lhomPathFamily) ∧
      (PNP.MonotoneAlgebraicCore.InMVP
          PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily ∧
        ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVBP
            PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily)) ∧
    -- (2) BCC '25 `[BCC25-E1..E3]` witnesses & Peano-free four-barrier bridge:
    (((PNP.BCC25BoundedTreewidthAndPathwidthCore.fullDaryTree 4 4).numV = 85 ∧
        (PNP.BCC25BoundedTreewidthAndPathwidthCore.pendant2Tree 4 2).numV = 53 ∧
        (PNP.BCC25BoundedTreewidthAndPathwidthCore.fullDaryTree 3 5).numV = 121 ∧
        (PNP.BCC25BoundedTreewidthAndPathwidthCore.pendant2Tree 3 3).numV = 94 ∧
        (PNP.BCC25BoundedTreewidthAndPathwidthCore.fullDaryTree 3 6).numV = 364 ∧
        (PNP.BCC25BoundedTreewidthAndPathwidthCore.pendant2Tree 3 4).numV = 283) ∧
      ((∀ L : List Bool → Bool,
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
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm
            (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) ∧
    -- (3) Clocked `Type 0` `BMPolyTimeFn ↔ CorePolyTimeFn` & Heyting refutation lattice:
    ((∀ f : PNP.BinaryMachine.Word → PNP.BinaryMachine.Word,
        PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
      (∀ I J K : PNP.HeytingFPBinaryBridge.BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) ∧
      (∀ (R : PNP.HeytingRefutationLattice.SearchProblem)
          (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem)
          (T : PNP.HeytingRefutationLattice.SearchProblem),
        PNP.HeytingFPBinaryBridge.BMPolyReduces
            (PNP.HeytingRefutationLattice.searchMeet R S.toSearchProblem) T ↔
          ∃ d : Nat, PNP.HeytingFPBinaryBridge.BMPolyReduces R
            (PNP.HeytingFPBinaryBridge.bmSearchImplDeg d S.toSearchProblem T)) ∧
      (∀ (R : PNP.HeytingRefutationLattice.SearchProblem)
          (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.BMPolyReduces R S.toSearchProblem →
        PNP.HeytingFPBinaryBridge.BMPolyReduces R
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem) →
        PNP.HeytingFPBinaryBridge.InBMFP R) ∧
      (∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d m : Nat),
        (∃ a : PNP.BinaryMachine.Word, a.length ≤ 3 * (m + 1) ^ 2 ∧
          ∀ x : PNP.BinaryMachine.Word, x.length = m →
            S.rel x (PNP.HeytingFPBinaryBridge.bmUnivCombiner S d a x)) ∨
        ∃ a' : PNP.BinaryMachine.Word, a'.length ≤ 3 * (m + 1) ^ 2 ∧
          ∀ M : PNP.BinaryMachine.Word, M.length = m →
            (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem).rel M
              (PNP.HeytingFPBinaryBridge.bmUnivRefuter S d a' M)) ∧
      (∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.InBMFPPolyIO S.toSearchProblem ∨
        PNP.HeytingFPBinaryBridge.InBMFPPolyAE
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem)) ∧
      (∀ φ : FFL.Propositional.Formula Nat,
        (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ →
        ∀ ρ : Nat → PNP.HeytingRefutationLattice.SearchProblem,
          PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch φ ρ = ⊤) ∧
      (PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0))
        (fun _ => PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ≠ ⊤) ∧
      (PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch
        (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
        (fun _ => PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ≠ ⊤) ∧
      (¬ PNP.HeytingFPBinaryBridge.InBMFP PNP.HeytingRefutationLattice.diagSearch.toSearchProblem ∧
        ∀ d : Nat, ¬ PNP.HeytingFPBinaryBridge.InBMFP
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d
            PNP.HeytingRefutationLattice.diagSearch.toSearchProblem))) := by
  have hkpr := PNP.KPRTernaryTreeSeparationCore.kpr_monotone_hierarchy_separations
  have hbw := PNP.BCC25BoundedDepthHierarchyAtlas.bcc25_published_proof_repairs_and_concrete_witnesses
  have hbf := PNP.BCC25BoundedDepthHierarchyAtlas.bcc25_peano_free_homomorphism_and_four_barriers_bridge
  have hbm := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  refine ⟨hkpr, ⟨⟨hbw.1.1.1, hbw.1.1.2.1, hbw.1.2.1.1, hbw.1.2.1.2.1, hbw.1.2.2.1.1, hbw.1.2.2.1.2.1⟩,
      hbf.2.1.1, hbf.2.1.2, hbf.2.2.1.1, hbf.2.2.1.2.1, hbf.2.2.1.2.2, hbf.2.2.2⟩, hbm⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **`CLV18` Homomorphism Completeness, Monotone Separations, & Four-Barrier Capstone
(Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates Peano arithmetic consistency exclusively to this final capstone theorem, uniting:
1. All seven `CLV18` completeness and bi-equivalence theorems over every `[CommRing R]`;
2. All `[CLV18-E1, E7, E8]` concrete witnesses and repairs;
3. Strict `KPR` separations (`mVF ⊊ mVBP ⊊ mVP ⊆ VP`) and `BCC25` monotone bounded-depth
   homomorphism Theorem 1 & Repaired Theorem 3;
4. Physical clocked `Type 0` `BMPolyTimeFn` equivalence and Heyting refutation lattice;
5. `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under isolated `Peano`. -/
theorem clv18_homomorphism_completeness_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Full `CLV18` algebraic homomorphism completeness suite over every `[CommRing R]`:
    (∀ (R : Type) [CommRing R],
      (IsVPComplete R (clv18VPIHFamily R) ∧
        clv18VPDHFamily R = clv18VPIDHFamily R ∧
        IsVPComplete R (clv18VPDHFamily R) ∧
        IsVPComplete R (clv18VPIDHFamily R)) ∧
      (PNP.IdealProofSystem.InVNP R (clv18VNPIHFamily R) ∧
        IsPPolyEquiv R (clv18VNPIHFamily R) (PNP.IdealProofSystem.permanentFamily R) ∧
        (IsVNPHard R (PNP.IdealProofSystem.permanentFamily R) →
          IsVNPComplete R (clv18VNPIHFamily R))) ∧
      (clv18VNPDHFamily R = clv18VNPIDHFamily R ∧
        PNP.IdealProofSystem.InVNP R (clv18VNPDHFamily R) ∧
        IsPPolyEquiv R (clv18VNPDHFamily R) (PNP.IdealProofSystem.permanentFamily R) ∧
        (IsVNPHard R (PNP.IdealProofSystem.permanentFamily R) →
          IsVNPComplete R (clv18VNPDHFamily R))) ∧
      ((∀ {k₁ k₂ : Nat}, 3 ≤ k₁ → k₁ % 2 = 1 → 3 ≤ k₂ → k₂ % 2 = 1 → k₁ ≠ k₂ →
          IsPPolyEquiv R (clv18VBPIHFamily R k₁ k₂) (PNP.CM14Depth3IMMNWLowerBound.immFamily R) ∧
          IsVBPComplete R (clv18VBPIHFamily R k₁ k₂)) ∧
        clv18VBPDHFamily R = clv18VBPIDHFamily R ∧
        IsPPolyEquiv R (clv18VBPDHFamily R) (PNP.CM14Depth3IMMNWLowerBound.immFamily R) ∧
        IsVBPComplete R (clv18VBPDHFamily R) ∧
        IsVBPComplete R (clv18VBPIDHFamily R)) ∧
      (∀ {k₁ k₂ : Nat}, 3 ≤ k₁ → k₁ % 2 = 1 → 3 ≤ k₂ → k₂ % 2 = 1 → k₁ ≠ k₂ →
        clv18VFDHFamily R = clv18VFIDHFamily R ∧
        IsVFComplete R (clv18VFDHFamily R) ∧
        IsVFComplete R (clv18VFIDHFamily R) ∧
        IsVFComplete R (clv18VFIHFamily R k₁ k₂))) ∧
    -- (2) `[CLV18-E1, E7, E8]` collisions, directed `m = 1` rotation witness, & graph bounds:
    ((naiveCLV18CycleLen 9 15 3 true = 45 ∧ naiveCLV18CycleLen 9 15 5 false = 45) ∧
      (5 ≤ (injDirHomList (MATd 0) (MBTd 0 1)).length ∧
        5 ≤ (dirHomList (MATd 0) (MBTd 0 1)).length) ∧
      ((MAT 0).numV = 4 ∧ (MBT 1 1).numV = 19 ∧ (MATd 0).numV = 5 ∧ (MBTd 1 1).numV = 36)) ∧
    -- (3) KPR monotone hierarchy separations (`mVF ⊊ mVBP ⊊ mVP ⊆ VP`):
    ((PNP.MonotoneHomomorphismHierarchyCore.InMVBP
          PNP.KPRHomomorphismSeparationsCore.lhomPathFamily ∧
        ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVF
            PNP.KPRHomomorphismSeparationsCore.lhomPathFamily) ∧
      (PNP.MonotoneAlgebraicCore.InMVP
          PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily ∧
        ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVBP
            PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily)) ∧
    -- (4) Clocked `Type 0` `BMPolyTimeFn` equivalence & Heyting `LEM`/Peirce refutation:
    ((∀ f : PNP.BinaryMachine.Word → PNP.BinaryMachine.Word,
        PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
      (PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0))
        (fun _ => PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ≠ ⊤) ∧
      (¬ PNP.HeytingFPBinaryBridge.InBMFP PNP.HeytingRefutationLattice.diagSearch.toSearchProblem)) ∧
    -- (5) `BCC25` Theorem 1 & Repaired Theorem 3 + `GrandBarrierSynthesis` four-barrier capstone:
    ((∀ (H : PNP.MonotoneHomomorphismHierarchyCore.PatternGraph) {Δ n : Nat},
        1 ≤ Δ → 0 < n → 1 ≤ PNP.BCC25BoundedTreewidthAndPathwidthCore.ptwDelta H Δ →
        (∃ C : PNP.BCC25MonotoneBoundedDepthHomCore.BDMonoCirc
              (PNP.KPRHomomorphismSeparationsCore.lhomNumVars H n),
          C.WellFormed ∧ C.prodDepth ≤ Δ ∧
          C.totalSize ≤
            (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) *
              n ^ (PNP.BCC25BoundedTreewidthAndPathwidthCore.ptwDelta H Δ + 1) ∧
          ∀ x : Fin (PNP.KPRHomomorphismSeparationsCore.lhomNumVars H n) → Nat,
            C.eval x = PNP.BCC25MonotoneBoundedDepthHomCore.colSubEval H n x) ∧
        (∀ C : PNP.BCC25MonotoneBoundedDepthHomCore.BDMonoCirc
              (PNP.KPRHomomorphismSeparationsCore.lhomNumVars H n),
          C.WellFormed → C.prodDepth ≤ Δ →
          (∀ x : Fin (PNP.KPRHomomorphismSeparationsCore.lhomNumVars H n) → Nat,
            C.eval x = PNP.BCC25MonotoneBoundedDepthHomCore.colSubEval H n x) →
          n ^ (PNP.BCC25BoundedTreewidthAndPathwidthCore.ptwDelta H Δ + 1) ≤ C.mulGateCount ∧
          n ^ (PNP.BCC25BoundedTreewidthAndPathwidthCore.ptwDelta H Δ + 1) ≤ C.totalSize)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  obtain ⟨hw1, ⟨he7, hmat0, hmbt11, _, hmatd0, hmbtd11, _⟩, _⟩ := clv18_errata_and_concrete_witnesses
  obtain ⟨⟨-, -, -, hkpr_path, hkpr_tree⟩, -, ⟨hbm_eq, -, -, -, -, -, -, hbm_lem, -, hbm_diag, -⟩⟩ :=
    clv18_monotone_barriers_and_heyting_bridge
  have hb := PNP.BCC25BoundedDepthHierarchyAtlas.bcc25_monotone_bounded_depth_and_barrier_capstone
  refine ⟨fun R _ =>
      let ⟨hvp, ⟨_, hvnp1⟩, ⟨hdh, _, hvnp2⟩, hvbp, hvf⟩ := clv18_complete_homomorphism_atlas R
      ⟨hvp, hvnp1, ⟨hdh, hvnp2⟩, hvbp, hvf⟩,
    ⟨hw1.1, he7, hmat0, hmbt11, hmatd0, hmbtd11⟩,
    ⟨hkpr_path, hkpr_tree⟩,
    ⟨hbm_eq, hbm_lem, hbm_diag⟩,
    ⟨hb.1.1, hb.2⟩⟩

end PNP.CLV18HomomorphismCompletenessAtlas
