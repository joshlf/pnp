/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import PNP.PigeonholeTreeResolution
import PNP.FiniteSearch
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.OrderingPrincipleSeparation
import PNP.GraphOrderingPrincipleCore
import PNP.GalesiLauriaPCDegreeOptimalityLB
import PNP.AlgebraicProofCore
import PNP.AlgebraicProofSimulations
import PNP.PCRMultilinearizationCore
import PNP.BoundaryExpanderKCNFCore
import PNP.AlekhnovichRazborovExpanderPC
import PNP.PebblingDAGAndBWCore
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.BlackboardProofSpaceCore
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.AlgebraicPebblingSpaceCore
import PNP.GraphKColoringCNFCore
import PNP.LauriaNordstromColoringGroebnerLB
import PNP.AlgebraicProofAutomationAtlas
import PNP.AlgebraicGraphColoringAtlas
import PNP.AlgebraicProofSpaceTradeoffAtlas
import PNP.PCXORSubstitutionCore
import PNP.FLMNVPCRVsPCSeparation
import PNP.FLMNVOrderingAndPebblingPCLB

/-!
# Polynomial Calculus XOR-Lifting, Separations, and Lower Bounds Grand Atlas

This capstone atlas synthesizes the complete mechanization of Filmus, Lauria, Mikša, Nordström, and
Vinyals (*Towards an Understanding of Polynomial Calculus: New Separations and Lower Bounds*,
*Theory of Computing* **21**(4):1–48, 2025; *ICALP 2013*) across four integrated pillars:

1. **Pillar 1 (`PCXORLiftingCorePackage`, from `PNP.PCXORSubstitutionCore`):**
   - Exact CNF XOR-substitution (`xorSubstCNF`) with satisfiability and unsatisfiability preservation
     (`xorSubst_unsat_iff`).
   - Exact `{0, 1} ↔ {±1}` Fourier basis isomorphism (`boolFourierEquiv`) and exact degree
     equivalence between Boolean `PC_F` and `{±1}` `FourierPC_F` over every `[Field F]` with
     `(2 : F) ≠ 0` (`pc_degree_eq_fourierPC_degree`, `pc_cnf_degree_eq_fourierPC_degree`).
   - Degree pullbacks under XOR-substitution for `PC_F`, `PCR_F`, `FourierPC_F`, and `AlgNS_R`
     (`flmnv_xorSubst_pc_degree_pullback`, `flmnv_xorSubst_pcr_degree_pullback`,
     `flmnv_xorSubst_algNS_degree_pullback`, `flmnv_xor_lifting_degree_lb`).
   - Exact exponential `{±1}`-to-`{0, 1}` monomial-size expansion: `2 ^ |S|` for Fourier monomials,
     `4 ^ |S|` for XOR-lifted Fourier monomials, and `1` (in `PCR`) vs. `2 ^ |vs|` (in `PC`) for
     wide positive clauses (`posClause_pcr_size_eq_one`, `posClause_pc_size_eq_two_pow`).

2. **Pillar 2 (`PCRVsPCAndXORSizeLiftingPackage`, from `PNP.FLMNVPCRVsPCSeparation`):**
   - Full unconditional algebraic proof-system hierarchy and Resolution incomparability over every
     `[Field F]`: `AlgNS_F ⊊_p PC_F ⊊_p PCR_F`, `DAGRes ⊊_p PCR_F`, and `PC_F ⋈_p DAGRes`
     (`algebraic_strict_hierarchy_and_res_incomp`).
   - FLMNV XOR-restriction `PCR` degree-to-monomial-size lifting (`flmnv_xorSubst_pcr_size_lb`,
     `flmnv_xorSubst_pcr_exp_size_lb_of_pc_deg`): degree `> 2 * L` lifts unconditionally to
     `4 ^ L ≤ π.size * 3 ^ L` and `2 ^ (L / 3) ≤ π.size`, breaking the quadratic `d^2 / N`
     Impagliazzo–Pudlák–Sgall barrier.
   - Explicit exponential `PCR_F` monomial-size lower bounds on XOR-lifted graph ordering
     (`MGT(G)[⊕_2]`), boundary-expander linear systems (`expanderMod2[⊕_2]`, `expanderMod3[⊕_2]`,
     `universalExpander[⊕_2]`), and Lauria–Nordström `k`-coloring formulas (`LN(G)[⊕_2]`).

3. **Pillar 3 (`OrderingPebblingCharLiftingPackage`, from `PNP.FLMNVOrderingAndPebblingPCLB`):**
   - Three-formula ordering-principle synthesis across `gtCNF n`, `mgtCNF (explicitMGTGraph n)`,
     and `xorSubstCNF (mgtCNF (explicitMGTGraph n))` (`mgtCNF_and_xorSubst_ordering_synthesis`).
   - Exact clause-set equivalence `pebXorCNF G ↔ xorSubstCNF (pebCNF G)`, linear-size
     constant-degree `PCR_F` refutations, static `Ω(h)` `AlgNS_F` degree lower bounds on pyramid
     XOR-pebbling, and `Ω(h)` `PCR_F` / `NS_F` monomial space lower bounds on tree XOR-pebbling
     (`pebbling_xor_algNS_vs_pcr_and_space_synthesis`).
   - Characteristic-2 collapse (`xorCharTwoHom`, `char_two_xorSubst_algNS_lift`, linear-size
     constant-degree `≤ 16` `AlgNS (ZMod 2)` and poly-size `PC`/`PCR (ZMod 2)` on
     `xorSubstCNF (expanderMod2CNF n)`) contrasted against `char ≠ 2` exponential hardness on the
     same formula and characteristic-independent all-field hardness on
     `xorSubstCNF (universalExpanderKCNF n)` and `xorSubstCNF (mgtCNF (explicitMGTGraph n))`.

4. **Pillar 4 (`CrossAtlasAlgebraicProofPackage`):**
   - Direct integration with the published algebraic proof-complexity atlases:
     - `PNP.AlgebraicProofAutomationAtlas.algebraic_proof_automation_grand_atlas`
       (Clegg–Edmonds–Impagliazzo Gröbner automation, `NP`-hardness wall, and weak automatability),
     - `PNP.AlgebraicGraphColoringAtlas.algebraic_graph_coloring_grand_atlas`
       (Lauria–Nordström `k`-coloring Gröbner degree/size lower bounds and CSP bridge),
     - `PNP.AlgebraicProofSpaceTradeoffAtlas.algebraic_proof_space_tradeoff_grand_atlas`
       (blackboard `PCR_F` and `NS_F` monomial space lower bounds and size–space trade-offs).
-/

namespace PNP.PolynomialCalculusLiftingAtlas

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.FiniteSearch
open PNP.BussFregePHP (PSimulates)
open PNP.SATCertificate (InP satWord)
open PNP.ProofAutomatabilityCore (Automatable)
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.OrderingPrincipleSeparation
open PNP.GraphOrderingPrincipleCore
open PNP.GalesiLauriaPCDegreeOptimalityLB
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.PCRMultilinearizationCore
open PNP.BoundaryExpanderKCNFCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.BCIPPebblingNSVsPCExponentialSep
open PNP.BlackboardProofSpaceCore
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.AlgebraicPebblingSpaceCore
open PNP.GraphKColoringCNFCore
open PNP.LauriaNordstromColoringGroebnerLB
open PNP.AlgebraicProofAutomationAtlas
open PNP.AlgebraicGraphColoringAtlas
open PNP.AlgebraicProofSpaceTradeoffAtlas
open PNP.PCXORSubstitutionCore
open PNP.FLMNVPCRVsPCSeparation
open PNP.FLMNVOrderingAndPebblingPCLB

/-! ## Pillar 1: XOR-Substitution, `{0,1} ↔ {±1}` Fourier Equivalence, and Monomial Blowup -/

/-- Bundled theorem statement for Pillar 1 (XOR-substitution, Fourier degree invariance, degree
pullbacks, and exact `{±1}`-to-`{0, 1}` monomial blowup). -/
structure PCXORLiftingCorePackage : Prop where
  -- XOR-substitution preserves unsatisfiability identically.
  unsat_iff :
    ∀ {n : Nat} (cnf : CNF n), (xorSubstCNF cnf).Unsatisfiable ↔ cnf.Unsatisfiable
  -- Over every `[Field F]` with `(2 : F) ≠ 0`, `PC_F` and `{±1}` `FourierPC_F` have identical
  -- minimum refutation degree on every CNF formula.
  fourier_deg_eq :
    ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {n : Nat} (cnf : CNF n) (d : Nat),
      (∃ π : PCProof F (cnf.map (clausePoly F)), π.deg ≤ d) ↔
      (∃ π : FourierPCProof F (cnf.map (fourierClausePoly F)), π.deg ≤ d)
  -- Over every `[CommRing R]`, `PC_R`, `PCR_R`, and `AlgNS_R` refutations of `xorSubstCNF cnf`
  -- pull back to refutations of `cnf` without increasing degree.
  degree_pullbacks :
    ∀ (R : Type) [CommRing R] [Nontrivial R] {n : Nat} (cnf : CNF n),
      (∀ π : PCProof R ((xorSubstCNF cnf).map (clausePoly R)),
        ∃ π' : PCProof R (cnf.map (clausePoly R)), π'.deg ≤ π.deg) ∧
      (∀ π : PCRProof R (xorSubstCNF cnf),
        ∃ π' : PCProof R (cnf.map (clausePoly R)), π'.deg ≤ π.deg) ∧
      (∀ π : PCRProof R (xorSubstCNF cnf),
        ∃ π' : PCRProof R cnf, π'.deg ≤ π.deg) ∧
      (∀ π : AlgNSRefutation R ((xorSubstCNF cnf).map (clausePoly R)),
        ∃ π' : AlgNSRefutation R (cnf.map (clausePoly R)), π'.deg ≤ π.deg)
  -- Exact `{±1}`-to-`{0, 1}` monomial expansion: `2 ^ |S|` for Fourier monomials, `4 ^ |S|` for
  -- XOR-lifted Fourier monomials, and `1` (in `PCR`) vs. `2 ^ |vs|` (in `PC`) for wide positive
  -- clauses.
  monomial_expansion :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {n : Nat} (S : Finset (Fin n)),
      polySize (fourierToBoolHom F n (fourierMono F S)) = 2 ^ S.card ∧
      polySize (fourierToBoolHom F (2 * n) (xorFourierMono F S)) = 4 ^ S.card) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] {n : Nat} {vs : List (Fin n)},
      vs.Nodup →
        polySize (pcrClausePoly R (posClause vs)) = 1 ∧
        polySize (clausePoly R (posClause vs)) = 2 ^ vs.length)

/-- **Pillar 1 Witness (`pc_xor_lifting_core_pillar`):**
Certified proof of `PCXORLiftingCorePackage` from `PNP.PCXORSubstitutionCore`. -/
theorem pc_xor_lifting_core_pillar : PCXORLiftingCorePackage where
  unsat_iff := xorSubst_unsat_iff
  fourier_deg_eq := fun _ _ h2 {_} cnf d => pc_cnf_degree_eq_fourierPC_degree h2 cnf d
  degree_pullbacks := fun _ _ _ {_} cnf =>
    ⟨fun π => flmnv_xorSubst_pc_degree_pullback π,
     fun π => flmnv_xorSubst_pcr_degree_pullback π,
     fun π => flmnv_xorSubst_pcr_to_pcr_deg_le cnf π,
     fun π => flmnv_xorSubst_algNS_degree_pullback π⟩
  monomial_expansion :=
    ⟨fun _ _ h2 {_} S =>
      ⟨fourier_mono_bool_size_eq_two_pow h2 S, by
        have h := (xor_fourier_mono_bool_size_eq_four_pow h2 S).2
        rw [Nat.pow_mul] at h
        exact h⟩,
     fun _ _ _ {_} vs hnd =>
      ⟨posClause_pcr_size_eq_one vs, posClause_pc_size_eq_two_pow hnd⟩⟩

/-! ## Pillar 2: `PCR_F` vs. `PC_F` Separation, Algebraic Hierarchy, and XOR Size Lifting -/

/-- Bundled theorem statement for Pillar 2 (strict algebraic hierarchy, `PC_F ⋈_p DAGRes`, FLMNV
XOR-restriction degree-to-size lifting breaking the quadratic `d^2 / N` barrier, and explicit
exponential `PCR_F` monomial-size lower bounds). -/
structure PCRVsPCAndXORSizeLiftingPackage : Prop where
  -- Over every `[Field F]`, `AlgNS_F ⊊_p PC_F ⊊_p PCR_F`, `DAGRes ⊊_p PCR_F`, and
  -- `PC_F ⋈_p DAGRes`.
  strict_hierarchy_and_res_incomp :
    ∀ (F : Type) [Field F],
      PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
      PSimulates (pcrCNFSystem F) (pcCNFSystem F) ∧
      ¬ PSimulates (pcCNFSystem F) (pcrCNFSystem F) ∧
      PSimulates (pcrCNFSystem F) dagResSystem ∧
      ¬ PSimulates dagResSystem (pcrCNFSystem F) ∧
      PIncomparable (pcCNFSystem F) dagResSystem
  -- General FLMNV XOR-restriction degree-to-size lifting: `PCR_F` degree `> 2 * L` on `cnf` with
  -- `cnfMaxLen cnf ≤ 2 * L` forces `4 ^ L ≤ π.size * 3 ^ L` and `2 ^ (L / 3) ≤ π.size` on
  -- `xorSubstCNF cnf` over every `[Field F]`.
  xor_size_lifting :
    ∀ (F : Type) [Field F] {n : Nat} (cnf : CNF n) (L : Nat),
      cnfMaxLen cnf ≤ 2 * L →
      (∀ π₀ : PCRProof F cnf, 2 * L < π₀.deg) →
      ∀ π : PCRProof F (xorSubstCNF cnf),
        4 ^ L ≤ π.size * 3 ^ L ∧ 2 ^ (L / 3) ≤ π.size
  -- Explicit exponential `PCR_F` monomial-size lower bounds on XOR-lifted graph ordering,
  -- boundary-expander linear systems, and Lauria–Nordström `k`-coloring formulas.
  explicit_xor_pcr_size_lbs :
    (∀ (F : Type) [Field F] (n : Nat), 12288 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (mgtCNF (explicitMGTGraph n))),
        n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n : Nat, 40000 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (expanderMod2CNF n)),
        (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
    (∀ (F : Type) [Field F], (3 : F) ≠ 0 → ∀ n : Nat, 40000 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (expanderMod3CNF n)),
        (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
    (∀ (F : Type) [Field F] (n : Nat), 40000 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (universalExpanderKCNF n)),
        (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
    (∀ (F : Type) [Field F] (n k : Nat), 3 ≤ k → 160000 * k + 4000000 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (kColorCNF (lnHardGraph n k) k)),
        n / 40000 < π.deg ∧ 2 ^ (n / 240000) ≤ π.size)

/-- **Pillar 2 Witness (`pcr_vs_pc_hierarchy_and_xor_size_lifting_pillar`):**
Certified proof of `PCRVsPCAndXORSizeLiftingPackage` from `PNP.FLMNVPCRVsPCSeparation`. -/
theorem pcr_vs_pc_hierarchy_and_xor_size_lifting_pillar :
    PCRVsPCAndXORSizeLiftingPackage where
  strict_hierarchy_and_res_incomp := fun F _ =>
    let h := algebraic_strict_hierarchy_and_res_incomp F
    ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩
  xor_size_lifting := fun _ _ {_} cnf _ hml hdeg π =>
    flmnv_xorSubst_pcr_size_lb cnf hml hdeg π
  explicit_xor_pcr_size_lbs :=
    ⟨fun F _ _ hn => (mgtCNF_xorSubst_pcr_exp_size_lb F hn).2.2.2,
     fun _ _ h2 _ hn => (expanderMod2_xorSubst_pcr_exp_size_lb h2 hn).2,
     fun _ _ h3 _ hn => (expanderMod3_xorSubst_pcr_exp_size_lb h3 hn).2,
     fun F _ _ hn => (universalExpander_xorSubst_pcr_exp_size_lb F hn).2,
     fun F _ _ _ hk hn => (lnColoring_xorSubst_pcr_exp_size_lb F hk hn).2⟩

/-! ## Pillar 3: Ordering Principles, Pebbling, and Field-Characteristic Sensitivity -/

/-- Bundled theorem statement for Pillar 3 (ordering-principle three-formula separation, pebbling
XOR-substitution across degree/size/space, and `char = 2` collapse vs. `char ≠ 2` and all-field
hardness). -/
structure OrderingPebblingCharLiftingPackage : Prop where
  -- Ordering-principle synthesis across `gtCNF n`, `mgtCNF (explicitMGTGraph n)`, and
  -- `xorSubstCNF (mgtCNF (explicitMGTGraph n))` over every `[Field F]`.
  ordering_synthesis :
    ∀ (F : Type) [Field F],
      (∀ n : Nat, 1 ≤ n →
        (gtCNF n).Unsatisfiable ∧
        (∃ π : DAGResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
        (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.size) ∧
        (∀ π : PCProof F ((gtCNF n).map (clausePoly F)), 2 ^ (n - 1) + 1 ≤ π.size) ∧
        (∀ π : AlgNSRefutation F ((gtCNF n).map (clausePoly F)), 2 ^ (n - 1) + 1 ≤ π.size)) ∧
      (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 1 ≤ n →
        ∃ π : PCRProof F (gtCNF n), π.size ≤ C * (n + 2) ^ d) ∧
      (∀ n : Nat, 12288 ≤ n →
        let G := explicitMGTGraph n
        (∃ π : PCRProof F (mgtCNF G), π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) ∧
        (∀ π : PCProof F ((mgtCNF G).map (clausePoly F)), n / 512 < π.deg) ∧
        (∀ π : PCRProof F (mgtCNF G), n / 512 < π.deg) ∧
        cnfMaxLen (xorSubstCNF (mgtCNF G)) ≤ 44 ∧
        (∀ π : PCRProof F (xorSubstCNF (mgtCNF G)),
          n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size))
  -- Pebbling XOR-substitution synthesis across `pebXorCNF G ↔ xorSubstCNF (pebCNF G)`,
  -- linear-size constant-degree `PCR_F`, static `AlgNS_F` degree `≥ h` on pyramids, and `Ω(h)`
  -- `PCR_F` / `NS_F` monomial space on trees.
  pebbling_synthesis :
    ∀ (F : Type) [Field F],
      (∀ G : PebDAG,
        (∀ c, c ∈ pebXorCNF G ↔ c ∈ xorSubstCNF (pebCNF G)) ∧
        cnfMaxLen (xorSubstCNF (pebCNF G)) ≤ 6 ∧
        (∃ π : DAGResProof (xorSubstCNF (pebCNF G)),
          π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6) ∧
        (∃ π : PCRProof F (xorSubstCNF (pebCNF G)),
          π.deg ≤ 7 ∧ π.steps.length ≤ 49 * (26 * G.numVerts + 6) + 1) ∧
        (∃ π : PCRSpaceProof F (pebXorCNF G),
          π.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree π ≤ 6)) ∧
      (∀ (h : Nat) (hh : 1 ≤ h),
        (∀ π : AlgNSRefutation F ((xorSubstCNF (pebCNF (pyrPebDAG h hh))).map (clausePoly F)),
          h ≤ π.deg) ∧
        (∃ π : PCRProof F (xorSubstCNF (pebCNF (pyrPebDAG h hh))),
          π.deg ≤ 7 ∧ π.steps.length ≤ 49 * (26 * (pyrPebDAG h hh).numVerts + 6) + 1)) ∧
      (∀ (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
        let G := treePebDAG h hh
        cnfWidth (pebXorCNF G) ≤ 6 ∧
        (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
        (∃ p1 : PCRSpaceProof F (pebXorCNF G),
          p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
        (∀ π : PCRSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * pcrMonomialSpace π + 4) ∧
        (∀ π : NSSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * nsMonomialSpace π + 28))
  -- Characteristic-2 linear collapse on `xorSubstCNF (expanderMod2CNF n)` contrasted against
  -- `char ≠ 2` exponential hardness on the same formula and characteristic-independent all-field
  -- hardness on `xorSubstCNF (universalExpanderKCNF n)` and
  -- `xorSubstCNF (mgtCNF (explicitMGTGraph n))`.
  characteristic_dichotomy :
    ((∀ n : Nat, 8 ≤ n →
      ∃ π : AlgNSRefutation (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.deg ≤ 16 ∧ π.size ≤ 2 ^ 33 * (n + 2)) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 8 ≤ n →
      ∃ π : PCProof (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 8 ≤ n →
      ∃ π : PCRProof (ZMod 2) (xorSubstCNF (expanderMod2CNF n)),
        π.size ≤ C * (n + 2) ^ d)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n : Nat, 40000 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (expanderMod2CNF n)),
        (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
    (∀ (F : Type) [Field F],
      (∀ n : Nat, 40000 ≤ n →
        ∀ π : PCRProof F (xorSubstCNF (universalExpanderKCNF n)),
          (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
      (∀ n : Nat, 12288 ≤ n →
        ∀ π : PCRProof F (xorSubstCNF (mgtCNF (explicitMGTGraph n))),
          n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size))

/-- **Pillar 3 Witness (`ordering_pebbling_and_characteristic_lifting_pillar`):**
Certified proof of `OrderingPebblingCharLiftingPackage` from `PNP.FLMNVOrderingAndPebblingPCLB`. -/
theorem ordering_pebbling_and_characteristic_lifting_pillar :
    OrderingPebblingCharLiftingPackage where
  ordering_synthesis := fun F _ => mgtCNF_and_xorSubst_ordering_synthesis F
  pebbling_synthesis := fun F _ => pebbling_xor_algNS_vs_pcr_and_space_synthesis F
  characteristic_dichotomy := characteristic_sensitive_vs_field_independent_xor_lifting

/-! ## Pillar 4: Cross-Atlas Algebraic Proof-Complexity Synthesis -/

/-- Bundled theorem statement for Pillar 4 integrating the three published algebraic proof-complexity
grand atlases (CEI Gröbner automation, Lauria–Nordström graph coloring, and algebraic proof-space
trade-offs). -/
structure CrossAtlasAlgebraicProofPackage : Prop where
  -- Published Clegg–Edmonds–Impagliazzo algebraic proof automation grand atlas (universal expander
  -- defeat, dynamic vs. static separation, prime-field incomparability, and `NP`-hardness wall).
  automation_highlights :
    (∀ (F : Type) [Field F],
      PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F)) ∧
    PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
    ((Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
      (Automatable PNP.AlgebraicProofVerifiers.nsF2Verifier → InP satWord) ∧
      (Automatable PNP.AlgebraicProofVerifiers.pcrF2Verifier → InP satWord))
  -- Published Lauria–Nordström algebraic `k`-colorability grand atlas package.
  graph_coloring_atlas : AlgebraicGraphColoringAtlasPackage
  -- Published algebraic proof-space and size–space trade-off grand atlas highlights (`PCR_F` and
  -- `NS_F` XOR-pebbling projection and superlinear `csTradeoffDAG` trade-offs over every field).
  proof_space_highlights :
    (∀ (F : Type) [Field F] {G : PebDAG} (π : PCRSpaceProof F (pebXorCNF G)),
      ∃ tr : BWPebTrace G, tr.peak ≤ 4 * pcrMonomialSpace π + 6) ∧
    (∀ (F : Type) [Field F] (B : Nat) (hB : 4 ≤ B),
      let G := csTradeoffDAG B B (B ^ 2) (by omega) (by omega) (Nat.pow_pos (by omega))
      G.numVerts = 1 + B * (B + 1) + B ^ 3 ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∃ p2 : PCRSpaceProof F (pebXorCNF G),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), 8 * pcrMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * pcrMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G), 8 * nsMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * nsMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length))

/-- **Pillar 4 Witness (`cross_atlas_algebraic_proof_complexity_pillar`):**
Certified proof of `CrossAtlasAlgebraicProofPackage` directly instantiating
`algebraic_proof_automation_grand_atlas`, `algebraic_graph_coloring_grand_atlas`, and
`algebraic_proof_space_tradeoff_grand_atlas`. -/
theorem cross_atlas_algebraic_proof_complexity_pillar :
    CrossAtlasAlgebraicProofPackage where
  automation_highlights :=
    let hA := algebraic_proof_automation_grand_atlas
    ⟨hA.2.2.1.2.2, hA.2.2.2.1.2.2,
     ⟨hA.2.2.2.2.1.1, hA.2.2.2.2.1.2.2.2.1, hA.2.2.2.2.1.2.2.2.2⟩⟩
  graph_coloring_atlas := algebraic_graph_coloring_grand_atlas
  proof_space_highlights :=
    let hS := algebraic_proof_space_tradeoff_grand_atlas
    ⟨hS.2.1.1, hS.2.2.1.2.2.2⟩

/-! ## Grand Capstone Atlas -/

/-- Master capstone package combining all four pillars of Polynomial Calculus XOR-lifting,
`PCR_F` vs. `PC_F` separations, ordering/pebbling/characteristic analyses, and cross-atlas
algebraic proof complexity. -/
structure PolynomialCalculusLiftingAtlasPackage : Prop where
  -- Pillar 1: XOR-substitution, Fourier degree equivalence, degree pullbacks, and monomial blowup.
  xorCore : PCXORLiftingCorePackage
  -- Pillar 2: Strict algebraic hierarchy, `PC_F ⋈_p DAGRes`, and XOR degree-to-size lifting.
  pcrVsPCAndLifting : PCRVsPCAndXORSizeLiftingPackage
  -- Pillar 3: Ordering principles, pebbling, and characteristic sensitivity vs. all-field hardness.
  orderingPebblingChar : OrderingPebblingCharLiftingPackage
  -- Pillar 4: Cross-atlas integration with automation, graph coloring, and proof-space trade-offs.
  crossAtlas : CrossAtlasAlgebraicProofPackage

/-- **Grand Polynomial Calculus XOR-Lifting and Separations Atlas
(`polynomial_calculus_lifting_grand_atlas`):**
Unified zero-axiom-extension synthesis combining:
1. Exact `{0, 1} ↔ {±1}` Fourier degree invariance, XOR-substitution degree pullbacks, and exact
   `2^d` / `4^d` monomial-size blowup (`pc_xor_lifting_core_pillar`);
2. Full strict algebraic proof-system hierarchy (`AlgNS_F ⊊_p PC_F ⊊_p PCR_F`, `DAGRes ⊊_p PCR_F`,
   `PC_F ⋈_p DAGRes`), XOR-restriction `PCR` size lifting (`4^L ≤ size * 3^L`, `2^(L/3) ≤ size`),
   and explicit exponential `PCR_F` monomial-size lower bounds across ordering, expanders, and
   `k`-coloring (`pcr_vs_pc_hierarchy_and_xor_size_lifting_pillar`);
3. Ordering-principle (`gtCNF`, `mgtCNF`, `MGT(G)[⊕_2]`), pebbling (`pebXorCNF ↔ xorSubstCNF (pebCNF)`),
   and `char = 2` linear collapse vs. `char ≠ 2` and all-field hardness
   (`ordering_pebbling_and_characteristic_lifting_pillar`);
4. Cross-atlas algebraic proof complexity uniting CEI automation, Lauria–Nordström graph coloring,
   and `PCR_F`/`NS_F` proof-space trade-offs (`cross_atlas_algebraic_proof_complexity_pillar`). -/
theorem polynomial_calculus_lifting_grand_atlas :
    PolynomialCalculusLiftingAtlasPackage where
  xorCore := pc_xor_lifting_core_pillar
  pcrVsPCAndLifting := pcr_vs_pc_hierarchy_and_xor_size_lifting_pillar
  orderingPebblingChar := ordering_pebbling_and_characteristic_lifting_pillar
  crossAtlas := cross_atlas_algebraic_proof_complexity_pillar

end PNP.PolynomialCalculusLiftingAtlas
