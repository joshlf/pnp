/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPAndProofDualityCore
import PNP.GKRSMonotoneCircuitFromTFNP
import PNP.GKRSTFNPBlackBoxAndMonotoneSeps
import PNP.MonotoneDepthConnectivityAtlas
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.PigeonholeVariantsAndTFNPAtlas

/-!
# Unified Monotone Complexity, Query-`TFNP`, and Proof-Complexity Duality Atlas

This capstone atlas unites the four-module Göös–Kamath–Robere–Sokolov (*ITCS* 2019) and
Beame–Cook–Edmonds–Impagliazzo–Pitassi (*JCSS* 1998) stack with the repository's existing
monotone-depth connectivity, deterministic query-to-communication lifting, and pigeonhole-`TFNP`
atlases:

1. **Query-`TFNP` ↔ Propositional Proof-Complexity Duality (`GKRSQueryTFNPDualityPackage`):**
   - Exact containment diagram `FP^{dt} ⊆ PLS^{dt} ∩ PPAD^{dt}` and
     `PPAD^{dt} ⊆ PPA^{dt} ∩ PPP^{dt}`.
   - Exact two-way characterizations: `FP^{dt}` ↔ `TreeRes` depth (`fp_dt_iff_treeRes_depth`),
     `PLS^{dt}` ↔ `DAGRes` (`pls_dt_iff_dagRes` via converse `dagRes_to_iter_reduction`),
     `PPA_p^{dt}` ↔ `NS_{𝔽_p}` degree (`ppa_p_dt_iff_ns_degree` via Boolean Möbius inversion and
     `ns_to_modPCount_reduction`), and `PPP^{dt}` ↔ `Pigeon` / `WPHP` / `BijectivePigeon`.

2. **Canonical GKRS Transformation & Lifting Transfer (`GKRSMonotoneCompilerAndLiftingPackage`):**
   - Canonical monotone function `gkrsGenFn F m` (`liftedMonotoneFn F m`) with monotone
     promise interval `gkrsYesSet F m` / `gkrsNoSet F m` and exact KW ↔ lifted-search duality.
   - Upper-bound compilers (`gkrs_proof_to_monotone_model`, `pls_to_lifted_monotoneCircuit`):
     `TreeRes` depth `d` → `MonoFormula` depth `≤ d · (log₂ m + 2)`,
     `DAGRes` size `S` / width `w` (and `PLS^{dt}`) → `MonotoneCircuit` size
     `≤ 2 · m · S · m ^ w + 1`, and `CP` → `MonotoneRealCircuit` size `≤ S + 1`.
   - Lower-bound transfer (`gkrs_lifting_to_monotone_lb`): GPW query-to-communication lifting +
     Spira balancing for `MonoFormula` depth/leaf-size, plus GGKS circuit lifting from `DAGRes`
     width lower bounds.

3. **Black-Box `TFNP^{dt}` Separations, `mSP_{𝔽_p}`, & Monotone Landscape
   (`GKRSBlackBoxAndMonotoneSepsPackage`):**
   - Unconditional black-box separations (`gkrs_blackbox_tfnp_separations`):
     `FP^{dt} ⊊ {PLS, PPAD, PPA, PPP}`, `PLS^{dt} ⊈ PPA_p^{dt}`, `PPA_p^{dt} ⋈ PPA_q^{dt}`
     (`p ≠ q`), `PPA^{dt} ⊈ PLS^{dt}`, `PPP^{dt} ⊈ PPA^{dt}`, and `PLS^{dt} ⋈ PPA^{dt}`.
   - Explicit degree-`≤ 8` `NS_{𝔽_2}` refutation and `(8, 0)` `PPA^{dt}` reduction for
     `gridTseitinCNF` against `Ω(g^3)` `DAGRes` width and `2^{Ω(g^2)}` `DAGRes` size
     (`gridTseitin_ppa_vs_pls_gap`).
   - Exact `NS_{𝔽_p}` → `MonotoneSpanProgram (ZMod p)` compiler (`ns_to_monotoneSpanProgram_spec`),
     unconditional exponential `mSP_{𝔽_2}` vs. `mP` separation on lifted `gridTseitinCNF`
     (`liftedTseitin_msp_poly_vs_monotoneCircuit_exp`), and `mNC¹ ⊊ mNL ⊊ mP` / `mP ⊆ mRealP`
     corollaries (`gkrs_monotone_landscape_corollaries`).

4. **Cross-Atlas Integration (`MonotoneTFNPDualityGrandAtlas`):**
   - Directly links the three GKRS packages with `MonotoneDepthConnectivityGrandAtlas`,
     `GPWDeterministicLiftingAtlasPackage`, and `pigeonhole_ns_degree_tfnp_dichotomy` /
     `pigeonhole_variants_proof_and_tfnp_grand_atlas`.

## Prior Art & Attribution

- Synthesizes `PNP.QueryTFNPAndProofDualityCore`, `PNP.GKRSMonotoneCircuitFromTFNP`,
  `PNP.GKRSTFNPBlackBoxAndMonotoneSeps`, `PNP.MonotoneDepthConnectivityAtlas`,
  `PNP.DeterministicLiftingAndPartitionAtlas`, and `PNP.PigeonholeVariantsAndTFNPAtlas`.

## References

- Mika Göös, Pritish Kamath, Robert Robere, and Dmitry Sokolov (2019), *Adventures in Monotone
  Complexity and TFNP*, Proc. 10th ITCS, LIPIcs vol. 124, Art. 38, pp. 38:1–38:19,
  `doi:10.4230/LIPIcs.ITCS.2019.38`.
- Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi (1998), *The
  Relative Complexity of NP Search Problems*, J. Comput. System Sci. 57(1):3–19.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic Communication vs.
  Partition Number*, SIAM J. Comput. 47(6):2435–2450.
-/

set_option maxHeartbeats 1600000
set_option autoImplicit false

namespace PNP.MonotoneTFNPDualityAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP (fphpAxioms ontoFPHPAxioms)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.AlgebraicProofCore (algNSCNFSystem pcrCNFSystem)
open PNP.QueryTFNP
open PNP.QueryTFNPBridge (treeResDepth cnfMaxWidth)
open PNP.BCEIPTFNP
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.SemiMonotoneKRWComposition (monoLeafSize)
open PNP.TreeCPDensityCore
open PNP.GGKSResolutionLifting (liftedSearchCNF)
open PNP.MonotoneCircuitFromResolutionLB
open PNP.MonotoneNCHierarchyCore
open PNP.MonotoneNCHierarchySeparations
open PNP.STConnMonotoneKWGameCore
open PNP.MonotoneDepthConnectivityAtlas
open PNP.DeterministicLiftingAndPartitionAtlas
open PNP.PigeonholeVariantsAndTFNPAtlas
open PNP.GKRSQueryTFNPDuality
open PNP.GKRSMonotoneCircuitFromTFNP
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps

/-! ## Section 1: Pillar 1 — Query-`TFNP` ↔ Propositional Proof-Complexity Duality -/

/-- **Pillar 1 (`GKRSQueryTFNPDualityPackage`):**
Bundles the query-`TFNP` containment diagram, exact `FP^{dt}`↔`TreeRes`, `PLS^{dt}`↔`DAGRes`,
`PPA_p^{dt}`↔`NS_{𝔽_p}`, and `PPP^{dt}`/`Pigeon` characterizations, and the `PLS^{dt}`/monotone
KW bridge. -/
structure GKRSQueryTFNPDualityPackage : Prop where
  -- Inclusion diagram `FP^{dt} ⊆ PLS^{dt} ∩ PPAD^{dt}` and `PPAD^{dt} ⊆ PPA^{dt} ∩ PPP^{dt}`.
  containment_diagram :
    (∀ F, InFP F → InPLS F ∧ InPPAD F) ∧ (∀ F, InPPAD F → InPPA F ∧ InPPP F)
  -- Exact `FP^{dt}` ↔ `TreeRes` depth characterization.
  fp_iff_treeRes :
    ∀ {n d : Nat} {F : CNF n} (hU : F.Unsatisfiable),
      SolvesDT d (cnfSearchProb F hU) ↔ ∃ p : TreeResProof F, treeResDepth p.tree ≤ d
  -- Exact `PLS^{dt}` ↔ `DAGRes` characterization (both directions).
  pls_iff_dagRes :
    ∀ {n : Nat} {F : CNF n} (hU : F.Unsatisfiable),
      (∀ π : DAGResProof F,
        Nonempty (DTReduction (π.width + 1) (π.width + 1) (cnfSearchProb F hU)
          (iterProblem π.size))) ∧
      (∀ {qd sd M : Nat},
        DTReduction qd sd (cnfSearchProb F hU) (iterProblem M) →
        ∃ π : DAGResProof F, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd))
  -- Exact `PPA_p^{dt}` ↔ `NS_{𝔽_p}` degree characterization (both directions).
  ppap_iff_ns :
    ∀ {p n : Nat} (hp : 2 ≤ p) {F : CNF n} (hU : F.Unsatisfiable),
      (∀ {qd sd M : Nat},
        DTReduction qd sd (cnfSearchProb F hU) (modPCountProblem p M hp) →
        ∃ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
          π.degree ≤ (p + 1) * qd + sd + cnfMaxWidth F + 2) ∧
      (∀ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
        ∃ M : Nat, Nonempty (DTReduction π.degree 0 (cnfSearchProb F hU)
          (modPCountProblem p M hp)))
  -- `PPP^{dt}` pigeonhole characterizations (`Pigeon`, `WPHP`, `BijectivePigeon`).
  ppp_pigeon :
    InPPP pigeonProblem ∧ InPPP weakPigeonProblem ∧
      InPPA bijectivePigeonProblem ∧ InPPP bijectivePigeonProblem
  -- `PLS^{dt}` ↔ lifted monotone KW circuit bridge.
  pls_monotone_kw_bridge :
    ∀ {N : Nat} {F : CNF N} (hU : F.Unsatisfiable),
      (∀ {qd sd M : Nat},
        DTReduction qd sd (cnfSearchProb F hU) (iterProblem M) →
        ∃ π : DAGResProof F, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)) ∧
      (∀ {m : Nat} (_hm : 1 ≤ m) (C : MonotoneCircuit (liftedInputLen F m)),
        C.WellFormed → (∀ u, C.eval u = liftedMonotoneFn F m u) →
        ∃ D : PNP.RectangleDAGCore.RectDAG (XDom N m) (YDom N m) (Clause N)
            (liftedSearchCNF F m),
          D.size ≤ 3 * C.size + 1) ∧
      (∀ {d M : Nat}, 1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
        (∀ π : DAGResProof F, 3 * d < π.width) →
        ∀ (C : MonotoneCircuit (liftedInputLen F (M ^ 5))),
          C.WellFormed → (∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) →
          M ^ d < 4 * (3 * C.size + 1))

/-- Pillar 1 holds unconditionally. -/
theorem gkrs_query_tfnp_duality_package : GKRSQueryTFNPDualityPackage where
  containment_diagram := gkrs_query_tfnp_proof_duality_summary.1
  fp_iff_treeRes := gkrs_query_tfnp_proof_duality_summary.2.1
  pls_iff_dagRes := gkrs_query_tfnp_proof_duality_summary.2.2.1
  ppap_iff_ns := gkrs_query_tfnp_proof_duality_summary.2.2.2.1
  ppp_pigeon := gkrs_query_tfnp_proof_duality_summary.2.2.2.2
  pls_monotone_kw_bridge := fun hU => pls_dt_monotoneCircuit_kw_bridge hU

/-! ## Section 2: Pillar 2 — GKRS Upper-Bound Compilers & Query-to-Comm Lifting Transfer -/

/-- **Pillar 2 (`GKRSMonotoneCompilerAndLiftingPackage`):**
Bundles the canonical monotone function `gkrsGenFn F m`, the three proof-to-monotone compilers
(`TreeRes`→`MonoFormula`, `DAGRes`/`PLS^{dt}`→`MonotoneCircuit`, `CP`→`MonotoneRealCircuit`), and
GPW/Spira/GGKS query-to-monotone lower-bound lifting. -/
structure GKRSMonotoneCompilerAndLiftingPackage : Prop where
  -- Canonical monotone function `gkrsGenFn F m` separates `gkrsYesSet` from `gkrsNoSet`.
  gen_monotone_sep :
    ∀ {N m : Nat} {F : CNF N} (_hU : F.Unsatisfiable),
      (∀ u v, (∀ q, u q = true → v q = true) →
        gkrsGenFn F m u = true → gkrsGenFn F m v = true) ∧
      SeparatesGKRS F m (gkrsGenFn F m)
  -- Upper-bound compilers (`TreeRes`→`MonoFormula`, `DAGRes`→`MonotoneCircuit`,
  -- `CP`→`MonotoneRealCircuit`).
  proof_to_monotone_model :
    ∀ {N m : Nat} {F : CNF N} (_hU : F.Unsatisfiable) (_hm : 1 ≤ m),
      (∀ p : TreeResProof F,
        ∃ φ : MonoFormula (liftedInputLen F m),
          φ.depth ≤ treeResDepth p.tree * (Nat.log 2 m + 2) ∧
          monoLeafSize φ ≤ 2 ^ (treeResDepth p.tree * (Nat.log 2 m + 2)) ∧
          SeparatesGKRS F m φ.eval) ∧
      (∀ π : DAGResProof F,
        ∃ C : MonotoneCircuit (liftedInputLen F m),
          C.WellFormed ∧
          C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧
          SeparatesGKRS F m C.eval) ∧
      (∀ π : CPProof (liftedSplitCNF F m).toCNF,
        ∃ C : MonotoneRealCircuit (liftedInputLen F m),
          C.WellFormed ∧
          C.size ≤ π.size + 1 ∧
          SeparatesGKRSReal F m C)
  -- Direct `PLS^{dt}` → `MonotoneCircuit` compiler.
  pls_to_monotoneCircuit :
    ∀ {N m qd sd M : Nat} {F : CNF N} (hU : F.Unsatisfiable) (_hm : 1 ≤ m),
      DTReduction qd sd (cnfSearchProb F hU) (iterProblem M) →
      ∃ (π : DAGResProof F) (C : MonotoneCircuit (liftedInputLen F m)),
        π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd) ∧
        C.WellFormed ∧
        C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧
        SeparatesGKRS F m C.eval
  -- Query-to-monotone lower-bound lifting (`DT`/`TreeRes`, `NS_{𝔽_p}`, and `DAGRes` width).
  lifting_to_monotone_lb :
    ∀ {N M d : Nat} {F : CNF N} (hU : F.Unsatisfiable),
      1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
      ((¬ SolvesDT d (cnfSearchProb F hU)) →
        ∀ φ : MonoFormula (liftedInputLen F (M ^ 5)),
          SeparatesGKRS F (M ^ 5) φ.eval →
          (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
          (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth ∧
          (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5)) ∧
      (∀ {p : Nat}, 2 ≤ p →
        (∀ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F), d + cnfMaxWidth F + 2 < π.degree) →
        ∀ φ : MonoFormula (liftedInputLen F (M ^ 5)),
          SeparatesGKRS F (M ^ 5) φ.eval →
          (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
          (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5)) ∧
      ((∀ π : DAGResProof F, 3 * d < π.width) →
        ∀ C : MonotoneCircuit (liftedInputLen F (M ^ 5)),
          C.WellFormed → (∀ u, C.eval u = gkrsGenFn F (M ^ 5) u) →
          M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))

/-- Pillar 2 holds unconditionally. -/
theorem gkrs_monotone_compiler_and_lifting_package : GKRSMonotoneCompilerAndLiftingPackage where
  gen_monotone_sep := fun hU => gkrsGenFn_monotone_and_separates hU
  proof_to_monotone_model := fun hU hm => gkrs_proof_to_monotone_model hU hm
  pls_to_monotoneCircuit := fun hU hm r => by
    obtain ⟨π, C, hπsz, hWF, hCsz, hsep, _, _⟩ := pls_to_lifted_monotoneCircuit hU hm r
    exact ⟨π, C, hπsz, hWF, hCsz, hsep⟩
  lifting_to_monotone_lb := fun hU hN hd1 hdN hM =>
    gkrs_lifting_to_monotone_lb hU hN hd1 hdN hM

/-! ## Section 3: Pillar 3 — Black-Box `TFNP^{dt}` Separations, `mSP_{𝔽_p}`, & Landscape -/

/-- **Pillar 3 (`GKRSBlackBoxAndMonotoneSepsPackage`):**
Bundles all unconditional black-box `TFNP^{dt}` separations, the explicit `gridTseitin`
`PPA^{dt}`-vs-`PLS^{dt}` gap, the `NS_{𝔽_p}` → `mSP_{𝔽_p}` compiler, the exponential
`mSP_{𝔽_2}`-vs-`mP` separation, and the monotone complexity landscape corollaries. -/
structure GKRSBlackBoxAndMonotoneSepsPackage : Prop where
  -- Unconditional black-box `TFNP^{dt}` separations and cross-prime algebraic incomparability.
  blackbox_tfnp_seps :
    (QueryClassStrictSubset InFP InPLS ∧
     QueryClassStrictSubset InFP InPPAD ∧
     QueryClassStrictSubset InFP InPPA ∧
     QueryClassStrictSubset InFP InPPP) ∧
    ((∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPLS (InPPAP p hp.two_le)) ∧
     (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
       QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le)) ∧
     (∀ {p q : Nat} [Fact p.Prime] [Fact q.Prime], p ≠ q →
       PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
       PIncomparable (PNP.AlgebraicProofCore.pcCNFSystem (ZMod p))
         (PNP.AlgebraicProofCore.pcCNFSystem (ZMod q)) ∧
       PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)))) ∧
    (QueryClassNotSubset InPPA InPLS ∧
     QueryClassNotSubset InPPP InPPA ∧
     (∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPPP (InPPAP p hp.two_le))) ∧
    (QueryClassIncomparable InPLS InPPA ∧
     QueryClassIncomparable InPLS InPPAD ∧
     QueryClassIncomparable InPLS InPPADS ∧
     QueryClassIncomparable InPLS InPPP ∧
     QueryClassIncomparable InPPA InPPP ∧
     QueryClassStrictSubset InPPADCapPLS InPPAD ∧
     QueryClassStrictSubset InPPADCapPLS InPLS)
  -- Explicit `gridTseitin` `NS_{𝔽_2}` degree `≤ 8` / `(8, 0)` `PPA^{dt}` reduction vs.
  -- `Ω(g^3)` `DAGRes` width and `2^{Ω(g^2)}` `DAGRes` size.
  tseitin_ppa_vs_pls :
    ∀ (g : Nat) (hg : 2 ≤ g),
      (gridTseitin_ns_f2_proof g hg).degree ≤ 8 ∧
      (∃ M : Nat, Nonempty (DTReduction 8 0
          (cnfSearchProb (gridTseitinCNF g hg) (gridTseitin_unsat g hg).1)
          (modPCountProblem 2 M (by decide)))) ∧
      (∃ M : Nat, Nonempty (DTReduction 8 0
          (cnfSearchProb (gridTseitinCNF g hg) (gridTseitin_unsat g hg).1)
          (lonelyProblem M))) ∧
      (∀ π : DAGResProof (gridTseitinCNF g hg),
        g ^ 3 / 9 ≤ π.width ∧ 2 ^ (g ^ 2 / 4096) ≤ π.size)
  -- General `NS_{𝔽_p}` → `MonotoneSpanProgram (ZMod p)` compiler.
  ns_to_msp :
    ∀ {p N m : Nat} (_hp : 2 ≤ p) (_hm : 1 ≤ m) {F : CNF N} (_hU : F.Unsatisfiable)
      (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)),
      ∃ P : MonotoneSpanProgram (ZMod p) (liftedInputLen F m),
        P.size ≤ (nsExpandedTerms π).length * m ^ π.degree ∧
        SeparatesGKRS F m (mspEvalBool P)
  -- Exponential `mSP_{𝔽_2}` vs. `mP` separation on lifted `gridTseitinCNF`.
  msp_poly_vs_mP_exp :
    ∀ (g : Nat) (hg : 4 ≤ g),
      let hg2 : 2 ≤ g := by omega
      let N := (grid4Graph g hg2).numE
      let M := 512 * N
      let m := M ^ 5
      let d := (g ^ 3 / 9 - 1) / 3
      ∃ P : MonotoneSpanProgram (ZMod 2) (liftedInputLen (gridTseitinCNF g hg2) m),
        liftedInputLen (gridTseitinCNF g hg2) m ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
        P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
        SeparatesGKRS (gridTseitinCNF g hg2) m (mspEvalBool P) ∧
        ∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) m),
          C.WellFormed →
          ((∀ u, C.eval u = mspEvalBool P u) ∨
           SeparatesGKRS (gridTseitinCNF g hg2) m C.eval) →
          M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)
  -- `mNC¹ ⊊ mNL ⊊ mP`, `mP ⊆ mRealP`, and exponential `CP` lower bounds.
  monotone_hierarchy_and_real :
    (IsMonotoneFamily pyrGenPolyFamily ∧ InMonotoneP pyrGenPolyFamily ∧
      ¬ InMonotoneNCLevel 1 pyrGenPolyFamily ∧ ¬ InMonotoneNC pyrGenPolyFamily ∧
      ¬ InMonotoneNL pyrGenPolyFamily) ∧
    (IsMonotoneFamily stConnFamily ∧ InMonotoneNL stConnFamily ∧
      InMonotoneNCLevel 2 stConnFamily ∧ ¬ InMonotoneNCLevel 1 stConnFamily) ∧
    (∀ {n : Nat} (C : MonotoneCircuit n),
      (monotoneCircuitToReal C).size = C.size ∧
      ∀ x : Assignment n, (monotoneCircuitToReal C).eval x = boolToRat (C.eval x))

/-- Pillar 3 holds unconditionally. -/
theorem gkrs_blackbox_and_monotone_seps_package : GKRSBlackBoxAndMonotoneSepsPackage where
  blackbox_tfnp_seps := gkrs_blackbox_tfnp_separations
  tseitin_ppa_vs_pls := gridTseitin_ppa_vs_pls_gap
  ns_to_msp := gkrs_monotone_landscape_corollaries.2.2.2.2.1
  msp_poly_vs_mP_exp := fun g hg => by
    obtain ⟨P, hlen, hsz, _, hsep, hlb⟩ := liftedTseitin_msp_poly_vs_monotoneCircuit_exp g hg
    exact ⟨P, hlen, hsz, hsep, hlb⟩
  monotone_hierarchy_and_real :=
    ⟨gkrs_monotone_landscape_corollaries.1.1,
     gkrs_monotone_landscape_corollaries.1.2.1,
     gkrs_monotone_landscape_corollaries.2.1.1⟩

/-! ## Section 4: Unified Grand Atlas Linking All Six Stacks -/

/-- **Unified Monotone–`TFNP`–Proof-Complexity Grand Atlas (`MonotoneTFNPDualityGrandAtlas`):**
Unites:
1. `queryTFNPDuality` (`QueryTFNPAndProofDualityCore`),
2. `monotoneCompilerAndLifting` (`GKRSMonotoneCircuitFromTFNP`),
3. `blackBoxAndMonotoneSeps` (`GKRSTFNPBlackBoxAndMonotoneSeps`),
4. `monotoneDepthConnectivity` (`MonotoneDepthConnectivityAtlas`),
5. `gpwDeterministicLifting` (`DeterministicLiftingAndPartitionAtlas`),
6. `pigeonholeNSDichotomy` (`PigeonholeVariantsAndTFNPAtlas`). -/
structure MonotoneTFNPDualityGrandAtlas : Prop where
  -- Pillar 1: exact `TFNP^{dt}` ↔ proof-complexity characterizations & containments.
  queryTFNPDuality : GKRSQueryTFNPDualityPackage
  -- Pillar 2: GKRS monotone compilers (`mNC¹`/`mP`/`mRealP`) & GPW/GGKS lifting transfer.
  monotoneCompilerAndLifting : GKRSMonotoneCompilerAndLiftingPackage
  -- Pillar 3: black-box `TFNP^{dt}` separations, `NS→mSP`, `mSP_{𝔽_2}` vs. `mP`, & landscape.
  blackBoxAndMonotoneSeps : GKRSBlackBoxAndMonotoneSepsPackage
  -- Cross-atlas 1: tight `Θ(log² N)` `STCONN` monotone depth & `mNC` hierarchy atlas.
  monotoneDepthConnectivity : MonotoneDepthConnectivityGrandAtlas
  -- Cross-atlas 2: GPW deterministic query-to-communication lifting & partition atlas.
  gpwDeterministicLifting : GPWDeterministicLiftingAtlasPackage
  -- Cross-atlas 3: pigeonhole `NS` degree vs. `TFNP^{dt}` dichotomy (`FPHP` vs. `ontoFPHP`).
  pigeonholeNSDichotomy :
    (∀ {p n : Nat}, Nat.Prime p → 1 ≤ n →
      ∀ (π : NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n)), n / 2 < π.degree) ∧
    (∀ {p n : Nat}, 2 ≤ p →
      ∃ π : NSProof (ZMod p) (ontoFPHPAxioms (ZMod p) (n + 1) n), π.degree ≤ 1)

/-- **Grand Monotone–`TFNP`–Proof-Complexity Atlas Theorem
(`gkrs_monotone_tfnp_duality_grand_atlas`):**
All six components of `MonotoneTFNPDualityGrandAtlas` hold unconditionally. -/
theorem gkrs_monotone_tfnp_duality_grand_atlas : MonotoneTFNPDualityGrandAtlas where
  queryTFNPDuality := gkrs_query_tfnp_duality_package
  monotoneCompilerAndLifting := gkrs_monotone_compiler_and_lifting_package
  blackBoxAndMonotoneSeps := gkrs_blackbox_and_monotone_seps_package
  monotoneDepthConnectivity := monotone_depth_connectivity_grand_atlas
  gpwDeterministicLifting := gpw_deterministic_lifting_grand_atlas
  pigeonholeNSDichotomy :=
    ⟨pigeonhole_ns_degree_tfnp_dichotomy.2.1, pigeonhole_ns_degree_tfnp_dichotomy.2.2.1⟩

/-- **Self-Contained Four-Row GKRS Duality Summary (`gkrs_monotone_tfnp_four_row_summary`):**
Headline theorem stating the four GKRS proof-system ↔ query-`TFNP` ↔ monotone-circuit rows
together with `PLS^{dt} ⋈ PPA^{dt}`, `mNC¹ ⊊ mNL ⊊ mP`, and the exponential `mSP_{𝔽_2}` vs. `mP`
separation. -/
theorem gkrs_monotone_tfnp_four_row_summary :
    -- Row 1: `FP^{dt} ↔ TreeRes ↔ MonoFormula (mNC¹)`
    (∀ {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable) (_hm : 1 ≤ m) (d : Nat),
      SolvesDT d (cnfSearchProb F hU) →
      ∃ φ : MonoFormula (liftedInputLen F m),
        φ.depth ≤ d * (Nat.log 2 m + 2) ∧ SeparatesGKRS F m φ.eval) ∧
    -- Row 2: `PLS^{dt} ↔ DAGRes ↔ MonotoneCircuit (mP)`
    (∀ {N m qd sd M : Nat} {F : CNF N} (hU : F.Unsatisfiable) (_hm : 1 ≤ m),
      DTReduction qd sd (cnfSearchProb F hU) (iterProblem M) →
      ∃ (π : DAGResProof F) (C : MonotoneCircuit (liftedInputLen F m)),
        π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd) ∧ C.WellFormed ∧
        C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧ SeparatesGKRS F m C.eval) ∧
    -- Row 3: `CP ↔ MonotoneRealCircuit (mRealP)`
    (∀ {N m : Nat} (F : CNF N) (_hm : 1 ≤ m) (π : CPProof (liftedSplitCNF F m).toCNF),
      ∃ C : MonotoneRealCircuit (liftedInputLen F m),
        C.WellFormed ∧ C.size ≤ π.size + 1 ∧ SeparatesGKRSReal F m C) ∧
    -- Row 4: `PPA_p^{dt} ↔ NS_{𝔽_p} ↔ MonotoneSpanProgram (mSP_{𝔽_p})`
    (∀ {p N m : Nat} (_hp : 2 ≤ p) (_hm : 1 ≤ m) {F : CNF N} (_hU : F.Unsatisfiable)
      (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)),
      ∃ P : MonotoneSpanProgram (ZMod p) (liftedInputLen F m),
        P.size ≤ (nsExpandedTerms π).length * m ^ π.degree ∧
        SeparatesGKRS F m (mspEvalBool P)) ∧
    -- Headline separations: `PLS^{dt} ⋈ PPA^{dt}`, `mNC¹ ⊊ mNL ⊊ mP`, and `mSP_{𝔽_2}` vs `mP`
    (QueryClassIncomparable InPLS InPPA ∧
     (IsMonotoneFamily stConnFamily ∧ InMonotoneNL stConnFamily ∧
        ¬ InMonotoneNCLevel 1 stConnFamily) ∧
     (IsMonotoneFamily pyrGenPolyFamily ∧ InMonotoneP pyrGenPolyFamily ∧
        ¬ InMonotoneNL pyrGenPolyFamily) ∧
     (∀ (g : Nat) (hg : 4 ≤ g),
        let hg2 : 2 ≤ g := by omega
        let N := (grid4Graph g hg2).numE
        let M := 512 * N
        let m := M ^ 5
        let d := (g ^ 3 / 9 - 1) / 3
        ∃ P : MonotoneSpanProgram (ZMod 2) (liftedInputLen (gridTseitinCNF g hg2) m),
          P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
          ∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) m),
            C.WellFormed → (∀ u, C.eval u = mspEvalBool P u) →
            M ^ d < 4 * (3 * C.size + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N m F hU hm d hdt
    obtain ⟨p, hp⟩ := (fp_dt_iff_treeRes_depth hU).mp hdt
    obtain ⟨φ, hdep, _, hsep, _, _⟩ := treeRes_to_lifted_monoFormula hU hm p
    exact ⟨φ, le_trans hdep (Nat.mul_le_mul_right _ hp), hsep⟩
  · exact gkrs_monotone_compiler_and_lifting_package.pls_to_monotoneCircuit
  · intro N m F hm π
    exact cp_to_lifted_monotoneRealCircuit F hm π
  · exact gkrs_blackbox_and_monotone_seps_package.ns_to_msp
  · refine ⟨pls_incomparable_ppa,
      ⟨isMonotone_stConnFamily, stConnFamily_in_mNL,
       gkrs_blackbox_and_monotone_seps_package.monotone_hierarchy_and_real.2.1.2.2.2⟩,
      ⟨isMonotone_pyrGenPolyFamily, inMonotoneP_pyrGenPolyFamily,
       gkrs_blackbox_and_monotone_seps_package.monotone_hierarchy_and_real.1.2.2.2.2⟩,
      fun g hg => by
        obtain ⟨P, _, hsz, _, hlb⟩ :=
          gkrs_blackbox_and_monotone_seps_package.msp_poly_vs_mP_exp g hg
        exact ⟨P, hsz, fun C hWF hcomp => (hlb C hWF (Or.inl hcomp)).1⟩⟩

end PNP.MonotoneTFNPDualityAtlas
