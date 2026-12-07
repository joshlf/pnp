/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RenamingAndTreeSubstitutionFregeCore
import PNP.BussRenamingFregeEquivEF
import PNP.BussLogicalFlowGraphsAndPKStructure
import PNP.ExtendedAndSubstitutionFregeEquiv
import PNP.FregeTreeAndLogDepthEquiv
import PNP.FregeRobustnessAndInvarianceAtlas
import PNP.TreeContractionAndBFVPAtlas

/-!
# Grand Atlas: Buss (1995) Propositional Proof Lengths, Renaming/Tree-SF, & Logical Flow Graphs

This capstone atlas unifies our three-module formalization of Samuel R. Buss's (1995)
*Some Remarks on Lengths of Propositional Proofs* (*Arch. Math. Logic* 34(6):377–394,
`doi:10.1007/BF02391554`) with the repository's published proof-complexity atlases
(`ExtendedAndSubstitutionFregeEquiv`, `FregeTreeAndLogDepthEquiv`,
`FregeRobustnessAndInvarianceAtlas`, and `TreeContractionAndBFVPAtlas`):

1. **Core Proof Systems & Choice-Free Soundness (`buss95_core_systems_and_soundness_pillar`):**
   - Complete computable syntax, complexity measures, and soundness for DAG Renaming Frege
     (`RFDeriv`, including pure-literal `IsPureLit`), Tree-like Renaming Frege (`TRFDeriv`,
     including pure-variable `IsPureVar`), Tree-like Substitution Frege (`TSFDeriv`),
     Single-Branch Serial Frege (`SerialFregeProof`), and Gentzen propositional sequent calculus
     `PK` (`PKDeriv allowCut`).
   - Exact literal-renaming size and depth bounds (`≤ 3 * |φ|` and `≤ depth + 1` in general;
     exact preservation `= |φ|` and `= depth` for pure variable renamings).
2. **Sharp Buss (1995) Two-Tier Proof-Length Dichotomy (`buss95_frege_and_ef_equivalence_pillar`):**
   - **Frege Tier (`PK ≡_p tF ≡_p F ≡_p trF ≡_p SerialF`):**
     - Tree-like Renaming Frege collapses to Tree-like Frege (`≤ (1 + 2 * renameDepth) * S ≤ 3 * S^2`
       for general literal renamings, and exact zero-blowup `≤ S` for pure variable renamings),
       establishing `trF ≡_p tF ≡_p F`.
     - Single-branch Serial Frege `p`-simulates DAG Frege (`O(S^3)` total size, spine length
       `steps.length + 1`, and simultaneous `O(log S)` formula-depth overhead).
     - Gentzen `PK` mutually `p`-simulates DAG/Tree Frege (`O(S^2)` `PK → tF → F`, `O(S^2)`
       `tF → PK`, and `O(S^6)` `F → tF → PK`).
   - **Extended / Substitution Frege Tier (`PureLit-rF ≡_p rF ≡_p tSF ≡_p SF ≡_p SF₀₁ ≡_p EF`):**
     - DAG Renaming Frege `p`-simulates `EF` using **pure-literal** renamings only (`O(S^3)`),
       so `PureLit-rF ≡_p rF ≡_p SF₀₁ ≡_p SF ≡_p EF` (`O(S^4)` backward).
     - Tree-like Substitution Frege `p`-simulates `EF` (`O(S^9)`) and DAG `SF` (`O(S^36)`) via
       bottom-up extension-variable elimination, establishing `tSF ≡_p SF ≡_p EF ≡_p rF`.
3. **Logical Flow Graphs & `PK` Structural Lower-Bound Machinery
   (`buss95_lfg_and_pk_structure_pillar`):**
   - Exact directed LFG edge invariants (`lfgEdge_spec`: polarity preservation, subformula
     label preservation, and monotone cut-size / proof-height propagation).
   - **Cut-Free `PK` LFG Acyclicity & Bounds:** zero directed cycles (`cutFreePK_lfg_acyclic`),
     every directed path has length `≤ 2 * proofHeight + 1` (`cutFreePK_lfg_path_len_le`) and
     traverses `≤ 1` axiom edge (`cutFreePK_lfg_at_most_one_axiom`).
   - **General `PK` Cycle Characterization & Non-Vacuity:** every directed cycle in general `PK`
     must traverse both `≥ 1` cut edge and `≥ 1` axiom edge (`pk_lfg_cycle_requires_cut_and_ax`),
     witnessed concretely by `pkCycleWitness_has_cycle`.
   - **Contraction Determinism & Carbone–Semmes / Buss Exponential Branching Bound:**
     contraction-free `PK` has out-degree `≤ 1` (`contrFreePK_lfg_out_unique`), while any cut-free
     `PK` derivation with `M` maximal directed paths from a node satisfies `M ≤ 2 ^ contrCount` and
     `Nat.log2 M ≤ contrCount` (`cutFreePK_contrCount_lower_bound`), tight on
     `contrBranchWitness_tight` (`contrCount = 1`, `2 = 2 ^ 1` paths).
4. **Grand Published Proof-Complexity Atlas Synthesis
   (`propositional_proof_lengths_buss95_grand_atlas`):**
   - Bridges Pillars 1–3 directly to `ExtendedAndSubstitutionFregeEquiv` (`EF ≡_p SF ≡_p SF₀₁ ≡_p CF`),
     `FregeTreeAndLogDepthEquiv` (`tF ≡_p F ≡_p NC¹-F`), `FregeRobustnessAndInvarianceAtlas`
     (universal basis & geometry invariance across arbitrary complete Boolean bases), and
     `TreeContractionAndBFVPAtlas` (Buss 1993 tree-contraction formula balancing `balanceFormula`).

## Scope & Transparency Notes

- All polynomial simulation degrees are explicit and constructive (`O(S^2)` `trF → tF`, `O(S)`
  pure-variable `trF → tF`, `O(S^3)` `F → SerialF`, `O(S^2)` `PK → tF/F`, `O(S^2)` `tF → PK`,
  `O(S^6)` `F → PK`, `O(S^3)` `EF → PureLit-rF`, `O(S^4)` `rF → EF`, `O(S^9)` `EF → tSF`,
  `O(S^36)` `SF → tSF`).
- `PK` and Logical Flow Graphs are formalized for finite-tree propositional sequent derivations
  over `BForm`; open proof-complexity separation conjectures discussed in Buss (1995) (such as
  whether `EF` super-polynomially separates from `F` or whether `PK` has super-polynomial cut
  speedup over cut-free `PK` on specific tautology families beyond the structural contraction
  bound) are intentionally not claimed.

## Primary References

- S. R. Buss, *Some Remarks on Lengths of Propositional Proofs*,
  *Archive for Mathematical Logic* 34(6):377–394, 1995, `doi:10.1007/BF02391554`.
- A. Carbone and S. Semmes, *Making proofs without adding structures*,
  *Bull. Symbolic Logic* 2(1):1–15, 1996.
- S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  *J. Symbolic Logic* 44(1):36–50, 1979.
- M. Dowd, *Propositional representation of arithmetic proofs*, PhD Thesis,
  University of Toronto, 1979.
- G. Krajiček and P. Pudlák, *Propositional proof systems, the consistency of first order
  theories and the complexity of computations*, *J. Symbolic Logic* 54(3):1063–1079, 1989.

All definitions are computable and all proofs rely solely on Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

namespace PNP.PropositionalProofLengthsBussAtlas

open PNP.FregeTreeAndDepth (BForm DAGFregeProof TreeFregeProof)
open PNP.FregeTreeAndLogDepth (frege_tree_dag_logdepth_grand_synthesis)
open PNP.GeneralFregeRobustness (ConnectiveSig FregeRule FregeSystem BasisOps)
open PNP.ReckhowBasisIndependence (CNFPEquiv fregeCNFSystem)
open PNP.BonetBussTreeFregeAndDeduction (treeFregeCNFSystem deductionFregeCNFSystem)
open PNP.FregeRobustnessAtlas (all_frege_geometries_and_bases_p_equiv)
open PNP.BussBalancedFormulaAndFrege (balanceFormula frege_proves_balanceFormula_iff)
open PNP.TreeContractionAndBFVPAtlas (buss93_tree_contraction_bfvp_grand_atlas)
open PNP.ExtendedAndSubstitutionFrege (PForm GenFregeDeriv stdPFormRules FDeriv PEFDeriv
  SFDeriv SF01Deriv CFDeriv sfToEFConst cookReckhowEFToSFConst efToCFConst cfToEFConst
  ef_p_equiv_sf ef_p_equiv_sf01 ef_p_equivalent_cf frege_ef_sf_cf_grand_equivalence)
open PNP.RenamingAndTreeSubstitutionFregeCore (pformDepth LitRenaming RFDeriv TRFDeriv TSFDeriv
  SerialFregeProof rfDeriv_sound trfDeriv_sound tsfDeriv_sound serialFrege_sound
  formSize_subst_litRenaming_le formDepth_subst_litRenaming_le formSize_subst_pureVar_eq
  formDepth_subst_pureVar_eq dagToTreePFormConst)
open PNP.BussRenamingFregeEquivEF (pureRFSimEFConst efToTSFConst trfToFDeriv
  trfToFDeriv_treeSize_le trfToFDeriv_treeSize_pureVar_le trf_p_equiv_tF trf_p_equiv_F
  rf_p_equiv_ef rf_p_equiv_sf rf_p_equiv_sf01 tsf_p_equiv_sf tsf_p_equiv_ef tsf_p_equiv_rf
  serialFrege_p_equiv_dagFrege buss95_frege_structural_equivalences)
open PNP.BussLogicalFlowGraphsAndPKStructure (PKDeriv SeqValid pkDeriv_sound OccNode EdgeKind
  LFGEdge LFGEdgeSpec LFGPath LFGPathPlus lfgMaxPaths pkCycleWitness contrBranchWitness
  pkToTreeFregeConst lfgEdge_spec cutFreePK_lfg_acyclic cutFreePK_lfg_path_len_le
  cutFreePK_lfg_at_most_one_axiom pk_lfg_cycle_requires_cut_and_ax pkCycleWitness_has_cycle
  contrFreePK_lfg_out_unique cutFreePK_contrCount_lower_bound contrBranchWitness_tight
  pk_p_equiv_dagFrege buss95_pk_frege_ef_lattice)

/-! ## Section 1: Pillar Packaging Theorems -/

/-- **Pillar 1 — Buss (1995) Core Proof Systems & Choice-Free Soundness
(`buss95_core_systems_and_soundness_pillar`):**
Packages semantic soundness for all five proof systems (`RFDeriv`, `TRFDeriv`, `TSFDeriv`,
`SerialFregeProof`, and `PKDeriv`) together with exact literal-renaming and pure-variable-renaming
size and depth bounds. -/
theorem buss95_core_systems_and_soundness_pillar :
    (∀ {goal : PForm}, RFDeriv goal → ∀ ρ : Nat → Bool, goal.eval ρ = true) ∧
    (∀ {φ : PForm}, TRFDeriv φ → ∀ ρ : Nat → Bool, φ.eval ρ = true) ∧
    (∀ {φ : PForm}, TSFDeriv φ → ∀ ρ : Nat → Bool, φ.eval ρ = true) ∧
    (∀ {φ : BForm}, SerialFregeProof φ → φ.IsTautology) ∧
    (∀ {allowCut : Bool} {Γ Δ : List BForm}, PKDeriv allowCut Γ Δ → SeqValid Γ Δ) ∧
    ((∀ (ρ : LitRenaming) (φ : PForm),
        (φ.subst ρ.toSubst).formSize ≤ 3 * φ.formSize ∧
        pformDepth (φ.subst ρ.toSubst) ≤ pformDepth φ + 1) ∧
     (∀ (ρ : LitRenaming), ρ.IsPureVar → ∀ φ : PForm,
        (φ.subst ρ.toSubst).formSize = φ.formSize ∧
        pformDepth (φ.subst ρ.toSubst) = pformDepth φ)) :=
  ⟨fun π ρ => rfDeriv_sound π ρ,
   fun d ρ => trfDeriv_sound d ρ,
   fun d ρ => tsfDeriv_sound d ρ,
   fun s => serialFrege_sound s,
   fun d => pkDeriv_sound d,
   ⟨fun ρ φ => ⟨formSize_subst_litRenaming_le ρ φ, formDepth_subst_litRenaming_le ρ φ⟩,
    fun ρ hρ φ => ⟨formSize_subst_pureVar_eq ρ hρ φ, formDepth_subst_pureVar_eq ρ hρ φ⟩⟩⟩

/-- **Pillar 2 — Sharp Buss (1995) Two-Tier Proof-Length Dichotomy
(`buss95_frege_and_ef_equivalence_pillar`):**
Packages the two sharp `p`-equivalence classes established constructively across Modules 2–3:
1. **Frege Tier (`PK ≡_p tF ≡_p F ≡_p trF ≡_p SerialF`):**
   - `trF → tF` literal-renaming collapse (`≤ (1 + 2 * renameDepth) * S`) with zero-blowup pure-var
     collapse (`≤ S`), plus full `trF ≡_p F`;
   - `SerialF ≡_p DAG-F` with spine length `steps.length + 1` and simultaneous `O(log S)` depth;
   - `PK ≡_p DAG-F` (`O(S^2)` forward, `O(S^6)` backward).
2. **Extended / Substitution Frege Tier (`PureLit-rF ≡_p rF ≡_p tSF ≡_p SF ≡_p SF₀₁ ≡_p EF`):**
   - `PureLit-rF ≡_p rF ≡_p EF` (`O(S^3)` forward with zero constants, `O(S^4)` backward);
   - `tSF ≡_p SF` (`O(S)` forward, `O(S^36)` backward) and `tSF ≡_p EF` (`O(S^9)` `EF → tSF`). -/
theorem buss95_frege_and_ef_equivalence_pillar :
    -- (1) Exact trF → tF bounds (general literal & zero-blowup pure variable) + trF ≡_p F
    ((∀ {φ : PForm} (d : TRFDeriv φ),
        (trfToFDeriv d).treeSize ≤ (1 + 2 * d.renameDepth) * d.treeSize) ∧
     (∀ {φ : PForm} {d : TRFDeriv φ}, d.IsPureVar →
        (trfToFDeriv d).treeSize ≤ d.treeSize) ∧
     ((∀ {φ : PForm} (d : TRFDeriv φ),
         ∃ π : GenFregeDeriv stdPFormRules [] φ, π.proofSize ≤ 3 * d.treeSize ^ 2) ∧
      (∀ {φ : PForm} (π : GenFregeDeriv stdPFormRules [] φ),
         ∃ d : TRFDeriv φ, d.treeSize ≤ dagToTreePFormConst * (π.proofSize + 1) ^ 3))) ∧
    -- (2) SerialFrege ≡_p DAGFrege with O(log S) formula depth
    ((∀ {φ : BForm} (s : SerialFregeProof φ),
        ∃ π : DAGFregeProof φ, π.dagSize ≤ s.totalSize ∧ π.dagMaxDepth ≤ s.maxDepth) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ s : SerialFregeProof φ,
          s.spineLen = π.steps.length + 1 ∧
          s.totalSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
          s.maxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) ∧
    -- (3) PK ≡_p DAGFrege (O(S^2) forward, O(S^6) backward)
    ((∀ {φ : BForm} (d : PKDeriv true [] [φ]),
        ∃ π : DAGFregeProof φ, π.dagSize ≤ (pkToTreeFregeConst + 200) * d.proofSize ^ 2) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ d : PKDeriv true [] [φ], d.proofSize ≤ 250 * (3500 * (π.dagSize + 1) ^ 3) ^ 2)) ∧
    -- (4) PureLit-rF ≡_p rF ≡_p EF
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : RFDeriv goal, π'.IsPureLit ∧
          π'.proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3) ∧
     (∀ {goal : PForm} (π : RFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    -- (5) tSF ≡_p SF and tSF ≡_p EF
    (((∀ {goal : PForm} (π : TSFDeriv goal),
         ∃ π' : SFDeriv goal, π'.proofSize ≤ π.treeSize) ∧
      (∀ {goal : PForm} (π : SFDeriv goal),
         ∃ π' : TSFDeriv goal,
           π'.treeSize ≤ efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9)) ∧
     ((∀ {goal : PForm} (π : TSFDeriv goal),
         ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.treeSize + 1) ^ 4) ∧
      (∀ {goal : PForm} (π : PEFDeriv [] goal),
         ∃ π' : TSFDeriv goal, π'.treeSize ≤ efToTSFConst * (π.proofSize + 1) ^ 9))) :=
  ⟨⟨fun d => trfToFDeriv_treeSize_le d,
    fun {_} {_} hp => trfToFDeriv_treeSize_pureVar_le hp,
    trf_p_equiv_F⟩,
   serialFrege_p_equiv_dagFrege,
   pk_p_equiv_dagFrege,
   rf_p_equiv_ef,
   ⟨tsf_p_equiv_sf, tsf_p_equiv_ef⟩⟩

/-- **Pillar 3 — Logical Flow Graphs & `PK` Structural Lower-Bound Machinery
(`buss95_lfg_and_pk_structure_pillar`):**
Packages exact directed LFG edge invariants (`lfgEdge_spec`), cut-free `PK` acyclicity, `2H + 1`
path-length bound and `≤ 1` axiom invariant, general `PK` cycle characterization (requiring both
a cut edge and an axiom edge) plus concrete cycle witness `pkCycleWitness`, contraction-free
out-degree-`≤ 1` determinism, and the Carbone–Semmes / Buss `2 ^ contrCount` branching lower bound
together with its tight witness `contrBranchWitness`. -/
theorem buss95_lfg_and_pk_structure_pillar :
    (∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
        {k : EdgeKind} {u v : OccNode}, LFGEdge d k u v → LFGEdgeSpec d k u v) ∧
    (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode), IsEmpty (LFGPathPlus d u u)) ∧
    (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) {u v : OccNode} (p : LFGPath d u v),
      p.len ≤ 2 * d.proofHeight + 1 ∧ p.axEdges ≤ 1) ∧
    ((∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) {u : OccNode}
        (c : LFGPathPlus d u u), 1 ≤ c.toPath.cutEdges ∧ 1 ≤ c.toPath.axEdges) ∧
     Nonempty (LFGPathPlus pkCycleWitness
       ⟨[false], .suc, 0, [.left]⟩ ⟨[false], .suc, 0, [.left]⟩)) ∧
    (∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ),
      d.contrCount = 0 → ∀ {k₁ k₂ : EdgeKind} {u v₁ v₂ : OccNode},
        LFGEdge d k₁ u v₁ → LFGEdge d k₂ u v₂ → k₁ = k₂ ∧ v₁ = v₂) ∧
    ((∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode) {M : Nat},
        M ≤ (lfgMaxPaths d u).length → M ≤ 2 ^ d.contrCount ∧ Nat.log2 M ≤ d.contrCount) ∧
     (contrBranchWitness.contrCount = 1 ∧
      (lfgMaxPaths contrBranchWitness ⟨[], .ant, 1, []⟩).length = 2)) :=
  ⟨fun {_ _ _} d {_ _ _} h => lfgEdge_spec d h,
   fun d u => cutFreePK_lfg_acyclic d u,
   fun {_ _} d {_ _} p => ⟨cutFreePK_lfg_path_len_le d p, cutFreePK_lfg_at_most_one_axiom d p⟩,
   ⟨fun {_ _ _} d {_} c => pk_lfg_cycle_requires_cut_and_ax d c, pkCycleWitness_has_cycle⟩,
   fun {_ _ _} d hcf {_ _ _ _ _} h1 h2 => contrFreePK_lfg_out_unique d hcf h1 h2,
   ⟨fun {_ _} d u {_} hM => cutFreePK_contrCount_lower_bound d u hM, contrBranchWitness_tight⟩⟩

/-! ## Section 2: Grand Unified Capstone Atlas -/

/-- **Grand Atlas — Buss (1995) Propositional Proof Lengths, Renaming/Tree-SF, Logical Flow Graphs,
& Published Proof-Complexity Synthesis (`propositional_proof_lengths_buss95_grand_atlas`):**
Unifies all four verified pillars into one self-contained theorem:
1. Core proof systems (`RFDeriv`, `TRFDeriv`, `TSFDeriv`, `SerialFregeProof`, `PKDeriv`),
   choice-free soundness, and exact literal / pure-variable renaming bounds;
2. Sharp Buss (1995) two-tier dichotomy separating the Frege tier
   (`PK ≡_p tF ≡_p F ≡_p trF ≡_p SerialF`) from the Extended/Substitution Frege tier
   (`PureLit-rF ≡_p rF ≡_p tSF ≡_p SF ≡_p SF₀₁ ≡_p EF`);
3. Logical Flow Graph structural theory for Gentzen `PK` (cut-free acyclicity, `2H + 1` path bound,
   general `PK` cycle characterization + witness, contraction-free determinism, and the tight
   Carbone–Semmes / Buss `2 ^ contrCount` bound);
4. Direct bridges to published `ExtendedAndSubstitutionFregeEquiv` (`EF ≡_p SF ≡_p SF₀₁ ≡_p CF`),
   `FregeTreeAndLogDepthEquiv` (`tF ≡_p F` with `O(log S)` depth), `FregeRobustnessAndInvarianceAtlas`
   (universal basis & geometry invariance), and `TreeContractionAndBFVPAtlas` (Buss 1993
   `balanceFormula`). -/
theorem propositional_proof_lengths_buss95_grand_atlas :
    -- (1) Core proof systems, choice-free soundness, and renaming bounds
    ((∀ {goal : PForm}, RFDeriv goal → ∀ ρ : Nat → Bool, goal.eval ρ = true) ∧
     (∀ {φ : PForm}, TRFDeriv φ → ∀ ρ : Nat → Bool, φ.eval ρ = true) ∧
     (∀ {φ : PForm}, TSFDeriv φ → ∀ ρ : Nat → Bool, φ.eval ρ = true) ∧
     (∀ {φ : BForm}, SerialFregeProof φ → φ.IsTautology) ∧
     (∀ {allowCut : Bool} {Γ Δ : List BForm}, PKDeriv allowCut Γ Δ → SeqValid Γ Δ) ∧
     ((∀ (ρ : LitRenaming) (φ : PForm),
         (φ.subst ρ.toSubst).formSize ≤ 3 * φ.formSize ∧
         pformDepth (φ.subst ρ.toSubst) ≤ pformDepth φ + 1) ∧
      (∀ (ρ : LitRenaming), ρ.IsPureVar → ∀ φ : PForm,
         (φ.subst ρ.toSubst).formSize = φ.formSize ∧
         pformDepth (φ.subst ρ.toSubst) = pformDepth φ))) ∧
    -- (2) Sharp Buss (1995) two-tier proof-length dichotomy (Frege tier vs EF/SF tier)
    (((∀ {φ : PForm} (d : TRFDeriv φ),
         (trfToFDeriv d).treeSize ≤ (1 + 2 * d.renameDepth) * d.treeSize) ∧
      (∀ {φ : PForm} {d : TRFDeriv φ}, d.IsPureVar →
         (trfToFDeriv d).treeSize ≤ d.treeSize) ∧
      ((∀ {φ : PForm} (d : TRFDeriv φ),
          ∃ π : GenFregeDeriv stdPFormRules [] φ, π.proofSize ≤ 3 * d.treeSize ^ 2) ∧
       (∀ {φ : PForm} (π : GenFregeDeriv stdPFormRules [] φ),
          ∃ d : TRFDeriv φ, d.treeSize ≤ dagToTreePFormConst * (π.proofSize + 1) ^ 3))) ∧
     ((∀ {φ : BForm} (s : SerialFregeProof φ),
         ∃ π : DAGFregeProof φ, π.dagSize ≤ s.totalSize ∧ π.dagMaxDepth ≤ s.maxDepth) ∧
      (∀ {φ : BForm} (π : DAGFregeProof φ),
         ∃ s : SerialFregeProof φ,
           s.spineLen = π.steps.length + 1 ∧
           s.totalSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
           s.maxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) ∧
     ((∀ {φ : BForm} (d : PKDeriv true [] [φ]),
         ∃ π : DAGFregeProof φ, π.dagSize ≤ (pkToTreeFregeConst + 200) * d.proofSize ^ 2) ∧
      (∀ {φ : BForm} (π : DAGFregeProof φ),
         ∃ d : PKDeriv true [] [φ], d.proofSize ≤ 250 * (3500 * (π.dagSize + 1) ^ 3) ^ 2)) ∧
     ((∀ {goal : PForm} (π : PEFDeriv [] goal),
         ∃ π' : RFDeriv goal, π'.IsPureLit ∧
           π'.proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : RFDeriv goal),
         ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
     (((∀ {goal : PForm} (π : TSFDeriv goal),
          ∃ π' : SFDeriv goal, π'.proofSize ≤ π.treeSize) ∧
       (∀ {goal : PForm} (π : SFDeriv goal),
          ∃ π' : TSFDeriv goal,
            π'.treeSize ≤ efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9)) ∧
      ((∀ {goal : PForm} (π : TSFDeriv goal),
          ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.treeSize + 1) ^ 4) ∧
       (∀ {goal : PForm} (π : PEFDeriv [] goal),
          ∃ π' : TSFDeriv goal, π'.treeSize ≤ efToTSFConst * (π.proofSize + 1) ^ 9)))) ∧
    -- (3) Logical Flow Graphs & Gentzen PK structural theorems
    ((∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
         {k : EdgeKind} {u v : OccNode}, LFGEdge d k u v → LFGEdgeSpec d k u v) ∧
     (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode), IsEmpty (LFGPathPlus d u u)) ∧
     (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) {u v : OccNode} (p : LFGPath d u v),
       p.len ≤ 2 * d.proofHeight + 1 ∧ p.axEdges ≤ 1) ∧
     ((∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) {u : OccNode}
         (c : LFGPathPlus d u u), 1 ≤ c.toPath.cutEdges ∧ 1 ≤ c.toPath.axEdges) ∧
      Nonempty (LFGPathPlus pkCycleWitness
        ⟨[false], .suc, 0, [.left]⟩ ⟨[false], .suc, 0, [.left]⟩)) ∧
     (∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ),
       d.contrCount = 0 → ∀ {k₁ k₂ : EdgeKind} {u v₁ v₂ : OccNode},
         LFGEdge d k₁ u v₁ → LFGEdge d k₂ u v₂ → k₁ = k₂ ∧ v₁ = v₂) ∧
     ((∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode) {M : Nat},
         M ≤ (lfgMaxPaths d u).length → M ≤ 2 ^ d.contrCount ∧ Nat.log2 M ≤ d.contrCount) ∧
      (contrBranchWitness.contrCount = 1 ∧
       (lfgMaxPaths contrBranchWitness ⟨[], .ant, 1, []⟩).length = 2))) ∧
    -- (4) Published EF/SF/SF01/CF, Frege tree/log-depth, basis-invariance, & Buss (1993) bridges
    ((((∀ {goal : PForm} (π : PEFDeriv [] goal),
          ∃ π' : SFDeriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
        (∀ {goal : PForm} (π : SFDeriv goal),
          ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
       ((∀ {goal : PForm} (π : PEFDeriv [] goal),
          ∃ π' : SF01Deriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
        (∀ {goal : PForm} (π : SF01Deriv goal),
          ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
       ((∀ {goal : PForm} (π : PEFDeriv [] goal),
          ∃ π' : CFDeriv goal, π'.proofSize ≤ efToCFConst * (π.proofSize + 1)) ∧
        (∀ {goal : PForm} (π : CFDeriv goal),
          ∃ π' : PEFDeriv [] goal,
            π'.proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2))) ∧
     ((∀ {φ : BForm} (π : TreeFregeProof φ),
         ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth) ∧
      (∀ {φ : BForm} (π : DAGFregeProof φ),
         ∃ π' : TreeFregeProof φ,
           π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
           π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) ∧
     (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
         (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
         (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
       CNFPEquiv (fregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
       CNFPEquiv (treeFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂) ∧
       CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂)) ∧
     (∀ φ : BForm,
       (∀ ρ : Nat → Bool, (balanceFormula φ).bEval ρ = φ.bEval ρ) ∧
       (balanceFormula φ).bDepth ≤ 18 * Nat.log2 φ.bSize + 18 ∧
       (balanceFormula φ).bSize ≤ 12288 * φ.bSize ^ 12 ∧
       (frege_proves_balanceFormula_iff φ).dagSize ≤ 2 * 10 ^ 16 * φ.bSize ^ 24)) := by
  have hEF := frege_ef_sf_cf_grand_equivalence
  have hF := frege_tree_dag_logdepth_grand_synthesis
  have hB93 := buss93_tree_contraction_bfvp_grand_atlas
  exact ⟨buss95_core_systems_and_soundness_pillar,
    buss95_frege_and_ef_equivalence_pillar,
    buss95_lfg_and_pk_structure_pillar,
    ⟨⟨hEF.2.2.1, hEF.2.2.2.1, hEF.2.2.2.2.1⟩,
     hF.1,
     fun sys₁ ops₁ sys₂ ops₂ =>
       let hR := all_frege_geometries_and_bases_p_equiv sys₁ ops₁ sys₂ ops₂
       ⟨hR.1, hR.2.1, hR.2.2.1⟩,
     hB93.2.2.1.1⟩⟩

end PNP.PropositionalProofLengthsBussAtlas
