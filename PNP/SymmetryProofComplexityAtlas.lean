/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SymmetryRuleResolutionCore
import PNP.KrishnamurthySymResUpperBounds
import PNP.UrquhartAsymmetricSymResLowerBounds
import PNP.InterferenceDeletionAndSRAtlas
import PNP.SubResolutionGrandAtlas

/-!
# Symmetry Proof-Complexity Grand Atlas: Krishnamurthy, Urquhart, Sub-Resolution, and `SR⁻`

This synthesis module assembles the complete proof-complexity atlas for symmetry-augmented
propositional proof systems, uniting:

1. **Core Symmetry Proof Systems & Automorphism Collapse (`PNP.SymmetryRuleResolutionCore`):**
   - Signed literal permutations `SignedPerm n`, global clause-set automorphisms
     `IsCNFAutomorphism F π`, local symmetries `IsLocalSymmetry`, and strict rigidity
     `IsRigidCNF F` (`Aut(F) = {id}`).
   - `Sym-Res`, `Sym-Tree-Res`, `Sym-Frege`, and `Sym-PC` semantic transport, choice-free
     soundness (`symRes_sound`, `symTreeRes_sound`), `DAGRes ≤_p Sym-Res`, `Sym-Tree-Res ≤_p
     Sym-Res`, the finite-subgroup quotient unfolding `symRes_to_dagRes_of_aut_bound`
     (`size ≤ B · S`, `width ≤ W`), and the exact rigidity collapse `symRes_eq_dagRes_of_rigid`
     (`size = S`, `width ≤ W`).
2. **Krishnamurthy's (1985) Polynomial Upper Bounds & `DAGRes ⊊_p Sym-Res`
   (`PNP.KrishnamurthySymResUpperBounds`, *Acta Informatica* 22(3):253–275, 1985,
   `doi:10.1007/BF00265682`):**
   - Faithful `S_{n+1} × S_n ↪ Aut(phpCNF n)` and `S_{2m+1} ↪ Aut(count2CNF m)`.
   - Explicit `O(n^2)` `Sym-Res` refutations of `phpCNF n`, `bijectivePHPCNF n`, and `count2CNF m`.
   - Unconditional exponential separation `DAGRes ⊊_p Sym-Res` (`dagRes_strictly_below_symRes_via_php`).
3. **Urquhart's (1999) Rigidification, `2^{Ω(n)}` Lower Bounds & Separations
   (`PNP.UrquhartAsymmetricSymResLowerBounds`, *Discrete Appl. Math.* 96–97:177–193, 1999,
   `doi:10.1016/S0166-218X(99)00039-6`):**
   - Generic asymmetric rigidification `rigidifyCNF W F` (`Aut = {id}`, unsatisfiability
     preservation, size/width-nonincreasing `DAGRes` projection).
   - Unconditional `2^{Ω(n)}` `Sym-Res` lower bounds on `rigidTseitinCNF`, `rigidGridTseitinCNF`,
     and `rigidExpanderMod2CNF n` (`1208 ≤ n`).
   - Unconditional non-simulation of `Res(⊕)`, `PC_{𝔽₂}`, `AC⁰[2]`-Frege, `PK`-Frege, `Frege`,
     `EF`, and `ER` by `Sym-Res`, plus unconditional `p`-incomparability `Sym-Res ∥_p PC_{𝔽₂}`.
4. **Sub-Resolution, CDCL & Buss–Thapen `SR⁻` Integration (`PNP.SubResolutionGrandAtlas`,
   `PNP.InterferenceDeletionAndSRAtlas`, *LMCS* 17(2):12, 2021,
   `doi:10.23638/lmcs-17(2:12)2021`):**
   - Complete strict dominance chain
     `UnitRes ≡_p InputRes ⊊_p {TreeRes ⋈_p OrderedRes} ⊊_p RegularRes ⊊_p PoolRes ≤_p DAGRes`
     `≡_p CDCL ⊊_p Sym-Res`, alongside `LinearRes ⊊_p Sym-Res` and `Sym-Tree-Res ≤_p Sym-Res`.
   - Single-step `SR⁻` embedding of every global symmetry-breaking clause `[l.neg, π(l)]`
     (`globalSymBreak_is_srStep`) alongside the full Buss–Thapen interference/deletion atlas.
-/

namespace PNP.SymmetryProofComplexityAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OntoAndBijectivePHPCore
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause
open PNP.ResXorLinearAlgebraCore
open PNP.AC02FregeWRPBarrier
open PNP.AlgebraicProofCore
open PNP.TC0Frege
open PNP.PKFregeToFregeCompiler
open PNP.ExtendedResAndPR
open PNP.BussThapen hiding negLit
open PNP.SubResolutionHierarchyCore
open PNP.LinearAndInputResSeparations
open PNP.RegularResAndROBP (regularResSystem)
open PNP.PoolResolution
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.SubResolutionGrandAtlas
open PNP.SymmetryRule
open PNP.KrishnamurthySymRes
open PNP.UrquhartSymRes

/-! ## Section 1: Strict Dominance of `Sym-Res` Over the Complete Sub-Resolution & CDCL Lattice -/

private theorem strict_below_symRes_of_le_dagRes {S : CNFProofSystem}
    (hS : PSimulates dagResSystem S) :
    PSimulates symResSystem S ∧ ¬ PSimulates S symResSystem :=
  ⟨PSimulates.trans dagRes_le_symRes hS,
   fun h => dagRes_cannot_p_simulate_symRes (PSimulates.trans hS h)⟩

/-- **`UnitRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Unit Resolution. -/
theorem unitRes_strictly_below_symRes :
    PSimulates symResSystem unitResSystem ∧ ¬ PSimulates unitResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes
    (PSimulates.trans inputRes_strictly_p_dominated_by_dagRes.1 chang_unitRes_p_equiv_inputRes.2)

/-- **`InputRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Input Resolution. -/
theorem inputRes_strictly_below_symRes :
    PSimulates symResSystem inputResSystem ∧ ¬ PSimulates inputResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes inputRes_strictly_p_dominated_by_dagRes.1

/-- **`TreeRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Tree Resolution. -/
theorem treeRes_strictly_below_symRes :
    PSimulates symResSystem treeResSystem ∧ ¬ PSimulates treeResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes treeRes_strictly_p_dominated_by_dagRes.1

/-- **`OrderedRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Ordered Resolution. -/
theorem orderedRes_strictly_below_symRes :
    PSimulates symResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes orderedRes_strictly_p_dominated_by_dagRes.1

/-- **`LinearRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Linear Resolution. -/
theorem linearRes_strictly_below_symRes :
    PSimulates symResSystem linearResSystem ∧ ¬ PSimulates linearResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes dagRes_p_simulates_linearRes

/-- **`RegularRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Regular Resolution. -/
theorem regularRes_strictly_below_symRes :
    PSimulates symResSystem regularResSystem ∧ ¬ PSimulates regularResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes regularRes_strictly_p_dominated_by_dagRes.1

/-- **`PoolRes ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates Pool Resolution. -/
theorem poolRes_strictly_below_symRes :
    PSimulates symResSystem poolResSystem ∧ ¬ PSimulates poolResSystem symResSystem :=
  strict_below_symRes_of_le_dagRes dagRes_p_simulates_poolRes

/-- **`CDCL ⊊_p Sym-Res` (unconditional):** `Sym-Res` strictly `p`-dominates `CDCL+Restarts`
(via `CDCL ≡_p DAGRes ⊊_p Sym-Res`). -/
theorem cdcl_strictly_below_symRes :
    PSimulates symResSystem cdclSystem ∧ ¬ PSimulates cdclSystem symResSystem :=
  strict_below_symRes_of_le_dagRes cdcl_equiv_dagRes.2

/-! ## Section 2: Unified Symmetry Proof-Complexity Grand Atlas -/

/-- **Bundled Symmetry Proof-Complexity Grand Atlas (`SymmetryAtlas`):**
Collects all core soundness, automorphism-quotient unfolding, rigidity collapse, Krishnamurthy
upper-bound, Urquhart lower-bound, exponential separation, sub-Resolution/CDCL dominance, and
Buss–Thapen `SR⁻` integration theorems in a single audit-ready structure. -/
structure SymmetryAtlas : Prop where
  -- Core soundness & simulation foundations for `Sym-Res`, `Sym-Tree-Res`, `Sym-Frege`, and
  -- `Sym-PC` semantic transport.
  core_soundness_and_sims :
    (∀ {n : Nat} {cnf : CNF n}, SymResProof cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n}, SymTreeResProof cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n}, SymFregeProof cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n} {π : SignedPerm n}, IsCNFAutomorphism cnf π →
      ∀ {P : Assignment n → Prop}, (∀ α, cnf.eval α = true → P α) →
      ∀ α, cnf.eval α = true → P (π.invPerm.actAssign α)) ∧
    PSimulates symResSystem dagResSystem ∧
    PSimulates symResSystem symTreeResSystem
  -- Finite-subgroup quotient unfolding (`size ≤ B · S`, `width ≤ W`) and strict rigidity
  -- collapse (`size = S`, `width ≤ W`).
  quotient_and_rigidity_collapse :
    (∀ {n B : Nat} {cnf : CNF n} (G : AutSubgroupList cnf), G.elems.length ≤ B →
      ∀ (π : SymResProof cnf),
      (∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → p ∈ G.elems) →
      ∃ π' : DAGResProof cnf,
        π'.size = π.size * G.elems.length ∧ π'.size ≤ B * π.size ∧ π'.width ≤ π.width) ∧
    (∀ {n : Nat} {cnf : CNF n}, IsRigidCNF cnf → ∀ π : SymResProof cnf,
      ∃ π' : DAGResProof cnf, π'.size = π.size ∧ π'.width ≤ π.width)
  -- Krishnamurthy (1985): faithful `S_{n+1} × S_n ↪ Aut(phpCNF n)`, `O(n^2)` `Sym-Res`
  -- refutations of `phpCNF n`, `bijectivePHPCNF n`, and `count2CNF m`, and unconditional
  -- `DAGRes ⊊_p Sym-Res`.
  krishnamurthy_upper_bounds_and_sep :
    (∀ {n : Nat}, 1 ≤ n → ∀ {σ₁ σ₂ : FinPerm (n + 1)} {τ₁ τ₂ : FinPerm n},
      phpPerm n σ₁ τ₁ = phpPerm n σ₂ τ₂ → σ₁ = σ₂ ∧ τ₁ = τ₂) ∧
    (∀ (n : Nat) (σ : FinPerm (n + 1)) (τ : FinPerm n),
      IsCNFAutomorphism (phpCNF n) (phpPerm n σ τ) ∧
      IsCNFAutomorphism (bijectivePHPCNF n) (phpPerm n σ τ)) ∧
    (∀ (m : Nat) (σ : FinPerm (2 * m + 1)),
      IsCNFAutomorphism (count2CNF m) (count2Perm m σ)) ∧
    (∀ n : Nat, ∃ π : SymResProof (phpCNF n), π.size ≤ 4 * (n + 1) ^ 2) ∧
    (∀ n : Nat, ∃ π : SymResProof (bijectivePHPCNF n), π.size ≤ 4 * (n + 1) ^ 2) ∧
    (∀ m : Nat, ∃ π : SymResProof (count2CNF m), π.size ≤ 8 * (m + 1) ^ 2) ∧
    (PSimulates symResSystem dagResSystem ∧ ¬ PSimulates dagResSystem symResSystem)
  -- Urquhart (1999): generic rigidification (`Aut = {id}`, unsat, `DAGRes` projection),
  -- general rigid expander Tseitin LB, `2^{Ω(m^2)}` 4D-grid Tseitin LB, and `2^{Ω(n)}`
  -- `rigidExpanderMod2CNF n` LB.
  urquhart_rigidification_and_lower_bounds :
    (∀ {n W : Nat} {F : CNF n}, 2 ≤ W → (∀ c ∈ F, clauseWidth c ≤ W) → W + 1 ≤ n →
      IsRigidCNF (rigidifyCNF W F)) ∧
    (∀ {n : Nat} (W : Nat) {F : CNF n} (π : DAGResProof (rigidifyCNF W F)),
      ∃ π' : DAGResProof F, π'.size ≤ π.size ∧ π'.width ≤ π.width) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      IsRigidCNF (rigidGridTseitinCNF m hm) ∧
      (rigidGridTseitinCNF m hm).Unsatisfiable ∧
      ∀ π : SymResProof (rigidGridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∀ {n : Nat}, 1208 ≤ n →
      IsRigidCNF (rigidExpanderMod2CNF n) ∧
      (rigidExpanderMod2CNF n).Unsatisfiable ∧
      (∀ π : SymResProof (rigidExpanderMod2CNF n), 2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
      (∀ π : SymResProof (rigidExpanderMod2CNF n),
        2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size))
  -- Unconditional non-simulations above `Sym-Res` (`Res(⊕)`, `PC_{𝔽₂}`, `AC⁰[2]`-Frege,
  -- `PK`-Frege, `Frege`, `EF`, `ER`) and unconditional `p`-incomparability `Sym-Res ∥_p PC_{𝔽₂}`.
  upper_separations_and_incomparability :
    ¬ PSimulates symResSystem parityExtendedSystem ∧
    ¬ PSimulates symResSystem dagResXorSystem ∧
    (¬ PSimulates symResSystem (pcCNFSystem (ZMod 2)) ∧
      ¬ PSimulates (pcCNFSystem (ZMod 2)) symResSystem) ∧
    ¬ PSimulates symResSystem (ac02FregeSystem 6) ∧
    ¬ PSimulates symResSystem pkFregeSystem ∧
    ¬ PSimulates symResSystem fregeSystem ∧
    ¬ PSimulates symResSystem efSymbolSystem ∧
    ¬ PSimulates symResSystem erSystem
  -- Complete strict dominance of `Sym-Res` over the sub-Resolution and `CDCL` lattice.
  sub_resolution_and_cdcl_dominance :
    (PSimulates symResSystem unitResSystem ∧ ¬ PSimulates unitResSystem symResSystem) ∧
    (PSimulates symResSystem inputResSystem ∧ ¬ PSimulates inputResSystem symResSystem) ∧
    (PSimulates symResSystem treeResSystem ∧ ¬ PSimulates treeResSystem symResSystem) ∧
    (PSimulates symResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem symResSystem) ∧
    (PSimulates symResSystem linearResSystem ∧ ¬ PSimulates linearResSystem symResSystem) ∧
    (PSimulates symResSystem regularResSystem ∧ ¬ PSimulates regularResSystem symResSystem) ∧
    (PSimulates symResSystem poolResSystem ∧ ¬ PSimulates poolResSystem symResSystem) ∧
    (PSimulates symResSystem cdclSystem ∧ ¬ PSimulates cdclSystem symResSystem)
  -- Global symmetry breaking embeds into Buss–Thapen `SR⁻` (`globalSymBreak_is_srStep`),
  -- united with the complete `BussThapenAtlas`.
  buss_thapen_sr_integration :
    (∀ {n : Nat} {F : CNF n} {π : SignedPerm n},
      IsCNFAutomorphism F π → ∀ l : Lit n,
        Nonempty (SRStep F [l.neg, π.actLit l] (globalSymBreakSubst π l))) ∧
    BussThapenAtlas

/-- **Symmetry Proof-Complexity Grand Atlas Theorem (`symmetry_proof_complexity_grand_atlas`):**
Master capstone theorem assembling all symmetry-rule soundness, quotient/rigidity collapse,
Krishnamurthy upper bounds, Urquhart rigidification lower bounds, algebraic/Frege/ER separations,
`Sym-Res ∥_p PC_{𝔽₂}` incomparability, sub-Resolution/CDCL strict dominance, and Buss–Thapen
`SR⁻` integration inside Lean 4. -/
theorem symmetry_proof_complexity_grand_atlas : SymmetryAtlas where
  core_soundness_and_sims :=
    ⟨fun π => symRes_sound π,
     fun t => symTreeRes_sound t,
     fun π => symFrege_sound π,
     fun {_ _ _} hπ {_} hP => symPC_semantic_transport hπ hP,
     dagRes_le_symRes,
     symTreeRes_le_symRes⟩
  quotient_and_rigidity_collapse :=
    ⟨fun G hB π hmemG => symRes_to_dagRes_of_aut_bound G hB π hmemG,
     fun hrig π => symRes_eq_dagRes_of_rigid hrig π⟩
  krishnamurthy_upper_bounds_and_sep :=
    ⟨fun {_} hn {_ _ _ _} h => phpPerm_injective hn h,
     krishnamurthy_symRes_symmetric_ub.1,
     krishnamurthy_symRes_symmetric_ub.2.1,
     krishnamurthy_symRes_symmetric_ub.2.2.1,
     krishnamurthy_symRes_symmetric_ub.2.2.2.1,
     krishnamurthy_symRes_symmetric_ub.2.2.2.2,
     ⟨dagRes_strictly_below_symRes_via_php.1, dagRes_strictly_below_symRes_via_php.2.1⟩⟩
  urquhart_rigidification_and_lower_bounds :=
    ⟨fun hW2 hFw hWn => rigidifyCNF_isRigid hW2 hFw hWn,
     fun {_} W {_} π => rigidifyCNF_project_dagRes W π,
     fun m hm => rigidGridTseitinCNF_symRes_exp_lb m hm,
     fun hn => urquhart_symRes_exp_lb hn⟩
  upper_separations_and_incomparability :=
    ⟨symRes_cannot_p_simulate_parityExtended,
     symRes_cannot_p_simulate_dagResXor,
     symRes_p_incomparable_pcF2,
     symRes_cannot_p_simulate_ac02Frege,
     symRes_cannot_p_simulate_pkFrege,
     symRes_cannot_p_simulate_frege,
     symRes_cannot_p_simulate_efSymbol,
     symRes_cannot_p_simulate_er⟩
  sub_resolution_and_cdcl_dominance :=
    ⟨unitRes_strictly_below_symRes,
     inputRes_strictly_below_symRes,
     treeRes_strictly_below_symRes,
     orderedRes_strictly_below_symRes,
     linearRes_strictly_below_symRes,
     regularRes_strictly_below_symRes,
     poolRes_strictly_below_symRes,
     cdcl_strictly_below_symRes⟩
  buss_thapen_sr_integration :=
    ⟨fun hπ l => globalSymBreak_is_srStep hπ l,
     buss_thapen_interference_deletion_sr_grand_atlas⟩

end PNP.SymmetryProofComplexityAtlas
