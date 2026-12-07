/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussThapenRATNoDeletionLowerBound

/-!
# Interference, Deletion & Substitution Redundancy: Atlas of the Buss–Thapen Systems

This module assembles the results of Samuel R. Buss and Neil Thapen, *"DRAT and Propagation
Redundancy Proofs Without New Variables"* (*SAT* 2019; *Logical Methods in Computer Science*
17(2):12, 2021, `doi:10.23638/LMCS-17(2:12)2021`), as formalized in
`PNP.DeletionAndSubstitutionRedundancyCore`, `PNP.BussThapenBitPHPSPRProofs`,
`PNP.BussThapenDeletionCollapseAndPolyProofs`, and `PNP.BussThapenRATNoDeletionLowerBound`,
and relates them to the existing extended-resolution infrastructure (`PNP.ExtendedResEquivEF`,
`PNP.PRSimulatesInER`, `PNP.PRWithoutNewVarsEquiv`).

## Main Results

1. **With new variables (or padded extension slots):** `ER ≡_p EF`, `PR⁻ ≤_p ER`, and `ER` / `EF`
   are effectively simulated by `RAT⁻` and `PR⁻` on padded formulas (Kiesl–Rebola-Pardo–Heule).
   The simulation of `DSR` by `ER` (Buss–Thapen Theorem 2.1) is not formalized here.
2. **Without new variables (Buss–Thapen Figure 1):**
   `DAGRes ≡_p RUP ≤_p RAT⁻ ≤_p SPR⁻ ≤_p PR⁻ ≤_p SR⁻ ≤_p DSR⁻`,
   `RAT⁻ ≤_p DRAT⁻ ≤_p DSPR⁻ ≤_p DPR⁻ ≤_p DSR⁻`, and the deletion collapse
   `DRAT⁻ ≡_p DSPR⁻ ≡_p DPR⁻`.
3. **Bit pigeonhole separations:** polynomial-size `SPR⁻`, `SR⁻`, and `DRAT⁻` refutations of
   `bitPHPCNF m` against the `2 ^ (2 ^ m / 96)` `RAT⁻` lower bound, hence `RAT⁻ ⊊_p SPR⁻` and
   `RAT⁻ ⊊_p DRAT⁻` (Buss–Thapen Corollary 5.5), and — as a corollary of the same lower bound through
   `DAGRes ≤_p RAT⁻` — an exponential `DAGRes` lower bound on `bitPHPCNF m` and
   `DAGRes ⊊_p SPR⁻`.
4. **Master synthesis:** `buss_thapen_interference_deletion_sr_grand_atlas`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.BussThapen

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR

/-! ## Section 1: Resolution Lower Bound on `BPHP` via `DAGRes ≤_p RAT⁻` -/

/-- Compile a `DAGRes` refutation into a `RAT⁻` refutation of at most twice the size. -/
def dagResToRATProof {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : RATProof cnf :=
  rupProof_to_ratProof (dagResToRUP π)

/-- `dagResToRATProof` at most doubles the size. -/
theorem dagResToRATProof_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToRATProof π).size ≤ 2 * π.size := by
  dsimp only [dagResToRATProof]
  rw [rupProof_to_ratProof_size]
  exact dagResToRUP_size π

/-- **Exponential `DAGRes` lower bound on `bitPHPCNF m` (corollary of the `RAT⁻` bound):** for
`m ≥ 4`, every resolution refutation of `bitPHPCNF m` has `2 * size ≥ 2 ^ (2 ^ m / 96)`. -/
theorem bitPHPCNF_dagRes_exp_lb {m : Nat} (hm : 4 ≤ m) (π : DAGResProof (bitPHPCNF m)) :
    2 ^ (2 ^ m / 96) ≤ 2 * π.size :=
  Nat.le_trans (bitPHPCNF_ratNoDel_exp_lb hm (dagResToRATProof π)) (dagResToRATProof_size π)

/-- `RAT⁻ ≥_p DAGRes` (through `RUP`). -/
theorem ratNoDel_p_simulates_dagRes : PSimulates ratNoDelSystem dagResSystem :=
  pSimulates_trans (interference_hierarchy_p_simulations).1 dagRes_p_equiv_rup.1

/-- **`DAGRes ⊊_p SPR⁻` (unconditional):** `SPR⁻` simulates resolution, while resolution needs
exponential size on `bitPHPCNF m` (`bitPHPCNF_dagRes_exp_lb`) where `SPR⁻` has polynomial-size
refutations. -/
theorem dagRes_strictly_p_dominated_by_sprNoDel :
    PSimulates sprNoDelSystem dagResSystem ∧ ¬ PSimulates dagResSystem sprNoDelSystem :=
  ⟨pSimulates_trans (interference_hierarchy_p_simulations).2.1 ratNoDel_p_simulates_dagRes,
    fun h => ratNoDel_not_pSimulates_sprNoDel (pSimulates_trans ratNoDel_p_simulates_dagRes h)⟩

/-- **`DAGRes ⊊_p PR⁻` (unconditional),** via `bitPHPCNF`. -/
theorem dagRes_strictly_p_dominated_by_prNoDel :
    PSimulates prNoDelSystem dagResSystem ∧ ¬ PSimulates dagResSystem prNoDelSystem :=
  ⟨pSimulates_trans (interference_hierarchy_p_simulations).2.2
      (dagRes_strictly_p_dominated_by_sprNoDel).1,
    fun h => (dagRes_strictly_p_dominated_by_sprNoDel).2
      (pSimulates_trans h (interference_hierarchy_p_simulations).2.2)⟩

/-- The computable `DPR⁻ → DRAT⁻` compiler of Buss–Thapen Theorem 3.3 (`dprToDrat`), under the name
used in the atlas. -/
abbrev dprNoNewVars_to_dratNoNewVars {n : Nat} {cnf : CNF n} (π : DPRNoNewVarsProof cnf) :
    DRATNoNewVarsProof cnf :=
  dprToDrat π

/-! ## Section 2: Systems With New Variables (Extension Variables or Padded Extension Slots) -/

/-- **With new variables:** `ER ≡_p EF`, `PR⁻ ≤_p ER`, and `ER` / `EF` effectively simulated by
`RAT⁻` / `PR⁻` on padded formulas (Kiesl–Rebola-Pardo–Heule). -/
theorem with_new_variables_collapse :
    (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem) ∧
    PSimulates erSystem prSystem ∧
    EffPSimulates ratSystem erSystem ∧ EffPSimulates prSystem erSystem ∧
    EffPSimulates ratSystem efSymbolSystem ∧ EffPSimulates prSystem efSymbolSystem :=
  ⟨er_p_equiv_ef, er_p_simulates_pr, rat_eff_p_simulates_er, pr_eff_p_simulates_er,
    rat_eff_p_simulates_ef, pr_eff_p_simulates_ef⟩

/-! ## Section 3: Master Synthesis -/

/-- **Bundled Buss–Thapen atlas.** Each field is an independently proved statement; see
`buss_thapen_interference_deletion_sr_grand_atlas`. -/
structure BussThapenAtlas : Prop where
  -- With new variables (padded): `ER ≡_p EF`, `PR⁻ ≤_p ER`, effective `RAT⁻` / `PR⁻` simulation of
  -- `ER` and `EF`.
  with_new_vars :
    (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem) ∧
    PSimulates erSystem prSystem ∧
    EffPSimulates ratSystem erSystem ∧ EffPSimulates prSystem erSystem ∧
    EffPSimulates ratSystem efSymbolSystem ∧ EffPSimulates prSystem efSymbolSystem
  -- Substitution redundancy: pull-back identity and satisfiability preservation.
  sr_semantics :
    (∀ {n : Nat} (σ : LitSubst n) (F : CNF n) (α : Assignment n),
      (reduceCNFSubst σ F).eval α = F.eval (composeAssign α σ)) ∧
    (∀ {n : Nat} {F : CNF n} {C : Clause n} {σ : LitSubst n}, SRStep F C σ →
      (CNFSat F ↔ CNFSat (C :: F)))
  -- A genuine (non-partial-assignment) `SR` step on `bitPHPCNF m` via a bit-flip symmetry.
  sr_genuine_step :
    ∀ (m : Nat) (y : Fin (2 ^ m)), y.val ≠ 0 →
      ∃ σ : LitSubst ((2 ^ m + 1) * m), (∀ ω : PartialAssign ((2 ^ m + 1) * m),
        σ ≠ PartialAssign.toSubst ω) ∧
        Nonempty (SRStep (bitPHPCNF m) (notAtHole m (pigeon0 m) y) σ)
  -- Embedding chains without new variables.
  no_new_vars_chains :
    (PSimulates rupSystem dagResSystem ∧ PSimulates dagResSystem rupSystem) ∧
    PSimulates ratNoDelSystem rupSystem ∧
    PSimulates sprNoDelSystem ratNoDelSystem ∧
    PSimulates prNoDelSystem sprNoDelSystem ∧
    PSimulates srNoDelSystem prNoDelSystem ∧
    PSimulates dsrNoNewVarsSystem srNoDelSystem ∧
    PSimulates dratNoNewVarsSystem ratNoDelSystem ∧
    PSimulates dsprNoNewVarsSystem dratNoNewVarsSystem ∧
    PSimulates dprNoNewVarsSystem dsprNoNewVarsSystem ∧
    PSimulates dsrNoNewVarsSystem dprNoNewVarsSystem
  -- Deletion collapse `DRAT⁻ ≡_p DSPR⁻ ≡_p DPR⁻` (Buss–Thapen Theorem 3.3).
  deletion_collapse :
    (PSimulates dratNoNewVarsSystem dsprNoNewVarsSystem ∧
      PSimulates dsprNoNewVarsSystem dratNoNewVarsSystem) ∧
    (PSimulates dsprNoNewVarsSystem dprNoNewVarsSystem ∧
      PSimulates dprNoNewVarsSystem dsprNoNewVarsSystem) ∧
    (PSimulates dratNoNewVarsSystem dprNoNewVarsSystem ∧
      PSimulates dprNoNewVarsSystem dratNoNewVarsSystem)
  -- Bounded-discrepancy simulation of `PR⁻` by `SPR⁻` (Buss–Thapen Theorem 3.10).
  bounded_discrepancy :
    ∀ {n : Nat} {cnf : CNF n} (π : PRProof cnf) (δ : Nat),
      (∀ l ∈ π.lines, Discrepancy.prLineDiscrepancy l ≤ δ) →
      ∃ π' : SPRProof cnf, π'.size ≤ (2 ^ δ) ^ 2 * (π.size + cnfSize cnf + n + 2) ^ 5
  -- Polynomial-size `SPR⁻`, `SR⁻`, and `DRAT⁻` refutations of `bitPHPCNF m`.
  bphp_upper :
    ∀ m : Nat,
      (∃ π : SPRProof (bitPHPCNF m), π.size ≤ 8 * (2 ^ m + 1) ^ 6) ∧
      (∃ π : SRNoNewVarsProof (bitPHPCNF m), π.size ≤ 8 * (2 ^ m + 1) ^ 6) ∧
      (∃ π : DRATNoNewVarsProof (bitPHPCNF m), π.size ≤ 2 ^ 31 * (2 ^ m + 1) ^ 30)
  -- Exponential lower bounds on `bitPHPCNF m` for `RAT⁻`, for `DRAT⁻` without deleting axioms,
  -- and for resolution.
  bphp_lower :
    ∀ m : Nat, 4 ≤ m →
      (∀ π : RATProof (bitPHPCNF m), 2 ^ (2 ^ m / 96) ≤ π.size) ∧
      (∀ π : DRATNoNewVarsProof (bitPHPCNF m), (∀ C, DelLine.del C ∈ π.lines → C ∉ bitPHPCNF m) →
        2 ^ (2 ^ m / 96) ≤ π.size) ∧
      (∀ π : DAGResProof (bitPHPCNF m), 2 ^ (2 ^ m / 96) ≤ 2 * π.size)
  -- Strict separations `RAT⁻ ⊊_p {SPR⁻, PR⁻, SR⁻, DRAT⁻}`.
  rat_separations :
    (PSimulates sprNoDelSystem ratNoDelSystem ∧ ¬ PSimulates ratNoDelSystem sprNoDelSystem) ∧
    (PSimulates prNoDelSystem ratNoDelSystem ∧ ¬ PSimulates ratNoDelSystem prNoDelSystem) ∧
    (PSimulates srNoDelSystem ratNoDelSystem ∧ ¬ PSimulates ratNoDelSystem srNoDelSystem) ∧
    (PSimulates dratNoNewVarsSystem ratNoDelSystem ∧
      ¬ PSimulates ratNoDelSystem dratNoNewVarsSystem)
  -- Unconditional `DAGRes ⊊_p SPR⁻` and `DAGRes ⊊_p PR⁻`, and `TreeRes ⊊_p PR⁻` on `PHP_n`.
  resolution_separations :
    (PSimulates sprNoDelSystem dagResSystem ∧ ¬ PSimulates dagResSystem sprNoDelSystem) ∧
    (PSimulates prNoDelSystem dagResSystem ∧ ¬ PSimulates dagResSystem prNoDelSystem) ∧
    (PSimulates prSystem treeResSystem ∧ ¬ PSimulates treeResSystem prSystem)

/-- **Buss–Thapen interference, deletion & substitution-redundancy grand atlas.** -/
theorem buss_thapen_interference_deletion_sr_grand_atlas : BussThapenAtlas where
  with_new_vars := with_new_variables_collapse
  sr_semantics := ⟨fun σ F α => eval_reduceCNFSubst_eq_composeAssign σ F α,
    fun st => srStep_preserves_sat st⟩
  sr_genuine_step := fun m y hy => bitPHP_genuine_srStep m y hy
  no_new_vars_chains := deletion_substitution_embedding_chains
  deletion_collapse := drat_dspr_dpr_p_equivalent
  bounded_discrepancy := fun π δ h => pr_to_spr_bounded_discrepancy π δ h
  bphp_upper := fun m =>
    ⟨bitPHPCNF_poly_sprNoDel m, bitPHPCNF_poly_srNoDel m, bitPHPCNF_poly_dratNoNewVars m⟩
  bphp_lower := fun _ hm =>
    ⟨fun π => bitPHPCNF_ratNoDel_exp_lb hm π,
      fun π hnodel => bitPHPCNF_dratNoAxiomDel_exp_lb hm π hnodel,
      fun π => bitPHPCNF_dagRes_exp_lb hm π⟩
  rat_separations :=
    ⟨ratNoDel_strictly_p_dominated_by_sprNoDel, ratNoDel_strictly_p_dominated_by_prNoDel,
      ratNoDel_strictly_p_dominated_by_srNoDel, ratNoDel_strictly_p_dominated_by_dratNoNewVars⟩
  resolution_separations :=
    ⟨dagRes_strictly_p_dominated_by_sprNoDel, dagRes_strictly_p_dominated_by_prNoDel,
      (pr_noNewVars_exponentially_separates_from_treeRes).1⟩

end PNP.BussThapen
