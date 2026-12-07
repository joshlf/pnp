/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussThapenDPRToDRATCore
import PNP.BussThapenPRToSPRDiscrepancy
import PNP.BussThapenBitPHPSPRProofs

/-!
# The Deletion Collapse `DRAT⁻ ≡_p DSPR⁻ ≡_p DPR⁻` and Low-Discrepancy `PR → SPR`

This module packages the main simulation results of Samuel R. Buss and Neil Thapen, *"DRAT and
Propagation Redundancy Proofs Without New Variables"* (*SAT* 2019; *Logical Methods in Computer
Science* 17(2):12, 2021, `doi:10.23638/LMCS-17(2:12)2021`), Section 3.

## Main Results

1. **Theorem 3.3 (`drat_p_simulates_dpr`):** `DRAT⁻` polynomially simulates `DPR⁻`, through the
   computable compiler `dprToDrat` of `PNP.BussThapenDPRToDRATCore` with the explicit bound
   `dprToDrat_size`; no variable outside `Fin n` is ever introduced.
2. **Collapse (`drat_dspr_dpr_p_equivalent`):** combined with the easy embeddings
   `DRAT⁻ ≤_p DSPR⁻ ≤_p DPR⁻`, the three deletion systems are pairwise polynomially equivalent.
3. **Theorem 3.10 (`pr_to_spr_bounded_discrepancy`):** deletion-free `PR` refutations whose `PR`
   steps all have discrepancy at most `δ` compile to `SPR` refutations of size
   `(2 ^ δ) ^ 2 * (S + |cnf| + n + 2) ^ 5`, without new variables.
4. **Bit pigeonhole in `DRAT⁻` (`bitPHPCNF_poly_dratNoNewVars`):** the polynomial-size `SPR⁻`
   refutation of `bitPHPCNF m` (Buss–Thapen Theorem 4.4) compiles to a `DRAT⁻` refutation of size
   at most `2 ^ 31 * (2 ^ m + 1) ^ 30`, without new variables.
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

/-- Size bound of `dprToDrat` in the `PSimulates` shape:
`(dprToDrat π).size ≤ 20400 * (π.size + cnfSize cnf + n + 2) ^ 5`. -/
theorem dprToDrat_size_le_poly {n : Nat} {cnf : CNF n} (π : DPRNoNewVarsProof cnf) :
    (dprToDrat π).size ≤ 20400 * (π.size + cnfSize cnf + n + 2) ^ 5 := by
  have h := dprToDrat_size π
  have hm : π.lines.length ≤ π.size := delProof_lines_le_size prRule_size_pos π
  have hc : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  have hA : cnf.length + π.lines.length + n + π.size + 1 ≤
      2 * (π.size + cnfSize cnf + n + 2) := by omega
  have h4 := Nat.pow_le_pow_left hA 4
  have hZ : π.lines.length ≤ π.size + cnfSize cnf + n + 2 := by omega
  have hmul := Nat.mul_le_mul hZ (Nat.mul_le_mul_left 1272 h4)
  have he : (π.size + cnfSize cnf + n + 2) * (1272 * (2 * (π.size + cnfSize cnf + n + 2)) ^ 4) =
      20352 * (π.size + cnfSize cnf + n + 2) ^ 5 := by ring
  have h5 : 2 ≤ (π.size + cnfSize cnf + n + 2) ^ 5 :=
    Nat.le_trans (by omega) (Nat.le_self_pow (by decide) _)
  omega

/-- **Buss–Thapen Theorem 3.3:** `DRAT⁻` polynomially simulates `DPR⁻` (both without new
variables), via the computable compiler `dprToDrat`. -/
theorem drat_p_simulates_dpr : PSimulates dratNoNewVarsSystem dprNoNewVarsSystem :=
  ⟨20400, 5, fun {_ _} π => ⟨dprToDrat π, dprToDrat_size_le_poly π⟩⟩

/-- **Collapse of the deletion systems without new variables (Buss–Thapen §3.1):**
`DRAT⁻ ≡_p DSPR⁻ ≡_p DPR⁻`, i.e. each of the three systems polynomially simulates the other two. -/
theorem drat_dspr_dpr_p_equivalent :
    (PSimulates dratNoNewVarsSystem dsprNoNewVarsSystem ∧
      PSimulates dsprNoNewVarsSystem dratNoNewVarsSystem) ∧
    (PSimulates dsprNoNewVarsSystem dprNoNewVarsSystem ∧
      PSimulates dprNoNewVarsSystem dsprNoNewVarsSystem) ∧
    (PSimulates dratNoNewVarsSystem dprNoNewVarsSystem ∧
      PSimulates dprNoNewVarsSystem dratNoNewVarsSystem) :=
  ⟨⟨pSimulates_trans drat_p_simulates_dpr dpr_p_simulates_dspr, dspr_p_simulates_drat⟩,
    ⟨pSimulates_trans dspr_p_simulates_drat drat_p_simulates_dpr, dpr_p_simulates_dspr⟩,
    ⟨drat_p_simulates_dpr, pSimulates_trans dpr_p_simulates_dspr dspr_p_simulates_drat⟩⟩

/-- **Buss–Thapen Theorem 3.10:** a deletion-free `PR` refutation without new variables whose `PR`
steps all have discrepancy at most `δ` (`Discrepancy.prLineDiscrepancy`) yields an `SPR`
refutation without new variables of size at most `(2 ^ δ) ^ 2 * (S + cnfSize cnf + n + 2) ^ 5`
(the paper's `O(2^δ S)` counts clauses; our size also counts every `RUP` certificate step). -/
theorem pr_to_spr_bounded_discrepancy {n : Nat} {cnf : CNF n} (π : PRProof cnf) (δ : Nat)
    (h : ∀ l ∈ π.lines, Discrepancy.prLineDiscrepancy l ≤ δ) :
    ∃ π' : SPRProof cnf, π'.size ≤ (2 ^ δ) ^ 2 * (π.size + cnfSize cnf + n + 2) ^ 5 :=
  Discrepancy.prProof_to_sprProof_discrepancy π δ h


/-- Identity conversion of a deletion-free `PRProof` into an `AddProof prRule`. -/
def prProofToAddProof {n : Nat} {cnf : CNF n} (π : PRProof cnf) : AddProof prRule cnf where
  lines := π.lines
  valid := by
    have h : ∀ (ls : List (PRLine n)) (F : CNF n),
        prLinesValid F ls = addLinesValid prRule F ls := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih => intro F; simp only [prLinesValid, addLinesValid, ih]
    rw [← h]; exact π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `SPR⁻ ≤ DPR⁻` at the level of proofs: an `SPRProof` becomes a `DPR⁻` refutation (no deletions)
of exactly the same size. -/
def sprProofToDPR {n : Nat} {cnf : CNF n} (π : SPRProof cnf) : DPRNoNewVarsProof cnf :=
  addProof_to_delProof (prProofToAddProof (sprProof_to_prProof π))

/-- `sprProofToDPR` preserves size. -/
theorem sprProofToDPR_size {n : Nat} {cnf : CNF n} (π : SPRProof cnf) :
    (sprProofToDPR π).size = π.size := by
  unfold sprProofToDPR
  rw [addProof_to_delProof_size]
  exact sprProof_to_prProof_size π

/-- **From a small `SPR⁻` refutation of `BPHP` to a small `DRAT⁻` refutation:** an `SPRProof` of
`bitPHPCNF m` of size at most `8 * (2 ^ m + 1) ^ 6` compiles (through `DPR⁻` and `dprToDrat`) to a
`DRAT⁻` refutation of size at most `2 ^ 31 * (2 ^ m + 1) ^ 30`, without new variables. -/
theorem bitPHPCNF_dratNoNewVars_of_spr (m : Nat) (π : SPRProof (bitPHPCNF m))
    (hπ : π.size ≤ 8 * (2 ^ m + 1) ^ 6) :
    ∃ π' : DRATNoNewVarsProof (bitPHPCNF m), π'.size ≤ 2 ^ 31 * (2 ^ m + 1) ^ 30 := by
  let ρ := sprProofToDPR π
  refine ⟨dprToDrat ρ, Nat.le_trans (dprToDrat_size ρ) ?_⟩
  have hS : ρ.size ≤ 8 * (2 ^ m + 1) ^ 6 := by rw [sprProofToDPR_size]; exact hπ
  have hL : ρ.lines.length ≤ ρ.size := delProof_lines_le_size prRule_size_pos ρ
  have hm : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hP : 1 ≤ 2 ^ m + 1 := by omega
  have hc : (bitPHPCNF m).length ≤ (2 ^ m + 1) ^ 6 := by
    have h1 := bitPHPCNF_length m
    have h2 : (2 ^ m + 1) * (2 ^ m + 1) * 2 ^ m ≤ (2 ^ m + 1) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 ^ m + 1) ^ 3 ≤ (2 ^ m + 1) ^ 6 := Nat.pow_le_pow_right hP (by omega)
    omega
  have hn : (2 ^ m + 1) * m ≤ (2 ^ m + 1) ^ 6 := by
    have h1 : (2 ^ m + 1) * m ≤ (2 ^ m + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 ^ m + 1) ^ 2 ≤ (2 ^ m + 1) ^ 6 := Nat.pow_le_pow_right hP (by omega)
    omega
  have h1 : 1 ≤ (2 ^ m + 1) ^ 6 := Nat.one_le_pow _ _ hP
  have hX : (bitPHPCNF m).length + ρ.lines.length + (2 ^ m + 1) * m + ρ.size + 1 ≤
      19 * (2 ^ m + 1) ^ 6 := by omega
  have hX4 := Nat.pow_le_pow_left hX 4
  have hmul := Nat.mul_le_mul (Nat.le_trans hL hS) (Nat.mul_le_mul_left 1272 hX4)
  have he : 8 * (2 ^ m + 1) ^ 6 * (1272 * (19 * (2 ^ m + 1) ^ 6) ^ 4) =
      1326146496 * (2 ^ m + 1) ^ 30 := by ring
  have h30 : 1 ≤ (2 ^ m + 1) ^ 30 := Nat.one_le_pow _ _ hP
  have h31 : (2 : Nat) ^ 31 = 2147483648 := by norm_num
  rw [h31]
  omega

/-- **Bit pigeonhole principle in `DRAT⁻` (Buss–Thapen Theorem 4.4 with Theorem 3.3):**
`bitPHPCNF m` has a `DRAT⁻` refutation (deletion allowed, no new variables) of size at most
`2 ^ 31 * (2 ^ m + 1) ^ 30`, polynomial in the `2 ^ m` holes. -/
theorem bitPHPCNF_poly_dratNoNewVars (m : Nat) :
    ∃ π : DRATNoNewVarsProof (bitPHPCNF m), π.size ≤ 2 ^ 31 * (2 ^ m + 1) ^ 30 := by
  obtain ⟨π, hπ⟩ := bitPHPCNF_poly_sprNoDel m
  exact bitPHPCNF_dratNoNewVars_of_spr m π hπ

end PNP.BussThapen
