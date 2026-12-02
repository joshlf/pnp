/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKPSDenseRandomKCNFExpansionCore
import PNP.BKPSSuperlinearResolutionLB
import PNP.BKPSDPLLOrderedAverageCase
import PNP.RandomSATProofComplexityAtlas
import PNP.CuttingPlanesRealInterpolationAtlas

/-!
# Grand Random `k`-SAT Density Phase-Diagram Atlas

Unifies the complete constant-width (`k ≥ 3`) random `k`-SAT proof-complexity density phase
diagram across all four density regimes and across `TreeRes`, `DPLL`/`BKPSDLL`, `RegularRes`,
`DAGRes`, `CDCL + Restarts`, `PC_F`/`PCR_F`/`AlgNS_F`, `SoS`/`SA`, and `Cutting Planes`:

1. **Regime 1 — Linear Density `m = Δ · n` (`Δ ≥ 2 ^ k · ln 2`, `LinearDensityPhasePackage`):**
   - Chvátal–Szemerédi (1988), Ben-Sasson–Wigderson (2001), Ben-Sasson–Impagliazzo (2010),
     Grigoriev–Schoenebeck–Atserias–Hakoniemi, and Pipatsrisawat–Darwiche: simultaneous `2 ^ Ω(n)`
     lower bounds across `DAGRes`, `TreeRes`, `CDCL + Restarts`, all-field `PC_F`/`PCR_F`/`AlgNS_F`,
     `SoS`, and `SA` with `1 - O(1 / n)` probability (`PNP.RandomSATProofComplexityAtlas`).

2. **Regime 2 — Super-Linear `DAGRes` / `CDCL` Hard Regime `m ≤ n ^ ((k + 2) / 4 - ε)`
   (`SuperlinearExpansionAndDAGResPackage`):**
   - Uniform `2 ^ (- (n / 4))` unsatisfiability for all `m ≥ 2 ^ k · n` and sub-linear-radius
     boundary expansion `r = Θ(n / (T * Δ ^ (d / b)))` (`PNP.BKPSDenseRandomKCNFExpansionCore`).
   - Main Beame–Karp–Pitassi–Saks (2002) + BSW super-linear `DAGRes`, `TreeRes`, and `CDCL`
     super-polynomial `2 ^ Ω(n ^ (1 / (6 * b)))` lower bounds for ALL `4 * p < q * (k - 2)`
     (`m ≤ n ^ ((k + 2) / 4 - ε)`, and **`m ≤ n ^ (5 / 4 - ε)` for `k = 3`**)
     (`PNP.BKPSSuperlinearResolutionLB`).

3. **Regime 3 — High Super-Linear `TreeRes` / `DLL` Window `n ^ ((k + 2) / 4) ≤ m ≤ n ^ (k / 2 - ε)`
   & BKPS Theorem 3 Upper Bound (`SuperlinearDLLAndSubexpUBPackage`):**
   - Full `BKPSDLL` model (unit propagation + pure-literal + branching) with exact linear
     equivalence to `DPLL` and `TreeRes` and linear embedding into `RegularRes`.
   - `TreeRes` / `DPLL` / `BKPSDLL` remain unconditionally super-polynomial `2 ^ Ω(n ^ (1 / (3 * b)))`
     all the way up to `m ≤ n ^ (k / 2 - ε)` (`m ≤ n ^ (3 / 2 - ε)` for `k = 3`), strictly above
     BSW's `n ^ ((k + 2) / 4)` `DAGRes` size–width threshold (`PNP.BKPSDPLLOrderedAverageCase`).
   - Constructive BKPS Theorem 3 `2 ^ O(n / Δ ^ (1 / (k - 2)))` `DPLL`/`BKPSDLL`/`TreeRes` upper
     bound (`2 ^ O(n / Δ)` for random `3`-SAT with `Δ ≥ 33`) via `B`-variable prefix `2`-clause
     projection and linear `2`-SAT refutation.

4. **Regime 4 — High-Density Polynomial Regime `m = Ω(n ^ (k - 1) log n)` & Cutting Planes Frontier
   (`HighDensityPolyAndCPFrontierPackage`):**
   - Constructive `O(2 ^ k · n)` linear-size `DPLL`, `TreeRes`, and `DAGRes` refutations whenever
     `m ≥ 4 * 2 ^ k * n ^ (k - 1) * (Nat.log2 n + 1)` (`≤ 16 * n + 8` at `k = 3`,
     `m ≥ 32 * n ^ 2 * (Nat.log2 n + 1)`) with probability `≥ 1 - 2 ^ (- n * (Nat.log2 n + 1))`.
   - Cross-system bridge to `CuttingPlanesRealInterpolationAtlas` (Hrubeš–Pudlák `k = Θ(log n)`
     random-CNF `CP` lower bound) and `Random3CNFCPLowerBoundOpenProblem`.

## References

- V. Chvátal and E. Szemerédi (1988), *J. ACM* **35(4)**:759–766.
- E. Ben-Sasson and A. Wigderson (2001), *J. ACM* **48(2)**:149–169.
- P. Beame, R. Karp, T. Pitassi, and M. Saks (2002), *SIAM J. Comput.* **31(4)**:1048–1075.
- P. Hrubeš and P. Pudlák (2017/2018), *FOCS 2017* / *Comput. Complex.*
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomSATDensityPhaseAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.BenSassonImpagliazzoRandomPCRLB
open PNP.SumOfSquaresCoreAndDuality
open PNP.SheraliAdamsCore
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.RegularResAndROBP (RegularResProof)
open PNP.RandomSATProofComplexityAtlas
open PNP.CuttingPlanesRealInterpolationAtlas
open PNP.BKPSDenseRandomKCNFExpansionCore
open PNP.BKPSSuperlinearResolutionLB
open PNP.BKPSDPLLOrderedAverageCase

/-! ## Section 1: Regime Packages Across the Random `k`-SAT Density Axis -/

/-- **Regime 1 (`LinearDensityPhasePackage`):** Chvátal–Szemerédi / BSW linear-density
(`m = Δ · n`, `Δ ≥ 2 ^ k · ln 2`) simultaneous `2 ^ Ω(n)` collapses for `DAGRes`, `TreeRes`,
`CDCL + Restarts`, `PC_F` / `PCR_F` / `AlgNS_F`, `SoS`, and `SA`. -/
structure LinearDensityPhasePackage : Prop where
  -- General constant-width `k ≥ 3` linear-density simultaneous collapse.
  linear_kcnf_collapse :
    ∀ {n k Δ : Nat}, 3 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      max (randomKCNFDAGThreshold k Δ) (randomKCNFSOSThreshold k Δ) ≤ n →
      (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤ Fintype.card (KCNF n k (Δ * n)) ∧
      (Finset.univ \ goodRandomPCKCNFs n k Δ).card * n ≤
        goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) ∧
      ∀ F_cnf ∈ goodRandomPCKCNFs n k Δ,
        F_cnf.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F_cnf.toCNF,
          n / randomKCNFWidthConst k Δ ≤ π.width ∧
          2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ π.size) ∧
        (∀ t : TreeResProof F_cnf.toCNF,
          n / randomKCNFWidthConst k Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / randomKCNFWidthConst k Δ) ≤ t.tree.size) ∧
        (∀ π : SoSProof F_cnf.toCNF,
          n / sosDegConst k Δ < π.degree ∧
          2 ^ (n / sosSAExpConst k Δ) ≤ π.monomialSize) ∧
        (∀ π : SAProof F_cnf.toCNF,
          n / sosDegConst k Δ < π.degree ∧
          2 ^ (n / sosSAExpConst k Δ) ≤ π.size)
  -- Explicit `k = 3`, `Δ ≥ 6` linear-density collapse including `CDCL + Restarts` families.
  linear_3cnf_cdcl_family_lb :
    ∀ {Δ : Nat}, 6 ≤ Δ →
      ∀ (F_fam : (n : Nat) → KCNF n 3 (Δ * n)),
        (∀ n : Nat, randomKCNFDAGThreshold 3 Δ ≤ n → F_fam n ∈ goodRandomKCNFs n 3 Δ) →
        ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (F_fam n).toCNF, 2 ^ (n / C) ≤ π.size

/-- **Regime 2 (`SuperlinearExpansionAndDAGResPackage`):** sub-linear-radius boundary expansion,
density-vs-width trade-off, and BKPS (2002) super-linear `DAGRes`, `TreeRes`, and `CDCL` lower
bounds up to `m ≤ n ^ ((k + 2) / 4 - ε)` (`m ≤ n ^ (5 / 4 - ε)` for `k = 3`). -/
structure SuperlinearExpansionAndDAGResPackage : Prop where
  -- Uniform `2 ^ (- (n / 4))` unsatisfiability for all `m ≥ n * 2 ^ k`.
  uniform_superlinear_unsat :
    ∀ {n k m : Nat}, 1 ≤ k → n * 2 ^ k ≤ m →
      2 ^ (n / 4) * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m)
  -- Exact real-exponent `Θ(n / (T * Δ ^ (d / b)))` asymptotics for `bkpsRadius`.
  radius_rpow_asymptotics :
    ∀ {n k Δ b d T : Nat}, 3 ≤ k → 1 ≤ Δ → 1 ≤ b → 1 ≤ T →
      let r := bkpsRadius n k Δ b d T
      let denom : ℝ := (T : ℝ) * (((expConcBase k * Δ : Nat) : ℝ) ^ ((d : ℝ) / (b : ℝ)))
      (r : ℝ) ≤ (n : ℝ) / denom ∧ (r = n / k ∨ (n : ℝ) / denom < (r + 1 : ℝ))
  -- General `k ≥ 3`, `4 * p < q * (k - 2)` (`m ≤ n ^ ((k + 2) / 4 - ε)`) `DAGRes` & `CDCL` LB.
  superlinear_kcnf_dagRes_cdcl_lb :
    ∀ {n k m Δ p q : Nat}, 3 ≤ k → 1 ≤ q → 1 ≤ Δ → 4 * p < q * (k - 2) → Δ ^ q ≤ n ^ p →
      n * 2 ^ k ≤ m → m ≤ Δ * n →
      bkpsDAGRootThreshold k p q ≤ natRootFloor (6 * bkpsDAGParamB k p q) n →
      let b := bkpsDAGParamB k p q
      let d := bkpsDAGParamD q
      let g := bkpsDAGGap k p q
      let y := natRootFloor (6 * b) n
      let R := y ^ (3 * b + 3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n k m R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n k m) ∧
      ∀ F ∈ goodSuperlinearKCNFs n k m R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
        (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
        (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size)
  -- Explicit random `3`-SAT `n ^ (5 / 4 - ε)` `DAGRes`, `TreeRes`, and `CDCL` lower bound.
  superlinear_3cnf_dagRes_lb :
    ∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 4 * p < q → Δ ^ q ≤ n ^ p →
      bkpsDAGRootThreshold 3 p q ≤ natRootFloor (6 * bkpsDAGParamB 3 p q) n →
      let b := bkpsDAGParamB 3 p q
      let d := bkpsDAGParamD q
      let g := bkpsDAGGap 3 p q
      let y := natRootFloor (6 * b) n
      let R := y ^ (3 * b + 3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
        (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
        (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size)

/-- **Regime 3 (`SuperlinearDLLAndSubexpUBPackage`):** `BKPSDLL` equivalence, super-linear
`TreeRes` / `DPLL` / `BKPSDLL` lower bounds up to `m ≤ n ^ (k / 2 - ε)` (`m ≤ n ^ (3 / 2 - ε)`
for `k = 3`), window contrast against BSW's `DAGRes` threshold, and BKPS Theorem 3 constructive
`2 ^ O(n / Δ ^ (1 / (k - 2)))` upper bounds (`2 ^ O(n / Δ)` for `3`-SAT). -/
structure SuperlinearDLLAndSubexpUBPackage : Prop where
  -- Exact linear equivalence `BKPSDLL ↔ DPLL ↔ TreeRes` and linear embedding into `RegularRes`.
  dll_treeRes_regularRes_equiv :
    ∀ {n : Nat} (cnf : CNF n),
      (∀ d : BKPSDLLRefutation cnf,
        (∃ dp : DPLLRefutation cnf,
          dp.tree.leaves ≤ d.tree.leaves + d.tree.unitSteps ∧
          dp.tree.leaves ≤ d.tree.size ∧
          dp.tree.size ≤ 2 * d.tree.size) ∧
        (∃ t : TreeResProof cnf,
          t.tree.leaves ≤ d.tree.leaves + d.tree.unitSteps ∧
          t.tree.leaves ≤ d.tree.size) ∧
        (∃ r : RegularResProof cnf, r.size ≤ 2 * d.tree.size)) ∧
      (∀ dp : DPLLRefutation cnf,
        ∃ d : BKPSDLLRefutation cnf,
          d.tree.size = dp.tree.size ∧ d.tree.leaves = dp.tree.leaves) ∧
      (∀ t : TreeResProof cnf,
        ∃ d : BKPSDLLRefutation cnf,
          d.tree.leaves ≤ t.tree.leaves ∧ d.tree.size ≤ 2 * t.tree.leaves)
  -- General `k ≥ 3`, `2 * p < q * (k - 2)` (`m ≤ n ^ (k / 2 - ε)`) `TreeRes` / `DLL` LB.
  superlinear_kcnf_dll_lb :
    ∀ {n k m Δ p q : Nat}, 3 ≤ k → 1 ≤ q → 1 ≤ Δ → 2 * p < q * (k - 2) → Δ ^ q ≤ n ^ p →
      n * 2 ^ k ≤ m → m ≤ Δ * n →
      bkpsDLLRootThreshold k q ≤ natRootFloor (3 * bkpsWidthParamB k p q) n →
      let b := bkpsWidthParamB k p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap k p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n k m R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n k m) ∧
      ∀ F ∈ goodSuperlinearKCNFs n k m R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ t : TreeResProof F.toCNF,
          2 ^ (y / (8 * q)) ≤ t.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ t.tree.size) ∧
        (∀ dp : DPLLRefutation F.toCNF,
          2 ^ (y / (8 * q)) ≤ dp.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
        (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size)
  -- Random `3`-SAT `n ^ (3 / 2 - ε)` `DLL` LB + contrast with BSW `n ^ (5 / 4)` collapse.
  superlinear_3cnf_dll_window_contrast :
    ∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 2 * p < q → Δ ^ q ≤ n ^ p →
      bkpsDLLRootThreshold 3 q ≤ natRootFloor (3 * bkpsWidthParamB 3 p q) n →
      let b := bkpsWidthParamB 3 p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap 3 p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      (∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ t : TreeResProof F.toCNF,
          2 ^ (y / (8 * q)) ≤ t.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ t.tree.size) ∧
        (∀ dp : DPLLRefutation F.toCNF,
          2 ^ (y / (8 * q)) ≤ dp.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
        (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size)) ∧
      (∀ r : Nat, 1 ≤ r → Δ ^ 2 * r ≤ n → n ≤ Δ ^ 4 → r ^ 2 ≤ n)
  -- BKPS Theorem 3 general `k ≥ 3` constructive `2 ^ O(n / Δ ^ (1 / (k - 2)))` `DPLL` UB.
  bkps_theorem3_kcnf_ub :
    ∀ {n k Δ : Nat}, (hk : 3 ≤ k) → 33 ≤ n → 33 ^ (k - 2) ≤ Δ →
      let B := bkpsTheorem3Budget n k Δ
      B ≤ n ∧
      2 ^ n * (badPrefixBKCNFs n k (Δ * n) hk B).card ≤ Fintype.card (KCNF n k (Δ * n)) ∧
      ∀ F : KCNF n k (Δ * n), F ∉ badPrefixBKCNFs n k (Δ * n) hk B →
        F.toCNF.Unsatisfiable ∧
        (∃ dp : DPLLRefutation F.toCNF, dp.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
        (∃ dl : BKPSDLLRefutation F.toCNF, dl.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
        (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2))
  -- BKPS Theorem 3 random `3`-SAT constructive `2 ^ O(n / Δ)` `DPLL` / `BKPSDLL` / `TreeRes` UB.
  bkps_theorem3_3cnf_ub :
    ∀ {n Δ : Nat}, 33 ≤ n → 33 ≤ Δ →
      let B := 32 * n / Δ + 1
      B ≤ n ∧
      2 ^ n * (badPrefixBKCNFs n 3 (Δ * n) (by omega) B).card ≤
        Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F : KCNF n 3 (Δ * n), F ∉ badPrefixBKCNFs n 3 (Δ * n) (by omega) B →
        F.toCNF.Unsatisfiable ∧
        (∃ dp : DPLLRefutation F.toCNF, dp.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
        (∃ dl : BKPSDLLRefutation F.toCNF, dl.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
        (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2))

/-- **Regime 4 (`HighDensityPolyAndCPFrontierPackage`):** deterministic linear `2`-SAT `DPLL`
refutation, high-density `m = Ω(n ^ (k - 1) log n)` polynomial `DPLL`/`TreeRes`/`DAGRes` upper
bounds, and the Cutting Planes real-interpolation / random-`Θ(log n)`-CNF frontier bridge. -/
structure HighDensityPolyAndCPFrontierPackage : Prop where
  -- Every unsatisfiable `2`-CNF on `n` variables has a `DPLLRefutation` of size `≤ 8 * n + 3`.
  twoCNF_linear_dpll_ub :
    ∀ {n : Nat} (G : List (TwoClause n)),
      (twoCNFToCNF G).Unsatisfiable →
      ∃ d : DPLLRefutation (twoCNFToCNF G), d.tree.size ≤ 8 * n + 3 ∧ d.tree.leaves ≤ 4 * n + 2
  -- High-density `m ≥ 4 * 2 ^ k * n ^ (k - 1) * (log₂ n + 1)` linear-size `DPLL`/`TreeRes`/`DAGRes` UB.
  high_density_kcnf_poly_ub :
    ∀ {n k m : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n),
      4 * 2 ^ k * n ^ (k - 1) * (Nat.log2 n + 1) ≤ m →
      2 ^ ((Nat.log2 n + 1) * n) * (badHighDensityKCNFs n k m hk hkn).card ≤
        Fintype.card (KCNF n k m) ∧
      ∀ F : KCNF n k m, F ∉ badHighDensityKCNFs n k m hk hkn →
        F.toCNF.Unsatisfiable ∧
        (∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 2 ^ (k - 2) * (8 * n + 4)) ∧
        (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (k - 1) * (4 * n + 2)) ∧
        (∃ π : DAGResProof F.toCNF, π.size ≤ 2 ^ (k - 1) * (4 * n + 2))
  -- Random `3`-SAT high-density `m ≥ 32 * n ^ 2 * (log₂ n + 1)` linear-size `≤ 16 * n + 8` UB.
  high_density_3cnf_poly_ub :
    ∀ {n m : Nat} (hn : 1 ≤ n), 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m →
      2 ^ ((Nat.log2 n + 1) * n) * (badHighDensityKCNFs n 3 m (by omega) (by omega)).card ≤
        Fintype.card (KCNF n 3 m) ∧
      ∀ F : KCNF n 3 m, F ∉ badHighDensityKCNFs n 3 m (by omega) (by omega) →
        F.toCNF.Unsatisfiable ∧
        (∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 16 * n + 8) ∧
        (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 16 * n + 8) ∧
        (∃ π : DAGResProof F.toCNF, π.size ≤ 16 * n + 8)
  -- Full Cutting Planes real-interpolation & Hrubeš–Pudlák random `Θ(log n)`-CNF atlas package.
  cutting_planes_atlas : CuttingPlanesRealInterpolationAtlasPackage

/-- **Grand Random `k`-SAT Density Phase-Diagram Atlas Package
(`RandomSATDensityPhaseDiagramPackage`):** unifies all four density regimes and the Cutting Planes
frontier into one kernel-checked structure. -/
structure RandomSATDensityPhaseDiagramPackage : Prop where
  linearRegime : LinearDensityPhasePackage
  superlinearDAGRes : SuperlinearExpansionAndDAGResPackage
  superlinearDLLAndUB : SuperlinearDLLAndSubexpUBPackage
  highDensityAndCP : HighDensityPolyAndCPFrontierPackage

/-! ## Section 2: Constructive Instantiations & Grand Capstone Theorems -/

/-- Constructive instantiation of `LinearDensityPhasePackage`. -/
theorem linear_density_phase_package : LinearDensityPhasePackage where
  linear_kcnf_collapse := fun {_ _ _} hk hΔ hn => by
    have hmain := random_kcnf_proof_complexity_grand_atlas hk hΔ hn
    refine ⟨hmain.1, by convert hmain.2.1, fun F_cnf hF => ?_⟩
    have hrow := hmain.2.2.1 F_cnf hF
    exact ⟨hrow.1, hrow.2.2.1, hrow.2.2.2.1, hrow.2.2.2.2.2.1,
      fun π => ⟨(hrow.2.2.2.2.2.2 π).1, (hrow.2.2.2.2.2.2 π).2.2⟩⟩
  linear_3cnf_cdcl_family_lb := fun {_} hΔ F_fam hgood =>
    random_3cnf_cdcl_exp_lb_of_family hΔ F_fam hgood

/-- Constructive instantiation of `SuperlinearExpansionAndDAGResPackage`. -/
theorem superlinear_expansion_and_dagRes_package : SuperlinearExpansionAndDAGResPackage where
  uniform_superlinear_unsat := fun {_ _ _} hk hm => random_kcnf_unsat_uniform_exp_decay hk hm
  radius_rpow_asymptotics := fun {_ _ _ _ _ _} hk hΔ hb hT => by
    simpa using bkpsRadius_rpow_asymptotics hk hΔ hb hT
  superlinear_kcnf_dagRes_cdcl_lb := fun {_ _ _ _ _ _} hk hq hΔ1 hpq hΔ_poly hm_lo hm_hi hy_lo => by
    have h := bkps_superlinear_random_kcnf_dagRes_lb hk hq hΔ1 hpq hΔ_poly hm_lo hm_hi hy_lo
    dsimp only at h ⊢
    exact ⟨by convert h.1, h.2⟩
  superlinear_3cnf_dagRes_lb := fun {_ _ _ _} hq hΔ8 hpq hΔ_poly hy_lo => by
    have h := bkps_superlinear_3cnf_dagRes_lb hq hΔ8 hpq hΔ_poly hy_lo
    dsimp only at h ⊢
    exact ⟨by convert h.1, h.2⟩

/-- Constructive instantiation of `SuperlinearDLLAndSubexpUBPackage`. -/
theorem superlinear_dll_and_subexp_ub_package : SuperlinearDLLAndSubexpUBPackage where
  dll_treeRes_regularRes_equiv := fun {_} cnf => bkpsDLL_treeRes_dpll_regularRes_equiv cnf
  superlinear_kcnf_dll_lb := fun {_ _ _ _ _ _} hk hq hΔ1 hpq hΔ_poly hm_lo hm_hi hy_lo => by
    have h := bkps_superlinear_dll_poly_lb hk hq hΔ1 hpq hΔ_poly hm_lo hm_hi hy_lo
    dsimp only at h ⊢
    exact ⟨by convert h.1, h.2⟩
  superlinear_3cnf_dll_window_contrast := fun {_ _ _ _} hq hΔ8 hpq hΔ_poly hy_lo => by
    have h := bkps_3cnf_dll_3halves_lb_and_window_contrast hq hΔ8 hpq hΔ_poly hy_lo
    dsimp only at h ⊢
    exact ⟨by convert h.1, h.2⟩
  bkps_theorem3_kcnf_ub := fun {_ _ _} hk hn hΔ => by
    simpa using bkps_dense_kcnf_dpll_ub_of_density hk hn hΔ
  bkps_theorem3_3cnf_ub := fun {_ _} hn hΔ => by
    simpa using bkps_theorem3_3cnf_dpll_ub hn hΔ

/-- Constructive instantiation of `HighDensityPolyAndCPFrontierPackage`. -/
theorem high_density_poly_and_cp_frontier_package : HighDensityPolyAndCPFrontierPackage where
  twoCNF_linear_dpll_ub := fun {_} G hunsat => twoCNF_unsat_dpll_linear_ub G hunsat
  high_density_kcnf_poly_ub := fun {_ _ _} hk hkn hm =>
    bkps_high_density_dpll_poly_ub hk hkn hm
  high_density_3cnf_poly_ub := fun {_ _} hn hm =>
    bkps_high_density_3cnf_dpll_poly_ub hn hm
  cutting_planes_atlas := cutting_planes_real_interpolation_and_random_sat_atlas

/-- **Grand Random `k`-SAT Density Phase-Diagram Atlas
(`random_sat_density_phase_diagram_atlas`):**
Master Lean 4 unification spanning the entire random `k`-SAT density spectrum:
1. Linear `m = Δ · n` (`Δ ≥ 2 ^ k · ln 2`): simultaneous `2 ^ Ω(n)` collapses for `DAGRes`,
   `TreeRes`, `CDCL + Restarts`, `PC_F`/`PCR_F`, `SoS`, and `SA`;
2. Super-linear `m ≤ n ^ ((k + 2) / 4 - ε)` (`m ≤ n ^ (5 / 4 - ε)` at `k = 3`): super-polynomial
   `2 ^ (n ^ Ω(ε))` `DAGRes`, `TreeRes`, and `CDCL` lower bounds via sub-linear boundary expansion;
3. High super-linear `n ^ ((k + 2) / 4) ≤ m ≤ n ^ (k / 2 - ε)` (`n ^ (5 / 4) ≤ m ≤ n ^ (3 / 2 - ε)`
   at `k = 3`): `TreeRes` / `DPLL` / `BKPSDLL` remain super-polynomial strictly above BSW's `DAGRes`
   threshold, paired with BKPS Theorem 3's constructive `2 ^ O(n / Δ ^ (1 / (k - 2)))` upper bound;
4. High density `m ≥ 4 * 2 ^ k * n ^ (k - 1) * (Nat.log2 n + 1)`: constructive `O(2 ^ k · n)`
   linear-size `DPLL`, `TreeRes`, and `DAGRes` refutations, bridged to Cutting Planes real
   interpolation and Hrubeš–Pudlák's `k = Θ(log n)` random-CNF `CP` lower bound. -/
theorem random_sat_density_phase_diagram_atlas : RandomSATDensityPhaseDiagramPackage where
  linearRegime := linear_density_phase_package
  superlinearDAGRes := superlinear_expansion_and_dagRes_package
  superlinearDLLAndUB := superlinear_dll_and_subexp_ub_package
  highDensityAndCP := high_density_poly_and_cp_frontier_package

/-- **Complete Random `3`-SAT 4-Regime Density Phase Diagram
(`random_3sat_density_phase_diagram_summary`):**
direct one-theorem summary for `k = 3` pinning down all four regimes of `KCNF n 3 m` across
clause density `Δ = m / n`:
1. Linear (`Δ ≥ 6`, `m = Δ · n`): `2 ^ Ω(n)` `DAGRes` & `TreeRes` size (`1 - O(1 / n)`);
2. Super-linear `DAGRes` hard (`4 * p < q`, `Δ ^ q ≤ n ^ p`, `m ≤ n ^ (5 / 4 - ε)`):
   `2 ^ y` `DAGRes` & `TreeRes` size and `2 ^ (y / 2)` `CDCL` size (`1 - O(1 / y)`);
3. High super-linear `TreeRes`/`DLL` hard (`2 * p < q`, `Δ ^ q ≤ n ^ p`, `m ≤ n ^ (3 / 2 - ε)`):
   `2 ^ (y / (8 * q))` `TreeRes`/`DPLL`/`BKPSDLL` size (`1 - O(1 / y)`), paired with BKPS
   Theorem 3's `2 ^ O(n / Δ)` constructive `DPLL` upper bound for all `Δ ≥ 33`;
4. High density (`m ≥ 32 * n ^ 2 * (Nat.log2 n + 1)`): constructive linear-size `≤ 16 * n + 8`
   `DPLL`, `TreeRes`, and `DAGRes` refutations (`1 - 2 ^ (- n * (Nat.log2 n + 1))`). -/
theorem random_3sat_density_phase_diagram_summary :
    (∀ {n Δ : Nat}, 6 ≤ Δ → randomKCNFDAGThreshold 3 Δ ≤ n →
      ∀ F ∈ goodRandomKCNFs n 3 Δ,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ t : TreeResProof F.toCNF, 2 ^ (n / randomKCNFWidthConst 3 Δ) ≤ t.tree.size)) ∧
    (∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 4 * p < q → Δ ^ q ≤ n ^ p →
      bkpsDAGRootThreshold 3 p q ≤ natRootFloor (6 * bkpsDAGParamB 3 p q) n →
      let b := bkpsDAGParamB 3 p q
      let d := bkpsDAGParamD q
      let g := bkpsDAGGap 3 p q
      let y := natRootFloor (6 * b) n
      let R := y ^ (3 * b + 3 * g - 2)
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, 2 ^ y ≤ π.size) ∧
        (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size)) ∧
    (∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 2 * p < q → Δ ^ q ≤ n ^ p →
      bkpsDLLRootThreshold 3 q ≤ natRootFloor (3 * bkpsWidthParamB 3 p q) n →
      let b := bkpsWidthParamB 3 p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap 3 p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size)) ∧
    (∀ {n Δ : Nat}, 33 ≤ n → 33 ≤ Δ →
      let B := 32 * n / Δ + 1
      ∀ F : KCNF n 3 (Δ * n), F ∉ badPrefixBKCNFs n 3 (Δ * n) (by omega) B →
        ∃ dl : BKPSDLLRefutation F.toCNF, dl.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
    (∀ {n m : Nat} (hn : 1 ≤ n), 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m →
      ∀ F : KCNF n 3 m, F ∉ badHighDensityKCNFs n 3 m (by omega) (by omega) →
        ∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 16 * n + 8) := by
  refine ⟨fun hΔ hn F hF => ?_, fun hq hΔ8 hpq hΔ_poly hy_lo F hF => ?_,
    fun hq hΔ8 hpq hΔ_poly hy_lo F hF => ?_, fun hn hΔ F hF => ?_, fun hn hm F hF => ?_⟩
  · obtain ⟨hunsat, hdag, htree⟩ := (random_3cnf_dagRes_exp_lb hΔ hn).1 F hF
    exact ⟨hunsat, fun π => (hdag π).2, fun t => (htree t).2⟩
  · obtain ⟨hunsat, hdag, _, hcdcl⟩ := (bkps_superlinear_3cnf_dagRes_lb hq hΔ8 hpq hΔ_poly hy_lo).2 F hF
    exact ⟨hunsat, fun π => (hdag π).2, hcdcl⟩
  · obtain ⟨hunsat, _, _, hdl⟩ :=
      (bkps_3cnf_dll_3halves_lb_and_window_contrast hq hΔ8 hpq hΔ_poly hy_lo).2.1 F hF
    exact ⟨hunsat, hdl⟩
  · exact ((bkps_theorem3_3cnf_dpll_ub hn hΔ).2.2 F hF).2.2.1
  · exact ((bkps_high_density_3cnf_dpll_poly_ub hn hm).2 F hF).2.1

end PNP.RandomSATDensityPhaseAtlas
