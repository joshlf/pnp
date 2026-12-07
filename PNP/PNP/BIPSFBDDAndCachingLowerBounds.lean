/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FormulaCachingAndFBDDCore
import PNP.BIPSFormulaCachingSeparations
import PNP.PoolResBeatsRegularRes
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovTseitinWidthLB
import PNP.ChvatalSzemerediRandomResLB
import PNP.GraphBijectivePHPExpanderResLB
import PNP.TreeCPCommunicationCore

/-!
# Unconditional Exponential Lower Bounds for FBDD and Formula/Component Caching Refutations

This module establishes the structural compilation bottleneck, Ben-Sasson–Wigderson width-to-size
trade-offs, unconditional `2^{Ω(n)}` lower bounds, and strict `p`-simulation separations against
`PoolRes` and general `DAGRes` for read-once branching program (`FBDDRefutation`) and
provenance-tracked formula/component caching refutations (`ActiveCacheProof`,
`ActiveCompCacheProof`, `FullCacheProof`), alongside the direct exponential lower bound for
provenance-free syntactic formula caching (`FormulaCacheProof`).

## Main Results

1. **Exact Linear Compilations into `RegularRes`, `PoolRes`, and `DAGRes` (Section 1):**
   - `fbddToRegularRes` / `fbddToDAGRes` / `fbddToPoolRes`: exact size-preserving compilations
     (`size = B.size`) from `FBDDRefutation` into `RegularResProof`, `DAGResProof`, and
     `PoolResProof`.
   - `fullCacheToRegularRes`, `fullCacheToDAGRes`, `fullCacheToPoolRes` (and their restrictions to
     `ActiveCompCacheProof` and `ActiveCacheProof`): linear compilations of size `≤ 2 * P.size`.
   - Exact `p`-equivalences and `p`-simulations:
     `ActiveCache ≤_p ActiveCompCache ≤_p FullCache ≡_p FBDD ≡_p RegularRes ≤_p PoolRes ≤_p DAGRes`.
2. **Ben-Sasson–Wigderson Width-to-Size Structural Bottleneck (Section 2):**
   - `fbdd_bsw_width_size_tradeoff` (`2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ B.size`)
     and factor-`2` analogues `fullCache_bsw_width_size_tradeoff`,
     `activeCompCache_bsw_width_size_tradeoff`, `activeCache_bsw_width_size_tradeoff`.
3. **Unconditional `2^{Ω(n)}` Lower Bounds Across Six Benchmark Families (Section 3):**
   - Alekhnovich–Johannsen–Pitassi–Urquhart ordering principle `ajpuGtCNF k` (`2 ^ ((k - 4) / 6)`);
   - Standard Pigeonhole Principle `phpCNF n`;
   - Explicit constant-degree expander bijective Graph-PHP
     `graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)` (`2 ^ (n / expGraphResConst)`);
   - `3D`-grid and Margulis–Gabber–Galil expander Tseitin formulas;
   - Chvátal–Szemerédi random `k`-CNF and random `3`-CNF (`goodRandomKCNFs n k Δ`);
   - Explicit `Mod_2`, `Mod_3`, and universal expander `k`-CNF families;
   - Direct `2 ^ m` lower bound on provenance-free syntactic `FormulaCacheProof (compSepCNF (2 * m) _)`.
4. **Strict `p`-Simulation Separations Below `PoolRes` and `DAGRes` (Section 4):**
   - `fbdd_strictly_below_poolRes`, `fbdd_strictly_below_dagRes`,
   - `fullCache_strictly_below_poolRes`, `fullCache_strictly_below_dagRes`,
   - `activeCompCache_strictly_below_poolRes`, `activeCompCache_strictly_below_dagRes`,
   - `activeCache_strictly_below_poolRes`, `activeCache_strictly_below_dagRes`.

## Scope Note on Provenance-Tracked vs. Syntactic Residual Caching

Provenance-tracked caching systems (`ActiveCacheProof`, `ActiveCompCacheProof`, `FullCacheProof`)
retain active clause identities from the input `cnf` and therefore compile linearly (`≤ 2 * P.size`)
into `FBDDRefutation` and `RegularResProof`, inheriting every `RegularRes` and `DAGRes` lower bound.
Provenance-free syntactic residual caching (`FormulaCacheProof`, `CompCacheProof`) hashes shortened
residual CNFs without clause provenance and does not admit a node-for-node sink-labeled `FBDD`
compilation; its exponential separation (`compSepCNF_exp_formulaCache_lb`) is proved directly in
`PNP.BIPSFormulaCachingSeparations` and integrated here.

## References

- P. Beame, R. Impagliazzo, T. Pitassi, & N. Segerlind, *Formula Caching in DPLL*,
  *ACM Trans. Comput. Theory* 1(3), Article 9, 2010 (conf. CCC 2003).
- E. Ben-Sasson & A. Wigderson, *Short Proofs Are Narrow — Resolution Made Simple*,
  *J. ACM* 48(2):149–169, 2001.
- M. Alekhnovich, J. Johannsen, T. Pitassi, & A. Urquhart, *An Exponential Separation Between
  Regular and General Resolution*, *Theory of Computing* 3:81–102, 2007.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIPSFBDDAndCachingLowerBounds

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP
open PNP.RegularVsDAGResolution
open PNP.PoolResolution
open PNP.PoolResBeatsRegularRes
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BoundaryExpanderKCNFCore
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.GraphOrderingPrincipleCore
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.TreeCPCommunicationCore
open PNP.FormulaCachingAndFBDDCore
open PNP.BIPSFormulaCachingSeparations
open PNP.OptimalProofSystems

/-! ## Section 1: Linear Compilations into `RegularRes`, `PoolRes`, and `DAGRes` -/

/-- Exact size-preserving compilation from `FBDDRefutation cnf` to general `DAGResProof cnf`
via bottom-up `RegularResProof` clause extraction. -/
def fbddToDAGRes {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) : DAGResProof cnf :=
  regularRes_to_dagRes (fbddToRegularRes B)

/-- `fbddToDAGRes` preserves proof size exactly (`(fbddToDAGRes B).size = B.size`). -/
theorem fbddToDAGRes_size_eq {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    (fbddToDAGRes B).size = B.size :=
  fbddToRegularRes_size_eq B

/-- Exact size-preserving compilation from `FBDDRefutation cnf` to `PoolResProof cnf`. -/
def fbddToPoolRes {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) : PoolResProof cnf :=
  searchROBPToPoolRes B.toSearchROBP

/-- `fbddToPoolRes` preserves proof size exactly (`(fbddToPoolRes B).size = B.size`). -/
theorem fbddToPoolRes_size_eq {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    (fbddToPoolRes B).size = B.size :=
  searchROBPToPoolRes_size B.toSearchROBP

/-- Linear compilation from `FullCacheProof cnf` to `RegularResProof cnf` via `FBDDRefutation`. -/
def fullCacheToRegularRes {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    RegularResProof cnf :=
  fbddToRegularRes (fullCacheToFBDD P)

/-- Exact linear size bound `(fullCacheToRegularRes P).size ≤ 2 * P.size`. -/
theorem fullCacheToRegularRes_size_le {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    (fullCacheToRegularRes P).size ≤ 2 * P.size := by
  rw [fullCacheToRegularRes, fbddToRegularRes_size_eq]
  exact fullCacheToFBDD_size_le P

/-- Linear compilation from `FullCacheProof cnf` to `DAGResProof cnf` of size `≤ 2 * P.size`. -/
def fullCacheToDAGRes {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) : DAGResProof cnf :=
  regularRes_to_dagRes (fullCacheToRegularRes P)

/-- Exact linear size bound `(fullCacheToDAGRes P).size ≤ 2 * P.size`. -/
theorem fullCacheToDAGRes_size_le {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    (fullCacheToDAGRes P).size ≤ 2 * P.size :=
  fullCacheToRegularRes_size_le P

/-- Linear compilation from `FullCacheProof cnf` to `PoolResProof cnf` of size `≤ 2 * P.size`. -/
def fullCacheToPoolRes {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) : PoolResProof cnf :=
  fbddToPoolRes (fullCacheToFBDD P)

/-- Exact linear size bound `(fullCacheToPoolRes P).size ≤ 2 * P.size`. -/
theorem fullCacheToPoolRes_size_le {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    (fullCacheToPoolRes P).size ≤ 2 * P.size := by
  rw [fullCacheToPoolRes, fbddToPoolRes_size_eq]
  exact fullCacheToFBDD_size_le P

/-- Linear compilation from provenance-tracked component caching (`ActiveCompCacheProof`) to
`RegularResProof` of size `≤ 2 * P.size`. -/
def activeCompCacheToRegularRes {n : Nat} {cnf : CNF n} (P : ActiveCompCacheProof cnf) :
    RegularResProof cnf :=
  fullCacheToRegularRes P.toFullCacheProof

/-- Exact linear size bound `(activeCompCacheToRegularRes P).size ≤ 2 * P.size`. -/
theorem activeCompCacheToRegularRes_size_le {n : Nat} {cnf : CNF n}
    (P : ActiveCompCacheProof cnf) :
    (activeCompCacheToRegularRes P).size ≤ 2 * P.size :=
  fullCacheToRegularRes_size_le P.toFullCacheProof

/-- Linear compilation from provenance-tracked component caching (`ActiveCompCacheProof`) to
`DAGResProof` of size `≤ 2 * P.size`. -/
def activeCompCacheToDAGRes {n : Nat} {cnf : CNF n} (P : ActiveCompCacheProof cnf) :
    DAGResProof cnf :=
  fullCacheToDAGRes P.toFullCacheProof

/-- Exact linear size bound `(activeCompCacheToDAGRes P).size ≤ 2 * P.size`. -/
theorem activeCompCacheToDAGRes_size_le {n : Nat} {cnf : CNF n}
    (P : ActiveCompCacheProof cnf) :
    (activeCompCacheToDAGRes P).size ≤ 2 * P.size :=
  fullCacheToDAGRes_size_le P.toFullCacheProof

/-- Linear compilation from provenance-tracked formula caching (`ActiveCacheProof`) to
`RegularResProof` of size `≤ 2 * P.size`. -/
def activeCacheToRegularRes {n : Nat} {cnf : CNF n} (P : ActiveCacheProof cnf) :
    RegularResProof cnf :=
  fullCacheToRegularRes P.toFullCacheProof

/-- Exact linear size bound `(activeCacheToRegularRes P).size ≤ 2 * P.size`. -/
theorem activeCacheToRegularRes_size_le {n : Nat} {cnf : CNF n} (P : ActiveCacheProof cnf) :
    (activeCacheToRegularRes P).size ≤ 2 * P.size :=
  fullCacheToRegularRes_size_le P.toFullCacheProof

/-- Linear compilation from provenance-tracked formula caching (`ActiveCacheProof`) to
`DAGResProof` of size `≤ 2 * P.size`. -/
def activeCacheToDAGRes {n : Nat} {cnf : CNF n} (P : ActiveCacheProof cnf) : DAGResProof cnf :=
  fullCacheToDAGRes P.toFullCacheProof

/-- Exact linear size bound `(activeCacheToDAGRes P).size ≤ 2 * P.size`. -/
theorem activeCacheToDAGRes_size_le {n : Nat} {cnf : CNF n} (P : ActiveCacheProof cnf) :
    (activeCacheToDAGRes P).size ≤ 2 * P.size :=
  fullCacheToDAGRes_size_le P.toFullCacheProof

/-- `FullCache` and `FBDD` are `p`-equivalent (`FullCache ≡_p FBDD`). -/
theorem fullCache_p_equiv_fbdd :
    PSimulates fullCacheSystem fbddSystem ∧ PSimulates fbddSystem fullCacheSystem :=
  ⟨fullCache_p_simulates_fbdd, fbdd_p_simulates_fullCache⟩

/-- `FullCache` and `RegularRes` are `p`-equivalent (`FullCache ≡_p RegularRes`). -/
theorem fullCache_p_equiv_regularRes :
    PSimulates fullCacheSystem regularResSystem ∧ PSimulates regularResSystem fullCacheSystem :=
  ⟨PSimulates.trans fullCache_p_simulates_fbdd fbdd_p_equiv_regularRes.1,
    PSimulates.trans fbdd_p_equiv_regularRes.2 fbdd_p_simulates_fullCache⟩

/-- `RegularRes` `p`-simulates `FullCache`, `ActiveCompCache`, and `ActiveCache`. -/
theorem regularRes_p_simulates_provenance_caching :
    PSimulates regularResSystem fullCacheSystem ∧
    PSimulates regularResSystem activeCompCacheSystem ∧
    PSimulates regularResSystem activeCacheSystem :=
  ⟨fullCache_p_equiv_regularRes.2,
    PSimulates.trans fullCache_p_equiv_regularRes.2 fullCache_p_simulates_activeCompCache,
    PSimulates.trans fullCache_p_equiv_regularRes.2
      (PSimulates.trans fullCache_p_simulates_activeCompCache
        activeCompCache_p_simulates_activeCache)⟩

/-- `PoolRes` `p`-simulates `FBDDRefutation`. -/
theorem poolRes_p_simulates_fbdd : PSimulates poolResSystem fbddSystem :=
  PSimulates.trans poolRes_p_simulates_regularRes fbdd_p_equiv_regularRes.2

/-- `PoolRes` `p`-simulates `FullCache`, `ActiveCompCache`, and `ActiveCache`. -/
theorem poolRes_p_simulates_provenance_caching :
    PSimulates poolResSystem fullCacheSystem ∧
    PSimulates poolResSystem activeCompCacheSystem ∧
    PSimulates poolResSystem activeCacheSystem :=
  ⟨PSimulates.trans poolRes_p_simulates_fbdd fbdd_p_simulates_fullCache,
    PSimulates.trans poolRes_p_simulates_fbdd fbdd_p_simulates_activeCompCache,
    PSimulates.trans poolRes_p_simulates_fbdd fbdd_p_simulates_activeCache⟩

/-- `DAGRes` `p`-simulates `FBDDRefutation`. -/
theorem dagRes_p_simulates_fbdd : PSimulates dagResSystem fbddSystem :=
  PSimulates.trans dagRes_p_simulates_poolRes poolRes_p_simulates_fbdd

/-- `DAGRes` `p`-simulates `FullCache`, `ActiveCompCache`, and `ActiveCache`. -/
theorem dagRes_p_simulates_provenance_caching :
    PSimulates dagResSystem fullCacheSystem ∧
    PSimulates dagResSystem activeCompCacheSystem ∧
    PSimulates dagResSystem activeCacheSystem :=
  ⟨PSimulates.trans dagRes_p_simulates_poolRes poolRes_p_simulates_provenance_caching.1,
    PSimulates.trans dagRes_p_simulates_poolRes poolRes_p_simulates_provenance_caching.2.1,
    PSimulates.trans dagRes_p_simulates_poolRes poolRes_p_simulates_provenance_caching.2.2⟩

/-! ## Section 2: Ben-Sasson–Wigderson Width-to-Size Structural Bottleneck -/

/-- **BSW Width-to-Size Bottleneck for `FBDDRefutation`:**
every `FBDDRefutation cnf` obeys the exact Ben-Sasson–Wigderson width-size trade-off
`2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ B.size`. -/
theorem fbdd_bsw_width_size_tradeoff {n : Nat} (cnf : CNF n) (B : FBDDRefutation cnf) :
    minDAGResWidth cnf ≤ (fbddToDAGRes B).width ∧
    2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ B.size := by
  let hdag := fbddToDAGRes B
  refine ⟨minDAGResWidth_le hdag, ?_⟩
  have hbsw := (bsw_general_width_size_tradeoff cnf).2.1 hdag
  rwa [fbddToDAGRes_size_eq] at hbsw

/-- **BSW Width-to-Size Bottleneck for `FullCacheProof`:**
every subsumption- and component-caching refutation `P : FullCacheProof cnf` satisfies
`2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size`. -/
theorem fullCache_bsw_width_size_tradeoff {n : Nat} (cnf : CNF n) (P : FullCacheProof cnf) :
    minDAGResWidth cnf ≤ (fullCacheToDAGRes P).width ∧
    2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size := by
  let hdag := fullCacheToDAGRes P
  refine ⟨minDAGResWidth_le hdag, ?_⟩
  exact Nat.le_trans ((bsw_general_width_size_tradeoff cnf).2.1 hdag) (fullCacheToDAGRes_size_le P)

/-- **BSW Width-to-Size Bottleneck for `ActiveCompCacheProof` (Decision-DNNF Component Caching).** -/
theorem activeCompCache_bsw_width_size_tradeoff {n : Nat} (cnf : CNF n)
    (P : ActiveCompCacheProof cnf) :
    minDAGResWidth cnf ≤ (activeCompCacheToDAGRes P).width ∧
    2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size :=
  fullCache_bsw_width_size_tradeoff cnf P.toFullCacheProof

/-- **BSW Width-to-Size Bottleneck for `ActiveCacheProof` (Provenance-Tracked Formula Caching).** -/
theorem activeCache_bsw_width_size_tradeoff {n : Nat} (cnf : CNF n) (P : ActiveCacheProof cnf) :
    minDAGResWidth cnf ≤ (activeCacheToDAGRes P).width ∧
    2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size :=
  fullCache_bsw_width_size_tradeoff cnf P.toFullCacheProof

/-! ## Section 3: Unconditional `2^{Ω(n)}` Lower Bounds Across Six Benchmark Families -/

/-- **Family 1 (`ajpuGtCNF k` — AJPU Ordering Principle):**
exponential `2 ^ ((k - 4) / 6)` lower bound against `FBDDRefutation`, `FullCacheProof`,
`ActiveCompCacheProof`, and `ActiveCacheProof`. -/
theorem ajpuGtCNF_fbdd_and_caching_exp_lb (k : Nat) :
    (∀ B : FBDDRefutation (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ B.size) ∧
    (∀ P : FullCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size) ∧
    (∀ P : ActiveCompCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size) ∧
    (∀ P : ActiveCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size) := by
  have hfbdd : ∀ B : FBDDRefutation (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ B.size := fun B =>
    ajpuGtCNF_searchROBP_exp_lower_bound k B.toSearchROBP
  have hfull : ∀ P : FullCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size := fun P =>
    Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
  exact ⟨hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 2 (`phpCNF n` — Standard Pigeonhole Principle):**
unconditional superpolynomial / exponential lower bound against `FBDDRefutation`,
`FullCacheProof`, `ActiveCompCacheProof`, and `ActiveCacheProof` via `dagRes_php_exp_lower_bound`. -/
theorem phpCNF_fbdd_and_caching_exp_lb (n : Nat) (hn : 4 ^ 125 ≤ n) :
    4 ≤ PNP.AC0FregePHPLowerBound.natRoot 125 n ∧
    (∀ B : FBDDRefutation (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (B.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
    (∀ P : FullCacheProof (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (2 * P.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
    (∀ P : ActiveCompCacheProof (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (2 * P.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
    (∀ P : ActiveCacheProof (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (2 * P.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) := by
  have hroot : 4 ≤ PNP.AC0FregePHPLowerBound.natRoot 125 n := by
    have hπ : DAGResProof (phpCNF n) :=
      regularRes_to_dagRes (fbddToRegularRes (regularResToFBDD
        (treeRes_to_regularRes (dpll_complete (phpCNF_unsat n)).toTreeRes).choose))
    exact (dagRes_php_exp_lower_bound n hn hπ).1
  have hfbdd : ∀ B : FBDDRefutation (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (B.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 := fun B => by
    have h := (dagRes_php_exp_lower_bound n hn (fbddToDAGRes B)).2
    rwa [fbddToDAGRes_size_eq] at h
  have hfull : ∀ P : FullCacheProof (phpCNF n),
      2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
        (2 * P.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 := fun P => by
    have h1 := hfbdd (fullCacheToFBDD P)
    have hsz := fullCacheToFBDD_size_le P
    have hmul : (fullCacheToFBDD P).size * (3 * n + 4) + 1 ≤ 2 * P.size * (3 * n + 4) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hsz) 1
    exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hmul) 1)
  exact ⟨hroot, hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 3 (Explicit Constant-Degree Expander Bijective Graph-PHP):**
unconditional `2 ^ (n / expGraphResConst)` exponential lower bound against `FBDDRefutation`,
`FullCacheProof`, `ActiveCompCacheProof`, and `ActiveCacheProof`. -/
theorem explicitExpanderGraphPHP_fbdd_and_caching_exp_lb {n : Nat} (hn : 6400000 ≤ n) :
    let F := graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)
    (∀ B : FBDDRefutation F, 2 ^ (n / expGraphResConst) ≤ B.size) ∧
    (∀ P : FullCacheProof F, 2 ^ (n / expGraphResConst) ≤ 2 * P.size) ∧
    (∀ P : ActiveCompCacheProof F, 2 ^ (n / expGraphResConst) ≤ 2 * P.size) ∧
    (∀ P : ActiveCacheProof F, 2 ^ (n / expGraphResConst) ≤ 2 * P.size) := by
  have hdag := (explicitExpanderGraphPHP_dagRes_exp_lb hn).2
  have hfbdd : ∀ B : FBDDRefutation (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      2 ^ (n / expGraphResConst) ≤ B.size := fun B => by
    have h := hdag (fbddToDAGRes B); rwa [fbddToDAGRes_size_eq] at h
  have hfull : ∀ P : FullCacheProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
      2 ^ (n / expGraphResConst) ≤ 2 * P.size := fun P =>
    Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
  exact ⟨hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 4a (`3D`-Grid Tseitin Formulas):**
unconditional `2^{Ω(m)}` lower bound against `FBDDRefutation`, `FullCacheProof`,
`ActiveCompCacheProof`, and `ActiveCacheProof`. -/
theorem grid3_tseitin_fbdd_and_caching_exp_lb (m : Nat) (hm : 2 ≤ m)
    (charge : Fin (grid3Graph m).numV → Bool) (hodd : totalCharge (grid3Graph m) charge = true) :
    let F := tseitinCNF (grid3Graph m) charge
    (∀ B : FBDDRefutation F, 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ B.size) ∧
    (∀ P : FullCacheProof F, 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ 2 * P.size) ∧
    (∀ P : ActiveCompCacheProof F, 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ 2 * P.size) ∧
    (∀ P : ActiveCacheProof F, 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ 2 * P.size) := by
  have hdag := (grid3_tseitin_dagRes_exp_lb m hm charge hodd).1
  have hfbdd : ∀ B : FBDDRefutation (tseitinCNF (grid3Graph m) charge),
      2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ B.size := fun B => by
    have h := (hdag (fbddToDAGRes B)).2; rwa [fbddToDAGRes_size_eq] at h
  have hfull : ∀ P : FullCacheProof (tseitinCNF (grid3Graph m) charge),
      2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ 2 * P.size := fun P =>
    Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
  exact ⟨hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 4b (Margulis–Gabber–Galil Expander Tseitin Formulas):**
unconditional `2^{Ω(n)}` lower bound against `FBDDRefutation`, `FullCacheProof`,
`ActiveCompCacheProof`, and `ActiveCacheProof`. -/
theorem explicit_mgt_tseitin_fbdd_and_caching_exp_lb (n : Nat) (hn : 64 ≤ n)
    (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true) :
    let G := simpleGraphToTseitin (explicitMGTGraph n)
    let F := tseitinCNF G charge
    (∀ B : FBDDRefutation F, 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ B.size) ∧
    (∀ P : FullCacheProof F, 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ 2 * P.size) ∧
    (∀ P : ActiveCompCacheProof F, 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ 2 * P.size) ∧
    (∀ P : ActiveCacheProof F, 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ 2 * P.size) := by
  have hdag := (explicit_mgt_tseitin_dagRes_exp_lb n hn charge hodd).2.2.2.2
  have hfbdd : ∀ B : FBDDRefutation (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge),
      2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ B.size := fun B => by
    have h := (hdag (fbddToDAGRes B)).2; rwa [fbddToDAGRes_size_eq] at h
  have hfull : ∀ P : FullCacheProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge),
      2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ 2 * P.size := fun P =>
    Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
  exact ⟨hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 5a (Chvátal–Szemerédi Random `k`-CNF):**
with high probability (`1 - O(1/n)`), random `k`-CNFs at supercritical clause density `Δ` are
unsatisfiable and require `2 ^ (n / randomKCNFDAGSizeConst k Δ)` size for `FBDDRefutation`,
`FullCacheProof`, `ActiveCompCacheProof`, and `ActiveCacheProof`. -/
theorem chvatal_szemeredi_random_kcnf_fbdd_and_caching_exp_lb {n k Δ : Nat}
    (hk : 3 ≤ k) (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (hn : randomKCNFDAGThreshold k Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      (∀ B : FBDDRefutation F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ B.size) ∧
      (∀ P : FullCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ 2 * P.size) ∧
      (∀ P : ActiveCompCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ 2 * P.size) ∧
      (∀ P : ActiveCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ 2 * P.size)) ∧
    (Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) := by
  obtain ⟨hgood, _, hbad⟩ := chvatal_szemeredi_random_kcnf_dagRes_exp_lb hk hΔ_thresh hn
  refine ⟨fun F hF => ?_, by convert hbad⟩
  obtain ⟨huns, hdag, _⟩ := hgood F hF
  have hfbdd : ∀ B : FBDDRefutation F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ B.size :=
    fun B => by have h := (hdag (fbddToDAGRes B)).2; rwa [fbddToDAGRes_size_eq] at h
  have hfull : ∀ P : FullCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ 2 * P.size :=
    fun P => Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
  exact ⟨huns, hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 5b (Random `3`-CNF at Density `Δ ≥ 6`):**
specialization of `chvatal_szemeredi_random_kcnf_fbdd_and_caching_exp_lb` to random `3`-CNFs. -/
theorem random_3cnf_fbdd_and_caching_exp_lb {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : randomKCNFDAGThreshold 3 Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n 3 Δ,
      F.toCNF.Unsatisfiable ∧
      (∀ B : FBDDRefutation F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ B.size) ∧
      (∀ P : FullCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ 2 * P.size) ∧
      (∀ P : ActiveCompCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ 2 * P.size) ∧
      (∀ P : ActiveCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ 2 * P.size)) ∧
    (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) := by
  obtain ⟨hgood, _, hbad⟩ := random_3cnf_dagRes_exp_lb hΔ hn
  refine ⟨fun F hF => ?_, by convert hbad⟩
  obtain ⟨huns, hdag, _⟩ := hgood F hF
  have hfbdd : ∀ B : FBDDRefutation F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ B.size :=
    fun B => by have h := (hdag (fbddToDAGRes B)).2; rwa [fbddToDAGRes_size_eq] at h
  have hfull : ∀ P : FullCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ 2 * P.size :=
    fun P => Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
  exact ⟨huns, hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩

/-- **Family 6 (Explicit `Mod_2`, `Mod_3`, and Universal Expander `k`-CNFs):**
uniform `2 ^ (n / C)` exponential lower bound against `FBDDRefutation`, `FullCacheProof`,
`ActiveCompCacheProof`, and `ActiveCacheProof`. -/
theorem expanderKCNF_families_fbdd_and_caching_exp_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ((∀ B : FBDDRefutation (expanderMod2CNF n), 2 ^ (n / C) ≤ B.size) ∧
        (∀ P : FullCacheProof (expanderMod2CNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ P : ActiveCompCacheProof (expanderMod2CNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ P : ActiveCacheProof (expanderMod2CNF n), 2 ^ (n / C) ≤ 2 * P.size)) ∧
      ((∀ B : FBDDRefutation (expanderMod3CNF n), 2 ^ (n / C) ≤ B.size) ∧
        (∀ P : FullCacheProof (expanderMod3CNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ P : ActiveCompCacheProof (expanderMod3CNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ P : ActiveCacheProof (expanderMod3CNF n), 2 ^ (n / C) ≤ 2 * P.size)) ∧
      ((∀ B : FBDDRefutation (universalExpanderKCNF n), 2 ^ (n / C) ≤ B.size) ∧
        (∀ P : FullCacheProof (universalExpanderKCNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ P : ActiveCompCacheProof (universalExpanderKCNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ P : ActiveCacheProof (universalExpanderKCNF n), 2 ^ (n / C) ≤ 2 * P.size)) := by
  obtain ⟨C, hC, hExp⟩ := expanderKCNF_families_exp_dagRes_lb
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨h2, h3, hU⟩ := hExp n hn
  have lift : ∀ {m : Nat} {F : CNF m}, (∀ π : DAGResProof F, n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) →
      (∀ B : FBDDRefutation F, 2 ^ (n / C) ≤ B.size) ∧
      (∀ P : FullCacheProof F, 2 ^ (n / C) ≤ 2 * P.size) ∧
      (∀ P : ActiveCompCacheProof F, 2 ^ (n / C) ≤ 2 * P.size) ∧
      (∀ P : ActiveCacheProof F, 2 ^ (n / C) ≤ 2 * P.size) := fun hF => by
    have hfbdd : ∀ B : FBDDRefutation _, 2 ^ (n / C) ≤ B.size := fun B => by
      have h := (hF (fbddToDAGRes B)).2; rwa [fbddToDAGRes_size_eq] at h
    have hfull : ∀ P : FullCacheProof _, 2 ^ (n / C) ≤ 2 * P.size := fun P =>
      Nat.le_trans (hfbdd (fullCacheToFBDD P)) (fullCacheToFBDD_size_le P)
    exact ⟨hfbdd, hfull, fun P => hfull P.toFullCacheProof, fun P => hfull P.toFullCacheProof⟩
  exact ⟨lift h2, lift h3, lift hU⟩

/-! ## Section 4: Strict `p`-Simulation Separations Below `PoolRes` and `DAGRes` -/

/-- **Strict Separation `FBDD ⊊_p PoolRes`:**
Pool Resolution strictly `p`-dominates `FBDDRefutation`. -/
theorem fbdd_strictly_below_poolRes :
    PSimulates poolResSystem fbddSystem ∧ ¬ PSimulates fbddSystem poolResSystem :=
  ⟨poolRes_p_simulates_fbdd, fun h =>
    regularRes_strictly_p_dominated_by_poolRes.2
      (PSimulates.trans fbdd_p_equiv_regularRes.2 h)⟩

/-- **Strict Separation `FBDD ⊊_p DAGRes`:**
general DAG Resolution strictly `p`-dominates `FBDDRefutation`. -/
theorem fbdd_strictly_below_dagRes :
    PSimulates dagResSystem fbddSystem ∧ ¬ PSimulates fbddSystem dagResSystem :=
  ⟨dagRes_p_simulates_fbdd, fun h =>
    fbdd_strictly_below_poolRes.2 (PSimulates.trans h dagRes_p_simulates_poolRes)⟩

/-- **Strict Separation `FullCache ⊊_p PoolRes`:**
Pool Resolution strictly `p`-dominates provenance-tracked subsumption/component caching. -/
theorem fullCache_strictly_below_poolRes :
    PSimulates poolResSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem poolResSystem :=
  ⟨poolRes_p_simulates_provenance_caching.1, fun h =>
    fbdd_strictly_below_poolRes.2 (PSimulates.trans fbdd_p_simulates_fullCache h)⟩

/-- **Strict Separation `FullCache ⊊_p DAGRes`:**
general DAG Resolution strictly `p`-dominates `FullCacheProof`. -/
theorem fullCache_strictly_below_dagRes :
    PSimulates dagResSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem dagResSystem :=
  ⟨dagRes_p_simulates_provenance_caching.1, fun h =>
    fullCache_strictly_below_poolRes.2 (PSimulates.trans h dagRes_p_simulates_poolRes)⟩

/-- **Strict Separation `ActiveCompCache ⊊_p PoolRes`:**
Pool Resolution strictly `p`-dominates provenance-tracked component caching (`ActiveCompCache`). -/
theorem activeCompCache_strictly_below_poolRes :
    PSimulates poolResSystem activeCompCacheSystem ∧
    ¬ PSimulates activeCompCacheSystem poolResSystem :=
  ⟨poolRes_p_simulates_provenance_caching.2.1, fun h =>
    fullCache_strictly_below_poolRes.2 (PSimulates.trans fullCache_p_simulates_activeCompCache h)⟩

/-- **Strict Separation `ActiveCompCache ⊊_p DAGRes`:**
general DAG Resolution strictly `p`-dominates provenance-tracked component caching. -/
theorem activeCompCache_strictly_below_dagRes :
    PSimulates dagResSystem activeCompCacheSystem ∧
    ¬ PSimulates activeCompCacheSystem dagResSystem :=
  ⟨dagRes_p_simulates_provenance_caching.2.1, fun h =>
    activeCompCache_strictly_below_poolRes.2 (PSimulates.trans h dagRes_p_simulates_poolRes)⟩

/-- **Strict Separation `ActiveCache ⊊_p PoolRes`:**
Pool Resolution strictly `p`-dominates provenance-tracked formula caching (`ActiveCache`). -/
theorem activeCache_strictly_below_poolRes :
    PSimulates poolResSystem activeCacheSystem ∧ ¬ PSimulates activeCacheSystem poolResSystem :=
  ⟨poolRes_p_simulates_provenance_caching.2.2, fun h =>
    activeCompCache_strictly_below_poolRes.2
      (PSimulates.trans activeCompCache_p_simulates_activeCache h)⟩

/-- **Strict Separation `ActiveCache ⊊_p DAGRes`:**
general DAG Resolution strictly `p`-dominates provenance-tracked formula caching. -/
theorem activeCache_strictly_below_dagRes :
    PSimulates dagResSystem activeCacheSystem ∧ ¬ PSimulates activeCacheSystem dagResSystem :=
  ⟨dagRes_p_simulates_provenance_caching.2.2, fun h =>
    activeCache_strictly_below_poolRes.2 (PSimulates.trans h dagRes_p_simulates_poolRes)⟩

/-- **Concrete Exponential Separation of `PoolRes` and `DAGRes` Over `FBDD` / `FullCache`:**
for every `k ≥ 1`, `ajpuGtCNF k` has `O(k^3)` `DAGResProof` and `O(k^6)` `PoolResProof`
refutations, while every `FBDDRefutation` requires size `≥ 2 ^ ((k - 4) / 6)` and every
`FullCacheProof` requires `2 * P.size ≥ 2 ^ ((k - 4) / 6)`. -/
theorem poolRes_and_dagRes_exp_separate_fbdd_and_fullCache (k : Nat) (hk : 1 ≤ k) :
    (ajpuGtCNF k).Unsatisfiable ∧
    (∃ πd : DAGResProof (ajpuGtCNF k), πd.size ≤ 300000 * k ^ 3) ∧
    (∃ πp : PoolResProof (ajpuGtCNF k), πp.size ≤ 7000000000 * k ^ 6) ∧
    (∀ B : FBDDRefutation (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ B.size) ∧
    (∀ P : FullCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size) :=
  ⟨(ajpuGtCNF_unsat k hk).1,
    ajpuGtCNF_dagRes_poly_refutation k hk,
    ajpuGtCNF_poolRes_poly_refutation k hk,
    (ajpuGtCNF_fbdd_and_caching_exp_lb k).1,
    (ajpuGtCNF_fbdd_and_caching_exp_lb k).2.1⟩

/-- **Master Summary of FBDD and Caching Lower Bounds (`bips_fbdd_and_caching_lower_bounds_summary`):**
unifies linear compilation bounds, the BSW width-size bottleneck, all six `2^{Ω(n)}` benchmark
lower-bound families for `FBDD` / provenance-tracked caching, the direct `2 ^ m` lower bound on
provenance-free syntactic `FormulaCache`, and strict dominance by `PoolRes` and `DAGRes`. -/
theorem bips_fbdd_and_caching_lower_bounds_summary :
    -- 1. Linear compilations to RegularRes / PoolRes / DAGRes
    ((∀ {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf),
        (fbddToRegularRes B).size = B.size ∧ (fbddToDAGRes B).size = B.size ∧
        (fbddToPoolRes B).size = B.size) ∧
      (∀ {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf),
        (fullCacheToRegularRes P).size ≤ 2 * P.size ∧
        (fullCacheToDAGRes P).size ≤ 2 * P.size ∧
        (fullCacheToPoolRes P).size ≤ 2 * P.size)) ∧
    -- 2. BSW width-to-size bottleneck
    ((∀ {n : Nat} (cnf : CNF n) (B : FBDDRefutation cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ B.size) ∧
      (∀ {n : Nat} (cnf : CNF n) (P : FullCacheProof cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size)) ∧
    -- 3. Six unconditional 2^{Ω(n)} lower-bound families (FBDD & FullCache) + syntactic FormulaCache LB
    ((∀ k : Nat, (∀ B : FBDDRefutation (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ B.size) ∧
        (∀ P : FullCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size)) ∧
      (∀ (n : Nat), 4 ^ 125 ≤ n →
        ∀ P : FullCacheProof (phpCNF n),
          2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
            (2 * P.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
      (∀ {n : Nat}, 6400000 ≤ n →
        ∀ P : FullCacheProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
          2 ^ (n / expGraphResConst) ≤ 2 * P.size) ∧
      (∀ (n : Nat), 64 ≤ n →
        ∀ charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool,
        totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
        ∀ P : FullCacheProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge),
          2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ 2 * P.size) ∧
      (∀ {n Δ : Nat}, 6 ≤ Δ → randomKCNFDAGThreshold 3 Δ ≤ n →
        ∀ F ∈ goodRandomKCNFs n 3 Δ,
          ∀ P : FullCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ 2 * P.size) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
        ∀ P : FullCacheProof (universalExpanderKCNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
      (∀ {m : Nat} (hm : 2 ≤ m) (P : FormulaCacheProof (compSepCNF (2 * m) (by omega))),
        2 ^ m ≤ P.size)) ∧
    -- 4. Strict dominance by PoolRes and DAGRes
    ((PSimulates poolResSystem fbddSystem ∧ ¬ PSimulates fbddSystem poolResSystem) ∧
      (PSimulates dagResSystem fbddSystem ∧ ¬ PSimulates fbddSystem dagResSystem) ∧
      (PSimulates poolResSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem poolResSystem) ∧
      (PSimulates dagResSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem dagResSystem) ∧
      (PSimulates poolResSystem activeCompCacheSystem ∧
        ¬ PSimulates activeCompCacheSystem poolResSystem) ∧
      (PSimulates dagResSystem activeCompCacheSystem ∧
        ¬ PSimulates activeCompCacheSystem dagResSystem) ∧
      (PSimulates poolResSystem activeCacheSystem ∧ ¬ PSimulates activeCacheSystem poolResSystem) ∧
      (PSimulates dagResSystem activeCacheSystem ∧
        ¬ PSimulates activeCacheSystem dagResSystem)) := by
  refine ⟨⟨fun B => ⟨fbddToRegularRes_size_eq B, fbddToDAGRes_size_eq B, fbddToPoolRes_size_eq B⟩,
      fun P => ⟨fullCacheToRegularRes_size_le P, fullCacheToDAGRes_size_le P,
        fullCacheToPoolRes_size_le P⟩⟩,
    ⟨fun cnf B => (fbdd_bsw_width_size_tradeoff cnf B).2,
      fun cnf P => (fullCache_bsw_width_size_tradeoff cnf P).2⟩,
    ⟨fun k => ⟨(ajpuGtCNF_fbdd_and_caching_exp_lb k).1, (ajpuGtCNF_fbdd_and_caching_exp_lb k).2.1⟩,
      fun n hn => (phpCNF_fbdd_and_caching_exp_lb n hn).2.2.1,
      fun hn => (explicitExpanderGraphPHP_fbdd_and_caching_exp_lb hn).2.1,
      fun n hn ch hodd => (explicit_mgt_tseitin_fbdd_and_caching_exp_lb n hn ch hodd).2.1,
      fun hΔ hn F hF => ((random_3cnf_fbdd_and_caching_exp_lb hΔ hn).1 F hF).2.2.1,
      ?_,
      fun hm P => compSepCNF_exp_formulaCache_lb hm P⟩,
    ⟨fbdd_strictly_below_poolRes, fbdd_strictly_below_dagRes,
      fullCache_strictly_below_poolRes, fullCache_strictly_below_dagRes,
      activeCompCache_strictly_below_poolRes, activeCompCache_strictly_below_dagRes,
      activeCache_strictly_below_poolRes, activeCache_strictly_below_dagRes⟩⟩
  obtain ⟨C, hC, hExp⟩ := expanderKCNF_families_fbdd_and_caching_exp_lb
  exact ⟨C, hC, fun n hn => (hExp n hn).2.2.2.1⟩

end PNP.BIPSFBDDAndCachingLowerBounds
