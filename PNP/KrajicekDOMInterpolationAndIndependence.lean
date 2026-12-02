/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekDOMToCPTranslation
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.KrajicekCommInterpolationAtlas
import PNP.TC0FregeSimulations

/-!
# Feasible Interpolation, Exponential Lower Bounds, & Independence for `DOM`

Combining the linear-size propositional translation `PNP.KrajicekDOMToCPTranslation` with Pudlák's
monotone real-circuit interpolation (`PNP.CuttingPlanesRealInterpolationAtlas`) and Krajíček's
Boolean communication-protocol interpolation (`PNP.KrajicekCommInterpolationAtlas`), this module
proves Krajíček's (JSL 1998) feasible interpolation, unconditional exponential lower bounds, and
independence results for the first-order theory of Discretely Ordered Modules (`DOM` and `DOM*`):

1. **Feasible Interpolation & `UnsatCert` Extraction for `DOM` and `DOM*` (`Section 1`):**
   - `dom_feasible_real_interpolation`: every `DOMProof` of a monotone split contradiction
     `S : SplitCNF nA nB nZ` (`S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S`) yields a well-formed,
     all-binary `MonotoneRealCircuit nZ` of size
     `≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * (5 * π.size) + 1`.
   - `domStar_feasible_bool_interpolation`: every bounded-coefficient `DOM*` refutation
     (`DOMStarBound π M`) yields a Boolean `MonotoneCircuit nZ` of size polynomial in `π.size`,
     variables, and `max M 1`, and packages `DOM*` as a `CliqueColoringCommSystem`
     (`domStarCommSystem`).
   - `dom_to_clause_selector_unsatCert` and `dom_to_monotone_real_unsatCert`: Hrubeš–Pudlák
     monotone real unsatisfiability certificates from `DOM` refutations.

2. **Unconditional Exponential & Super-Polynomial `DOM` Lower Bounds (`Section 2`):**
   - `dom_clique_coloring_exp_lb`: unconditional `2 ^ Ω((n / log^2 n) ^ (1 / 6))` proof-length
     lower bound (`2 ^ t ≤ 5 * π.size + 1` for `t ≥ 2`, `1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n`)
     on `cliqueColoringSplitCNF n (t ^ 2 + 1)`.
   - `dom_clique_coloring_superpoly_lb`: super-polynomial `DOM` lower bound on `Clique–Coloring`.
   - `domStar_clique_coloring_exp_lb`: Boolean-communication exponential lower bound for `DOM*`.
   - `dom_bms_exp_lb`: unconditional `2 ^ Ω(m ^ (1 / 6))` proof-length lower bound
     (`2 ^ r ≤ 5 * π.size + 1` for `r ≥ 2`, `128 * r ^ 6 + 2 ≤ m`) on Haken–Cook Broken Mosquito
     Screen `bmsSplitCNF m`.
   - `dom_random_kcnf_exp_lb`: high-probability `2 ^ Ω(n ^ (1 / 8))` exponential `DOM` lower bound
     on random `Θ(log n)`-CNFs.

3. **`PHP` Upper Bound, Independence of `Clique–Coloring`, & `TC⁰-Frege`/`Frege` Boundary
   (`Section 3`):**
   - `dom_proves_php_poly_size`: constructive `≤ 3 * (n + 1) ^ 3` `DOM` refutation of `phpCNF n`,
     together with `dom_exponentially_separates_from_treeRes` and `dom_p_simulates_dagRes`.
   - `dom_cannot_prove_clique_coloring_poly`, `dom_theory_clique_coloring_independence`, and
     `domStar_quasipoly_clique_coloring_independence`: no polynomial-size `DOM` refutation family
     exists for `Clique–Coloring`, and any first-order theory admitting a polynomial translation
     into `DOM` (or quasi-polynomial translation into `DOM*`) cannot prove `Clique–Coloring`.
   - `unaryDOMProofSystem`, `tc0_frege_p_simulates_unaryDOM`, `frege_p_simulates_unaryDOM`, and
     `dom_vs_tc0_frege_boundary`: positions `DOM` (`=_p CP`) between `DAGRes` and
     `TC⁰-Frege ≤_p Frege` (`DAGRes ≤_p DOM =_p CP`, `Unary-DOM ≤_p TC⁰-Frege ≤_p Frege`). Note:
     while `VTC⁰` / `TC⁰-Frege` / `Frege` are expected to prove `Clique–Coloring` polynomially via
     reduction to `PHP`, a direct polynomial `Frege` upper bound on `cliqueColoringSplitCNF` is not
     mechanized in this development; `dom_vs_tc0_frege_boundary` states the exact verified
     simulations and separations without unproved claims.

## References

- Jan Krajíček, *Discretely Ordered Modules as a First-Order Extension of the Cutting Planes Proof
  System*, J. Symbolic Logic 63(4):1582–1596, 1998 (`doi:10.2307/2586668`).
- Jan Krajíček, *Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results
  for Bounded Arithmetic*, J. Symbolic Logic 62(2):457–486, 1997.
- Pavel Pudlák, *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone Computations*,
  J. Symbolic Logic 62(3):981–998, 1997.
- Armin Haken and Stephen A. Cook, *An Exponential Lower Bound for the Size of Monotone Real
  Circuits*, J. Comput. System Sci. 58(2):326–335, 1999.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekDOMInterpolationAndIndependence

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.BrokenMosquitoScreenRealLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.CuttingPlanesRealInterpolationAtlas
open PNP.KrajicekCommInterpolationCore
open PNP.KrajicekResAndCPCommInterp
open PNP.KrajicekS22IndependenceBridge
open PNP.KrajicekCommInterpolationAtlas
open PNP.TC0Frege
open PNP.DiscretelyOrderedModulesCore
open PNP.KrajicekDOMToCPTranslation

/-! ## Section 1: Feasible Interpolation & `UnsatCert` Extraction for `DOM` and `DOM*` -/

/-- **Krajíček (1998) / Pudlák (1997) Monotone Real Feasible Interpolation for `DOM`
(`dom_feasible_real_interpolation`):**
Every `DOM` refutation `π : DOMProof S.toCNF` of a monotone split contradiction
(`S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S`) yields an explicit well-formed, all-binary
`MonotoneRealCircuit nZ` of size
`≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * (5 * π.size) + 1`
separating `Sat(A)` from `Sat(B)`. -/
theorem dom_feasible_real_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) (π : DOMProof S.toCNF) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧
      AllBinaryMRC I ∧
      I.size ≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * (5 * π.size) + 1 ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  let π_cp := domToCPProof π
  have hsz_cp : π_cp.size ≤ 5 * π.size := dom_to_cp_translation π
  obtain ⟨I, hwf, hbin, hsz, hsep⟩ := cp_to_monotone_real_interpolant S hmono π_cp
  refine ⟨I, hwf, hbin, Nat.le_trans hsz ?_, hsep⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsz_cp) 1

/-- **Krajíček (1997 / 1998) Boolean Monotone Feasible Interpolation for Bounded-Coefficient `DOM*`
(`domStar_feasible_bool_interpolation`):**
Every `DOM*` refutation `π : DOMProof S.toCNF` with coefficient bound `M` (`DOMStarBound π M`)
of a split contradiction with `S.zPosOnlyInA` yields a Boolean `MonotoneCircuit nZ` separating
`Sat(A)` from `Sat(B)` of size polynomial in `π.size`, variables, and `max M 1`. -/
theorem domStar_feasible_bool_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (π : DOMProof S.toCNF) (M : Nat) (hM : DOMStarBound π M) :
    ∃ I : MonotoneCircuit nZ,
      I.WellFormed ∧
      I.size ≤ (5 * π.size) *
        (nZ * ((nA + nB + nZ) * max M 1) + (2 * ((nA + nB + nZ) * max M 1) + 1)) *
        (4 * (2 * ((nA + nB + nZ) * max M 1) + 1)) ∧
      (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false) := by
  obtain ⟨hcpM, hsz_cp⟩ := domStar_to_cpStar_translation π M hM
  obtain ⟨I, hwf, hsz, hA, hB⟩ :=
    krajicek_comm_interpolation_atlas.cpStar S hpos (domToCPProof π) (max M 1) hcpM
  refine ⟨I, hwf, Nat.le_trans hsz ?_, hA, hB⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsz_cp)

/-- Global clause-selector `UnsatCert` extraction from any `DOMProof`. -/
theorem dom_to_clause_selector_unsatCert {N : Nat} (U : List (Clause N)) (sF : Assignment U.length)
    (π : DOMProof (selectClauses U sF)) :
    ∃ C : MonotoneRealCircuit U.length,
      C.size ≤ 5 * π.size + 3 * (selectClauses U sF).length + 2 ∧
      IsClauseSelectorUnsatCert U sF C := by
  have hsz_cp := dom_to_cp_translation π
  obtain ⟨C, hsz, hcert⟩ := cp_to_clause_selector_unsatCert U sF (domToCPProof π)
  exact ⟨C, by omega, hcert⟩

/-- Partitioned `(X₀, X₁)`-`UnsatCert` extraction from any `DOMProof`. -/
theorem dom_to_monotone_real_unsatCert {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : DOMProof cnf) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.size ≤ 5 * π.size + 3 * cnf.length + 2 ∧
      AllBinaryMRC C ∧
      IsRealUnsatCertificate cnf C := by
  have hsz_cp := dom_to_cp_translation π
  obtain ⟨C, hsz, hbin, hcert⟩ := cp_to_monotone_real_unsatCert cnf (domToCPProof π)
  exact ⟨C, by omega, hbin, hcert⟩

/-- A bounded-coefficient `DOM*` refutation of `cliqueColoringSplitCNF n k` together with a
coefficient bound `M`. -/
structure DOMStarRef (n k : Nat) where
  -- The `DOM` refutation.
  proof : DOMProof (cliqueColoringSplitCNF n k).toCNF
  -- Coefficient bound `M`.
  bound : Nat
  -- Every derived line has all coefficients in `[-M, M]`.
  bounded : DOMStarBound proof bound

/-- Size of a `DOM*` refutation: proof lines plus coefficient bound plus number of variables. -/
def DOMStarRef.size {n k : Nat} (π : DOMStarRef n k) : Nat :=
  π.proof.size + π.bound + ccTotalVars n k

private theorem domStar_cpStar_size_le {n k : Nat} (π : DOMStarRef n k) :
    (⟨domToCPProof π.proof, max π.bound 1,
      (domStar_to_cpStar_translation π.proof π.bound π.bounded).1⟩ : CPStarRef n k).size ≤
      5 * π.size + 1 := by
  have hsz := dom_to_cp_translation π.proof
  change (domToCPProof π.proof).size + max π.bound 1 + ccTotalVars n k ≤
    5 * (π.proof.size + π.bound + ccTotalVars n k) + 1
  omega

/-- Bounded-coefficient `DOM*` packaged as a Krajíček `CliqueColoringCommSystem` via
`domStar_to_cpStar_translation` and `cpStarCommSystem`. -/
def domStarCommSystem : CliqueColoringCommSystem where
  Ref := DOMStarRef
  size π := π.size
  proto π := cpProto _ (domToCPProof π.proof) (max π.bound 1)
  solves π :=
    cpProto_solves _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) (domToCPProof π.proof)
      (max π.bound 1) (domStar_to_cpStar_translation π.proof π.bound π.bounded).1
  c := 48 * 6 ^ 6
  e := 6
  cost_le := by
    intro n k π
    let r : CPStarRef n k :=
      ⟨domToCPProof π.proof, max π.bound 1,
        (domStar_to_cpStar_translation π.proof π.bound π.bounded).1⟩
    have hcp : (cpStarCommSystem.proto r).totalCost ≤ 48 * r.size ^ 6 + 48 :=
      cpStarCommSystem.cost_le r
    have hr : r.size ≤ 6 * π.size := by
      have h1 := domStar_cpStar_size_le π
      have hpos : 1 ≤ π.proof.size := List.length_pos_of_ne_nil π.proof.nonempty
      change r.size ≤ 5 * π.size + 1 at h1
      have hπ1 : 1 ≤ π.size := by dsimp only [DOMStarRef.size]; omega
      omega
    have hpow : r.size ^ 6 ≤ (6 * π.size) ^ 6 := Nat.pow_le_pow_left hr 6
    have hexp : (6 * π.size) ^ 6 = 6 ^ 6 * π.size ^ 6 := Nat.mul_pow 6 π.size 6
    have hbound : 48 * r.size ^ 6 + 48 ≤ 48 * 6 ^ 6 * π.size ^ 6 + 48 * 6 ^ 6 := by
      have hmul : 48 * r.size ^ 6 ≤ 48 * (6 ^ 6 * π.size ^ 6) := by
        rw [← hexp]; exact Nat.mul_le_mul_left 48 hpow
      have hmul' : 48 * (6 ^ 6 * π.size ^ 6) = 48 * 6 ^ 6 * π.size ^ 6 := (Nat.mul_assoc ..).symm
      have h48 : 48 ≤ 48 * 6 ^ 6 := Nat.le_mul_of_pos_right 48 (by decide)
      omega
    exact Nat.le_trans hcp hbound

/-! ## Section 2: Unconditional Exponential `DOM` Lower Bounds (`Clique–Coloring`, `BMS`, Random) -/

/-- **Unconditional `2 ^ Ω((n / log^2 n) ^ (1 / 6))` `DOM` Lower Bound for `Clique–Coloring`
(`dom_clique_coloring_exp_lb`):**
For every `t ≥ 2` and `n ≥ 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2`, every `DOMProof` refutation
`π` of `cliqueColoringSplitCNF n (t ^ 2 + 1)` satisfies `2 ^ t ≤ 5 * π.size + 1`. -/
theorem dom_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : DOMProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 5 * π.size + 1 := by
  have hcp := (cp_clique_coloring_tight_exp_lb ht hn (domToCPProof π)).1
  have hsz := dom_to_cp_translation π
  omega

/-- **Super-Polynomial `DOM` Lower Bound for `Clique–Coloring`
(`dom_clique_coloring_superpoly_lb`):**
For every polynomial `A * n ^ d` and all sufficiently large `n`, there exists `k ≤ n` such that
every `DOMProof` of `cliqueColoringSplitCNF n k` has size strictly exceeding `A * n ^ d`. -/
theorem dom_clique_coloring_superpoly_lb (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size := by
  obtain ⟨N, hN⟩ := cutting_planes_clique_coloring_superpoly_lower_bound (5 * A) d
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hkn, hall⟩ := hN n hn
  refine ⟨k, hkn, fun π => ?_⟩
  have hcp := hall (domToCPProof π)
  have hsz := dom_to_cp_translation π
  have hmul : 5 * (A * n ^ d) = (5 * A) * n ^ d := (Nat.mul_assoc 5 A (n ^ d)).symm
  omega

/-- **Boolean-Communication Exponential Lower Bound for `DOM*` (`domStar_clique_coloring_exp_lb`):**
For `t ≥ 2` and `n ≥ 256 * t ^ 8`, every bounded-coefficient `DOM*` refutation of
`cliqueColoringSplitCNF n (t ^ 2 + 1)` with coefficient bound `M` obeys Krajíček's Boolean
communication bound. -/
theorem domStar_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : DOMProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (M : Nat) (hM : DOMStarBound π M) :
    2 ^ t ≤ (5 * π.size) * blockSize (n * n) (ccTotalVars n (t ^ 2 + 1) * max M 1) *
      (4 * (2 * (ccTotalVars n (t ^ 2 + 1) * max M 1) + 1)) := by
  obtain ⟨hcpM, hsz⟩ := domStar_to_cpStar_translation π M hM
  have hlb := krajicek_cpStar_cliqueColoring_exp_lb ht hn (domToCPProof π) (max M 1) hcpM
  exact Nat.le_trans hlb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsz))

/-- **Unconditional `2 ^ Ω(m ^ (1 / 6))` `DOM` Lower Bound for Broken Mosquito Screen (`BMS_m`)
(`dom_bms_exp_lb`):**
For every `r ≥ 2` and `m ≥ 128 * r ^ 6 + 2`, every `DOMProof` refutation `π` of
`bmsSplitCNF m` satisfies `2 ^ r ≤ 5 * π.size + 1`. -/
theorem dom_bms_exp_lb {m r : Nat}
    (hr : 2 ≤ r) (hm_bound : 128 * r ^ 6 + 2 ≤ m)
    (π : DOMProof (bmsSplitCNF m).toCNF) :
    2 ^ r ≤ 5 * π.size + 1 := by
  have hcp := (cp_bms_exp_lb hr hm_bound (domToCPProof π)).1
  have hsz := dom_to_cp_translation π
  omega

/-- **High-Probability `2 ^ Ω(n ^ (1 / 8))` `DOM` Lower Bound on Random `Θ(log n)`-CNFs
(`dom_random_kcnf_exp_lb`):**
For every `n₀` with `112 ≤ Nat.log2 n₀`, all but at most a `2 ^ (-hpParamL n₀)` fraction of
`m`-clause `k`-CNFs are simultaneously unsatisfiable and require `DOMProof` size at least
`2 ^ (hpParamT n₀ - 1) / 5` (i.e. `2 ^ (hpParamT n₀ - 1) ≤ 5 * π.size`). -/
theorem dom_random_kcnf_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    let badAndSat := @Finset.filter _
      (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
        ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ
    2 ^ hpParamL n₀ * badAndSat.card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F ∉ badAndSat →
      F.toCNF.Unsatisfiable ∧
      ∀ π : DOMProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ 5 * π.size := by
  obtain ⟨hcard, hgood⟩ := hrubes_pudlak_random_kcnf_cp_exp_lb hln
  refine ⟨hcard, fun F hF => ?_⟩
  obtain ⟨hunsat, hlb⟩ := hgood F hF
  exact ⟨hunsat, fun π => Nat.le_trans (hlb (domToCPProof π)) (dom_to_cp_translation π)⟩

/-! ## Section 3: `PHP` Upper Bound, Independence of `Clique–Coloring`, & `TC⁰-Frege`/`Frege` Boundary -/

/-- **Polynomial `DOM` Refutation of the Pigeonhole Principle (`dom_proves_php_poly_size`):**
For every `n : Nat`, `phpCNF n` admits a constructive `DOMProof` of size `≤ 3 * (n + 1) ^ 3`. -/
theorem dom_proves_php_poly_size (n : Nat) :
    ∃ π : DOMProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3 := by
  obtain ⟨π_cp, hsz⟩ := cutting_planes_proves_php_poly_size n
  refine ⟨cpToDOMProof π_cp, ?_⟩
  rw [(cp_to_dom_embedding π_cp).1]
  exact hsz

/-- **Exponential Separation of `DOM` from Tree Resolution on `PHP_n`
(`dom_exponentially_separates_from_treeRes`):**
`DOM` refutes `phpCNF n` in `≤ 3 * (n + 1) ^ 3` lines while every `TreeResProof` requires
size `≥ 2 ^ n`. -/
theorem dom_exponentially_separates_from_treeRes (n : Nat) :
    (∃ π : DOMProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) :=
  ⟨dom_proves_php_poly_size n, (cutting_planes_exponentially_separates_from_treeRes n).2.1⟩

/-- **`DOM` `p`-Simulates General DAG Resolution (`dom_p_simulates_dagRes`):**
Every `DAGResProof cnf` translates into a `DOMProof cnf` of size `≤ (6 * n + 2) * π.size + 3`. -/
theorem dom_p_simulates_dagRes : PSimulates domProofSystem dagResSystem := by
  refine ⟨9, 2, fun {n cnf} π => ?_⟩
  obtain ⟨π_cp, hsz⟩ := cp_p_simulates_dagRes π
  refine ⟨cpToDOMProof π_cp, ?_⟩
  change (cpToDOMProof π_cp).size ≤ 9 * (π.size + cnfSize cnf + n + 2) ^ 2
  rw [(cp_to_dom_embedding π_cp).1]
  let Z := π.size + cnfSize cnf + n + 2
  have h1 : 6 * n + 2 ≤ 6 * Z := by dsimp only [Z]; omega
  have h2 : π.size ≤ Z := by dsimp only [Z]; omega
  have hmul : (6 * n + 2) * π.size ≤ 6 * Z * Z := Nat.mul_le_mul h1 h2
  have hsq : Z * Z = Z ^ 2 := (Nat.pow_two Z).symm
  have hZ2 : 4 ≤ Z ^ 2 := by
    have hZ : 2 ≤ Z := by dsimp only [Z]; omega
    rw [Nat.pow_two]; exact Nat.mul_le_mul hZ hZ
  have h6 : 6 * Z * Z = 6 * Z ^ 2 := by rw [Nat.mul_assoc, hsq]
  change π_cp.size ≤ 9 * Z ^ 2
  omega

/-- **Unprovability of `Clique–Coloring` in Polynomial-Size `DOM`
(`dom_cannot_prove_clique_coloring_poly`):**
No polynomial `A * n ^ d` bounds the `DOMProof` refutation length of `cliqueColoringSplitCNF n k`
for all `n` and `k ≤ n`. -/
theorem dom_cannot_prove_clique_coloring_poly :
    ¬ ∃ A d : Nat, ∀ n k : Nat, k ≤ n →
      ∃ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, π.size ≤ A * n ^ d := by
  rintro ⟨A, d, hpoly⟩
  obtain ⟨N, hN⟩ := dom_clique_coloring_superpoly_lb A d
  obtain ⟨k, hkn, hall⟩ := hN N (Nat.le_refl _)
  obtain ⟨π, hπ⟩ := hpoly N k hkn
  have hlt := hall π
  omega

/-- Explicit translation interface for a first-order theory `T` whose proofs of the relativized
`Clique–Coloring` principle translate into polynomial-size `DOMProof` refutations. -/
structure DOMTheoryTranslation where
  -- Proposition asserting that theory `T` proves the `Clique–Coloring` principle.
  ProvesCC : Prop
  -- Polynomial translation of a `T`-proof of `Clique–Coloring` into `DOMProof` refutations.
  translate : ProvesCC →
    ∃ A d : Nat, ∀ n k : Nat, k ≤ n →
      ∃ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, π.size ≤ A * n ^ d

/-- **Krajíček (1998) Independence of `Clique–Coloring` for `DOM`-Level Theories
(`dom_theory_clique_coloring_independence`):**
Any first-order theory admitting a polynomial translation into `DOMProof` refutations cannot prove
the `Clique–Coloring` principle. -/
theorem dom_theory_clique_coloring_independence (T : DOMTheoryTranslation) : ¬ T.ProvesCC :=
  fun hp => dom_cannot_prove_clique_coloring_poly (T.translate hp)

/-- **Quasi-Polynomial Independence for `DOM*`-Level Theories
(`domStar_quasipoly_clique_coloring_independence`):**
Any first-order theory whose proofs of `Clique–Coloring` translate into quasi-polynomial-size
bounded-coefficient `DOM*` refutations cannot prove `Clique–Coloring`. -/
theorem domStar_quasipoly_clique_coloring_independence
    (T : QuasiPolyCommTranslation domStarCommSystem) : ¬ T.ProvesCC :=
  krajicek_quasipoly_clique_coloring_independence domStarCommSystem T

/-- Unary-weight `DOM*` proof system (`unaryDOMProofSystem`), measuring proof size by the unary
Cutting Planes size of its linear-size translation `domToCPProof π` plus `π.size`. -/
def unaryDOMProofSystem : CNFProofSystem where
  Proof cnf := DOMProof cnf
  size π := cpUnarySize (domToCPProof π) + π.size
  sound π := cp_sound (domToCPProof π)

private theorem psimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c₁, k₁, h1⟩ := hST
  obtain ⟨c₂, k₂, h2⟩ := hTU
  refine ⟨c₁ * (c₂ + 2) ^ k₁, max k₂ 1 * k₁, fun {n cnf} π => ?_⟩
  obtain ⟨πT, hπT⟩ := h2 π
  obtain ⟨πS, hπS⟩ := h1 πT
  refine ⟨πS, Nat.le_trans hπS ?_⟩
  let Z := U.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ_pow : Z ≤ Z ^ max k₂ 1 := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ max k₂ 1 := Nat.pow_le_pow_right hZ1 (Nat.le_max_right k₂ 1)
  have hZk₂ : Z ^ k₂ ≤ Z ^ max k₂ 1 := Nat.pow_le_pow_right hZ1 (Nat.le_max_left k₂ 1)
  have hbase : T.size πT + cnfSize cnf + n + 2 ≤ (c₂ + 2) * Z ^ max k₂ 1 := by
    have hrest : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have hmul : c₂ * Z ^ k₂ ≤ c₂ * Z ^ max k₂ 1 := Nat.mul_le_mul_left c₂ hZk₂
    have h1z : 1 * Z ^ max k₂ 1 ≤ 2 * Z ^ max k₂ 1 := Nat.mul_le_mul_right _ (by decide)
    rw [Nat.add_mul]
    have : T.size πT ≤ c₂ * Z ^ max k₂ 1 := Nat.le_trans hπT hmul
    have : cnfSize cnf + n + 2 ≤ 2 * Z ^ max k₂ 1 := by
      calc cnfSize cnf + n + 2 ≤ Z := hrest
        _ ≤ Z ^ max k₂ 1 := hZ_pow
        _ = 1 * Z ^ max k₂ 1 := (Nat.one_mul _).symm
        _ ≤ 2 * Z ^ max k₂ 1 := h1z
    omega
  calc
    c₁ * (T.size πT + cnfSize cnf + n + 2) ^ k₁
        ≤ c₁ * ((c₂ + 2) * Z ^ max k₂ 1) ^ k₁ :=
          Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase k₁)
    _ = c₁ * ((c₂ + 2) ^ k₁ * (Z ^ max k₂ 1) ^ k₁) := by rw [Nat.mul_pow]
    _ = (c₁ * (c₂ + 2) ^ k₁) * Z ^ (max k₂ 1 * k₁) := by
          rw [← Nat.mul_assoc, ← Nat.pow_mul]

/-- Unary `Cutting Planes` `p`-simulates `unaryDOMProofSystem` with zero extra blowup. -/
theorem unaryCP_p_simulates_unaryDOM :
    PSimulates unaryCuttingPlanesSystem unaryDOMProofSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨domToCPProof π, ?_⟩⟩
  change cpUnarySize (domToCPProof π) ≤
    1 * (cpUnarySize (domToCPProof π) + π.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- **Depth-`d` `TC⁰`-Frege (`d ≥ 1`) `p`-Simulates `Unary-DOM` (`tc0_frege_p_simulates_unaryDOM`):**
Composes `tc0_frege_p_simulates_cp` with `unaryCP_p_simulates_unaryDOM`. -/
theorem tc0_frege_p_simulates_unaryDOM {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) unaryDOMProofSystem :=
  psimulates_trans (tc0_frege_p_simulates_cp hd) unaryCP_p_simulates_unaryDOM

/-- **Unrestricted Frege `p`-Simulates `Unary-DOM` (`frege_p_simulates_unaryDOM`):**
Composes `frege_p_simulates_tc0_frege 1` with `tc0_frege_p_simulates_unaryDOM`. -/
theorem frege_p_simulates_unaryDOM :
    PSimulates pkFregeSystem unaryDOMProofSystem :=
  psimulates_trans (frege_p_simulates_tc0_frege 1) (tc0_frege_p_simulates_unaryDOM (by decide))

/-- **Verified `DOM` vs. `TC⁰-Frege` / `Frege` Proof-Complexity Boundary
(`dom_vs_tc0_frege_boundary`):**
Bundles the exact verified simulation and lower-bound boundary separating `DOM` (`=_p CP`) from
weaker and stronger systems:
1. `DOM` proves `phpCNF n` in polynomial size `≤ 3 * (n + 1) ^ 3` and `p`-simulates `DAGRes`,
   exponentially separating `DOM` from `TreeRes` on `PHP_n`;
2. `DOM` requires `2 ^ Ω((n / log^2 n) ^ (1 / 6))` lines on `Clique–Coloring` and
   `2 ^ Ω(m ^ (1 / 6))` lines on `BMS_m`, and cannot prove `Clique–Coloring` in polynomial size;
3. `Unary-DOM` is `p`-simulated by depth-`d` `TC⁰-Frege` (every `d ≥ 1`) and by unrestricted
   `Frege`. -/
theorem dom_vs_tc0_frege_boundary :
    (∀ n : Nat, ∃ π : DOMProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
    PSimulates domProofSystem dagResSystem ∧
    (PSimulates domProofSystem cuttingPlanesSystem ∧ PSimulates cuttingPlanesSystem domProofSystem) ∧
    (¬ ∃ A d : Nat, ∀ n k : Nat, k ≤ n →
      ∃ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, π.size ≤ A * n ^ d) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : DOMProof (bmsSplitCNF m).toCNF, 2 ^ r ≤ 5 * π.size + 1) ∧
    (∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unaryDOMProofSystem) ∧
    PSimulates pkFregeSystem unaryDOMProofSystem :=
  ⟨dom_proves_php_poly_size,
   dom_p_simulates_dagRes,
   dom_p_equiv_cp,
   dom_cannot_prove_clique_coloring_poly,
   fun hr hm π => dom_bms_exp_lb hr hm π,
   fun _ hd => tc0_frege_p_simulates_unaryDOM hd,
   frege_p_simulates_unaryDOM⟩

end PNP.KrajicekDOMInterpolationAndIndependence
