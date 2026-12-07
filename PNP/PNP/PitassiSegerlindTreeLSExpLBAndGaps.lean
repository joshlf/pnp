/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import PNP.TreeLikeLSAndProtectionMatrixCore
import PNP.PitassiSegerlindDecisionTreeToLSLift
import PNP.ABSRWBoundaryExpansion
import PNP.ExpanderSoSLowerBounds
import PNP.ChvatalGomoryRankBounds
import PNP.CliqueCardinalityLSPlusSeparation
import PNP.SheraliAdamsPHPLowerBound
import PNP.BussFregePHPPolyProof
import PNP.TreeCPVsDAGCP

/-!
# Pitassi–Segerlind Exponential Tree-Like `LS`/`LS₊` Lower Bounds, Separations, & Integrality Gaps

This module combines the protection-matrix adversary, `SoS`/`SA`-to-branch lift, single-variable
centroid compilation, and FGLSS Vertex Cover reduction from
`PNP.PitassiSegerlindDecisionTreeToLSLift` with the published expander, `PHP_n`, hypercube,
pebbling, and clique lower bounds in `PNP` to establish four groups of unconditional theorems:

1. **Exponential Tree-Like `LS₊` Lower Bounds on Expander `𝔽₂`, Hypercube, & Parity CNFs
   (`Section 1`):**
   - `explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb`: for every `n ≥ 48320`, every
     `r ≤ n / 2416`, and every right-hand side `b : Fin (2 * n) → Bool`, every
     `TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)` requires at least
     `2 ^ (n / 4832)` leaves and nodes (and every syntactic `TreeLSPlusProof` requires `Ω(n)`
     rounds).
   - `allCubeCNF_treeLSPlusBranch_exp_lb` and `unsatParityCNF_treeLSPlusBranch_exp_lb`: direct
     half-integral `ProtectionDelayer r false` lower bounds `2 ^ (n - (r + 2)) ≤ π.tree.leaves`
     for every `r` and `n` on `allCubeCNF n` and `unsatParityCNF n`.

2. **The `PHP_n` Dichotomy: `TreeLSBranch(1) ⊊_p TreeLSPlusBranch(1)` & `O(n³)` `TreeLS0`
   (`Section 2`):**
   - `php_treeLSBranch_exp_lb`: every linear `TreeLSBranchProof r (phpCNF n)` requires at least
     `2 ^ ((n - 1) - (r + 1))` leaves (from `phpPseudoExpectation`).
   - `php_treeLSPlusBranch_one_leaf`: an explicit `1`-leaf, `1`-round, `O(n³)`-step
     `TreeLSPlusBranchProof 1 (phpCNF n)` refutation using Grigoriev–Hirsch–Pasechnik hole PSD
     squares.
   - `php_treeLS0_poly_size`: an explicit `O(n³)`-size syntactic `TreeLS0Proof (phpCNF n)` comb
     refutation (single-variable lifts only, zero PSD cuts).
   - Unconditional separations `treeLSBranch1_strictly_p_dominated_by_treeLSPlusBranch1`,
     `treeLSBranch1_cannot_p_simulate_lsPlusDAG`, `dagRes_cannot_p_simulate_treeLSPlusBranch1`,
     and `dagRes_cannot_p_simulate_treeLS0`.

3. **Tree-vs-DAG Separations & `DAGRes` Incomparability (`Section 3`):**
   - `pebIndCNF_singleVarLift_exp_lb` and `pebIndCNF_treeLS0_exp_lb`: exponential
     `2 ^ ((h - 4) / 3)` leaf/size lower bounds for syntactic `TreeLS0Proof` and
     `TreeLSPlusSingleVarProof` on `pebIndCNF h ((128 * tri h) ^ 5)`, yielding
     `TreeLS0 ⊊_p DAG-LS`, `TreeLS0 ⊊_p DAG-LS₊`, `TreeLSPlusSingleVar ⊊_p DAG-LS₊`, and
     `TreeLS0 ⋈_p DAGRes`.
   - `pebPyr3XOR h hh`: `3`-bit XOR-lifted pyramid pebbling contradictions with an explicit
     `O(h²)` `DAGResProof` (`pebPyr3XOR_dagRes_poly`) and a `2 ^ (h - 2)` leaf lower bound for
     `TreeLSPlusBranchProof 1` via a direct half-integral `ProtectionDelayer 1 false`
     (`pebPyr3XOR_treeLSPlusBranch1_exp_lb`), yielding `treeLSPlusBranch1_cannot_p_simulate_dagRes`
     and `treeLSPlusBranch1_dag_separations_and_incomparability` (`TreeLSPlusBranch(1)` fails to
     p-simulate `DAGRes`, `DAG-LS₀`, `DAG-LS`, and `DAG-LS₊`, and `TreeLSPlusBranch(1) ⋈_p DAGRes`).

4. **Unconditional Tree-Like `LS`/`LS₊` Integrality Gaps (`Section 4`):**
   - `exists_hard_rhs_f2`: elementary integer counting proof (`6 ^ (2 * n)` generating weight)
     that every `2n × n` `𝔽₂` matrix admits a right-hand side `b` with `satCountF2 M b a ≤ 2 * n - n / 6`
     for every assignment `a`.
   - `expander_max8xor_treeLSPlus_integrality_gap`: unconditional `12 / 11` `MAX-8-XOR` gap on
     `explicitExpanderMat n` surviving `r ≤ n / 2416` rounds and `2 ^ (n / 4832)` tree-like `LS₊`
     leaves.
   - `expander_fglss_vc_treeLSPlus_integrality_gap`: unconditional `1 + 1 / 1530` Vertex Cover
     integrality gap on the `256 * n`-vertex FGLSS graph `fglssGraph (explicitExpanderMat n) b`
     surviving `r ≤ n / 40000` rounds and `2 ^ (n / 40000)` `LSBranchOptProof` leaves.
   - `pitassi_segerlind_7_6_vc_and_2_max3xor_transfer`: exact `7/6 - ε/3` Vertex Cover and
     `2/(1 + 2ε)` `MAX-3-XOR` tree-like `LS₊` gap transfer for any `3`-uniform `𝔽₂` system with
     a linear-degree `SoSPseudoExpectation`.
   - `completeGraph_linear_ls_vc_gap`: exact `2 - 2 / n` LP/`LS₀` gap and `n - 2`-round linear
     `LS` Vertex Cover gap on the complete graph `K_n`.

## References

- Toniann Pitassi and Nathan Segerlind (2012), *"Exponential Lower Bounds and Integrality Gaps
  for Tree-Like Lovász–Schrijver Procedures"*, *SIAM J. Comput.* 41(1):128–159
  (`doi:10.1137/100816833`).
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (2002), *"Complexity of
  semi-algebraic proofs"*, *Moscow Math. J.* 2(4):647–679.
- Grant Schoenebeck (2008), *"Linear level Lasserre lower bounds for certain `k`-CSPs"*,
  *FOCS 2008*, pp. 593–602.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PitassiSegerlindTreeLSExpLBAndGaps

open Classical
open PNP.FiniteSearch (Assignment)
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_phpCNF_le)
open PNP.AC0FregePHPLowerBound (natRoot natRoot_ge_of_pow_le)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ
  assignToRat cnfToPolySystem)
open PNP.ChvatalGomoryRankBounds (HalfIntegral HalfFace numHalves updatePoint updatePoint_self
  updatePoint_ne halfIntegral_inUnitCube halfIntegral_update_zero halfIntegral_update_one
  clause_holdsQ_of_two_halves allCubeCNF allCubeCNF_unsat halfFace_two_fracSol_allCubeCNF
  unsatParityCNF unsatParityCNF_unsat cliquePolytope pairExclusion)
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation (InConePoly LSProtected LSPolytope
  clique_lsPolytope_survives clique_linear_ls_round_lb)
open PNP.LSAndLSPlusDAGProofCore (QLineq qSum PureLS0DAGProof pureLS0DAGSystem
  dagRes_to_pureLS0DAG dagRes_embeds_in_pureLS0DAG)
open PNP.LSPlusSemidefiniteCore (LSPlusDAGProof LSDAGProof lsDAGSystem lsPlusDAGSystem
  pureLS0DAG_embeds_in_lsDAG lsDAG_embeds_in_lsPlusDAG php_lsPlusDAG_poly_size
  sqTermsPoly)
open PNP.LSPlusProtectionAndPHPLowerBound (PSDProtectionWitness LSPlusMatPolytope
  prodMomentMat halfIntegral_prodMomentMat_psdProtected halfFace_two_fracSol_unsatParityCNF)
open PNP.SheraliAdamsPHPLowerBound (phpPseudoExpectation)
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_exactRowWeight
  explicitExpanderMat_rowWeight_le_8)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ExpanderSoSLowerBounds (explicitExpander_sos_pseudoExpectation)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.TreeCPCommunicationCore (RealProtocol dagRes_php_exp_lower_bound)
open PNP.TreeCPDensityCore (tri tri_pos tri_succ tri_mono pyrIdx pebSinkClause pebSourceClause
  pebPropClause pebPyrCNF DAGResBuilder advBit advBit_spec not_clauseFalsified_of_hasDTBool_false
  pebPyrCNF_no_short_dt pebIndCNF pebIndCNF_dagRes_poly indIsAlice
  XDom YDom indPtrClause indSinkClause indSourceClause indTargetClause indPropClause
  clauseFalsifiedBy updatePartial)
open PNP.TreeCPVsDAGCP (pebIndCNF_realProtocol_depth_lb indEncA indEncB indCombXY)
open PNP.TreeLikeLSAndProtectionMatrixCore
open PNP.PitassiSegerlindDecisionTreeToLSLift

/-! ## Section 1: Exponential Tree-Like `LS₊` Lower Bounds on Expander `𝔽₂`, Hypercube, & Parity -/

/-- **Explicit Expander `𝔽₂` Exponential Tree-Like `LS₊` Lower Bound (`n ≥ 12080`):**
for every `n ≥ 12080`, every right-hand side `b : Fin (2 * n) → Bool`, and every round bound `r`,
any `TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)` has at least
`2 ^ (((2 * ((n / 604 - 1) / 2) - 16) - (2 * r + 2)) / 2)` leaves and nodes. -/
theorem explicitExpander_treeLSPlusBranch_exp_lb (n r : Nat) (hn : 12080 ≤ n)
    (b : Fin (2 * n) → Bool)
    (π : TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)) :
    2 ^ (((2 * ((n / 604 - 1) / 2) - 16) - (2 * r + 2)) / 2) ≤ π.tree.leaves ∧
    2 ^ (((2 * ((n / 604 - 1) / 2) - 16) - (2 * r + 2)) / 2) ≤ π.tree.size :=
  sosPseudo_to_treeLSPlusBranch_exp_lb (explicitExpander_sos_pseudoExpectation n hn b) π

/-- **Explicit Expander `𝔽₂` Linear-Round Exponential Tree-Like `LS₊` Lower Bound (`n ≥ 48320`):**
even when every branch leaf may run up to `r ≤ n / 2416` rounds of semidefinite `LS₊`, every
`TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)` requires at least
`2 ^ (n / 4832)` leaves and nodes. -/
theorem explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb (n r : Nat) (hn : 48320 ≤ n)
    (hr : r ≤ n / 2416) (b : Fin (2 * n) → Bool)
    (π : TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)) :
    2 ^ (n / 4832) ≤ π.tree.leaves ∧ 2 ^ (n / 4832) ≤ π.tree.size := by
  have hraw := explicitExpander_treeLSPlusBranch_exp_lb n r (by omega) b π
  have hexp : n / 4832 ≤ ((2 * ((n / 604 - 1) / 2) - 16) - (2 * r + 2)) / 2 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
  exact ⟨Nat.le_trans hpow hraw.1, Nat.le_trans hpow hraw.2⟩

/-- **Explicit Expander `𝔽₂` Linear Round Lower Bound for Syntactic `TreeLSPlusProof`:**
for every `n ≥ 12080` and `b : Fin (2 * n) → Bool`, `LSPlusMatPolytope r` survives for all
`2 * r + 2 ≤ 2 * ((n / 604 - 1) / 2) - 16`, so every syntactic `TreeLSPlusProof` requires at
least `(n / 604 - 1) / 2 - 8` rounds. -/
theorem explicitExpander_treeLSPlus_round_lb (n : Nat) (hn : 12080 ≤ n) (b : Fin (2 * n) → Bool) :
    let D := 2 * ((n / 604 - 1) / 2) - 16
    (∀ r : Nat, 2 * r + 2 ≤ D →
      ∃ x : Fin n → ℚ, LSPlusMatPolytope r (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b)) x) ∧
    (∀ π : TreeLSPlusProof (f2LinearSystemCNF (explicitExpanderMat n) b),
      (D - 2) / 2 < π.tree.rounds) := by
  intro D
  have hsurv : ∀ r : Nat, 2 * r + 2 ≤ D →
      ∃ x : Fin n → ℚ,
        LSPlusMatPolytope r (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b)) x := by
    intro r hr
    let E := explicitExpander_sos_pseudoExpectation n hn b
    let del := sosPseudoToProtectionDelayer r E hr
    obtain ⟨x, _, hprot⟩ := del.protect del.init (emptyAssign n) del.init_inv
    simp only [Bool.false_eq_true, ↓reduceIte] at hprot
    exact ⟨x, hprot⟩
  refine ⟨hsurv, fun π => ?_⟩
  have hD2 : 2 ≤ D := by dsimp only [D]; omega
  obtain ⟨x, hx⟩ := hsurv ((D - 2) / 2) (by omega)
  exact treeLSPlusProof_rounds_gt_of_lsPlusMatPolytope π hx

/-! ### Half-Integral `ProtectionDelayer` for `allCubeCNF` and `unsatParityCNF` -/

/-- Partial-assignment-induced half-integral point: assigned bits map to `0`/`1`, unset bits to `1/2`. -/
def partialToHalfPoint {n : Nat} (ρ : PartialAssign n) : Fin n → ℚ :=
  fun v => match ρ v with
    | none => (1 : ℚ) / 2
    | some false => 0
    | some true => 1

private theorem partialToHalfPoint_halfIntegral {n : Nat} (ρ : PartialAssign n) :
    HalfIntegral (partialToHalfPoint ρ) := by
  intro v
  dsimp only [partialToHalfPoint]
  cases ρ v with
  | none => exact Or.inr (Or.inl rfl)
  | some b => cases b <;> simp

private theorem partialToHalfPoint_agree {n : Nat} (ρ : PartialAssign n) :
    AgreeOn (partialToHalfPoint ρ) ρ := by
  intro v b hv
  dsimp only [partialToHalfPoint]
  rw [hv]
  cases b <;> rfl

/-- Count of unassigned coordinates in a partial assignment `ρ : PartialAssign n`. -/
def numUnset {n : Nat} (ρ : PartialAssign n) : Nat :=
  ((List.finRange n).filter (fun v => ρ v == none)).length

private theorem partialToHalfPoint_eq_half_iff (o : Option Bool) :
    decide ((match o with
      | none => (1 : ℚ) / 2
      | some false => 0
      | some true => 1) = (1 : ℚ) / 2) = (o == none) := by
  cases o with
  | none => simp
  | some b =>
      cases b with
      | false =>
          have hne : (0 : ℚ) ≠ (1 : ℚ) / 2 := by norm_num
          simp [hne]
      | true =>
          have hne : (1 : ℚ) ≠ (1 : ℚ) / 2 := by norm_num
          simp [hne]

private theorem numHalves_partialToHalfPoint {n : Nat} (ρ : PartialAssign n) :
    numHalves (partialToHalfPoint ρ) = numUnset ρ := by
  dsimp only [numHalves, numUnset]
  congr 1
  refine List.filter_congr fun v _ => ?_
  exact partialToHalfPoint_eq_half_iff (ρ v)

private theorem numUnset_emptyAssign (n : Nat) : numUnset (emptyAssign n) = n := by
  dsimp only [numUnset, emptyAssign]
  have hf : (List.finRange n).filter (fun _ => ((none : Option Bool) == none)) = List.finRange n :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [hf, List.length_finRange]

private theorem numUnset_assignSet {n : Nat} (ρ : PartialAssign n) {v : Fin n} (hv : ρ v = none)
    (b : Bool) : numUnset ρ = numUnset (assignSet ρ v b) + 1 := by
  dsimp only [numUnset]
  have hgen : ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
      (xs.filter (fun u => ρ u == none)).length =
      (xs.filter (fun u => assignSet ρ v b u == none)).length + 1 := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
        obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hmem with rfl | has
        · have htail : as.filter (fun u => assignSet ρ v b u == none) =
              as.filter (fun u => ρ u == none) := by
            refine List.filter_congr fun u hu => ?_
            have hne : u ≠ v := fun h => ha_nin (h ▸ hu)
            simp [assignSet, hne]
          have hset : (assignSet ρ v b v == none) = false := by simp [assignSet]
          have hρv : (ρ v == none) = true := by rw [hv]; rfl
          rw [List.filter_cons, List.filter_cons, hρv, hset, htail]
          simp
        · have hne : a ≠ v := fun h => ha_nin (h ▸ has)
          have ih' := ih has_nd has
          have hset : assignSet ρ v b a = ρ a := by simp [assignSet, hne]
          rw [List.filter_cons, List.filter_cons, hset]
          cases (ρ a == none) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)

private theorem numHalves_updatePoint_half {n : Nat} (x : Fin n → ℚ) (i : Fin n)
    (hi : x i = (1 : ℚ) / 2) (val : ℚ) (hval : val ≠ (1 : ℚ) / 2) :
    numHalves x = numHalves (updatePoint x i val) + 1 := by
  dsimp only [numHalves]
  have hgen : ∀ (xs : List (Fin n)), xs.Nodup → i ∈ xs →
      (xs.filter (fun j => decide (x j = (1 : ℚ) / 2))).length =
      (xs.filter (fun j => decide (updatePoint x i val j = (1 : ℚ) / 2))).length + 1 := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
        obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hmem with rfl | has
        · have htail : as.filter (fun k => decide (updatePoint x i val k = (1 : ℚ) / 2)) =
              as.filter (fun k => decide (x k = (1 : ℚ) / 2)) := by
            refine List.filter_congr fun k hk => ?_
            have hne : k ≠ i := fun h => ha_nin (h ▸ hk)
            rw [updatePoint_ne x hne]
          rw [List.filter_cons, List.filter_cons, updatePoint_self, decide_eq_false hval,
            decide_eq_true hi, htail]
          simp
        · have hne : a ≠ i := fun h => ha_nin (h ▸ has)
          have ih' := ih has_nd has
          rw [List.filter_cons, List.filter_cons, updatePoint_ne x hne]
          cases decide (x a = (1 : ℚ) / 2) <;>
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- Every point on `HalfFace (r + 2)` survives `r` rounds of `LSPlusMatPolytope` whenever every
point on `HalfFace 2` lies in `FracSol P`. -/
theorem halfFace_lsPlusMatPolytope {n : Nat} (P : PolySystem n)
    (hbase : ∀ x : Fin n → ℚ, HalfFace 2 x → FracSol P x) :
    ∀ (r : Nat) (x : Fin n → ℚ), HalfFace (r + 2) x → LSPlusMatPolytope r P x
  | 0, x, hx => hbase x hx
  | r + 1, x, hx => by
      refine ⟨prodMomentMat x, halfIntegral_prodMomentMat_psdProtected hx.1
        (halfFace_lsPlusMatPolytope P hbase r x ⟨hx.1, Nat.le_trans (Nat.le_succ _) hx.2⟩)
        (fun j hj => ⟨?_, ?_⟩)⟩
      · have hnum := numHalves_updatePoint_half x j hj 0 (by norm_num)
        exact halfFace_lsPlusMatPolytope P hbase r _
          ⟨halfIntegral_update_zero hx.1 j, by have := hx.2; omega⟩
      · have hnum := numHalves_updatePoint_half x j hj 1 (by norm_num)
        exact halfFace_lsPlusMatPolytope P hbase r _
          ⟨halfIntegral_update_one hx.1 j, by have := hx.2; omega⟩

/-- Generic `ProtectionDelayer r false cnf` for any CNF whose `HalfFace 2` lies inside `FracSol`. -/
def halfFaceProtectionDelayer {n : Nat} (r : Nat) (cnf : CNF n)
    (hbase : ∀ x : Fin n → ℚ, HalfFace 2 x → FracSol (cnfToPolySystem cnf) x)
    (hn : r + 2 ≤ n) : ProtectionDelayer r false cnf where
  State := Nat
  init := n
  inv := fun k ρ => numUnset ρ = k ∧ r + 2 ≤ k
  pot := fun k => k - (r + 2)
  init_inv := ⟨numUnset_emptyAssign n, hn⟩
  protect := fun k ρ ⟨hcnt, hge⟩ => by
    refine ⟨partialToHalfPoint ρ, partialToHalfPoint_agree ρ, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine halfFace_lsPlusMatPolytope (cnfToPolySystem cnf) hbase r (partialToHalfPoint ρ) ?_
    refine ⟨partialToHalfPoint_halfIntegral ρ, ?_⟩
    rw [numHalves_partialToHalfPoint, hcnt]
    exact hge
  step := fun k ρ ⟨hcnt, hge⟩ hpos v hv => by
    right; right
    refine ⟨k - 1, k - 1, ?_, ?_, by omega, by omega⟩
    · have hu := numUnset_assignSet ρ hv false
      exact ⟨by omega, by omega⟩
    · have hu := numUnset_assignSet ρ hv true
      exact ⟨by omega, by omega⟩

/-- **Hypercube CNF Exponential Tree-Like `LS₊` Lower Bound:**
for every `n` and `r`, every `TreeLSPlusBranchProof r (allCubeCNF n)` has at least
`2 ^ (n - (r + 2))` leaves and nodes. -/
theorem allCubeCNF_treeLSPlusBranch_exp_lb (n r : Nat)
    (π : TreeLSPlusBranchProof r (allCubeCNF n)) :
    2 ^ (n - (r + 2)) ≤ π.tree.leaves ∧ 2 ^ (n - (r + 2)) ≤ π.tree.size := by
  by_cases hn : r + 2 ≤ n
  · exact protectionDelayer_treeLSPlusBranch_exp_lb
      (halfFaceProtectionDelayer r (allCubeCNF n) (fun _ hx => halfFace_two_fracSol_allCubeCNF hx) hn) π
  · have hzero : n - (r + 2) = 0 := by omega
    rw [hzero, Nat.pow_zero]
    exact ⟨lsBranchTree_leaves_pos π.tree,
      Nat.le_trans (lsBranchTree_leaves_pos π.tree) (lsBranchTree_leaves_le_size π.tree)⟩

/-- **Unsatisfiable Parity CNF Exponential Tree-Like `LS₊` Lower Bound:**
for every `n` and `r`, every `TreeLSPlusBranchProof r (unsatParityCNF n)` has at least
`2 ^ (n - (r + 2))` leaves and nodes. -/
theorem unsatParityCNF_treeLSPlusBranch_exp_lb (n r : Nat)
    (π : TreeLSPlusBranchProof r (unsatParityCNF n)) :
    2 ^ (n - (r + 2)) ≤ π.tree.leaves ∧ 2 ^ (n - (r + 2)) ≤ π.tree.size := by
  by_cases hn : r + 2 ≤ n
  · exact protectionDelayer_treeLSPlusBranch_exp_lb
      (halfFaceProtectionDelayer r (unsatParityCNF n) (fun _ hx => halfFace_two_fracSol_unsatParityCNF hx) hn) π
  · have hzero : n - (r + 2) = 0 := by omega
    rw [hzero, Nat.pow_zero]
    exact ⟨lsBranchTree_leaves_pos π.tree,
      Nat.le_trans (lsBranchTree_leaves_pos π.tree) (lsBranchTree_leaves_le_size π.tree)⟩

/-! ## Section 2: The `PHP_n` Dichotomy (`TreeLSBranch(1) ⊊_p TreeLSPlusBranch(1)` & `O(n³)` `TreeLS0`) -/

/-- **Exponential Lower Bound for Linear `TreeLSBranchProof r` on `PHP_n`:**
for every `n ≥ 1` and round bound `r`, every linear `TreeLSBranchProof r (phpCNF n)` requires at
least `2 ^ ((n - 1) - (r + 1))` leaves and nodes (via `phpPseudoExpectation`). -/
theorem php_treeLSBranch_exp_lb (n r : Nat) (hn : 1 ≤ n)
    (π : TreeLSBranchProof r (phpCNF n)) :
    2 ^ ((n - 1) - (r + 1)) ≤ π.tree.leaves ∧ 2 ^ ((n - 1) - (r + 1)) ≤ π.tree.size :=
  saPseudo_to_treeLSBranch_exp_lb (phpPseudoExpectation hn (le_refl (n - 1))) π

/-! ### Explicit `1`-Leaf, `1`-Round `TreeLSPlusBranchProof 1 (phpCNF n)` -/

/-- Ordered pairs `(i, i')` with `i < i'` drawn from a list `xs`. -/
private def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

private theorem orderedPairs_length_le {α : Type} :
    ∀ xs : List α, (orderedPairs xs).length ≤ xs.length * xs.length
  | [] => by simp [orderedPairs]
  | x :: xs => by
      simp only [orderedPairs, List.length_append, List.length_map, List.length_cons]
      have ih := orderedPairs_length_le xs
      nlinarith

private theorem mem_orderedPairs_lt {n : Nat} :
    ∀ (xs : List (Fin n)), (∀ a b, xs = a :: b → ∀ y ∈ b, a.val < y.val) →
      ∀ (xs' : List (Fin n)), xs'.Pairwise (fun a b => a.val < b.val) →
        ∀ p ∈ orderedPairs xs', p.1.val < p.2.val := by
  intro _ _ xs' hpw
  induction xs' with
  | nil => intro p hp; cases hp
  | cons a rest ih =>
      obtain ⟨hlt, hpw_rest⟩ := List.pairwise_cons.mp hpw
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        exact hlt y hy
      · exact ih hpw_rest p h2

private theorem finRange_pairwise_lt (m : Nat) :
    (List.finRange m).Pairwise (fun a b : Fin m => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem mem_orderedPairs_finRange {m : Nat} {p : Fin m × Fin m}
    (hp : p ∈ orderedPairs (List.finRange m)) : p.1.val < p.2.val :=
  mem_orderedPairs_lt [] (by intro _ _ h; cases h) (List.finRange m) (finRange_pairwise_lt m) p hp

private theorem orderedPairs_sum_sq_id {α : Type} (f : α → ℚ)
    (h01 : ∀ x, f x * f x = f x) :
    ∀ xs : List α,
      (1 - ratSum xs f) * (1 - ratSum xs f) +
        ratSum (orderedPairs xs) (fun p => 2 * (f p.1 * (1 - f p.1 - f p.2))) =
      1 - ratSum xs f
  | [] => by simp [orderedPairs]
  | x :: xs => by
      have ih := orderedPairs_sum_sq_id f h01 xs
      simp only [orderedPairs, ratSum_append, ratSum_cons]
      have hmap : ratSum (xs.map (fun y => (x, y)))
          (fun p => 2 * (f p.1 * (1 - f p.1 - f p.2))) =
          -(2 * f x * ratSum xs f) := by
        clear ih
        induction xs with
        | nil => simp
        | cons y ys ihy =>
            simp only [List.map_cons, ratSum_cons, ihy]
            have hx2 := h01 x
            calc 2 * (f x * (1 - f x - f y)) + -(2 * f x * ratSum ys f)
                = 2 * f x - 2 * (f x * f x) - 2 * f x * f y - 2 * f x * ratSum ys f := by ring
              _ = 2 * f x - 2 * f x - 2 * f x * f y - 2 * f x * ratSum ys f := by rw [hx2]
              _ = -(2 * f x * (f y + ratSum ys f)) := by ring
      rw [hmap]
      have hx2 := h01 x
      linear_combination ih + hx2

private theorem qSum_cons_local {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl

private theorem qSum_congr_local {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [qSum_cons_local, qSum_cons_local, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem lit_eval_coeff_eq (b s : Bool) :
    (if b = true then (if s = true then (1 : ℚ) else -1) else 0) +
      (if s = true then (0 : ℚ) else 1) = if (b == s) = true then 1 else 0 := by
  cases b <;> cases s <;> norm_num

private theorem evalQ_qLineq_toQMLPoly {n : Nat} (l : QLineq n) (a : Assignment n) :
    l.toQMLPoly.evalQ a = l.evalBool a - l.rhs := by
  have h1 : l.toQMLPoly.evalQ a = evalPointQ (assignToRat a) l.toQMLPoly :=
    (evalPointQ_assignToRat a (le_trans (qmlSemDeg_le_maxDeg _) l.toQMLPoly_maxDeg_le)).symm
  rw [h1, qLineq_toQMLPoly_evalPointQ]
  congr 1
  dsimp only [QLineq.evalLHS, QLineq.evalBool, assignToRat]
  exact qSum_congr_local fun v _ => by cases a v <;> simp

private theorem evalQ_qLineq_ofClause_eq_ratSum {n : Nat} (c : Clause n) (a : Assignment n) :
    (QLineq.ofClause c).toQMLPoly.evalQ a =
      ratSum c (fun lt => if lt.eval a then 1 else 0) - 1 := by
  rw [evalQ_qLineq_toQMLPoly]
  dsimp only [QLineq.evalBool]
  have haux : ∀ cl : Clause n,
      qSum (List.finRange n) (fun v => if a v then (QLineq.ofClause cl).coeffs v else 0) -
        (QLineq.ofClause cl).rhs =
      ratSum cl (fun lt => if lt.eval a then 1 else 0) - 1 := by
    intro cl
    induction cl with
    | nil =>
        have hz : qSum (List.finRange n) (fun v => if a v then (0 : ℚ) else 0) = 0 := by
          have : ∀ xs : List (Fin n), qSum xs (fun v => if a v then (0 : ℚ) else 0) = 0 := by
            intro xs; induction xs with | nil => rfl | cons _ _ ih => rw [qSum_cons_local, ih]; simp
          exact this (List.finRange n)
        have hzero_c : ∀ v : Fin n, (QLineq.ofClause ([] : Clause n)).coeffs v = 0 := by
          intro v; simp [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, intSum_nil]
        have hrhs0 : (QLineq.ofClause ([] : Clause n)).rhs = 1 := by
          simp [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, intSum_nil]
        rw [qSum_congr_local (fun v _ => by rw [hzero_c v]), hz, hrhs0, ratSum_nil]
    | cons lt rest ihr =>
        have hcoeff : ∀ v : Fin n,
            (QLineq.ofClause (lt :: rest)).coeffs v =
              (QLineq.ofClause rest).coeffs v +
                if v = lt.var then (if lt.sign then 1 else -1) else 0 := by
          intro v
          dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
          rw [intSum_cons, Int.cast_add]
          by_cases hveq : v = lt.var
          · subst hveq; cases lt.sign <;> simp <;> ring
          · have hneq : (lt.var == v) = false := beq_false_of_ne (Ne.symm hveq)
            simp [hveq, hneq]
        have hrhs : (QLineq.ofClause (lt :: rest)).rhs =
            (QLineq.ofClause rest).rhs - (if lt.sign then 0 else 1) := by
          dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
          rw [intSum_cons]
          cases lt.sign <;> push_cast <;> ring
        have hsum_split :
            qSum (List.finRange n) (fun v => if a v then (QLineq.ofClause (lt :: rest)).coeffs v else 0) =
            qSum (List.finRange n) (fun v => if a v then (QLineq.ofClause rest).coeffs v else 0) +
            qSum (List.finRange n) (fun v => if a v then
              (if v = lt.var then (if lt.sign then (1 : ℚ) else -1) else 0) else 0) := by
          have hadd : ∀ (xs : List (Fin n)) (f g : Fin n → ℚ),
              qSum xs (fun v => f v + g v) = qSum xs f + qSum xs g := by
            intro xs f g; induction xs with
            | nil => simp [qSum]
            | cons u us ih => rw [qSum_cons_local, qSum_cons_local, qSum_cons_local, ih]; ring
          rw [← hadd]
          refine qSum_congr_local fun v _ => ?_
          rw [hcoeff v]
          cases a v <;> simp
        have hsingle :
            qSum (List.finRange n) (fun v => if a v then
              (if v = lt.var then (if lt.sign then (1 : ℚ) else -1) else 0) else 0) =
            if a lt.var then (if lt.sign then (1 : ℚ) else -1) else 0 := by
          have hgen : ∀ (xs : List (Fin n)), xs.Nodup → lt.var ∈ xs →
              qSum xs (fun v => if v = lt.var then
                (if a v then (if lt.sign then (1 : ℚ) else -1) else 0) else 0) =
              if a lt.var then (if lt.sign then (1 : ℚ) else -1) else 0 := by
            intro xs hnd hmem
            induction xs with
            | nil => cases hmem
            | cons u us ihu =>
                obtain ⟨hunin, husnd⟩ := List.nodup_cons.mp hnd
                rcases List.mem_cons.mp hmem with rfl | hus
                · have hz : qSum us (fun v => if v = lt.var then
                      (if a v then (if lt.sign then (1 : ℚ) else -1) else 0) else 0) = 0 := by
                    clear ihu hnd husnd hmem
                    induction us with
                    | nil => rfl
                    | cons w ws ihw =>
                        have hne : w ≠ lt.var := fun h => hunin (h ▸ List.mem_cons_self)
                        have hnin' : lt.var ∉ ws := fun h => hunin (List.mem_cons_of_mem w h)
                        rw [qSum_cons_local, ite_eq_right_iff.mpr (fun h => False.elim (hne h)), zero_add, ihw hnin']
                  rw [qSum_cons_local, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), hz, add_zero]
                · have hne : u ≠ lt.var := fun h => hunin (h ▸ hus)
                  rw [qSum_cons_local, ite_eq_right_iff.mpr (fun h => False.elim (hne h)), zero_add, ihu husnd hus]
          rw [← hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange lt.var)]
          refine qSum_congr_local fun v _ => ?_
          by_cases hveq : v = lt.var <;> cases a v <;> simp [hveq]
        rw [hsum_split, hsingle, hrhs, ratSum_cons]
        have hlit : (if a lt.var then (if lt.sign then (1 : ℚ) else -1) else 0) +
            (if lt.sign then (0 : ℚ) else 1) = if lt.eval a then 1 else 0 :=
          lit_eval_coeff_eq (a lt.var) lt.sign
        linarith
  exact haux c

private theorem evalQ_phpTotalityClause (n : Nat) (i : Fin (n + 1))
    (a : Assignment ((n + 1) * n)) :
    (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a =
      ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0) - 1 := by
  rw [evalQ_qLineq_ofClause_eq_ratSum]
  congr 1
  dsimp only [phpTotalityClause]
  have hgen : ∀ js : List (Fin n),
      ratSum (js.map fun j => Lit.mk (phpVar n i j) true) (fun lt => if lt.eval a then (1 : ℚ) else 0) =
      ratSum js (fun j => if a (phpVar n i j) then 1 else 0) := by
    intro js; induction js with
    | nil => rfl
    | cons j rest ih =>
        rw [List.map_cons, ratSum_cons, ratSum_cons, ih]
        simp [Lit.eval]
  exact hgen (List.finRange n)

private theorem evalQ_phpInjectivityClause (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (a : Assignment ((n + 1) * n)) :
    (QLineq.ofClause (phpInjectivityClause n i₁ i₂ j)).toQMLPoly.evalQ a =
      1 - (if a (phpVar n i₁ j) then 1 else 0) - (if a (phpVar n i₂ j) then 1 else 0) := by
  rw [evalQ_qLineq_ofClause_eq_ratSum]
  dsimp only [phpInjectivityClause, Lit.eval]
  simp only [ratSum_cons, ratSum_nil]
  by_cases h1 : a (phpVar n i₁ j) = true <;> by_cases h2 : a (phpVar n i₂ j) = true
  · simp [h1, h2]
  · have h2f : a (phpVar n i₂ j) = false := Bool.eq_false_iff.mpr h2
    simp [h1, h2f]
  · have h1f : a (phpVar n i₁ j) = false := Bool.eq_false_iff.mpr h1
    simp [h1f, h2]
  · have h1f : a (phpVar n i₁ j) = false := Bool.eq_false_iff.mpr h1
    have h2f : a (phpVar n i₂ j) = false := Bool.eq_false_iff.mpr h2
    simp [h1f, h2f]

/-- Affine form `1 - ∑_{i : Fin (n+1)} x_{i, j}` for hole `j : Fin n`. -/
private def phpHoleAffine (n : Nat) (j : Fin n) : AffineForm ((n + 1) * n) where
  const := 1
  coeff := fun v => if ∃ i : Fin (n + 1), v = phpVar n i j then -1 else 0

private theorem list_ne_of_mem_erase {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (hnd : xs.Nodup) (hm : b ∈ xs.erase a) : b ≠ a := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
      obtain ⟨hxnin, hrest⟩ := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa
        simp only [List.erase_cons_head] at hm
        intro hba; subst hba; exact hxnin hm
      · rw [List.erase_cons_tail (by simp [hxa])] at hm
        rcases List.mem_cons.mp hm with rfl | hmr
        · exact hxa
        · exact ih hrest hmr

private theorem phpHoleAffine_evalQ (n : Nat) (j : Fin n) (a : Assignment ((n + 1) * n)) :
    (phpHoleAffine n j).toQMLPoly.evalQ a =
      1 - ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) := by
  rw [← evalPointQ_assignToRat a (le_trans (qmlSemDeg_le_maxDeg _) (AffineForm.toQMLPoly_maxDeg_le _)),
    evalPointQ_affineForm_toQMLPoly]
  dsimp only [AffineForm.evalPoint, phpHoleAffine]
  -- Evaluate `ratSum (List.finRange ((n+1)*n))` by filtering to the `n+1` variables of hole `j`.
  have hsum_eq : ratSum (List.finRange ((n + 1) * n))
      (fun v => (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) * assignToRat a v) =
      -ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) := by
    have hmem_inj : ∀ i₁ i₂ : Fin (n + 1), phpVar n i₁ j = phpVar n i₂ j → i₁ = i₂ :=
      fun _ _ h => (phpVar_inj h).1
    have hsub : ∀ (is : List (Fin (n + 1))) (vs : List (Fin ((n + 1) * n))),
        is.Nodup → vs.Nodup → (∀ i ∈ is, phpVar n i j ∈ vs) →
        (∀ v ∈ vs, (∃ i : Fin (n + 1), v = phpVar n i j) → ∃ i ∈ is, v = phpVar n i j) →
        ratSum vs (fun v => (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) *
          assignToRat a v) =
        -ratSum is (fun i => if a (phpVar n i j) then 1 else 0) := by
      intro is
      induction is with
      | nil =>
          intro vs _ _ _ hback
          have hz : ∀ v ∈ vs,
              (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) * assignToRat a v = 0 := by
            intro v hv
            split_ifs with hex
            · obtain ⟨i, hi, _⟩ := hback v hv hex; cases hi
            · simp
          have hzero : ∀ l : List (Fin ((n + 1) * n)),
              (∀ v ∈ l, (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) *
                assignToRat a v = 0) →
              ratSum l (fun v => (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) *
                assignToRat a v) = 0 := by
            intro l hl; induction l with | nil => rfl | cons u us ih =>
              rw [ratSum_cons, hl u List.mem_cons_self, zero_add]
              exact ih fun w hw => hl w (List.mem_cons_of_mem u hw)
          rw [hzero vs hz]; simp
      | cons i₀ rest ih =>
          intro vs hnd_is hnd_vs hfwd hback
          obtain ⟨hi₀_nin, hrest_nd⟩ := List.nodup_cons.mp hnd_is
          let v₀ := phpVar n i₀ j
          have hv₀_mem : v₀ ∈ vs := hfwd i₀ List.mem_cons_self
          have hsplit : ratSum vs (fun v => (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) *
                assignToRat a v) =
              ((if ∃ i : Fin (n + 1), v₀ = phpVar n i j then (-1 : ℚ) else 0) * assignToRat a v₀) +
              ratSum (vs.erase v₀) (fun v => (if ∃ i : Fin (n + 1), v = phpVar n i j then (-1 : ℚ) else 0) *
                assignToRat a v) := by
            clear ih hfwd hback
            induction vs with
            | nil => cases hv₀_mem
            | cons u us ihu =>
                obtain ⟨hunin, husnd⟩ := List.nodup_cons.mp hnd_vs
                rcases List.mem_cons.mp hv₀_mem with rfl | hus
                · simp [List.erase_cons_head]
                · have hne : u ≠ v₀ := fun h => hunin (h ▸ hus)
                  have hbeq : (u == v₀) = false := beq_false_of_ne hne
                  rw [List.erase_cons_tail (by simp [hne]), ratSum_cons, ratSum_cons, ihu husnd hus]
                  ring
          rw [hsplit]
          have hterm0 : (if ∃ i : Fin (n + 1), v₀ = phpVar n i j then (-1 : ℚ) else 0) *
              assignToRat a v₀ = -(if a v₀ then (1 : ℚ) else 0) := by
            have hex : ∃ i : Fin (n + 1), v₀ = phpVar n i j := ⟨i₀, rfl⟩
            simp only [hex, ↓reduceIte, assignToRat]
            cases a v₀ <;> norm_num
          rw [hterm0]
          have hih := ih (vs.erase v₀) hrest_nd (hnd_vs.erase v₀)
            (fun i hi => by
              have hne : phpVar n i j ≠ v₀ := fun h => hi₀_nin ((hmem_inj i i₀ h) ▸ hi)
              exact (List.mem_erase_of_ne hne).mpr (hfwd i (List.mem_cons_of_mem i₀ hi)))
            (fun v hv hex => by
              have hv_in : v ∈ vs := List.mem_of_mem_erase hv
              have hv_ne : v ≠ v₀ := list_ne_of_mem_erase hnd_vs hv
              obtain ⟨i, hi, rfl⟩ := hback v hv_in hex
              rcases List.mem_cons.mp hi with rfl | hirest
              · exact False.elim (hv_ne rfl)
              · exact ⟨i, hirest, rfl⟩)
          rw [hih, ratSum_cons]; ring
    exact hsub (List.finRange (n + 1)) (List.finRange ((n + 1) * n))
      (List.nodup_finRange _) (List.nodup_finRange _)
      (fun i _ => List.mem_finRange _)
      (fun v _ ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩)
  rw [hsum_eq]; ring

private theorem ratSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    ratSum xs (fun x => ratSum ys (fun y => f x y)) =
    ratSum ys (fun y => ratSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      simp only [ratSum_nil]
      induction ys with
      | nil => rfl
      | cons _ _ ih => rw [ratSum_cons, ← ih, zero_add]
  | cons x rest ih =>
      simp only [ratSum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          rw [ratSum_cons, ratSum_cons, ratSum_cons, ← ihy]; ring

private theorem evalQ_treeLinPoly {n : Nat} (lin : List (ℚ × TreeLSPlusTree n)) (a : Assignment n) :
    (treeLinPoly lin).evalQ a = ratSum lin (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) := by
  induction lin with
  | nil => simp [treeLinPoly, QMLPoly.evalQ_zero]
  | cons t rest ih =>
      change ((t.2.conclusion.toQMLPoly.scale t.1).add (treeLinPoly rest)).evalQ a = _
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ratSum_cons, ih]

private theorem evalQ_ofLit_bool {n : Nat} (lt : Lit n) (a : Assignment n) :
    (QMLPoly.ofLit lt).evalQ a = if lt.eval a then 1 else 0 := by
  dsimp only [QMLPoly.ofLit]
  rw [QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  cases lt.eval a <;> simp

private theorem evalQ_treeLiftPoly_pos {n : Nat} (lp : List (ℚ × Fin n × TreeLSPlusTree n))
    (a : Assignment n) :
    (treeLiftPoly true lp).evalQ a =
      ratSum lp (fun t => t.1 * ((if a t.2.1 then (1 : ℚ) else 0) * t.2.2.conclusion.toQMLPoly.evalQ a)) := by
  induction lp with
  | nil => simp [treeLiftPoly, QMLPoly.evalQ_zero]
  | cons t rest ih =>
      change ((((QMLPoly.ofLit ⟨t.2.1, true⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add
        (treeLiftPoly true rest)).evalQ a = _
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, evalQ_ofLit_bool, ratSum_cons, ih]
      by_cases h : a t.2.1 = true <;> simp [Lit.eval, h]

private theorem evalQ_treeLiftPoly_neg {n : Nat} (ln : List (ℚ × Fin n × TreeLSPlusTree n))
    (a : Assignment n) :
    (treeLiftPoly false ln).evalQ a =
      ratSum ln (fun t => t.1 * ((if a t.2.1 then (0 : ℚ) else 1) * t.2.2.conclusion.toQMLPoly.evalQ a)) := by
  induction ln with
  | nil => simp [treeLiftPoly, QMLPoly.evalQ_zero]
  | cons t rest ih =>
      change ((((QMLPoly.ofLit ⟨t.2.1, false⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add
        (treeLiftPoly false rest)).evalQ a = _
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, evalQ_ofLit_bool, ratSum_cons, ih]
      by_cases h : a t.2.1 = true <;> simp [Lit.eval, h]

private theorem evalQ_sqTermsPoly {n : Nat} (sq : List (ℚ × AffineForm n)) (a : Assignment n) :
    (sqTermsPoly sq).evalQ a =
      ratSum sq (fun t => t.1 * ((t.2.toQMLPoly.evalQ a) * (t.2.toQMLPoly.evalQ a))) := by
  induction sq with
  | nil => simp [sqTermsPoly, QMLPoly.evalQ_zero]
  | cons t rest ih =>
      change (((sqCutMod01 t.2).scale t.1).add (sqTermsPoly rest)).evalQ a = _
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, eval_sqCutMod01, ratSum_cons, ih, t.2.toQMLPoly_evalQ]

/-- Single `1`-round syntactic `TreeLSPlusTree` refuting `phpCNF n` into
`branchPenaltyIneq (emptyAssign _) 1 (fun _ => 0)`. -/
def phpRound1LSPlusTree (n : Nat) : TreeLSPlusTree ((n + 1) * n) :=
  let lin : List (ℚ × TreeLSPlusTree ((n + 1) * n)) :=
    (List.finRange (n + 1)).map fun i => (1, .axiomClause (phpTotalityClause n i))
  let lp : List (ℚ × Fin ((n + 1) * n) × TreeLSPlusTree ((n + 1) * n)) :=
    (List.finRange n).flatMap fun j =>
      (orderedPairs (List.finRange (n + 1))).map fun p =>
        (2, phpVar n p.1 j, .axiomClause (phpInjectivityClause n p.1 p.2 j))
  let sq : List (ℚ × AffineForm ((n + 1) * n)) :=
    (List.finRange n).map fun j => (1, phpHoleAffine n j)
  .combine lin lp [] sq (branchPenaltyIneq (emptyAssign ((n + 1) * n)) 1 (fun _ => 0))

private theorem ratSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → ℚ) :
    ratSum (xs.map g) f = ratSum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ratSum_cons, ih]

private theorem ratSum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → ℚ) :
    ratSum (xs.flatMap g) f = ratSum xs (fun x => ratSum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.flatMap_cons, ratSum_append, ratSum_cons, ih]

private theorem phpRound1LSPlusTree_valid (n : Nat) :
    (phpRound1LSPlusTree n).Valid (phpCNF n) ∧
    (phpRound1LSPlusTree n).rounds ≤ 1 ∧
    (phpRound1LSPlusTree n).size ≤ (n + 1) ^ 3 + 2 := by
  dsimp only [phpRound1LSPlusTree]
  refine ⟨?_, ?_, ?_⟩
  · rw [TreeLSPlusTree.Valid]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨zero_le_one, by rw [TreeLSPlusTree.Valid]; exact phpTotalityClause_mem_phpCNF n i⟩
    · intro t ht
      obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact ⟨by norm_num,
        by rw [TreeLSPlusTree.Valid]; exact phpInjectivityClause_mem_phpCNF (mem_orderedPairs_finRange hp) j⟩
    · intro t ht; cases ht
    · intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact zero_le_one
    · refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [treeCombinePoly]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
        evalQ_treeLinPoly, evalQ_treeLiftPoly_pos, evalQ_treeLiftPoly_neg, evalQ_sqTermsPoly]
      simp only [ratSum_nil, add_zero]
      have htot : ratSum ((List.finRange (n + 1)).map fun i =>
          ((1 : ℚ), TreeLSPlusTree.axiomClause (phpTotalityClause n i)))
          (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) =
          ratSum (List.finRange (n + 1)) (fun i =>
            ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0)) - ((n + 1 : Nat) : ℚ) := by
        rw [ratSum_map]
        dsimp only [TreeLSPlusTree.conclusion]
        have hcon : ratSum (List.finRange (n + 1)) (fun i =>
              1 * (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a) =
            ratSum (List.finRange (n + 1)) (fun i =>
              ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0) + (-1)) := by
          refine ratSum_congr fun i _ => ?_
          rw [one_mul, evalQ_phpTotalityClause]; ring
        rw [hcon, ratSum_add]
        have hconst : ∀ xs : List (Fin (n + 1)), ratSum xs (fun _ => (-1 : ℚ)) = -(xs.length : ℚ) := by
          intro xs
          induction xs with | nil => simp | cons _ _ ih => rw [ratSum_cons, ih, List.length_cons]; push_cast; ring
        rw [hconst, List.length_finRange]; ring
      have hholes :
          ratSum ((List.finRange n).flatMap fun j =>
            (orderedPairs (List.finRange (n + 1))).map fun p =>
              ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j)))
            (fun t => t.1 * ((if a t.2.1 then (1 : ℚ) else 0) * t.2.2.conclusion.toQMLPoly.evalQ a)) +
          ratSum ((List.finRange n).map fun j => ((1 : ℚ), phpHoleAffine n j))
            (fun t => t.1 * (t.2.toQMLPoly.evalQ a * t.2.toQMLPoly.evalQ a)) =
          (n : ℚ) - ratSum (List.finRange n) (fun j =>
            ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0)) := by
        rw [ratSum_flatMap, ratSum_map, ← ratSum_add]
        have hperHole : ∀ j ∈ List.finRange n,
            ratSum ((orderedPairs (List.finRange (n + 1))).map fun p =>
              ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j)))
              (fun t => t.1 * ((if a t.2.1 then (1 : ℚ) else 0) * t.2.2.conclusion.toQMLPoly.evalQ a)) +
            1 * ((phpHoleAffine n j).toQMLPoly.evalQ a * (phpHoleAffine n j).toQMLPoly.evalQ a) =
            1 + -ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) := by
          intro j _
          rw [ratSum_map, one_mul, phpHoleAffine_evalQ]
          dsimp only [TreeLSPlusTree.conclusion]
          have hpair : ratSum (orderedPairs (List.finRange (n + 1))) (fun p =>
                2 * ((if a (phpVar n p.1 j) then (1 : ℚ) else 0) *
                  (QLineq.ofClause (phpInjectivityClause n p.1 p.2 j)).toQMLPoly.evalQ a)) =
              ratSum (orderedPairs (List.finRange (n + 1))) (fun p =>
                2 * ((if a (phpVar n p.1 j) then (1 : ℚ) else 0) *
                  (1 - (if a (phpVar n p.1 j) then (1 : ℚ) else 0) -
                    (if a (phpVar n p.2 j) then (1 : ℚ) else 0)))) :=
            ratSum_congr fun p _ => by rw [evalQ_phpInjectivityClause]
          rw [hpair, add_comm]
          have hid := orderedPairs_sum_sq_id
            (fun i : Fin (n + 1) => if a (phpVar n i j) then (1 : ℚ) else 0)
            (fun i => by cases a (phpVar n i j) <;> norm_num)
            (List.finRange (n + 1))
          linarith
        rw [ratSum_congr hperHole, ratSum_add]
        have h1s : ∀ xs : List (Fin n), ratSum xs (fun _ => (1 : ℚ)) = (xs.length : ℚ) := by
          intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; ring
        have hneg : ∀ (xs : List (Fin n)) (f : Fin n → ℚ), ratSum xs (fun x => -f x) = -ratSum xs f := by
          intro xs f; induction xs with | nil => simp | cons _ _ ih => simp [ih]; ring
        rw [h1s, hneg, List.length_finRange]; ring
      have hrhs : (branchPenaltyIneq (emptyAssign ((n + 1) * n)) 1 (fun _ => 0)).toQMLPoly.evalQ a = -1 := by
        rw [← evalPointQ_assignToRat a (le_trans (qmlSemDeg_le_maxDeg _) (QLineq.toQMLPoly_maxDeg_le _))]
        exact branchPenaltyIneq_evalPointQ_agree (fun _ _ h => by cases h)
      have hsw := ratSum_swap (List.finRange (n + 1)) (List.finRange n)
        (fun i j => if a (phpVar n i j) then (1 : ℚ) else 0)
      rw [hrhs]
      have hzero_add : ∀ x : ℚ, 0 + x = x := zero_add
      rw [hzero_add, htot, add_assoc, hholes, hsw]
      push_cast
      ring
  · dsimp only [TreeLSPlusTree.rounds]
    have hm1 : ∀ (xs : List (ℚ × TreeLSPlusTree ((n + 1) * n))),
        (∀ t ∈ xs, t.2.rounds = 0) → TreeLSPlusTree.rounds.maxLin xs = 0 := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons t ts ih =>
          dsimp only [TreeLSPlusTree.rounds.maxLin]
          rw [hxs t List.mem_cons_self, ih fun u hu => hxs u (List.mem_cons_of_mem t hu)]; rfl
    have hm2 : ∀ (xs : List (ℚ × Fin ((n + 1) * n) × TreeLSPlusTree ((n + 1) * n))),
        (∀ t ∈ xs, t.2.2.rounds = 0) → TreeLSPlusTree.rounds.maxLift xs ≤ 1 := by
      intro xs hxs; induction xs with
      | nil => exact Nat.zero_le 1
      | cons t ts ih =>
          dsimp only [TreeLSPlusTree.rounds.maxLift]
          rw [hxs t List.mem_cons_self]
          exact Nat.max_le.mpr ⟨le_refl 1, ih fun u hu => hxs u (List.mem_cons_of_mem t hu)⟩
    have hlin0 : TreeLSPlusTree.rounds.maxLin ((List.finRange (n + 1)).map fun i =>
        ((1 : ℚ), TreeLSPlusTree.axiomClause (phpTotalityClause n i))) = 0 :=
      hm1 _ fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; rfl
    have hlp1 : TreeLSPlusTree.rounds.maxLift ((List.finRange n).flatMap fun j =>
        (orderedPairs (List.finRange (n + 1))).map fun p =>
          ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j))) ≤ 1 :=
      hm2 _ fun t ht => by
        obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp ht
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm; rfl
    rw [hlin0]
    have hnil :
        TreeLSPlusTree.rounds.maxLift ([] : List (ℚ × Fin ((n + 1) * n) × TreeLSPlusTree ((n + 1) * n))) = 0 := rfl
    rw [hnil]
    split_ifs <;> omega
  · dsimp only [TreeLSPlusTree.size]
    have hsum1 : ∀ (xs : List (ℚ × TreeLSPlusTree ((n + 1) * n))),
        (∀ t ∈ xs, t.2.size = 1) → TreeLSPlusTree.size.sumLin xs = xs.length := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons t ts ih =>
          dsimp only [TreeLSPlusTree.size.sumLin]
          rw [hxs t List.mem_cons_self, ih fun u hu => hxs u (List.mem_cons_of_mem t hu), List.length_cons]
          omega
    have hsum2 : ∀ (xs : List (ℚ × Fin ((n + 1) * n) × TreeLSPlusTree ((n + 1) * n))),
        (∀ t ∈ xs, t.2.2.size = 1) → TreeLSPlusTree.size.sumLift xs = xs.length := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons t ts ih =>
          dsimp only [TreeLSPlusTree.size.sumLift]
          rw [hxs t List.mem_cons_self, ih fun u hu => hxs u (List.mem_cons_of_mem t hu), List.length_cons]
          omega
    have hlinS : TreeLSPlusTree.size.sumLin ((List.finRange (n + 1)).map fun i =>
        ((1 : ℚ), TreeLSPlusTree.axiomClause (phpTotalityClause n i))) = n + 1 := by
      rw [hsum1 _ (fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; rfl), List.length_map, List.length_finRange]
    have hlpS : TreeLSPlusTree.size.sumLift ((List.finRange n).flatMap fun j =>
        (orderedPairs (List.finRange (n + 1))).map fun p =>
          ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j))) =
        ((List.finRange n).flatMap fun j =>
          (orderedPairs (List.finRange (n + 1))).map fun p =>
            ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j))).length :=
      hsum2 _ (fun t ht => by
        obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp ht
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm; rfl)
    have hnilS :
        TreeLSPlusTree.size.sumLift ([] : List (ℚ × Fin ((n + 1) * n) × TreeLSPlusTree ((n + 1) * n))) = 0 := rfl
    rw [hlinS, hlpS, hnilS]
    have hflat_le : ∀ {α β : Type} (l : List α) (g : α → List β) (B : Nat),
        (∀ x ∈ l, (g x).length ≤ B) → (l.flatMap g).length ≤ l.length * B := by
      intro α β l g B hB
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := hB x List.mem_cons_self
          have h2 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
          omega
    have hlp_len : ((List.finRange n).flatMap fun j =>
        (orderedPairs (List.finRange (n + 1))).map fun p =>
          ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j))).length ≤
        n * ((n + 1) * (n + 1)) := by
      have h1 := hflat_le (List.finRange n)
        (fun j => (orderedPairs (List.finRange (n + 1))).map fun p =>
          ((2 : ℚ), phpVar n p.1 j, TreeLSPlusTree.axiomClause (phpInjectivityClause n p.1 p.2 j)))
        ((n + 1) * (n + 1))
        (fun j _ => by
          rw [List.length_map]
          have hord := orderedPairs_length_le (List.finRange (n + 1))
          rwa [List.length_finRange] at hord)
      rwa [List.length_finRange] at h1
    have hpow3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by ring
    nlinarith

/-- **`1`-Leaf, `1`-Round `TreeLSPlusBranchProof 1 (phpCNF n)` Refutation:**
`PHP_n` is refuted by a single `LSBranchTree.leaf` whose internal round-`1` `LS₊` derivation has
size `≤ (n + 1) ^ 3 + 2`. -/
def phpTreeLSPlusBranchOneLeaf (n : Nat) : TreeLSPlusBranchProof 1 (phpCNF n) where
  tree := .leaf 1 (fun _ => 0) (phpRound1LSPlusTree n)
  valid := by
    have hv := phpRound1LSPlusTree_valid n
    exact ⟨zero_lt_one, fun _ => le_refl 0, hv.1, hv.2.1, fun h => Bool.noConfusion h, rfl⟩

/-- Size and leaf bounds for `phpTreeLSPlusBranchOneLeaf n`. -/
theorem php_treeLSPlusBranch_one_leaf (n : Nat) :
    ∃ π : TreeLSPlusBranchProof 1 (phpCNF n),
      π.tree.leaves = 1 ∧ π.tree.size = 1 :=
  ⟨phpTreeLSPlusBranchOneLeaf n, rfl, rfl⟩

/-! ### Explicit `O(n³)` Syntactic `TreeLS0Proof (phpCNF n)` Comb Refutation -/

/-- Prefix hole inequality `1 - ∑_{i < k} x_{i, j} ≥ 0` for hole `j : Fin n` and `k ≤ n + 1`. -/
private def phpHolePrefixIneq (n : Nat) (j : Fin n) (k : Nat) : QLineq ((n + 1) * n) where
  coeffs := fun v => if ∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j then -1 else 0
  rhs := -1

private theorem phpHolePrefixIneq_evalQ (n : Nat) (j : Fin n) (k : Nat) (hk : k ≤ n + 1)
    (a : Assignment ((n + 1) * n)) :
    (phpHolePrefixIneq n j k).toQMLPoly.evalQ a =
      1 - ratSum (List.finRange k) (fun i => if a (phpVar n ⟨i.val, by omega⟩ j) then 1 else 0) := by
  rw [← evalPointQ_assignToRat a (le_trans (qmlSemDeg_le_maxDeg _) (QLineq.toQMLPoly_maxDeg_le _)),
    qLineq_toQMLPoly_evalPointQ]
  dsimp only [QLineq.evalLHS, phpHolePrefixIneq]
  have hmem_inj : ∀ i₁ i₂ : Fin (n + 1), phpVar n i₁ j = phpVar n i₂ j → i₁ = i₂ :=
    fun _ _ h => (phpVar_inj h).1
  have hsub : ∀ (is : List (Fin k)) (vs : List (Fin ((n + 1) * n))),
      is.Nodup → vs.Nodup → (∀ i ∈ is, phpVar n ⟨i.val, by omega⟩ j ∈ vs) →
      (∀ v ∈ vs, (∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j) →
        ∃ i ∈ is, v = phpVar n ⟨i.val, by omega⟩ j) →
      qSum vs (fun v => (if ∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j then (-1 : ℚ) else 0) *
        assignToRat a v) =
      -ratSum is (fun i => if a (phpVar n ⟨i.val, by omega⟩ j) then 1 else 0) := by
    intro is
    induction is with
    | nil =>
        intro vs _ _ _ hback
        have hzero : ∀ l : List (Fin ((n + 1) * n)),
            (∀ v ∈ l, ¬(∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j)) →
            qSum l (fun v => (if ∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j then (-1 : ℚ) else 0) *
              assignToRat a v) = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons u us ih =>
              rw [qSum_cons_local, ite_eq_right_iff.mpr (fun h => False.elim (hl u List.mem_cons_self h)),
                zero_mul, zero_add]
              exact ih fun w hw => hl w (List.mem_cons_of_mem u hw)
        rw [hzero vs (fun v hv hex => by obtain ⟨i, hi, _⟩ := hback v hv hex; cases hi)]
        simp
    | cons i₀ rest ih =>
        intro vs hnd_is hnd_vs hfwd hback
        obtain ⟨hi₀_nin, hrest_nd⟩ := List.nodup_cons.mp hnd_is
        let v₀ := phpVar n ⟨i₀.val, by omega⟩ j
        have hv₀_mem : v₀ ∈ vs := hfwd i₀ List.mem_cons_self
        have hsplit : qSum vs (fun v => (if ∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j then (-1 : ℚ) else 0) *
              assignToRat a v) =
            ((if ∃ i : Fin (n + 1), i.val < k ∧ v₀ = phpVar n i j then (-1 : ℚ) else 0) * assignToRat a v₀) +
            qSum (vs.erase v₀) (fun v => (if ∃ i : Fin (n + 1), i.val < k ∧ v = phpVar n i j then (-1 : ℚ) else 0) *
              assignToRat a v) := by
          clear ih hfwd hback
          induction vs with
          | nil => cases hv₀_mem
          | cons u us ihu =>
              obtain ⟨hunin, husnd⟩ := List.nodup_cons.mp hnd_vs
              rcases List.mem_cons.mp hv₀_mem with rfl | hus
              · rw [List.erase_cons_head, qSum_cons_local]
              · have hne : u ≠ v₀ := fun h => hunin (h ▸ hus)
                rw [List.erase_cons_tail (by simp [hne]), qSum_cons_local, qSum_cons_local, ihu husnd hus]
                ring
        rw [hsplit]
        have hterm0 : (if ∃ i : Fin (n + 1), i.val < k ∧ v₀ = phpVar n i j then (-1 : ℚ) else 0) *
            assignToRat a v₀ = -(if a v₀ then (1 : ℚ) else 0) := by
          have hex : ∃ i : Fin (n + 1), i.val < k ∧ v₀ = phpVar n i j :=
            ⟨⟨i₀.val, by omega⟩, i₀.isLt, rfl⟩
          simp only [hex, ↓reduceIte, assignToRat]
          cases a v₀ <;> norm_num
        rw [hterm0]
        have hih := ih (vs.erase v₀) hrest_nd (hnd_vs.erase v₀)
          (fun i hi => by
            have hne : phpVar n ⟨i.val, by omega⟩ j ≠ v₀ := by
              intro h
              have hfin : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨i₀.val, by omega⟩ := hmem_inj _ _ h
              have heq : i = i₀ := Fin.ext (Fin.mk.inj hfin)
              exact hi₀_nin (heq ▸ hi)
            exact (List.mem_erase_of_ne hne).mpr (hfwd i (List.mem_cons_of_mem i₀ hi)))
          (fun v hv hex => by
            have hv_in : v ∈ vs := List.mem_of_mem_erase hv
            have hv_ne : v ≠ v₀ := list_ne_of_mem_erase hnd_vs hv
            obtain ⟨i, hi, rfl⟩ := hback v hv_in hex
            rcases List.mem_cons.mp hi with rfl | hirest
            · exact False.elim (hv_ne rfl)
            · exact ⟨i, hirest, rfl⟩)
        rw [hih, ratSum_cons]; ring
  rw [hsub (List.finRange k) (List.finRange ((n + 1) * n))
    (List.nodup_finRange k) (List.nodup_finRange _)
    (fun i _ => List.mem_finRange _)
    (fun v _ ⟨i, hik, hveq⟩ => ⟨⟨i.val, hik⟩, List.mem_finRange _, hveq⟩)]
  ring

/-- Inductive `TreeLS0` comb deriving `1 - ∑_{i < k} x_{i, j} ≥ 0` for hole `j`. -/
private def phpHolePrefixLS0Tree (n : Nat) (j : Fin n) :
    (k : Nat) → k ≤ n + 1 → TreeLSPlusTree ((n + 1) * n)
  | 0, _ => .combine [(1, .axiomOne)] [] [] [] (phpHolePrefixIneq n j 0)
  | k + 1, hk =>
      let prev := phpHolePrefixLS0Tree n j k (by omega)
      let v := phpVar n ⟨k, by omega⟩ j
      let lp := (List.finRange k).map fun i =>
        ((1 : ℚ), v, TreeLSPlusTree.axiomClause (phpInjectivityClause n ⟨i.val, by omega⟩ ⟨k, by omega⟩ j))
      .combine [] lp [(1, v, prev)] [] (phpHolePrefixIneq n j (k + 1))

private theorem phpHolePrefixLS0Tree_spec (n : Nat) (j : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      (phpHolePrefixLS0Tree n j k hk).conclusion = phpHolePrefixIneq n j k ∧
      (phpHolePrefixLS0Tree n j k hk).Valid (phpCNF n) ∧
      (phpHolePrefixLS0Tree n j k hk).IsPureLS0 ∧
      (phpHolePrefixLS0Tree n j k hk).size ≤ (k + 1) ^ 2 + 1
  | 0, hk => by
      dsimp only [phpHolePrefixLS0Tree]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [TreeLSPlusTree.Valid]
        refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
        · intro t ht; rcases List.mem_singleton.mp ht with rfl
          exact ⟨zero_le_one, by rw [TreeLSPlusTree.Valid]; trivial⟩
        · refine qmlPoly_equiv_of_forall_eval fun a => ?_
          dsimp only [treeCombinePoly]
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
            evalQ_treeLinPoly, evalQ_treeLiftPoly_pos, evalQ_treeLiftPoly_neg, evalQ_sqTermsPoly]
          simp only [ratSum_cons, ratSum_nil, add_zero, TreeLSPlusTree.conclusion]
          rw [phpHolePrefixIneq_evalQ n j 0 hk a]
          have h1 : (QLineq.one ((n + 1) * n)).toQMLPoly.evalQ a = 1 := by
            rw [evalQ_qLineq_toQMLPoly]
            have hz : ∀ xs : List (Fin ((n + 1) * n)), qSum xs (fun v => if a v then (0 : ℚ) else 0) = 0 := by
              intro xs; induction xs with | nil => rfl | cons _ _ ih => rw [qSum_cons_local, ih]; simp
            dsimp only [QLineq.evalBool, QLineq.one]; rw [hz]; norm_num
          rw [h1]; simp
      · rw [TreeLSPlusTree.IsPureLS0]
        refine ⟨rfl, Or.inl ⟨rfl, rfl⟩, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro t ht; rcases List.mem_singleton.mp ht with rfl; rw [TreeLSPlusTree.IsPureLS0]; trivial
      · dsimp only [TreeLSPlusTree.size, TreeLSPlusTree.size.sumLin, TreeLSPlusTree.size.sumLift]; omega
  | k + 1, hk => by
      have ih := phpHolePrefixLS0Tree_spec n j k (by omega)
      dsimp only [phpHolePrefixLS0Tree]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [TreeLSPlusTree.Valid]
        refine ⟨(fun _ h => by cases h), ?_, ?_, (fun _ h => by cases h), ?_⟩
        · intro t ht
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          exact ⟨zero_le_one, by rw [TreeLSPlusTree.Valid]; exact phpInjectivityClause_mem_phpCNF i.isLt j⟩
        · intro t ht
          rcases List.mem_singleton.mp ht with rfl
          exact ⟨zero_le_one, ih.2.1⟩
        · refine qmlPoly_equiv_of_forall_eval fun a => ?_
          dsimp only [treeCombinePoly]
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
            evalQ_treeLinPoly, evalQ_treeLiftPoly_pos, evalQ_treeLiftPoly_neg, evalQ_sqTermsPoly]
          simp only [ratSum_cons, ratSum_nil, zero_add, add_zero, ratSum_map]
          rw [ih.1]
          dsimp only [TreeLSPlusTree.conclusion]
          rw [phpHolePrefixIneq_evalQ n j k (by omega) a, phpHolePrefixIneq_evalQ n j (k + 1) hk a]
          have hfin_succ : ratSum (List.finRange (k + 1))
              (fun i => if a (phpVar n ⟨i.val, by omega⟩ j) then (1 : ℚ) else 0) =
              ratSum (List.finRange k) (fun i => if a (phpVar n ⟨i.val, by omega⟩ j) then (1 : ℚ) else 0) +
              (if a (phpVar n ⟨k, by omega⟩ j) then (1 : ℚ) else 0) := by
            have hfr : List.finRange (k + 1) =
                (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
              rw [List.finRange_succ_last]
            rw [hfr, ratSum_append, ratSum_map, ratSum_cons, ratSum_nil, add_zero]
            rfl
          rw [hfin_succ]
          by_cases hvk : a (phpVar n ⟨k, by omega⟩ j) = true
          · simp only [hvk, ↓reduceIte, one_mul, zero_mul, add_zero]
            have hpair : ratSum (List.finRange k) (fun i =>
                  (QLineq.ofClause (phpInjectivityClause n ⟨i.val, by omega⟩ ⟨k, by omega⟩ j)).toQMLPoly.evalQ a) =
                -ratSum (List.finRange k) (fun i => if a (phpVar n ⟨i.val, by omega⟩ j) then (1 : ℚ) else 0) := by
              have hcon : ratSum (List.finRange k) (fun i =>
                    (QLineq.ofClause (phpInjectivityClause n ⟨i.val, by omega⟩ ⟨k, by omega⟩ j)).toQMLPoly.evalQ a) =
                  ratSum (List.finRange k) (fun i => -(if a (phpVar n ⟨i.val, by omega⟩ j) then (1 : ℚ) else 0)) := by
                refine ratSum_congr fun i _ => ?_
                rw [evalQ_phpInjectivityClause, hvk]; simp
              rw [hcon]
              clear hcon
              generalize List.finRange k = xs
              induction xs with | nil => simp | cons _ _ ihx => simp [ihx]; ring
            rw [hpair]; ring
          · have hvkf : a (phpVar n ⟨k, by omega⟩ j) = false := Bool.eq_false_iff.mpr hvk
            simp only [hvkf, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, mul_zero]
            have hz : ∀ xs : List (Fin k), ratSum xs (fun _ => (0 : ℚ)) = 0 := by
              intro xs; induction xs with | nil => rfl | cons _ _ ihx => simp [ihx]
            rw [hz]; ring
      · rw [TreeLSPlusTree.IsPureLS0]
        refine ⟨rfl, Or.inr ⟨phpVar n ⟨k, by omega⟩ j, ?_, ?_⟩, (fun _ h => by cases h), ?_, ?_⟩
        · intro t ht; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; rfl
        · intro t ht; rcases List.mem_singleton.mp ht with rfl; rfl
        · intro t ht; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; rw [TreeLSPlusTree.IsPureLS0]; trivial
        · intro t ht; rcases List.mem_singleton.mp ht with rfl; exact ih.2.2.1
      · dsimp only [TreeLSPlusTree.size, TreeLSPlusTree.size.sumLin, TreeLSPlusTree.size.sumLift]
        have hsum_lp : ∀ l : List (Fin k),
            TreeLSPlusTree.size.sumLift (l.map fun i => ((1 : ℚ), phpVar n ⟨k, by omega⟩ j,
              TreeLSPlusTree.axiomClause (phpInjectivityClause n ⟨i.val, by omega⟩ ⟨k, by omega⟩ j))) =
            l.length := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ihl =>
              simp only [List.map_cons, TreeLSPlusTree.size.sumLift, TreeLSPlusTree.size, List.length_cons, ihl]
              omega
        rw [hsum_lp (List.finRange k), List.length_finRange]
        have hprev := ih.2.2.2
        nlinarith

/-- **`O(n³)` Syntactic `TreeLS0Proof` of `PHP_n` (`php_treeLS0_poly_size`):**
every `phpCNF n` admits a pure tree-like `LS₀` refutation (single-variable lifts only, zero PSD
cuts) of size at most `2 * (n + 2) ^ 3`. -/
theorem php_treeLS0_poly_size (n : Nat) :
    ∃ π : TreeLS0Proof (phpCNF n), π.tree.size ≤ 2 * (n + 2) ^ 3 := by
  let holes : List (ℚ × TreeLSPlusTree ((n + 1) * n)) :=
    (List.finRange n).map fun j => (1, phpHolePrefixLS0Tree n j (n + 1) (le_refl _))
  let pigs : List (ℚ × TreeLSPlusTree ((n + 1) * n)) :=
    (List.finRange (n + 1)).map fun i => (1, .axiomClause (phpTotalityClause n i))
  let target : QLineq ((n + 1) * n) := ⟨fun _ => 0, 1⟩
  let root : TreeLSPlusTree ((n + 1) * n) := .combine (holes ++ pigs) [] [] [] target
  have hvalid : root.Valid (phpCNF n) := by
    rw [TreeLSPlusTree.Valid]
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with hh | hp
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hh
        exact ⟨zero_le_one, (phpHolePrefixLS0Tree_spec n j (n + 1) (le_refl _)).2.1⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        exact ⟨zero_le_one, by rw [TreeLSPlusTree.Valid]; exact phpTotalityClause_mem_phpCNF n i⟩
    · refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [treeCombinePoly]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
        evalQ_treeLinPoly, evalQ_treeLiftPoly_pos, evalQ_treeLiftPoly_neg, evalQ_sqTermsPoly]
      simp only [ratSum_nil, add_zero, ratSum_append]
      have hH : ratSum holes (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) =
          (n : ℚ) - ratSum (List.finRange n) (fun j =>
            ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0)) := by
        dsimp only [holes]
        rw [ratSum_map]
        have hcon : ratSum (List.finRange n) (fun j =>
              1 * (phpHolePrefixLS0Tree n j (n + 1) (le_refl _)).conclusion.toQMLPoly.evalQ a) =
            ratSum (List.finRange n) (fun j =>
              1 + -ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0)) := by
          refine ratSum_congr fun j _ => ?_
          rw [one_mul, (phpHolePrefixLS0Tree_spec n j (n + 1) (le_refl _)).1,
            phpHolePrefixIneq_evalQ n j (n + 1) (le_refl _) a]
          ring
        rw [hcon, ratSum_add]
        have h1s : ∀ xs : List (Fin n), ratSum xs (fun _ => (1 : ℚ)) = (xs.length : ℚ) := by
          intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; ring
        have hneg : ∀ (xs : List (Fin n)) (f : Fin n → ℚ), ratSum xs (fun x => -f x) = -ratSum xs f := by
          intro xs f; induction xs with | nil => simp | cons _ _ ih => simp [ih]; ring
        rw [h1s, hneg, List.length_finRange]; ring
      have hP : ratSum pigs (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) =
          ratSum (List.finRange (n + 1)) (fun i =>
            ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0)) - ((n + 1 : Nat) : ℚ) := by
        dsimp only [pigs]
        rw [ratSum_map]
        dsimp only [TreeLSPlusTree.conclusion]
        have hcon : ratSum (List.finRange (n + 1)) (fun i =>
              1 * (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a) =
            ratSum (List.finRange (n + 1)) (fun i =>
              ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0) + (-1)) := by
          refine ratSum_congr fun i _ => ?_
          rw [one_mul, evalQ_phpTotalityClause]; ring
        rw [hcon, ratSum_add]
        have hconst : ∀ xs : List (Fin (n + 1)), ratSum xs (fun _ => (-1 : ℚ)) = -(xs.length : ℚ) := by
          intro xs
          induction xs with | nil => simp | cons _ _ ih => rw [ratSum_cons, ih, List.length_cons]; push_cast; ring
        rw [hconst, List.length_finRange]; ring
      have hT : target.toQMLPoly.evalQ a = -1 := by
        rw [evalQ_qLineq_toQMLPoly]
        have hz : ∀ xs : List (Fin ((n + 1) * n)), qSum xs (fun v => if a v then (0 : ℚ) else 0) = 0 := by
          intro xs; induction xs with | nil => rfl | cons _ _ ih => rw [qSum_cons_local, ih]; simp
        dsimp only [QLineq.evalBool, target]; rw [hz]; norm_num
      rw [hH, hP, hT, ratSum_swap (List.finRange (n + 1)) (List.finRange n)]
      push_cast; ring
  have hpure : root.IsPureLS0 := by
    rw [TreeLSPlusTree.IsPureLS0]
    refine ⟨rfl, Or.inl ⟨rfl, rfl⟩, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    intro t ht
    rcases List.mem_append.mp ht with hh | hp
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hh
      exact (phpHolePrefixLS0Tree_spec n j (n + 1) (le_refl _)).2.2.1
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      rw [TreeLSPlusTree.IsPureLS0]; trivial
  have hcontra : root.conclusion.isContradiction = true := by
    dsimp only [root, TreeLSPlusTree.conclusion, QLineq.isContradiction, target]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    exact ⟨fun _ => trivial, zero_lt_one⟩
  refine ⟨⟨⟨root, hvalid, hcontra⟩, hpure⟩, ?_⟩
  dsimp only [root, TreeLSPlusTree.size, TreeLSPlusTree.size.sumLift]
  have hsum_app : ∀ (l₁ l₂ : List (ℚ × TreeLSPlusTree ((n + 1) * n))),
      TreeLSPlusTree.size.sumLin (l₁ ++ l₂) = TreeLSPlusTree.size.sumLin l₁ + TreeLSPlusTree.size.sumLin l₂ := by
    intro l₁ l₂; induction l₁ with
    | nil => simp [TreeLSPlusTree.size.sumLin]
    | cons t ts ih => simp [TreeLSPlusTree.size.sumLin, ih, Nat.add_assoc]
  have hsum_le : ∀ (l : List (ℚ × TreeLSPlusTree ((n + 1) * n))) (B : Nat),
      (∀ t ∈ l, t.2.size ≤ B) → TreeLSPlusTree.size.sumLin l ≤ l.length * B := by
    intro l B hB; induction l with
    | nil => simp [TreeLSPlusTree.size.sumLin]
    | cons t ts ih =>
        simp only [TreeLSPlusTree.size.sumLin, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB t List.mem_cons_self
        have h2 := ih fun u hu => hB u (List.mem_cons_of_mem t hu)
        omega
  rw [hsum_app]
  have h1 := hsum_le holes ((n + 2) ^ 2 + 1) (fun t ht => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact (phpHolePrefixLS0Tree_spec n j (n + 1) (le_refl _)).2.2.2)
  have h2 := hsum_le pigs 1 (fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; rfl)
  have hlenH : holes.length = n := by simp [holes]
  have hlenP : pigs.length = n + 1 := by simp [pigs]
  rw [hlenH] at h1; rw [hlenP] at h2
  have hpow : (n + 2) ^ 3 = (n + 2) * (n + 2) ^ 2 := by ring
  nlinarith

/-! ### Polynomial-vs-Exponential Growth Helper & `PHP_n` Separations -/

/-- Elementary growth lemma: `2 ^ (n - 3)` eventually beats `c * (A * (n + 2) ^ 3 + B) ^ k`. -/
private theorem exp_beats_poly_cubic (c k A B : Nat) :
    ∃ n : Nat, 4 ≤ n ∧ c * (A * (n + 2) ^ 3 + B) ^ k < 2 ^ (n - 3) := by
  let M := max (c + 1) (max A B + 1)
  let d := max 16 (8 * k + 2 * M + 20)
  have hd_pos : 16 ≤ d := le_max_left _ _
  have hd_ge : 8 * k + 2 * M + 20 ≤ d := le_max_right _ _
  have hM_le : M ≤ d := by omega
  have hA_le : A ≤ d := Nat.le_trans (by dsimp only [M]; omega) hM_le
  have hB_le : B ≤ d := Nat.le_trans (by dsimp only [M]; omega) hM_le
  have hc_lt_d : c < d := by dsimp only [M] at hM_le; omega
  let n := 2 ^ (d + 3) + 3
  have hn4 : 4 ≤ n := by
    have : 1 ≤ 2 ^ (d + 3) := Nat.pow_pos (by decide)
    dsimp only [n]; omega
  refine ⟨n, hn4, ?_⟩
  have hbase_le : A * (n + 2) ^ 3 + B ≤ 2 ^ (4 * (d + 5)) := by
    have hn2 : n + 2 ≤ 2 ^ (d + 4) := by
      have h5 : 5 ≤ 2 ^ (d + 3) :=
        Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow : 2 ^ (d + 4) = 2 ^ (d + 3) + 2 ^ (d + 3) := by rw [Nat.pow_succ, Nat.mul_two]
      dsimp only [n]; omega
    have hA : A ≤ 2 ^ (d + 4) :=
      Nat.le_trans hA_le (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (by omega))))
    have hB : B ≤ 2 ^ (d + 4) :=
      Nat.le_trans hB_le (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (by omega))))
    have hcube : (n + 2) ^ 3 ≤ 2 ^ (3 * (d + 4)) := by
      calc (n + 2) ^ 3 ≤ (2 ^ (d + 4)) ^ 3 := Nat.pow_le_pow_left hn2 3
        _ = 2 ^ ((d + 4) * 3) := (Nat.pow_mul 2 (d + 4) 3).symm
        _ = 2 ^ (3 * (d + 4)) := by congr 1; ring
    have hprod : A * (n + 2) ^ 3 ≤ 2 ^ (4 * (d + 4)) := by
      calc A * (n + 2) ^ 3 ≤ 2 ^ (d + 4) * 2 ^ (3 * (d + 4)) := Nat.mul_le_mul hA hcube
        _ = 2 ^ ((d + 4) + 3 * (d + 4)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (4 * (d + 4)) := by congr 1; ring
    have hB2 : B ≤ 2 ^ (4 * (d + 4)) :=
      Nat.le_trans hB (Nat.pow_le_pow_right (by decide) (by omega))
    have h2x : 2 ^ (4 * (d + 4)) + 2 ^ (4 * (d + 4)) ≤ 2 ^ (4 * (d + 5)) := by
      have : 2 ^ (4 * (d + 4)) + 2 ^ (4 * (d + 4)) = 2 ^ (4 * (d + 4) + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [this]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hc_le : c < 2 ^ d := Nat.lt_trans hc_lt_d Nat.lt_two_pow_self
  have hlt_exp : d + k * (4 * (d + 5)) < 2 ^ (d + 3) := by
    have hlin : ∀ t : Nat, 4 ≤ t → t * t < 2 ^ (t + 3) := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
          by_cases hm : 4 ≤ m
          · have ih' := ih hm
            have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
            have hpow : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by
              rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            omega
          · have : m = 3 := by omega
            subst this; decide
    have hdd : d * d < 2 ^ (d + 3) := hlin d (by omega)
    have h8k : 8 * k ≤ d := by omega
    have htot : d + k * (4 * (d + 5)) ≤ d * d := by nlinarith
    exact Nat.lt_of_le_of_lt htot hdd
  calc c * (A * (n + 2) ^ 3 + B) ^ k
      < 2 ^ d * (2 ^ (4 * (d + 5))) ^ k := by
        have hpow_le : (A * (n + 2) ^ 3 + B) ^ k ≤ (2 ^ (4 * (d + 5))) ^ k :=
          Nat.pow_le_pow_left hbase_le k
        have hpos : 0 < (2 ^ (4 * (d + 5))) ^ k := Nat.pow_pos (Nat.pow_pos (by decide))
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hpow_le)
          (Nat.mul_lt_mul_of_pos_right hc_le hpos)
    _ = 2 ^ d * 2 ^ (k * (4 * (d + 5))) := by rw [← Nat.pow_mul, Nat.mul_comm (4 * (d + 5)) k]
    _ = 2 ^ (d + k * (4 * (d + 5))) := (Nat.pow_add 2 _ _).symm
    _ < 2 ^ (n - 3) := by
        have hnsub : n - 3 = 2 ^ (d + 3) := by dsimp only [n]; omega
        rw [hnsub]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_exp

/-- **Unconditional Separation `TreeLSBranch(1) ≰_p TreeLSPlusBranch(1)` on `PHP_n`:**
round-`1` linear branch-and-project `LS` cannot polynomially simulate round-`1` semidefinite
branch-and-project `LS₊`. -/
theorem treeLSBranch1_cannot_p_simulate_treeLSPlusBranch1 :
    ¬ PSimulates (treeLSBranchSystem 1) (treeLSPlusBranchSystem 1) := by
  intro ⟨c, k, hsim⟩
  obtain ⟨n, hn4, hbig⟩ := exp_beats_poly_cubic c k 6 20
  obtain ⟨πPlus, _, hszPlus⟩ := php_treeLSPlusBranch_one_leaf n
  obtain ⟨πLin, hπLin⟩ := hsim πPlus
  have hlb := (php_treeLSBranch_exp_lb n 1 (by omega) πLin).2
  have hcnf := cnfSize_phpCNF_le n
  have harg : πPlus.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 6 * (n + 2) ^ 3 + 20 := by
    have hnn : (n + 1) * n ≤ (n + 2) ^ 3 := by nlinarith
    omega
  have hup : c * (πPlus.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k < 2 ^ (n - 3) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k)) hbig
  change πLin.tree.size ≤ c * (πPlus.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k at hπLin
  have hsub : (n - 1) - (1 + 1) = n - 3 := by omega
  rw [hsub] at hlb
  omega

/-- **Strict Dominance `TreeLSBranch(1) ⊊_p TreeLSPlusBranch(1)`:**
round-`1` semidefinite branch-and-project `LS₊` strictly p-dominates round-`1` linear
branch-and-project `LS`. -/
theorem treeLSBranch1_strictly_p_dominated_by_treeLSPlusBranch1 :
    PSimulates (treeLSPlusBranchSystem 1) (treeLSBranchSystem 1) ∧
    ¬ PSimulates (treeLSBranchSystem 1) (treeLSPlusBranchSystem 1) :=
  ⟨⟨1, 1, fun π => ⟨π.toLSPlus,
      by simp [treeLSPlusBranchSystem, treeLSBranchSystem, TreeLSBranchProof.toLSPlus]; omega⟩⟩,
   treeLSBranch1_cannot_p_simulate_treeLSPlusBranch1⟩

/-- **Unconditional Separation `TreeLSBranch(1) ≰_p DAG-LS₊` on `PHP_n`.** -/
theorem treeLSBranch1_cannot_p_simulate_lsPlusDAG :
    ¬ PSimulates (treeLSBranchSystem 1) lsPlusDAGSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨n, hn4, hbig⟩ := exp_beats_poly_cubic c k 20 100
  obtain ⟨πDag, _, hπDag, _⟩ := php_lsPlusDAG_poly_size n
  obtain ⟨πLin, hπLin⟩ := hsim πDag
  have hlb := (php_treeLSBranch_exp_lb n 1 (by omega) πLin).2
  have hcnf := cnfSize_phpCNF_le n
  have harg : πDag.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 20 * (n + 2) ^ 3 + 100 := by
    have h1 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (n + 1) * n ≤ (n + 2) ^ 3 := by nlinarith
    omega
  have hup : c * (πDag.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k < 2 ^ (n - 3) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k)) hbig
  change πLin.tree.size ≤ c * (πDag.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k at hπLin
  have hsub : (n - 1) - (1 + 1) = n - 3 := by omega
  rw [hsub] at hlb
  omega

/-- Elementary growth helper for `DAGRes` on `PHP_n`: `2 ^ m` beats any polynomial in `m ^ 125`. -/
private theorem exp_beats_poly_root125 (c k A B : Nat) :
    ∃ m : Nat, 4 ≤ m ∧
      (c * (A * (m ^ 125 + 2) ^ 3 + B) ^ k * (3 * m ^ 125 + 4) + 1) *
        (2 * (m ^ 125 + 1) * m ^ 125 + 2 * m ^ 125 + 5) + 1 < 2 ^ m := by
  let deg := 125 * (3 * k + 3) + 10
  let M := max (c + 1) (max (A + B + 1) 10)
  let t := max 20 (2 * deg + 2 * M)
  have ht20 : 20 ≤ t := le_max_left _ _
  have ht_ge : 2 * deg + 2 * M ≤ t := le_max_right _ _
  let m := 2 ^ t
  have hm4 : 4 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [m]; omega
  refine ⟨m, hm4, ?_⟩
  have hpow2_m : ∀ e : Nat, m ^ e = 2 ^ (t * e) := by
    intro e; dsimp only [m]; rw [← Nat.pow_mul]
  have hm125_2 : m ^ 125 + 2 ≤ 2 ^ (125 * t + 1) := by
    rw [hpow2_m 125, Nat.pow_succ, Nat.mul_two]
    have h2 : 2 ≤ 2 ^ (t * 125) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mul_comm t 125] at h2 ⊢; omega
  have hA : A ≤ 2 ^ t := Nat.le_trans (by dsimp only [M] at ht_ge; omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hB : B ≤ 2 ^ t := Nat.le_trans (by dsimp only [M] at ht_ge; omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hc : c ≤ 2 ^ t := Nat.le_trans (by dsimp only [M] at ht_ge; omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hinner : A * (m ^ 125 + 2) ^ 3 + B ≤ 2 ^ (376 * t + 5) := by
    have hcube : (m ^ 125 + 2) ^ 3 ≤ 2 ^ (3 * (125 * t + 1)) := by
      calc (m ^ 125 + 2) ^ 3 ≤ (2 ^ (125 * t + 1)) ^ 3 := Nat.pow_le_pow_left hm125_2 3
        _ = 2 ^ ((125 * t + 1) * 3) := (Nat.pow_mul 2 _ 3).symm
        _ = 2 ^ (3 * (125 * t + 1)) := by congr 1; ring
    have h1 : A * (m ^ 125 + 2) ^ 3 ≤ 2 ^ (376 * t + 3) := by
      calc A * (m ^ 125 + 2) ^ 3 ≤ 2 ^ t * 2 ^ (3 * (125 * t + 1)) := Nat.mul_le_mul hA hcube
        _ = 2 ^ (t + 3 * (125 * t + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (376 * t + 3) := by congr 1; ring
    have h2 : B ≤ 2 ^ (376 * t + 3) := Nat.le_trans hB (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (376 * t + 3) + 2 ^ (376 * t + 3) ≤ 2 ^ (376 * t + 5) := by
      rw [← Nat.mul_two, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfac1 : c * (A * (m ^ 125 + 2) ^ 3 + B) ^ k * (3 * m ^ 125 + 4) + 1 ≤
      2 ^ (k * (376 * t + 5) + 127 * t + 5) := by
    have hp : (A * (m ^ 125 + 2) ^ 3 + B) ^ k ≤ 2 ^ (k * (376 * t + 5)) := by
      calc (A * (m ^ 125 + 2) ^ 3 + B) ^ k ≤ (2 ^ (376 * t + 5)) ^ k := Nat.pow_le_pow_left hinner k
        _ = 2 ^ ((376 * t + 5) * k) := (Nat.pow_mul 2 _ k).symm
        _ = 2 ^ (k * (376 * t + 5)) := by congr 1; ring
    have h3m : 3 * m ^ 125 + 4 ≤ 2 ^ (125 * t + 3) := by
      rw [hpow2_m 125, Nat.mul_comm t 125]
      have h1 : 4 ≤ 2 ^ (125 * t) :=
        Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 2 ^ (125 * t + 3) = 8 * 2 ^ (125 * t) := by rw [Nat.pow_add, Nat.mul_comm]
      omega
    have hmul : c * (A * (m ^ 125 + 2) ^ 3 + B) ^ k * (3 * m ^ 125 + 4) ≤
        2 ^ (k * (376 * t + 5) + 127 * t + 3) := by
      calc c * (A * (m ^ 125 + 2) ^ 3 + B) ^ k * (3 * m ^ 125 + 4)
          ≤ (2 ^ t * 2 ^ (k * (376 * t + 5))) * 2 ^ (125 * t + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul hc hp) h3m
        _ = 2 ^ (t + k * (376 * t + 5) + (125 * t + 3)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (k * (376 * t + 5) + 127 * t + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1le : 1 ≤ 2 ^ (k * (376 * t + 5) + 127 * t + 3) := Nat.pow_pos (by decide)
    have h2x : 2 ^ (k * (376 * t + 5) + 127 * t + 3) + 2 ^ (k * (376 * t + 5) + 127 * t + 3) ≤
        2 ^ (k * (376 * t + 5) + 127 * t + 5) := by
      rw [← Nat.mul_two, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfac2 : 2 * (m ^ 125 + 1) * m ^ 125 + 2 * m ^ 125 + 5 ≤ 2 ^ (251 * t + 5) := by
    rw [hpow2_m 125, Nat.mul_comm t 125]
    have hsq : 2 ^ (125 * t) * 2 ^ (125 * t) = 2 ^ (250 * t) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hle1 : 2 ^ (125 * t) ≤ 2 ^ (250 * t) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 5 ≤ 2 ^ (250 * t) :=
      Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h8 : 8 * 2 ^ (250 * t) ≤ 2 ^ (251 * t + 5) := by
      have : 8 * 2 ^ (250 * t) = 2 ^ (250 * t + 3) := by rw [Nat.pow_add, Nat.mul_comm]
      rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  have hprod : (c * (A * (m ^ 125 + 2) ^ 3 + B) ^ k * (3 * m ^ 125 + 4) + 1) *
      (2 * (m ^ 125 + 1) * m ^ 125 + 2 * m ^ 125 + 5) + 1 ≤
      2 ^ (k * (376 * t + 5) + 378 * t + 12) := by
    have hp := Nat.mul_le_mul hfac1 hfac2
    rw [← Nat.pow_add] at hp
    have h1 : 1 ≤ 2 ^ (k * (376 * t + 5) + 127 * t + 5 + (251 * t + 5)) := Nat.pow_pos (by decide)
    have h2 : 2 ^ (k * (376 * t + 5) + 127 * t + 5 + (251 * t + 5)) +
        2 ^ (k * (376 * t + 5) + 127 * t + 5 + (251 * t + 5)) ≤
        2 ^ (k * (376 * t + 5) + 378 * t + 12) := by
      rw [← Nat.mul_two, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hexp_lt : k * (376 * t + 5) + 378 * t + 12 < 2 ^ t := by
    have hsq_lt : ∀ s : Nat, 6 ≤ s → s * s < 2 ^ s := by
      intro s hs
      induction s with
      | zero => omega
      | succ r ih =>
          by_cases hr : 6 ≤ r
          · have ih' := ih hr
            have hstep : (r + 1) * (r + 1) ≤ 2 * (r * r) := by nlinarith
            rw [Nat.pow_succ, Nat.mul_comm]
            omega
          · have : r = 5 := by omega
            subst this; decide
    have htt := hsq_lt t (by omega)
    have hkt : 376 * k + 380 ≤ t := by dsimp only [deg] at ht_ge; omega
    have hbound : k * (376 * t + 5) + 378 * t + 12 ≤ t * t := by nlinarith
    exact Nat.lt_of_le_of_lt hbound htt
  exact Nat.lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt)

/-- **Unconditional Separation `DAGRes ≰_p TreeLSPlusBranch(1)` on `PHP_n`.** -/
theorem dagRes_cannot_p_simulate_treeLSPlusBranch1 :
    ¬ PSimulates dagResSystem (treeLSPlusBranchSystem 1) := by
  intro ⟨c, k, hsim⟩
  obtain ⟨m, hm4, hbig⟩ := exp_beats_poly_root125 c k 6 20
  let n := m ^ 125
  have hn4 : 4 ^ 125 ≤ n := Nat.pow_le_pow_left hm4 125
  obtain ⟨πPlus, _, hszPlus⟩ := php_treeLSPlusBranch_one_leaf n
  obtain ⟨πDag, hπDag⟩ := hsim πPlus
  have hlb := (dagRes_php_exp_lower_bound n hn4 πDag).2
  have hroot : m ≤ natRoot 125 n := natRoot_ge_of_pow_le (by decide) (le_refl _)
  have h2m : 2 ^ m ≤ 2 ^ natRoot 125 n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hroot
  have hcnf := cnfSize_phpCNF_le n
  have harg : πPlus.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 6 * (n + 2) ^ 3 + 20 := by
    have hnn : (n + 1) * n ≤ (n + 2) ^ 3 := by nlinarith
    omega
  change πDag.size ≤ c * (πPlus.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k at hπDag
  have hsz_le : πDag.size ≤ c * (6 * (n + 2) ^ 3 + 20) ^ k :=
    Nat.le_trans hπDag (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k))
  have hprod_le : (πDag.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 ≤
      (c * (6 * (n + 2) ^ 3 + 20) ^ k * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsz_le) 1)) 1
  dsimp only [n] at hprod_le hlb h2m
  omega

/-- **Unconditional Separation `DAGRes ≰_p TreeLS0` on `PHP_n`.** -/
theorem dagRes_cannot_p_simulate_treeLS0 : ¬ PSimulates dagResSystem treeLS0System := by
  intro ⟨c, k, hsim⟩
  obtain ⟨m, hm4, hbig⟩ := exp_beats_poly_root125 c k 10 20
  let n := m ^ 125
  have hn4 : 4 ^ 125 ≤ n := Nat.pow_le_pow_left hm4 125
  obtain ⟨πLS0, hszLS0⟩ := php_treeLS0_poly_size n
  obtain ⟨πDag, hπDag⟩ := hsim πLS0
  have hlb := (dagRes_php_exp_lower_bound n hn4 πDag).2
  have hroot : m ≤ natRoot 125 n := natRoot_ge_of_pow_le (by decide) (le_refl _)
  have h2m : 2 ^ m ≤ 2 ^ natRoot 125 n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hroot
  have hcnf := cnfSize_phpCNF_le n
  have harg : πLS0.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 10 * (n + 2) ^ 3 + 20 := by
    have hnn : (n + 1) * n ≤ (n + 2) ^ 3 := by nlinarith
    omega
  change πDag.size ≤ c * (πLS0.tree.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k at hπDag
  have hsz_le : πDag.size ≤ c * (10 * (n + 2) ^ 3 + 20) ^ k :=
    Nat.le_trans hπDag (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k))
  have hprod_le : (πDag.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 ≤
      (c * (10 * (n + 2) ^ 3 + 20) ^ k * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsz_le) 1)) 1
  dsimp only [n] at hprod_le hlb h2m
  omega

/-! ## Section 3: Tree-vs-DAG Separations & `DAGRes` Incomparability -/

/-- `CNFProofSystem` instance for syntactic `TreeLSPlusSingleVarProof` (single-variable lifts +
arbitrary PSD square cuts). -/
def treeLSPlusSingleVarSystem : CNFProofSystem where
  Proof := fun cnf => TreeLSPlusSingleVarProof cnf
  size := fun π => π.tree.size
  sound := fun π => treeLSPlusProof_sound π.toTreeLSPlusProof

/-- **Exponential `TreeLSPlusSingleVar` Lower Bound on `pebIndCNF`:**
for every `h ≥ 4` and `m := (128 * tri h) ^ 5`, every `TreeLSPlusSingleVarProof (pebIndCNF h m _)`
has at least `2 ^ ((h - 4) / 3)` leaves and nodes. -/
theorem pebIndCNF_singleVarLift_exp_lb (h : Nat) (hh : 4 ≤ h)
    (π : TreeLSPlusSingleVarProof (pebIndCNF h ((128 * tri h) ^ 5) (by omega))) :
    2 ^ ((h - 4) / 3) ≤ π.tree.leaves ∧ 2 ^ ((h - 4) / 3) ≤ π.tree.size := by
  let N := tri h
  let m := (128 * N) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨P, hPsolv, hPbound⟩ :=
    singleVarLift_to_realProtocol (indIsAlice N m) (indEncA N m hm) (indEncB N m hm) π
  have hPsolv' : ∀ x : XDom N m, ∀ y : YDom N m,
      P.eval x y ∈ pebIndCNF h m (by omega) ∧
      (P.eval x y).eval (indCombXY N m hm x y) = false := fun x y => hPsolv x y
  have hdep := pebIndCNF_realProtocol_depth_lb h hh P hPsolv'
  have hexp : (h - 4) / 3 ≤ (P.depth - 3) / 3 := by omega
  have hpow : 2 ^ ((h - 4) / 3) ≤ π.tree.leaves :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) hPbound
  exact ⟨hpow, Nat.le_trans hpow (treeLSPlusTree_leaves_le_size π.tree)⟩

/-- **Exponential Syntactic `TreeLS0` Lower Bound on `pebIndCNF`:**
for every `h ≥ 4` and `m := (128 * tri h) ^ 5`, every `TreeLS0Proof (pebIndCNF h m _)` requires
at least `2 ^ ((h - 4) / 3)` leaves and nodes. -/
theorem pebIndCNF_treeLS0_exp_lb (h : Nat) (hh : 4 ≤ h)
    (π : TreeLS0Proof (pebIndCNF h ((128 * tri h) ^ 5) (by omega))) :
    2 ^ ((h - 4) / 3) ≤ π.tree.leaves ∧ 2 ^ ((h - 4) / 3) ≤ π.tree.size :=
  pebIndCNF_singleVarLift_exp_lb h hh (TreeLS0Proof.toSingleVar π)

private theorem cnfSize_pebIndCNF_le_local (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    cnfSize (pebIndCNF h m hh) ≤ 4 * (tri h + 1) * m ^ 3 * (m + 7) := by
  have hcl_len : ∀ C ∈ pebIndCNF h m hh, C.length + 1 ≤ m + 7 := by
    intro C hC
    dsimp only [pebIndCNF] at hC
    rcases List.mem_append.mp hC with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1; simp [indPtrClause]
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2; simp [indSinkClause]
      · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h3
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; simp [indSourceClause, indTargetClause]
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h4
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb; simp [indPropClause]
  have hfl_le : ∀ {α β : Type} (l : List α) (g : α → List β) (B : Nat),
      (∀ x ∈ l, (g x).length ≤ B) → (l.flatMap g).length ≤ l.length * B := by
    intro α β l g B hB
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB x List.mem_cons_self
        have h2 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
        omega
  have hsz_le : ∀ (F : CNF (2 * tri h * m)) (B : Nat),
      (∀ C ∈ F, C.length + 1 ≤ B) → cnfSize F ≤ F.length * B := by
    intro F B hB
    induction F with
    | nil => simp [cnfSize]
    | cons c cs ih =>
        simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB c List.mem_cons_self
        have h2 := ih fun d hd => hB d (List.mem_cons_of_mem c hd)
        omega
  have hlen : (pebIndCNF h m hh).length ≤ 4 * (tri h + 1) * m ^ 3 := by
    dsimp only [pebIndCNF]
    rw [List.length_append, List.length_append, List.length_append, List.length_map, List.length_map,
      List.length_finRange, List.length_finRange]
    have hsrc : ((List.finRange h).flatMap fun c => (List.finRange m).map fun a =>
        indSourceClause h m hh c a).length ≤ h * m := by
      have := hfl_le (List.finRange h) (fun c => (List.finRange m).map fun a =>
        indSourceClause h m hh c a) m (fun _ _ => by simp)
      rwa [List.length_finRange] at this
    have hprop : ((List.finRange (h - 1)).flatMap fun r => (List.finRange (r.val + 1)).flatMap fun c =>
        PNP.TreeCPDensityCore.indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤
        tri h * m ^ 3 := by
      have hrc : ∀ r : Fin (h - 1),
          ((List.finRange (r.val + 1)).flatMap fun c =>
            PNP.TreeCPDensityCore.indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤
          (r.val + 1) * m ^ 3 := by
        intro r
        have := hfl_le (List.finRange (r.val + 1))
          (fun c => PNP.TreeCPDensityCore.indPropVertexClauses h m r.val c.val (by omega) (by omega))
          (m ^ 3) (fun c _ => by
          dsimp only [PNP.TreeCPDensityCore.indPropVertexClauses]
          have h1 := hfl_le (List.finRange m)
            (fun a => (List.finRange m).flatMap fun b =>
              (List.finRange m).map fun e => indPropClause h m r.val c.val (by omega) (by omega) a b e)
            (m * m) (fun a _ => by
              have h2 := hfl_le (List.finRange m)
                (fun b => (List.finRange m).map fun e =>
                  indPropClause h m r.val c.val (by omega) (by omega) a b e)
                m (fun b _ => by simp)
              rwa [List.length_finRange] at h2)
          rw [List.length_finRange] at h1
          have : m * (m * m) = m ^ 3 := by ring
          omega)
        rwa [List.length_finRange] at this
      have hsum_row : ∀ (k : Nat) (hk : k ≤ h - 1),
          ((List.finRange k).flatMap fun r => (List.finRange (r.val + 1)).flatMap fun c =>
            PNP.TreeCPDensityCore.indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤
          tri k * m ^ 3 := by
        intro k
        induction k with
        | zero => intro _; simp [tri]
        | succ k' ihk =>
            intro hk'
            rw [List.finRange_succ_last, List.flatMap_append, List.length_append, List.flatMap_singleton,
              List.flatMap_map]
            have h1 := ihk (by omega)
            have h2 := hrc ⟨k', by omega⟩
            have hlast_val : (Fin.last k' : Fin (k' + 1)).val = k' := Fin.val_last k'
            have hcast : ((List.finRange k').flatMap fun a : Fin k' =>
                (List.finRange (a.castSucc.val + 1)).flatMap fun c =>
                  PNP.TreeCPDensityCore.indPropVertexClauses h m a.castSucc.val c.val (by omega) (by omega)).length =
                ((List.finRange k').flatMap fun r : Fin k' =>
                  (List.finRange (r.val + 1)).flatMap fun c =>
                    PNP.TreeCPDensityCore.indPropVertexClauses h m r.val c.val (by omega) (by omega)).length := rfl
            rw [hcast, tri_succ]
            have hlast_eq : ((List.finRange ((Fin.last k' : Fin (k' + 1)).val + 1)).flatMap fun c =>
                PNP.TreeCPDensityCore.indPropVertexClauses h m (Fin.last k' : Fin (k' + 1)).val c.val
                  (by omega) (by omega)).length =
                ((List.finRange (k' + 1)).flatMap fun c =>
                  PNP.TreeCPDensityCore.indPropVertexClauses h m k' c.val (by omega) (by omega)).length := rfl
            rw [hlast_eq]
            dsimp only at h2
            have : (tri k' + (k' + 1)) * m ^ 3 = tri k' * m ^ 3 + (k' + 1) * m ^ 3 := Nat.add_mul _ _ _
            omega
      exact Nat.le_trans (hsum_row (h - 1) (le_refl _))
        (Nat.mul_le_mul_right (m ^ 3) (tri_mono (Nat.sub_le h 1)))
    have htri_ge : h ≤ tri h := by
      cases h with | zero => omega | succ h' => rw [tri_succ]; omega
    have hm_le3 : m ≤ m ^ 3 := by
      have : m * 1 ≤ m * (m * m) := Nat.mul_le_mul_left m (Nat.mul_pos hm hm)
      have : m * (m * m) = m ^ 3 := by ring
      omega
    have hhm : h * m ≤ tri h * m ^ 3 := Nat.mul_le_mul htri_ge hm_le3
    have htri1 : tri h ≤ tri h * m ^ 3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hm)
    nlinarith
  exact Nat.le_trans (hsz_le _ _ hcl_len) (Nat.mul_le_mul_right _ hlen)

private theorem exp_div3_beats_poly_pebInd (c k : Nat) :
    ∃ h : Nat, 4 ≤ h ∧
      let m := (128 * tri h) ^ 5
      c * (10 * (tri h + 1) * m ^ 3 + 4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2) ^ k <
        2 ^ ((h - 4) / 3) := by
  let deg := 44 * k + 1
  let e := 160 * k + c + 20
  let s := max 12 (2 * deg + e + 10)
  have hs12 : 12 ≤ s := le_max_left _ _
  have hs_ge : 2 * deg + e + 10 ≤ s := le_max_right _ _
  let h := 3 * 2 ^ s + 4
  have hh4 : 4 ≤ h := by dsimp only [h]; omega
  refine ⟨h, hh4, ?_⟩
  dsimp only
  let m := (128 * tri h) ^ 5
  have htri_le : tri h ≤ h * h := by
    have : ∀ t : Nat, tri t ≤ t * t := by
      intro t; induction t with | zero => rfl | succ r ih => rw [tri_succ]; nlinarith
    exact this h
  have h128 : 128 * tri h ≤ 2 ^ 7 * h ^ 2 := by
    have : h * h = h ^ 2 := by ring
    omega
  have hm_le : m ≤ 2 ^ 35 * h ^ 10 := by
    calc m = (128 * tri h) ^ 5 := rfl
      _ ≤ (2 ^ 7 * h ^ 2) ^ 5 := Nat.pow_le_pow_left h128 5
      _ = (2 ^ 7) ^ 5 * (h ^ 2) ^ 5 := Nat.mul_pow _ _ 5
      _ = 2 ^ 35 * h ^ 10 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have harg : 10 * (tri h + 1) * m ^ 3 + 4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2 ≤
      2 ^ 150 * h ^ 44 := by
    have hm1 : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    have htri1 : tri h + 1 ≤ 2 * h ^ 2 := by
      have : h * h = h ^ 2 := by ring
      have : 1 ≤ h ^ 2 := Nat.pow_pos (by omega)
      omega
    have hm4 : m ^ 4 ≤ 2 ^ 140 * h ^ 40 := by
      calc m ^ 4 ≤ (2 ^ 35 * h ^ 10) ^ 4 := Nat.pow_le_pow_left hm_le 4
        _ = (2 ^ 35) ^ 4 * (h ^ 10) ^ 4 := Nat.mul_pow _ _ 4
        _ = 2 ^ 140 * h ^ 40 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    have hm3 : m ^ 3 ≤ m ^ 4 := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hm1
    have hterm : 10 * (tri h + 1) * m ^ 3 + 4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2 ≤
        50 * (tri h + 1) * m ^ 4 := by
      have hm_le4 : m ≤ m ^ 4 := by
        calc m = m ^ 1 := (Nat.pow_one m).symm
          _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
      have h1 : m ^ 3 * (m + 7) ≤ 8 * m ^ 4 := by
        have h7 : 7 ≤ 7 * m := Nat.le_mul_of_pos_right 7 hm1
        have : m ^ 3 * m = m ^ 4 := (Nat.pow_succ m 3).symm
        nlinarith
      have h2m4 : 2 ≤ 2 * (tri h + 1) * m ^ 4 := by
        have : 1 ≤ (tri h + 1) * m ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos hm1)
        nlinarith
      nlinarith
    have h50 : 50 * (tri h + 1) * m ^ 4 ≤ 100 * 2 ^ 140 * h ^ 42 := by
      calc 50 * (tri h + 1) * m ^ 4
          ≤ 50 * (2 * h ^ 2) * (2 ^ 140 * h ^ 40) := Nat.mul_le_mul (Nat.mul_le_mul_left 50 htri1) hm4
        _ = 100 * 2 ^ 140 * (h ^ 2 * h ^ 40) := by ring
        _ = 100 * 2 ^ 140 * h ^ 42 := by rw [← Nat.pow_add]
    have h100 : 100 * 2 ^ 140 ≤ 2 ^ 150 := by
      have : 100 ≤ 2 ^ 10 := by decide
      calc 100 * 2 ^ 140 ≤ 2 ^ 10 * 2 ^ 140 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 150 := (Nat.pow_add 2 10 140).symm
    have hh42 : h ^ 42 ≤ h ^ 44 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.le_trans hterm (Nat.le_trans h50 (Nat.mul_le_mul h100 hh42))
  have hh_pow : h ≤ 2 ^ (s + 2) := by
    dsimp only [h]
    have h4le : 4 ≤ 2 ^ s := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
    omega
  have hc_lt : c < 2 ^ s := Nat.lt_of_le_of_lt (by dsimp only [e] at hs_ge; omega) Nat.lt_two_pow_self
  have hbound : c * (2 ^ 150 * h ^ 44) ^ k < 2 ^ (s + 150 * k + 44 * k * (s + 2)) := by
    have hp : (2 ^ 150 * h ^ 44) ^ k ≤ 2 ^ (150 * k + 44 * k * (s + 2)) := by
      calc (2 ^ 150 * h ^ 44) ^ k
          = (2 ^ 150) ^ k * (h ^ 44) ^ k := Nat.mul_pow _ _ k
        _ = 2 ^ (150 * k) * h ^ (44 * k) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
        _ ≤ 2 ^ (150 * k) * (2 ^ (s + 2)) ^ (44 * k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh_pow _)
        _ = 2 ^ (150 * k) * 2 ^ ((s + 2) * (44 * k)) := by rw [← Nat.pow_mul]
        _ = 2 ^ (150 * k + 44 * k * (s + 2)) := by rw [← Nat.pow_add, Nat.mul_comm (s + 2) (44 * k)]
    have hpos : 0 < 2 ^ (150 * k + 44 * k * (s + 2)) := Nat.pow_pos (by decide)
    calc c * (2 ^ 150 * h ^ 44) ^ k
        ≤ c * 2 ^ (150 * k + 44 * k * (s + 2)) := Nat.mul_le_mul_left c hp
      _ < 2 ^ s * 2 ^ (150 * k + 44 * k * (s + 2)) := Nat.mul_lt_mul_of_pos_right hc_lt hpos
      _ = 2 ^ (s + 150 * k + 44 * k * (s + 2)) := by rw [← Nat.pow_add, Nat.add_assoc]
  have hexp_le : s + 150 * k + 44 * k * (s + 2) ≤ 2 ^ s := by
    have hsq_lt : ∀ r : Nat, 6 ≤ r → r * r < 2 ^ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ u ih =>
          by_cases hu : 6 ≤ u
          · have ih' := ih hu
            have : (u + 1) * (u + 1) ≤ 2 * (u * u) := by nlinarith
            rw [Nat.pow_succ, Nat.mul_comm]; omega
          · have : u = 5 := by omega
            subst this; decide
    have hss := hsq_lt s (by omega)
    have h1 : 88 * k ≤ s := by dsimp only [deg] at hs_ge; omega
    have h2 : 150 * k ≤ s := by dsimp only [e] at hs_ge; omega
    have htot : s + 150 * k + 44 * k * (s + 2) ≤ s * s := by nlinarith
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt htot hss)
  have hdiv : (h - 4) / 3 = 2 ^ s := by dsimp only [h]; omega
  rw [hdiv]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k))
    (Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le))

/-- **Unconditional Separation `TreeLSPlusSingleVar ≰_p DAGRes` on `pebIndCNF`.** -/
theorem treeLSPlusSingleVar_cannot_p_simulate_dagRes :
    ¬ PSimulates treeLSPlusSingleVarSystem dagResSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨h, hh4, hbig⟩ := exp_div3_beats_poly_pebInd c k
  dsimp only at hbig
  let m := (128 * tri h) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨πDag, hπDag⟩ := pebIndCNF_dagRes_poly h m (by omega) hm
  obtain ⟨πSV, hπSV⟩ := hsim πDag
  have hlb := (pebIndCNF_singleVarLift_exp_lb h hh4 πSV).2
  have hcnf := cnfSize_pebIndCNF_le_local h m (by omega) hm
  have harg : πDag.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2 ≤
      10 * (tri h + 1) * m ^ 3 + 4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2 := by omega
  have hup := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k)) hbig
  change πSV.tree.size ≤ c * (πDag.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2) ^ k at hπSV
  omega

/-- Transitivity of polynomial simulation (`PSimulates`). -/
private theorem pSimulates_trans {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  obtain ⟨c1, k1, h1⟩ := h12
  obtain ⟨c2, k2, h2⟩ := h23
  refine ⟨c1 * (c2 + 1) ^ k1, (k2 + 1) * k1, fun {n} {cnf} π3 => ?_⟩
  obtain ⟨π2, hπ2⟩ := h2 π3
  obtain ⟨π1, hπ1⟩ := h1 π2
  refine ⟨π1, ?_⟩
  let M := S₃.size π3 + cnfSize cnf + n + 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have harg : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c2 + 1) * M ^ (k2 + 1) := by
    have hpow : M ≤ M ^ (k2 + 1) := by
      have : M ^ 1 ≤ M ^ (k2 + 1) := Nat.pow_le_pow_right hM1 (by omega)
      simpa using this
    have hpow2 : M ^ k2 ≤ M ^ (k2 + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h1' : S₂.size π2 ≤ c2 * M ^ (k2 + 1) :=
      Nat.le_trans hπ2 (Nat.mul_le_mul_left c2 hpow2)
    have h2' : cnfSize cnf + n + 2 ≤ M ^ (k2 + 1) :=
      Nat.le_trans (by dsimp only [M]; omega) hpow
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc S₁.size π1
      ≤ c1 * (S₂.size π2 + cnfSize cnf + n + 2) ^ k1 := hπ1
    _ ≤ c1 * ((c2 + 1) * M ^ (k2 + 1)) ^ k1 :=
        Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left harg k1)
    _ = c1 * ((c2 + 1) ^ k1 * (M ^ (k2 + 1)) ^ k1) := by rw [Nat.mul_pow]
    _ = c1 * (c2 + 1) ^ k1 * M ^ ((k2 + 1) * k1) := by rw [Nat.mul_assoc, ← Nat.pow_mul]

/-- **Unconditional Separation `TreeLS0 ≰_p DAGRes` on `pebIndCNF`.** -/
theorem treeLS0_cannot_p_simulate_dagRes : ¬ PSimulates treeLS0System dagResSystem := by
  intro hsim
  apply treeLSPlusSingleVar_cannot_p_simulate_dagRes
  exact pSimulates_trans
    ⟨1, 1, fun π => ⟨TreeLS0Proof.toSingleVar π,
      by simp [treeLSPlusSingleVarSystem, treeLS0System, TreeLS0Proof.toSingleVar]; omega⟩⟩
    hsim

/-- **Unconditional Separation `TreeLS0 ≰_p DAG-LS₀`, `TreeLS0 ⊊_p DAG-LS`, `TreeLS0 ⊊_p DAG-LS₊`,
and `TreeLS0 ⋈_p DAGRes`.** -/
theorem treeLS0_dag_separations_and_incomparability :
    (¬ PSimulates treeLS0System pureLS0DAGSystem) ∧
    (PSimulates lsDAGSystem treeLS0System ∧ ¬ PSimulates treeLS0System lsDAGSystem) ∧
    (PSimulates lsPlusDAGSystem treeLS0System ∧ ¬ PSimulates treeLS0System lsPlusDAGSystem) ∧
    (¬ PSimulates treeLS0System dagResSystem ∧ ¬ PSimulates dagResSystem treeLS0System) := by
  have hnot_pure : ¬ PSimulates treeLS0System pureLS0DAGSystem := fun h =>
    treeLS0_cannot_p_simulate_dagRes (pSimulates_trans h dagRes_embeds_in_pureLS0DAG)
  have hnot_ls : ¬ PSimulates treeLS0System lsDAGSystem := fun h =>
    hnot_pure (pSimulates_trans h pureLS0DAG_embeds_in_lsDAG)
  have hnot_lsPlus : ¬ PSimulates treeLS0System lsPlusDAGSystem := fun h =>
    hnot_ls (pSimulates_trans h lsDAG_embeds_in_lsPlusDAG)
  have hsim_ls : PSimulates lsDAGSystem treeLS0System :=
    pSimulates_trans treeLS_simulation_chain.2.2.1 treeLS_simulation_chain.1
  have hsim_lsPlus : PSimulates lsPlusDAGSystem treeLS0System :=
    pSimulates_trans lsDAG_embeds_in_lsPlusDAG hsim_ls
  exact ⟨hnot_pure, ⟨hsim_ls, hnot_ls⟩, ⟨hsim_lsPlus, hnot_lsPlus⟩,
    ⟨treeLS0_cannot_p_simulate_dagRes, dagRes_cannot_p_simulate_treeLS0⟩⟩

/-- **Strict Dominance `TreeLSPlusSingleVar ⊊_p DAG-LS₊` and `TreeLSPlusSingleVar ⋈_p DAGRes`.** -/
theorem treeLSPlusSingleVar_separations :
    (PSimulates lsPlusDAGSystem treeLSPlusSingleVarSystem ∧
     ¬ PSimulates treeLSPlusSingleVarSystem lsPlusDAGSystem) ∧
    (¬ PSimulates treeLSPlusSingleVarSystem dagResSystem ∧
     ¬ PSimulates dagResSystem treeLSPlusSingleVarSystem) := by
  have hsim_dag : PSimulates lsPlusDAGSystem treeLSPlusSingleVarSystem :=
    pSimulates_trans treeLS_simulation_chain.2.2.2
      ⟨1, 1, fun π => ⟨π.toTreeLSPlusProof, by simp [treeLSPlusSystem, treeLSPlusSingleVarSystem]; omega⟩⟩
  have hnot_dag : ¬ PSimulates treeLSPlusSingleVarSystem lsPlusDAGSystem := fun h =>
    treeLSPlusSingleVar_cannot_p_simulate_dagRes
      (pSimulates_trans h (pSimulates_trans lsDAG_embeds_in_lsPlusDAG
        (pSimulates_trans pureLS0DAG_embeds_in_lsDAG dagRes_embeds_in_pureLS0DAG)))
  have hnot_rev : ¬ PSimulates dagResSystem treeLSPlusSingleVarSystem := fun h =>
    dagRes_cannot_p_simulate_treeLS0
      (pSimulates_trans h ⟨1, 1, fun π => ⟨TreeLS0Proof.toSingleVar π, by
        simp [treeLSPlusSingleVarSystem, treeLS0System, TreeLS0Proof.toSingleVar]; omega⟩⟩)
  exact ⟨⟨hsim_dag, hnot_dag⟩, ⟨treeLSPlusSingleVar_cannot_p_simulate_dagRes, hnot_rev⟩⟩

/-! ### `3`-Bit XOR-Lifted Pyramid Pebbling `pebPyr3XOR` (`TreeLSPlusBranch(1) ⊊_p DAG-LS₊` & `⋈_p DAGRes`) -/

/-- Variable index `(v, k)` (`k ∈ Fin 3`) in the `3`-bit XOR-lifted pyramid on `N` vertices. -/
def xor3Var (N : Nat) (v : Fin N) (k : Fin 3) : Fin (3 * N) :=
  ⟨3 * v.val + k.val, by omega⟩

private theorem xor3Var_inj {N : Nat} {v₁ v₂ : Fin N} {k₁ k₂ : Fin 3}
    (h : xor3Var N v₁ k₁ = xor3Var N v₂ k₂) : v₁ = v₂ ∧ k₁ = k₂ := by
  have hv : 3 * v₁.val + k₁.val = 3 * v₂.val + k₂.val := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Recover the pyramid vertex `v` and bit index `k ∈ Fin 3` from `q : Fin (3 * N)`. -/
def xor3Decode (N : Nat) (q : Fin (3 * N)) : Fin N × Fin 3 :=
  (⟨q.val / 3, by omega⟩, ⟨q.val % 3, by omega⟩)

private theorem xor3Var_xor3Decode (N : Nat) (q : Fin (3 * N)) :
    xor3Var N (xor3Decode N q).1 (xor3Decode N q).2 = q :=
  Fin.ext (by dsimp only [xor3Var, xor3Decode]; omega)

/-- Single `3`-literal clause forbidding a specific triple `(b₀, b₁, b₂)` on vertex `v`. -/
def xor3Clause (N : Nat) (v : Fin N) (b₀ b₁ b₂ : Bool) : Clause (3 * N) :=
  [⟨xor3Var N v ⟨0, by decide⟩, !b₀⟩,
   ⟨xor3Var N v ⟨1, by decide⟩, !b₁⟩,
   ⟨xor3Var N v ⟨2, by decide⟩, !b₂⟩]

/-- The `4` clauses enforcing `x_{v,0} ⊕ x_{v,1} ⊕ x_{v,2} = true` (forbidding even-parity triples). -/
def xor3PosClauses (N : Nat) (v : Fin N) : CNF (3 * N) :=
  [xor3Clause N v false false false,
   xor3Clause N v false true true,
   xor3Clause N v true false true,
   xor3Clause N v true true false]

/-- The `4` clauses enforcing `x_{v,0} ⊕ x_{v,1} ⊕ x_{v,2} = false` (forbidding odd-parity triples). -/
def xor3NegClauses (N : Nat) (v : Fin N) : CNF (3 * N) :=
  [xor3Clause N v false false true,
   xor3Clause N v false true false,
   xor3Clause N v true false false,
   xor3Clause N v true true true]

/-- Propagation clauses for internal pyramid vertex `(r, c)` in `pebPyr3XOR h`. -/
def xor3PropVertexClauses (h r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) : CNF (3 * tri h) :=
  let N := tri h
  let u := pyrIdx h (r + 1) c hr (by omega)
  let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
  let p := pyrIdx h r c (by omega) hc
  (xor3NegClauses N u).flatMap fun c₁ =>
    (xor3NegClauses N w).flatMap fun c₂ =>
      (xor3PosClauses N p).map fun c₃ => c₁ ++ c₂ ++ c₃

/-- The `3`-bit XOR-lifted pyramid pebbling contradiction `pebPyr3XOR h` (`1 ≤ h`, `3 * tri h` vars). -/
def pebPyr3XOR (h : Nat) (hh : 1 ≤ h) : CNF (3 * tri h) :=
  xor3NegClauses (tri h) (pyrIdx h 0 0 hh (le_refl 0)) ++
  ((List.finRange h).flatMap fun c =>
    xor3PosClauses (tri h) (pyrIdx h (h - 1) c.val (by omega) (by omega))) ++
  ((List.finRange (h - 1)).flatMap fun r =>
    (List.finRange (r.val + 1)).flatMap fun c =>
      xor3PropVertexClauses h r.val c.val (by omega) (by omega))

private theorem xor3Sink_mem (h : Nat) (hh : 1 ≤ h) {cl : Clause (3 * tri h)}
    (hcl : cl ∈ xor3NegClauses (tri h) (pyrIdx h 0 0 hh (le_refl 0))) :
    cl ∈ pebPyr3XOR h hh :=
  List.mem_append_left _ (List.mem_append_left _ hcl)

private theorem xor3Source_mem (h : Nat) (hh : 1 ≤ h) (c : Fin h) {cl : Clause (3 * tri h)}
    (hcl : cl ∈ xor3PosClauses (tri h) (pyrIdx h (h - 1) c.val (by omega) (by omega))) :
    cl ∈ pebPyr3XOR h hh :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hcl⟩))

private theorem xor3Prop_mem (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    {c₁ c₂ c₃ : Clause (3 * tri h)}
    (h1 : c₁ ∈ xor3NegClauses (tri h) (pyrIdx h (r + 1) c hr (by omega)))
    (h2 : c₂ ∈ xor3NegClauses (tri h) (pyrIdx h (r + 1) (c + 1) hr (by omega)))
    (h3 : c₃ ∈ xor3PosClauses (tri h) (pyrIdx h r c (by omega) hc)) :
    c₁ ++ c₂ ++ c₃ ∈ pebPyr3XOR h hh := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨⟨r, by omega⟩, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨⟨c, Nat.lt_succ_of_le hc⟩, List.mem_finRange _, ?_⟩⟩
  dsimp only [xor3PropVertexClauses]
  exact List.mem_flatMap.mpr ⟨c₁, h1, List.mem_flatMap.mpr ⟨c₂, h2, List.mem_map.mpr ⟨c₃, h3, rfl⟩⟩⟩

private theorem xor3PosClauses_len_eq {N : Nat} {v : Fin N} {c : Clause (3 * N)}
    (hc : c ∈ xor3PosClauses N v) : c.length = 3 := by
  simp only [xor3PosClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

private theorem xor3NegClauses_len_eq {N : Nat} {v : Fin N} {c : Clause (3 * N)}
    (hc : c ∈ xor3NegClauses N v) : c.length = 3 := by
  simp only [xor3NegClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-- Quadratic CNF size bound for `pebPyr3XOR h`: `cnfSize (pebPyr3XOR h hh) ≤ 700 * h ^ 2 + 100`. -/
theorem cnfSize_pebPyr3XOR_le (h : Nat) (hh : 1 ≤ h) :
    cnfSize (pebPyr3XOR h hh) ≤ 700 * h ^ 2 + 100 := by
  have hwid : ∀ C ∈ pebPyr3XOR h hh, C.length + 1 ≤ 10 := by
    intro C hC
    dsimp only [pebPyr3XOR] at hC
    rcases List.mem_append.mp hC with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [xor3NegClauses_len_eq h1]; omega
      · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h2
        rw [xor3PosClauses_len_eq hc]; omega
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h3
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
      dsimp only [xor3PropVertexClauses] at hc
      obtain ⟨c₁, h1, hc1⟩ := List.mem_flatMap.mp hc
      obtain ⟨c₂, h2, hc2⟩ := List.mem_flatMap.mp hc1
      obtain ⟨c₃, h3', rfl⟩ := List.mem_map.mp hc2
      simp [xor3NegClauses_len_eq h1, xor3NegClauses_len_eq h2, xor3PosClauses_len_eq h3']
  have hfl_le : ∀ {α β : Type} (l : List α) (g : α → List β) (B : Nat),
      (∀ x ∈ l, (g x).length ≤ B) → (l.flatMap g).length ≤ l.length * B := by
    intro α β l g B hB
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB x List.mem_cons_self
        have h2 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
        omega
  have hsz_le : ∀ (F : CNF (3 * tri h)) (B : Nat),
      (∀ C ∈ F, C.length + 1 ≤ B) → cnfSize F ≤ F.length * B := by
    intro F B hB
    induction F with
    | nil => simp [cnfSize]
    | cons c cs ih =>
        simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB c List.mem_cons_self
        have h2 := ih fun d hd => hB d (List.mem_cons_of_mem c hd)
        omega
  have hlen : (pebPyr3XOR h hh).length ≤ 64 * h * h + 4 * h + 4 := by
    dsimp only [pebPyr3XOR]
    rw [List.length_append, List.length_append]
    have h1 : (xor3NegClauses (tri h) (pyrIdx h 0 0 hh (le_refl 0))).length = 4 := rfl
    have h2 : ((List.finRange h).flatMap fun c =>
        xor3PosClauses (tri h) (pyrIdx h (h - 1) c.val (by omega) (by omega))).length ≤ h * 4 := by
      have := hfl_le (List.finRange h)
        (fun c => xor3PosClauses (tri h) (pyrIdx h (h - 1) c.val (by omega) (by omega)))
        4 (fun _ _ => le_refl 4)
      rwa [List.length_finRange] at this
    have h3 : ((List.finRange (h - 1)).flatMap fun r =>
        (List.finRange (r.val + 1)).flatMap fun c =>
          xor3PropVertexClauses h r.val c.val (by omega) (by omega)).length ≤ (h - 1) * (h * 64) := by
      have hprop64 : ∀ (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r),
          (xor3PropVertexClauses h r c hr hc).length = 64 := by
        intro r c hr hc
        dsimp only [xor3PropVertexClauses, xor3NegClauses, xor3PosClauses]
        rfl
      have := hfl_le (List.finRange (h - 1))
        (fun r => (List.finRange (r.val + 1)).flatMap fun c =>
          xor3PropVertexClauses h r.val c.val (by omega) (by omega))
        (h * 64) (fun r _ => by
          have hinner := hfl_le (List.finRange (r.val + 1))
            (fun c => xor3PropVertexClauses h r.val c.val (by omega) (by omega))
            64 (fun c _ => le_of_eq (hprop64 r.val c.val (by omega) (by omega)))
          rw [List.length_finRange] at hinner
          exact Nat.le_trans hinner (Nat.mul_le_mul_right 64 (by omega)))
      rwa [List.length_finRange] at this
    have hmul_le : (h - 1) * (h * 64) ≤ 64 * h * h := by
      have : h - 1 ≤ h := Nat.sub_le h 1
      nlinarith
    omega
  have := Nat.le_trans (hsz_le _ 10 hwid) (Nat.mul_le_mul_right 10 hlen)
  nlinarith

/-- Reusable `7`-step resolution gadget eliminating a `3`-bit XOR vertex `v`: given already-derived
indices for the `4` clauses of `xor3PosClauses N v` and the `4` clauses `c ++ D` (`c ∈ xor3NegClauses N v`),
derives `D` in exactly `7` binary resolution steps. -/
private def resolveAwayXor3 {N : Nat} {cnf : CNF (3 * N)} (b : DAGResBuilder cnf)
    (v : Fin N) (pre post : Clause (3 * N))
    (p000 p011 p101 p110 : Nat)
    (n001 n010 n100 n111 : Nat)
    (hp000 : b.clauses[p000]? = some (xor3Clause N v false false false))
    (hp011 : b.clauses[p011]? = some (xor3Clause N v false true true))
    (hp101 : b.clauses[p101]? = some (xor3Clause N v true false true))
    (hp110 : b.clauses[p110]? = some (xor3Clause N v true true false))
    (hn001 : b.clauses[n001]? = some (pre ++ xor3Clause N v false false true ++ post))
    (hn010 : b.clauses[n010]? = some (pre ++ xor3Clause N v false true false ++ post))
    (hn100 : b.clauses[n100]? = some (pre ++ xor3Clause N v true false false ++ post))
    (hn111 : b.clauses[n111]? = some (pre ++ xor3Clause N v true true true ++ post)) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 7 ∧
      (∀ (i : Nat) (cl : Clause (3 * N)), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some (pre ++ post) } := by
  let v0 := xor3Var N v ⟨0, by decide⟩
  let v1 := xor3Var N v ⟨1, by decide⟩
  let v2 := xor3Var N v ⟨2, by decide⟩
  let D := pre ++ post
  have hsubP : ∀ (a b' c' : Bool) (l : Lit (3 * N)),
      l ∈ xor3Clause N v a b' c' → l = ⟨v2, !c'⟩ ∨ l ∈ ([⟨v0, !a⟩, ⟨v1, !b'⟩] ++ D) := by
    intro a b' c' l hl
    simp only [xor3Clause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [v0, v1, v2]
  have hsubN : ∀ (a b' c' : Bool) (l : Lit (3 * N)),
      l ∈ pre ++ xor3Clause N v a b' c' ++ post → l = ⟨v2, !c'⟩ ∨ l ∈ ([⟨v0, !a⟩, ⟨v1, !b'⟩] ++ D) := by
    intro a b' c' l hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact Or.inr (List.mem_append_right _ (List.mem_append_left _ h1))
      · exact hsubP a b' c' l h2
    · exact Or.inr (List.mem_append_right _ (List.mem_append_right _ h3))
  have hsub2 : ∀ (s0 s1 : Bool) (l : Lit (3 * N)),
      l ∈ ([⟨v0, s0⟩, ⟨v1, s1⟩] ++ D) → l = ⟨v1, s1⟩ ∨ l ∈ ([⟨v0, s0⟩] ++ D) := by
    intro s0 s1 l hl
    rcases List.mem_append.mp hl with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
    · exact Or.inr (List.mem_append_right _ h)
  have hsub1 : ∀ (s0 : Bool) (l : Lit (3 * N)),
      l ∈ ([⟨v0, s0⟩] ++ D) → l = ⟨v0, s0⟩ ∨ l ∈ D := by
    intro s0 l hl
    rcases List.mem_append.mp hl with h | h
    · simp only [List.mem_singleton] at h; exact Or.inl h
    · exact Or.inr h
  obtain ⟨⟨b1, i00⟩, hl1, hm1, hg1⟩ := b.pushResolve v2 p000 n001
    (xor3Clause N v false false false) (pre ++ xor3Clause N v false false true ++ post)
    ([⟨v0, true⟩, ⟨v1, true⟩] ++ D) hp000 hn001
    (by simp [xor3Clause, v2]) (by simp [xor3Clause, v2])
    (by simpa using hsubP false false false) (by simpa using hsubN false false true)
  obtain ⟨⟨b2, i01⟩, hl2, hm2, hg2⟩ := b1.pushResolve v2 n010 p011
    (pre ++ xor3Clause N v false true false ++ post) (xor3Clause N v false true true)
    ([⟨v0, true⟩, ⟨v1, false⟩] ++ D) (hm1 _ _ hn010) (hm1 _ _ hp011)
    (by simp [xor3Clause, v2]) (by simp [xor3Clause, v2])
    (by simpa using hsubN false true false) (by simpa using hsubP false true true)
  obtain ⟨⟨b3, i10⟩, hl3, hm3, hg3⟩ := b2.pushResolve v2 n100 p101
    (pre ++ xor3Clause N v true false false ++ post) (xor3Clause N v true false true)
    ([⟨v0, false⟩, ⟨v1, true⟩] ++ D) (hm2 _ _ (hm1 _ _ hn100)) (hm2 _ _ (hm1 _ _ hp101))
    (by simp [xor3Clause, v2]) (by simp [xor3Clause, v2])
    (by simpa using hsubN true false false) (by simpa using hsubP true false true)
  obtain ⟨⟨b4, i11⟩, hl4, hm4, hg4⟩ := b3.pushResolve v2 p110 n111
    (xor3Clause N v true true false) (pre ++ xor3Clause N v true true true ++ post)
    ([⟨v0, false⟩, ⟨v1, false⟩] ++ D) (hm3 _ _ (hm2 _ _ (hm1 _ _ hp110)))
    (hm3 _ _ (hm2 _ _ (hm1 _ _ hn111)))
    (by simp [xor3Clause, v2]) (by simp [xor3Clause, v2])
    (by simpa using hsubP true true false) (by simpa using hsubN true true true)
  obtain ⟨⟨b5, i0⟩, hl5, hm5, hg5⟩ := b4.pushResolve v1 i00 i01
    ([⟨v0, true⟩, ⟨v1, true⟩] ++ D) ([⟨v0, true⟩, ⟨v1, false⟩] ++ D) ([⟨v0, true⟩] ++ D)
    (hm4 _ _ (hm3 _ _ (hm2 _ _ hg1))) (hm4 _ _ (hm3 _ _ hg2))
    (by simp) (by simp) (hsub2 true true) (hsub2 true false)
  obtain ⟨⟨b6, i1⟩, hl6, hm6, hg6⟩ := b5.pushResolve v1 i10 i11
    ([⟨v0, false⟩, ⟨v1, true⟩] ++ D) ([⟨v0, false⟩, ⟨v1, false⟩] ++ D) ([⟨v0, false⟩] ++ D)
    (hm5 _ _ (hm4 _ _ hg3)) (hm5 _ _ hg4)
    (by simp) (by simp) (hsub2 false true) (hsub2 false false)
  obtain ⟨⟨b7, iD⟩, hl7, hm7, hg7⟩ := b6.pushResolve v0 i0 i1
    ([⟨v0, true⟩] ++ D) ([⟨v0, false⟩] ++ D) D (hm6 _ _ hg5) hg6
    (by simp) (by simp) (hsub1 true) (hsub1 false)
  refine ⟨(b7, iD), by dsimp only at hl1 hl2 hl3 hl4 hl5 hl6 hl7 ⊢; omega,
    fun i cl hi => hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))))), hg7⟩

/-- Predicate stating that all `4` positive `XOR₃` clauses for vertex `v` are present in `b`. -/
private def HasXor3Pos {N : Nat} {cnf : CNF (3 * N)} (b : DAGResBuilder cnf) (v : Fin N) : Prop :=
  (∃ i : Nat, b.clauses[i]? = some (xor3Clause N v false false false)) ∧
  (∃ i : Nat, b.clauses[i]? = some (xor3Clause N v false true true)) ∧
  (∃ i : Nat, b.clauses[i]? = some (xor3Clause N v true false true)) ∧
  (∃ i : Nat, b.clauses[i]? = some (xor3Clause N v true true false))

private theorem hasXor3Pos_mono {N : Nat} {cnf : CNF (3 * N)} {b₁ b₂ : DAGResBuilder cnf}
    (hmono : ∀ (i : Nat) (cl : Clause (3 * N)), b₁.clauses[i]? = some cl → b₂.clauses[i]? = some cl)
    {v : Fin N} (h : HasXor3Pos b₁ v) : HasXor3Pos b₂ v :=
  ⟨⟨h.1.choose, hmono _ _ h.1.choose_spec⟩,
   ⟨h.2.1.choose, hmono _ _ h.2.1.choose_spec⟩,
   ⟨h.2.2.1.choose, hmono _ _ h.2.2.1.choose_spec⟩,
   ⟨h.2.2.2.choose, hmono _ _ h.2.2.2.choose_spec⟩⟩

-- Derive `c₁ ++ c₃` in `11` steps by pushing the `4` propagation axioms and resolving away child `w`.
private noncomputable def deriveXor3HalfProp (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (b : DAGResBuilder (pebPyr3XOR h hh))
    (hw : HasXor3Pos b (pyrIdx h (r + 1) (c + 1) hr (by omega)))
    (c₁ c₃ : Clause (3 * tri h))
    (h1 : c₁ ∈ xor3NegClauses (tri h) (pyrIdx h (r + 1) c hr (by omega)))
    (h3 : c₃ ∈ xor3PosClauses (tri h) (pyrIdx h r c (by omega) hc)) :
    { p : DAGResBuilder (pebPyr3XOR h hh) × Nat //
      p.1.steps.length = b.steps.length + 11 ∧
      (∀ (i : Nat) (cl : Clause (3 * tri h)), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some (c₁ ++ c₃) } := by
  let N := tri h
  let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
  obtain ⟨⟨b1, n001⟩, hl1, hm1, hg1⟩ := b.pushAx (c₁ ++ xor3Clause N w false false true ++ c₃)
    (xor3Prop_mem h r c hh hr hc h1 (by dsimp only [N, w, xor3NegClauses]; simp) h3)
  obtain ⟨⟨b2, n010⟩, hl2, hm2, hg2⟩ := b1.pushAx (c₁ ++ xor3Clause N w false true false ++ c₃)
    (xor3Prop_mem h r c hh hr hc h1 (by dsimp only [N, w, xor3NegClauses]; simp) h3)
  obtain ⟨⟨b3, n100⟩, hl3, hm3, hg3⟩ := b2.pushAx (c₁ ++ xor3Clause N w true false false ++ c₃)
    (xor3Prop_mem h r c hh hr hc h1 (by dsimp only [N, w, xor3NegClauses]; simp) h3)
  obtain ⟨⟨b4, n111⟩, hl4, hm4, hg4⟩ := b3.pushAx (c₁ ++ xor3Clause N w true true true ++ c₃)
    (xor3Prop_mem h r c hh hr hc h1 (by dsimp only [N, w, xor3NegClauses]; simp) h3)
  have hm14 : ∀ i cl, b.clauses[i]? = some cl → b4.clauses[i]? = some cl :=
    fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))
  obtain ⟨⟨b5, iD⟩, hl5, hm5, hg5⟩ := resolveAwayXor3 b4 w c₁ c₃
    hw.1.choose hw.2.1.choose hw.2.2.1.choose hw.2.2.2.choose n001 n010 n100 n111
    (hm14 _ _ hw.1.choose_spec) (hm14 _ _ hw.2.1.choose_spec)
    (hm14 _ _ hw.2.2.1.choose_spec) (hm14 _ _ hw.2.2.2.choose_spec)
    (hm4 _ _ (hm3 _ _ (hm2 _ _ hg1))) (hm4 _ _ (hm3 _ _ hg2)) (hm4 _ _ hg3) hg4
  exact ⟨(b5, iD), by dsimp only at hl1 hl2 hl3 hl4 hl5 ⊢; omega,
    fun i cl hi => hm5 _ _ (hm14 _ _ hi), hg5⟩

-- Derive a single positive `XOR₃` clause `c₃` for parent `(r, c)` in `51` steps.
private noncomputable def deriveXor3SinglePos (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (b : DAGResBuilder (pebPyr3XOR h hh))
    (hu : HasXor3Pos b (pyrIdx h (r + 1) c hr (by omega)))
    (hw : HasXor3Pos b (pyrIdx h (r + 1) (c + 1) hr (by omega)))
    (c₃ : Clause (3 * tri h))
    (h3 : c₃ ∈ xor3PosClauses (tri h) (pyrIdx h r c (by omega) hc)) :
    { p : DAGResBuilder (pebPyr3XOR h hh) × Nat //
      p.1.steps.length = b.steps.length + 51 ∧
      (∀ (i : Nat) (cl : Clause (3 * tri h)), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c₃ } := by
  let N := tri h
  let u := pyrIdx h (r + 1) c hr (by omega)
  obtain ⟨⟨b1, i1⟩, hl1, hm1, hg1⟩ := deriveXor3HalfProp h r c hh hr hc b hw
    (xor3Clause N u false false true) c₃ (by dsimp only [N, u, xor3NegClauses]; simp) h3
  obtain ⟨⟨b2, i2⟩, hl2, hm2, hg2⟩ := deriveXor3HalfProp h r c hh hr hc b1 (hasXor3Pos_mono hm1 hw)
    (xor3Clause N u false true false) c₃ (by dsimp only [N, u, xor3NegClauses]; simp) h3
  obtain ⟨⟨b3, i3⟩, hl3, hm3, hg3⟩ := deriveXor3HalfProp h r c hh hr hc b2
    (hasXor3Pos_mono (fun i cl hi => hm2 _ _ (hm1 _ _ hi)) hw)
    (xor3Clause N u true false false) c₃ (by dsimp only [N, u, xor3NegClauses]; simp) h3
  obtain ⟨⟨b4, i4⟩, hl4, hm4, hg4⟩ := deriveXor3HalfProp h r c hh hr hc b3
    (hasXor3Pos_mono (fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi))) hw)
    (xor3Clause N u true true true) c₃ (by dsimp only [N, u, xor3NegClauses]; simp) h3
  have hm14 : ∀ (i : Nat) (cl : Clause (3 * tri h)), b.clauses[i]? = some cl → b4.clauses[i]? = some cl :=
    fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))
  obtain ⟨⟨b5, ires⟩, hl5, hm5, hg5⟩ := resolveAwayXor3 b4 u [] c₃
    hu.1.choose hu.2.1.choose hu.2.2.1.choose hu.2.2.2.choose i1 i2 i3 i4
    (hm14 _ _ hu.1.choose_spec) (hm14 _ _ hu.2.1.choose_spec)
    (hm14 _ _ hu.2.2.1.choose_spec) (hm14 _ _ hu.2.2.2.choose_spec)
    (hm4 _ _ (hm3 _ _ (hm2 _ _ hg1))) (hm4 _ _ (hm3 _ _ hg2)) (hm4 _ _ hg3) hg4
  exact ⟨(b5, ires), by dsimp only at hl1 hl2 hl3 hl4 hl5 ⊢; omega, fun i cl hi => hm5 _ _ (hm14 _ _ hi), hg5⟩

-- Derive all `4` positive `XOR₃` clauses for parent `(r, c)` in `204` steps.
private noncomputable def deriveXor3Vertex (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (b : DAGResBuilder (pebPyr3XOR h hh))
    (hu : HasXor3Pos b (pyrIdx h (r + 1) c hr (by omega)))
    (hw : HasXor3Pos b (pyrIdx h (r + 1) (c + 1) hr (by omega))) :
    { b' : DAGResBuilder (pebPyr3XOR h hh) //
      b'.steps.length = b.steps.length + 204 ∧
      (∀ (i : Nat) (cl : Clause (3 * tri h)), b.clauses[i]? = some cl → b'.clauses[i]? = some cl) ∧
      HasXor3Pos b' (pyrIdx h r c (by omega) hc) } := by
  let N := tri h
  let p := pyrIdx h r c (by omega) hc
  obtain ⟨⟨b1, i1⟩, hl1, hm1, hg1⟩ := deriveXor3SinglePos h r c hh hr hc b hu hw
    (xor3Clause N p false false false) (by dsimp only [N, p, xor3PosClauses]; simp)
  obtain ⟨⟨b2, i2⟩, hl2, hm2, hg2⟩ := deriveXor3SinglePos h r c hh hr hc b1
    (hasXor3Pos_mono hm1 hu) (hasXor3Pos_mono hm1 hw)
    (xor3Clause N p false true true) (by dsimp only [N, p, xor3PosClauses]; simp)
  obtain ⟨⟨b3, i3⟩, hl3, hm3, hg3⟩ := deriveXor3SinglePos h r c hh hr hc b2
    (hasXor3Pos_mono (fun i cl hi => hm2 _ _ (hm1 _ _ hi)) hu)
    (hasXor3Pos_mono (fun i cl hi => hm2 _ _ (hm1 _ _ hi)) hw)
    (xor3Clause N p true false true) (by dsimp only [N, p, xor3PosClauses]; simp)
  obtain ⟨⟨b4, i4⟩, hl4, hm4, hg4⟩ := deriveXor3SinglePos h r c hh hr hc b3
    (hasXor3Pos_mono (fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi))) hu)
    (hasXor3Pos_mono (fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi))) hw)
    (xor3Clause N p true true false) (by dsimp only [N, p, xor3PosClauses]; simp)
  refine ⟨b4, by dsimp only at hl1 hl2 hl3 hl4 ⊢; omega,
    fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi))),
    ⟨⟨i1, hm4 _ _ (hm3 _ _ (hm2 _ _ hg1))⟩, ⟨i2, hm4 _ _ (hm3 _ _ hg2)⟩,
     ⟨i3, hm4 _ _ hg3⟩, ⟨i4, hg4⟩⟩⟩

/-- **Quadratic `DAGRes` Refutation of `pebPyr3XOR h` (`pebPyr3XOR_dagRes_poly`):**
for every `h ≥ 1`, `pebPyr3XOR h hh` admits a `DAGResProof` of size `≤ 204 * tri h + 20`. -/
theorem pebPyr3XOR_dagRes_poly (h : Nat) (hh : 1 ≤ h) :
    ∃ π : DAGResProof (pebPyr3XOR h hh), π.size ≤ 204 * tri h + 20 := by
  let N := tri h
  have pushSources : ∀ (k : Nat) (hk : k ≤ h),
      { b : DAGResBuilder (pebPyr3XOR h hh) //
        b.steps.length ≤ 4 * k ∧
        ∀ c : Nat, (hc : c < k) → HasXor3Pos b (pyrIdx h (h - 1) c (by omega) (by omega)) } := by
    intro k
    induction k with
    | zero => intro _; exact ⟨DAGResBuilder.empty _, le_refl 0, fun _ hc => by omega⟩
    | succ k' ih =>
        intro hk'
        obtain ⟨b0, hl0, has0⟩ := ih (by omega)
        let c : Fin h := ⟨k', by omega⟩
        let v := pyrIdx h (h - 1) c.val (by omega) (by omega)
        obtain ⟨⟨b1, i1⟩, hl1, hm1, hg1⟩ := b0.pushAx (xor3Clause N v false false false)
          (xor3Source_mem h hh c (by dsimp only [N, v, xor3PosClauses]; simp))
        obtain ⟨⟨b2, i2⟩, hl2, hm2, hg2⟩ := b1.pushAx (xor3Clause N v false true true)
          (xor3Source_mem h hh c (by dsimp only [N, v, xor3PosClauses]; simp))
        obtain ⟨⟨b3, i3⟩, hl3, hm3, hg3⟩ := b2.pushAx (xor3Clause N v true false true)
          (xor3Source_mem h hh c (by dsimp only [N, v, xor3PosClauses]; simp))
        obtain ⟨⟨b4, i4⟩, hl4, hm4, hg4⟩ := b3.pushAx (xor3Clause N v true true false)
          (xor3Source_mem h hh c (by dsimp only [N, v, xor3PosClauses]; simp))
        refine ⟨b4, by dsimp only at hl1 hl2 hl3 hl4 ⊢; omega, fun c' hc' => ?_⟩
        by_cases hcc : c' < k'
        · exact hasXor3Pos_mono (fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))) (has0 c' hcc)
        · have heq : c' = k' := by omega
          subst heq
          exact ⟨⟨i1, hm4 _ _ (hm3 _ _ (hm2 _ _ hg1))⟩, ⟨i2, hm4 _ _ (hm3 _ _ hg2)⟩,
            ⟨i3, hm4 _ _ hg3⟩, ⟨i4, hg4⟩⟩
  have propRow : ∀ (r : Nat) (hr : r + 1 < h) (k : Nat) (hk : k ≤ r + 1)
      (b : DAGResBuilder (pebPyr3XOR h hh)),
      (∀ c : Nat, (hc : c ≤ r + 1) → HasXor3Pos b (pyrIdx h (r + 1) c hr hc)) →
      { b' : DAGResBuilder (pebPyr3XOR h hh) //
        b'.steps.length = b.steps.length + 204 * k ∧
        (∀ (i : Nat) (cl : Clause (3 * tri h)), b.clauses[i]? = some cl → b'.clauses[i]? = some cl) ∧
        ∀ c : Nat, (hc : c < k) → HasXor3Pos b' (pyrIdx h r c (by omega) (by omega)) } := by
    intro r hr k
    induction k with
    | zero =>
        intro _ b _
        exact ⟨b, by simp, fun _ _ hi => hi, fun _ hc => by omega⟩
    | succ k' ih =>
        intro hk b hbelow
        obtain ⟨b0, hl0, hm0, has0⟩ := ih (by omega) b hbelow
        obtain ⟨b1, hl1, hm1, has1⟩ := deriveXor3Vertex h r k' hh hr (by omega) b0
          (hasXor3Pos_mono hm0 (hbelow k' (by omega)))
          (hasXor3Pos_mono hm0 (hbelow (k' + 1) (by omega)))
        refine ⟨b1, by omega, fun i cl hi => hm1 _ _ (hm0 _ _ hi), fun c' hc' => ?_⟩
        by_cases hcc : c' < k'
        · exact hasXor3Pos_mono hm1 (has0 c' hcc)
        · have heq : c' = k' := by omega
          subst heq; exact has1
  have climbExact : ∀ (d : Nat) (hd : d < h),
      { b : DAGResBuilder (pebPyr3XOR h hh) //
        b.steps.length ≤ 4 * h + 204 * (tri (h - 1) - tri (h - 1 - d)) ∧
        ∀ c : Nat, (hc : c ≤ h - 1 - d) →
          HasXor3Pos b (pyrIdx h (h - 1 - d) c (by omega) hc) } := by
    intro d
    induction d with
    | zero =>
        intro _
        obtain ⟨b0, hl0, has0⟩ := pushSources h (le_refl h)
        refine ⟨b0, by omega, fun c hc => has0 c (by omega)⟩
    | succ d' ih =>
        intro hd'
        obtain ⟨b0, hl0, has0⟩ := ih (by omega)
        let r := h - 1 - (d' + 1)
        have hr1 : r + 1 = h - 1 - d' := by dsimp only [r]; omega
        have hrlt : r + 1 < h := by omega
        obtain ⟨b1, hl1, _, has1⟩ := propRow r hrlt (r + 1) (le_refl _) b0
          (fun c hc => by
            have hidx : pyrIdx h (r + 1) c hrlt hc =
                pyrIdx h (h - 1 - d') c (by omega) (by omega) :=
              Fin.ext (by simp [pyrIdx, hr1])
            rw [hidx]; exact has0 c (by omega))
        have htri_step : tri (h - 1 - d') = tri r + (r + 1) := by
          rw [← hr1, tri_succ]
        have htri_mono : tri (h - 1 - d') ≤ tri (h - 1) := tri_mono (by omega)
        refine ⟨b1, ?_, fun c hc => has1 c (by omega)⟩
        have hdiff : tri (h - 1) - tri r = (tri (h - 1) - tri (h - 1 - d')) + (r + 1) := by omega
        change b1.steps.length ≤ 4 * h + 204 * (tri (h - 1) - tri r)
        rw [hdiff, Nat.mul_add]
        omega
  obtain ⟨bTop, hlTop, hasTop⟩ := climbExact (h - 1) (by omega)
  have hrootIdx : pyrIdx h (h - 1 - (h - 1)) 0 (by omega) (Nat.zero_le _) =
      pyrIdx h 0 0 hh (le_refl 0) := by congr 1; omega
  have hrootPos : HasXor3Pos bTop (pyrIdx h 0 0 hh (le_refl 0)) := by
    rw [← hrootIdx]; exact hasTop 0 (Nat.zero_le _)
  let rootV := pyrIdx h 0 0 hh (le_refl 0)
  obtain ⟨⟨b1, n1⟩, hl1, hm1, hg1⟩ := bTop.pushAx (xor3Clause N rootV false false true)
    (xor3Sink_mem h hh (by dsimp only [N, rootV, xor3NegClauses]; simp))
  obtain ⟨⟨b2, n2⟩, hl2, hm2, hg2⟩ := b1.pushAx (xor3Clause N rootV false true false)
    (xor3Sink_mem h hh (by dsimp only [N, rootV, xor3NegClauses]; simp))
  obtain ⟨⟨b3, n3⟩, hl3, hm3, hg3⟩ := b2.pushAx (xor3Clause N rootV true false false)
    (xor3Sink_mem h hh (by dsimp only [N, rootV, xor3NegClauses]; simp))
  obtain ⟨⟨b4, n4⟩, hl4, hm4, hg4⟩ := b3.pushAx (xor3Clause N rootV true true true)
    (xor3Sink_mem h hh (by dsimp only [N, rootV, xor3NegClauses]; simp))
  have hm14 : ∀ (i : Nat) (cl : Clause (3 * tri h)), bTop.clauses[i]? = some cl → b4.clauses[i]? = some cl :=
    fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))
  obtain ⟨⟨bFin, iEmpty⟩, hlFin, _, hgFin⟩ := resolveAwayXor3 b4 rootV [] []
    hrootPos.1.choose hrootPos.2.1.choose hrootPos.2.2.1.choose hrootPos.2.2.2.choose
    n1 n2 n3 n4
    (hm14 _ _ hrootPos.1.choose_spec) (hm14 _ _ hrootPos.2.1.choose_spec)
    (hm14 _ _ hrootPos.2.2.1.choose_spec) (hm14 _ _ hrootPos.2.2.2.choose_spec)
    (by simpa using hm4 _ _ (hm3 _ _ (hm2 _ _ hg1)))
    (by simpa using hm4 _ _ (hm3 _ _ hg2))
    (by simpa using hm4 _ _ hg3)
    (by simpa using hg4)
  have hwval : (DAGResStep.weaken iEmpty []).isValid (pebPyr3XOR h hh) bFin.clauses = true := by
    dsimp only [DAGResStep.isValid]; rw [hgFin]; rfl
  obtain ⟨⟨bDone, idxDone⟩, heqDone, hidxDone, _, hgDone⟩ := bFin.push (.weaken iEmpty []) hwval
  dsimp only at heqDone hidxDone hgDone
  have hne : bDone.steps ≠ [] := by
    intro hem; rw [heqDone] at hem; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hem
  have hlast : bDone.clauses[bDone.steps.length - 1]? = some [] := by
    have hidx : bDone.steps.length - 1 = idxDone := by
      rw [heqDone, List.length_append, List.length_singleton, hidxDone]; omega
    rw [hidx]; exact hgDone
  obtain ⟨π, hπsz⟩ := bDone.finish hne hlast
  have htri_split : tri h = tri (h - 1) + h := by
    cases h with | zero => omega | succ h' => simp [tri_succ]
  have hlenDone : bDone.steps.length = bFin.steps.length + 1 := by
    rw [heqDone, List.length_append, List.length_singleton]
  have hsub0 : tri (h - 1 - (h - 1)) = 0 := by
    have : h - 1 - (h - 1) = 0 := by omega
    rw [this]; rfl
  rw [hsub0, Nat.sub_zero] at hlTop
  dsimp only at hl1 hl2 hl3 hl4 hlFin
  exact ⟨π, by omega⟩

/-! ### Exponential `TreeLSPlusBranchProof 1 (pebPyr3XOR h hh)` Lower Bound -/

/-- `3`-bit XOR parity of a local assignment `a : Fin 3 → Bool`. -/
private def xor3Val (a : Fin 3 → Bool) : Bool :=
  xor (a ⟨0, by decide⟩) (xor (a ⟨1, by decide⟩) (a ⟨2, by decide⟩))

/-- `ProtectionDelayer 1 false (pebPyr3XOR h hh)` using `advBit` and `halfIntegral_prodMomentMat_psdProtected`. -/
def pebPyr3XORProtectionDelayer (h : Nat) (hh : 2 ≤ h) :
    ProtectionDelayer 1 false (pebPyr3XOR h (by omega)) where
  State := { p : Nat × PartialAssign (tri h) //
    PNP.TreeCPDensityCore.hasDTBool (pebPyrCNF h (by omega)) p.2 p.1 = false }
  init := ⟨(h - 2, fun _ => none), pebPyrCNF_no_short_dt h hh⟩
  inv := fun s ρ =>
    ∀ v : Fin (tri h),
      match s.1.2 v with
      | none => ∀ j : Fin 3, ρ (xor3Var (tri h) v j) = none
      | some b => ∃ a : Fin 3 → Bool, xor3Val a = b ∧
          ∀ (j : Fin 3) (val : Bool), ρ (xor3Var (tri h) v j) = some val → a j = val
  pot := fun s => s.1.1
  init_inv := fun _ _ => rfl
  protect := fun s ρ hinv => by
    let N := tri h
    let x : Fin (3 * N) → ℚ := fun q =>
      let vk := xor3Decode N q
      match hvs : s.1.2 vk.1 with
      | none => (1 : ℚ) / 2
      | some b =>
          let hvb := hinv vk.1
          let _ := hvs
          if (Classical.choose (by simpa [hvs] using hvb :
              ∃ a : Fin 3 → Bool, xor3Val a = b ∧
                ∀ (j : Fin 3) (val : Bool), ρ (xor3Var N vk.1 j) = some val → a j = val)) vk.2
          then 1 else 0
    have hx_hi : HalfIntegral x := by
      intro q
      dsimp only [x]
      split
      · exact Or.inr (Or.inl rfl)
      · split_ifs <;> simp
    have hx_agree : AgreeOn x ρ := by
      intro q val hq
      dsimp only [x]
      have hdec := xor3Var_xor3Decode N q
      split
      · rename_i hnone
        have hv := hinv (xor3Decode N q).1
        rw [hnone] at hv
        have hq0 := hv (xor3Decode N q).2
        rw [hdec] at hq0
        rw [hq0] at hq; cases hq
      · rename_i b hsome
        have hspec := Classical.choose_spec (by simpa [hsome] using hinv (xor3Decode N q).1 :
          ∃ a : Fin 3 → Bool, xor3Val a = b ∧
            ∀ (j : Fin 3) (val : Bool), ρ (xor3Var N (xor3Decode N q).1 j) = some val → a j = val)
        have ha := hspec.2 (xor3Decode N q).2 val (by rw [hdec]; exact hq)
        cases val <;> simp [ha]
    have hfrac : ∀ y : Fin (3 * N) → ℚ, HalfIntegral y →
        (∀ v : Fin N, match s.1.2 v with
          | none => 2 ≤ ((List.finRange 3).filter (fun j => decide (y (xor3Var N v j) = (1 : ℚ) / 2))).length
          | some b => ∃ a : Fin 3 → Bool, xor3Val a = b ∧
              ∀ j : Fin 3, y (xor3Var N v j) = if a j then 1 else 0) →
        FracSol (cnfToPolySystem (pebPyr3XOR h (by omega))) y := by
      intro y hy_hi hy_prop
      refine ⟨halfIntegral_inUnitCube hy_hi, ?_⟩
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hl
      have hclause_of_sub : ∀ (sub : Clause (3 * N)),
          (∃ pre post, C = pre ++ sub ++ post) →
          ((∃ lt ∈ sub, (if lt.sign then y lt.var else 1 - y lt.var) = 1) ∨
           2 ≤ (sub.filter (fun lt => decide (y lt.var = (1 : ℚ) / 2))).length) →
          cpHoldsQ (clauseToCPLineq C) y := by
        intro sub ⟨pre, post, hCeq⟩ hcase
        rcases hcase with ⟨lt, hlt, hlt1⟩ | htwo
        · dsimp only [cpHoldsQ]
          have hrhs : ((clauseToCPLineq C).rhs : ℚ) =
              1 - (intSum C (fun l => if l.sign then 0 else 1) : ℚ) := by
            dsimp only [clauseToCPLineq]; rw [Int.cast_sub, Int.cast_one]
          rw [hrhs]
          have hsum := PNP.ChvatalGomoryRankBounds.clauseToCPLineq_lhsQ_add_negs C y
          have hmemC : lt ∈ C := by
            rw [hCeq]
            exact List.mem_append_left _ (List.mem_append_right _ hlt)
          have hnn : ∀ u : Lit (3 * N), (0 : ℚ) ≤ if u.sign then y u.var else 1 - y u.var := by
            intro u
            cases u.sign
            · exact sub_nonneg.mpr (halfIntegral_inUnitCube hy_hi u.var).2
            · exact (halfIntegral_inUnitCube hy_hi u.var).1
          have hge1 : (1 : ℚ) ≤
              PNP.ChvatalGomoryRankCore.ratSum C (fun l => if l.sign then y l.var else 1 - y l.var) := by
            have haux : ∀ (cs : Clause (3 * N)), lt ∈ cs →
                (if lt.sign then y lt.var else 1 - y lt.var) ≤
                  PNP.ChvatalGomoryRankCore.ratSum cs (fun l => if l.sign then y l.var else 1 - y l.var) := by
              intro cs hm
              induction cs with
              | nil => cases hm
              | cons u us ih =>
                  rw [PNP.ChvatalGomoryRankCore.ratSum_cons]
                  rcases List.mem_cons.mp hm with rfl | hus
                  · linarith [PNP.ChvatalGomoryRankCore.ratSum_nonneg_of_forall (l := us) fun w _ => hnn w]
                  · linarith [hnn u, ih hus]
            linarith [haux C hmemC]
          linarith [hsum, hge1]
        · refine clause_holdsQ_of_two_halves C (halfIntegral_inUnitCube hy_hi) ?_
          rw [hCeq, List.filter_append, List.filter_append, List.length_append, List.length_append]
          exact Nat.le_trans htwo (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      have hlit_sat : ∀ (v : Fin N) (pol : Bool) (sub : Clause (3 * N)),
          (if pol then sub ∈ xor3PosClauses N v else sub ∈ xor3NegClauses N v) →
          (s.1.2 v = some pol ∨ s.1.2 v = none) →
          ((∃ lt ∈ sub, (if lt.sign then y lt.var else 1 - y lt.var) = 1) ∨
           2 ≤ (sub.filter (fun lt => decide (y lt.var = (1 : ℚ) / 2))).length) := by
        intro v pol sub hsub hvs
        have hvprop := hy_prop v
        rcases hvs with hsome | hnone
        · rw [hsome] at hvprop
          obtain ⟨a, hax, hay⟩ := hvprop
          left
          have hcheck : ∀ b₀ b₁ b₂ : Bool, xor b₀ (xor b₁ b₂) ≠ pol →
              ∃ lt ∈ xor3Clause N v b₀ b₁ b₂, (if lt.sign then y lt.var else 1 - y lt.var) = 1 := by
            intro b₀ b₁ b₂ hne
            have hdif : a ⟨0, by decide⟩ ≠ b₀ ∨ a ⟨1, by decide⟩ ≠ b₁ ∨ a ⟨2, by decide⟩ ≠ b₂ := by
              by_contra hall
              push Not at hall
              rcases hall with ⟨h0, h1, h2⟩
              dsimp only [xor3Val] at hax
              rw [h0, h1, h2] at hax
              exact hne hax
            rcases hdif with h0 | h1 | h2
            · refine ⟨⟨xor3Var N v ⟨0, by decide⟩, !b₀⟩, by simp [xor3Clause], ?_⟩
              rw [hay ⟨0, by decide⟩]
              cases ha0 : a ⟨0, by decide⟩ <;> cases b₀ <;> simp_all
            · refine ⟨⟨xor3Var N v ⟨1, by decide⟩, !b₁⟩, by simp [xor3Clause], ?_⟩
              rw [hay ⟨1, by decide⟩]
              cases ha1 : a ⟨1, by decide⟩ <;> cases b₁ <;> simp_all
            · refine ⟨⟨xor3Var N v ⟨2, by decide⟩, !b₂⟩, by simp [xor3Clause], ?_⟩
              rw [hay ⟨2, by decide⟩]
              cases ha2 : a ⟨2, by decide⟩ <;> cases b₂ <;> simp_all
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, xor3NegClauses, List.mem_cons,
              List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl <;> exact hcheck _ _ _ (by decide)
          · simp only [↓reduceIte, xor3PosClauses, List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl <;> exact hcheck _ _ _ (by decide)
        · rw [hnone] at hvprop
          right
          have hfilt : ∀ b₀ b₁ b₂ : Bool,
              ((xor3Clause N v b₀ b₁ b₂).filter (fun lt => decide (y lt.var = (1 : ℚ) / 2))).length =
              ((List.finRange 3).filter (fun j => decide (y (xor3Var N v j) = (1 : ℚ) / 2))).length := by
            intro b₀ b₁ b₂
            have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
            rw [hfr3]
            dsimp only [xor3Clause]
            simp only [List.filter_cons, List.filter_nil]
            cases decide (y (xor3Var N v ⟨0, by decide⟩) = (1 : ℚ) / 2) <;>
              cases decide (y (xor3Var N v ⟨1, by decide⟩) = (1 : ℚ) / 2) <;>
              cases decide (y (xor3Var N v ⟨2, by decide⟩) = (1 : ℚ) / 2) <;> rfl
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, xor3NegClauses, List.mem_cons,
              List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl <;> rw [hfilt] <;> exact hvprop
          · simp only [↓reduceIte, xor3PosClauses, List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl <;> rw [hfilt] <;> exact hvprop
      dsimp only [pebPyr3XOR] at hC
      rcases List.mem_append.mp hC with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have hnf := not_clauseFalsified_of_hasDTBool_false s.2 (pebSinkClause h (by omega))
            (PNP.TreeCPDensityCore.pebSinkClause_mem h (by omega))
          have hvs : s.1.2 (pyrIdx h 0 0 (by omega) (le_refl 0)) = some false ∨
              s.1.2 (pyrIdx h 0 0 (by omega) (le_refl 0)) = none := by
            cases hv : s.1.2 (pyrIdx h 0 0 (by omega) (le_refl 0)) with
            | none => exact Or.inr rfl
            | some b =>
                cases b
                · exact Or.inl rfl
                · exfalso; apply hnf
                  simp [clauseFalsifiedBy, pebSinkClause, hv]
          exact hclause_of_sub C ⟨[], [], by simp⟩ (hlit_sat _ false C h1 hvs)
        · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h2
          have hnf := not_clauseFalsified_of_hasDTBool_false s.2 (pebSourceClause h (by omega) c)
            (PNP.TreeCPDensityCore.pebSourceClause_mem h (by omega) c)
          have hvs : s.1.2 (pyrIdx h (h - 1) c.val (by omega) (by omega)) = some true ∨
              s.1.2 (pyrIdx h (h - 1) c.val (by omega) (by omega)) = none := by
            cases hv : s.1.2 (pyrIdx h (h - 1) c.val (by omega) (by omega)) with
            | none => exact Or.inr rfl
            | some b =>
                cases b
                · exfalso; apply hnf
                  simp [clauseFalsifiedBy, pebSourceClause, hv]
                · exact Or.inl rfl
          exact hclause_of_sub C ⟨[], [], by simp⟩ (hlit_sat _ true C hc hvs)
      · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h3
        obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
        dsimp only [xor3PropVertexClauses] at hc
        obtain ⟨c₁, h1, hc1⟩ := List.mem_flatMap.mp hc
        obtain ⟨c₂, h2, hc2⟩ := List.mem_flatMap.mp hc1
        obtain ⟨c₃, h3', rfl⟩ := List.mem_map.mp hc2
        have hnf := not_clauseFalsified_of_hasDTBool_false s.2
          (pebPropClause h r.val c.val (by omega) (by omega))
          (PNP.TreeCPDensityCore.pebPropClause_mem h r.val c.val (by omega) (by omega) (by omega))
        let u := pyrIdx h (r.val + 1) c.val (by omega) (by omega)
        let w := pyrIdx h (r.val + 1) (c.val + 1) (by omega) (by omega)
        let p := pyrIdx h r.val c.val (by omega) (by omega)
        by_cases hu : s.1.2 u = some false ∨ s.1.2 u = none
        · exact hclause_of_sub c₁ ⟨[], c₂ ++ c₃, by simp [List.append_assoc]⟩ (hlit_sat u false c₁ h1 hu)
        · by_cases hw : s.1.2 w = some false ∨ s.1.2 w = none
          · exact hclause_of_sub c₂ ⟨c₁, c₃, by simp [List.append_assoc]⟩ (hlit_sat w false c₂ h2 hw)
          · have hp : s.1.2 p = some true ∨ s.1.2 p = none := by
              have huT : s.1.2 u = some true := by
                cases hvu : s.1.2 u with
                | none => exact False.elim (hu (Or.inr hvu))
                | some b =>
                    cases b with
                    | false => exact False.elim (hu (Or.inl hvu))
                    | true => rfl
              have hwT : s.1.2 w = some true := by
                cases hvw : s.1.2 w with
                | none => exact False.elim (hw (Or.inr hvw))
                | some b =>
                    cases b with
                    | false => exact False.elim (hw (Or.inl hvw))
                    | true => rfl
              cases hvp : s.1.2 p with
              | none => exact Or.inr rfl
              | some b =>
                  cases b
                  · exfalso; apply hnf
                    simp [clauseFalsifiedBy, pebPropClause, u, w, p, huT, hwT, hvp]
                  · exact Or.inl rfl
            exact hclause_of_sub c₃ ⟨c₁ ++ c₂, [], by simp⟩ (hlit_sat p true c₃ h3' hp)
    have hx_prop : ∀ v : Fin N, match s.1.2 v with
        | none => ∀ j : Fin 3, x (xor3Var N v j) = (1 : ℚ) / 2
        | some b => ∃ a : Fin 3 → Bool, xor3Val a = b ∧
            ∀ j : Fin 3, x (xor3Var N v j) = if a j then 1 else 0 := by
      intro v
      have hd : ∀ j : Fin 3, xor3Decode N (xor3Var N v j) = (v, j) := fun j => by
        have hinj := xor3Var_inj (xor3Var_xor3Decode N (xor3Var N v j))
        exact Prod.ext hinj.1 hinj.2
      cases hvs : s.1.2 v with
      | none =>
          intro j
          dsimp only [x]
          rw [hd j]
          dsimp only
          split
          · rfl
          · rename_i _ hsome; rw [hvs] at hsome; cases hsome
      | some b =>
          let a := Classical.choose (by simpa [hvs] using hinv v :
            ∃ a : Fin 3 → Bool, xor3Val a = b ∧
              ∀ (j : Fin 3) (val : Bool), ρ (xor3Var N v j) = some val → a j = val)
          have hspec := Classical.choose_spec (by simpa [hvs] using hinv v :
            ∃ a : Fin 3 → Bool, xor3Val a = b ∧
              ∀ (j : Fin 3) (val : Bool), ρ (xor3Var N v j) = some val → a j = val)
          refine ⟨a, hspec.1, fun j => ?_⟩
          dsimp only [x]
          rw [hd j]
          dsimp only
          split
          · rename_i hnone; rw [hvs] at hnone; cases hnone
          · rename_i b' hsome
            have hb : b' = b := Option.some.inj (hsome.symm.trans hvs)
            subst hb; rfl
    have hx_frac : FracSol (cnfToPolySystem (pebPyr3XOR h (by omega))) x := by
      refine hfrac x hx_hi (fun v => ?_)
      have hv := hx_prop v
      cases hvs : s.1.2 v with
      | none =>
          rw [hvs] at hv
          have hf : (List.finRange 3).filter (fun j => decide (x (xor3Var N v j) = (1 : ℚ) / 2)) =
              List.finRange 3 := List.filter_eq_self.mpr (fun j _ => decide_eq_true (hv j))
          dsimp only; rw [hf, List.length_finRange]; omega
      | some b => rw [hvs] at hv; exact hv
    have hflip_frac : ∀ (q : Fin (3 * N)), x q = (1 : ℚ) / 2 →
        ∀ val : ℚ, (val = 0 ∨ val = 1) →
          FracSol (cnfToPolySystem (pebPyr3XOR h (by omega))) (updatePoint x q val) := by
      intro q hqhalf val hval
      have hy_hi : HalfIntegral (updatePoint x q val) := by
        rcases hval with rfl | rfl
        · exact halfIntegral_update_zero hx_hi q
        · exact halfIntegral_update_one hx_hi q
      refine hfrac (updatePoint x q val) hy_hi (fun v => ?_)
      have hv := hx_prop v
      cases hvs : s.1.2 v with
      | none =>
          rw [hvs] at hv
          have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
          rw [hfr3]
          by_cases huv : v = (xor3Decode N q).1
          · have hne_other : ∀ j : Fin 3, j.val ≠ (xor3Decode N q).2.val →
                updatePoint x q val (xor3Var N v j) = (1 : ℚ) / 2 := by
              intro j hj
              have hqne : xor3Var N v j ≠ q := fun heq => hj (by
                have := xor3Var_inj (heq.trans (xor3Var_xor3Decode N q).symm)
                exact congrArg Fin.val this.2)
              rw [updatePoint_ne x hqne]; exact hv j
            have hlt3 : (xor3Decode N q).2.val < 3 := (xor3Decode N q).2.isLt
            by_cases hj0 : (xor3Decode N q).2.val = 0
            · have h1 := hne_other ⟨1, by decide⟩ (by show 1 ≠ _; omega)
              have h2 := hne_other ⟨2, by decide⟩ (by show 2 ≠ _; omega)
              simp only [List.filter_cons, List.filter_nil, h1, h2, decide_true, ↓reduceIte]
              cases decide (updatePoint x q val (xor3Var N v ⟨0, by decide⟩) = (1 : ℚ) / 2) <;> simp
            · by_cases hj1 : (xor3Decode N q).2.val = 1
              · have h0 := hne_other ⟨0, by decide⟩ (by show 0 ≠ _; omega)
                have h2 := hne_other ⟨2, by decide⟩ (by show 2 ≠ _; omega)
                simp only [List.filter_cons, List.filter_nil, h0, h2, decide_true, ↓reduceIte]
                cases decide (updatePoint x q val (xor3Var N v ⟨1, by decide⟩) = (1 : ℚ) / 2) <;> simp
              · have h0 := hne_other ⟨0, by decide⟩ (by show 0 ≠ _; omega)
                have h1 := hne_other ⟨1, by decide⟩ (by show 1 ≠ _; omega)
                simp only [List.filter_cons, List.filter_nil, h0, h1, decide_true, ↓reduceIte]
                cases decide (updatePoint x q val (xor3Var N v ⟨2, by decide⟩) = (1 : ℚ) / 2) <;> simp
          · have hall : ∀ j : Fin 3, updatePoint x q val (xor3Var N v j) = (1 : ℚ) / 2 := by
              intro j
              have hqne : xor3Var N v j ≠ q := fun heq => huv (xor3Var_inj (heq.trans (xor3Var_xor3Decode N q).symm)).1
              rw [updatePoint_ne x hqne]; exact hv j
            simp [hall]
      | some b =>
          rw [hvs] at hv
          obtain ⟨a, hax, hax_eq⟩ := hv
          refine ⟨a, hax, fun j => ?_⟩
          have hqne : xor3Var N v j ≠ q := by
            intro heq
            rw [← heq, hax_eq j] at hqhalf
            cases hja : a j
            · simp [hja] at hqhalf
            · simp [hja] at hqhalf
          rw [updatePoint_ne x hqne, hax_eq j]
    refine ⟨x, hx_agree, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨prodMomentMat x, halfIntegral_prodMomentMat_psdProtected hx_hi hx_frac
      (fun q hq => ⟨hflip_frac q hq 0 (Or.inl rfl), hflip_frac q hq 1 (Or.inr rfl)⟩)⟩
  step := fun s ρ hinv hpos q hq => by
    let N := tri h
    let v := (xor3Decode N q).1
    let j := (xor3Decode N q).2
    have hqeq : xor3Var N v j = q := xor3Var_xor3Decode N q
    cases hvs : s.1.2 v with
    | some b =>
        have hvb := hinv v
        rw [hvs] at hvb
        obtain ⟨a, ha_xor, ha_ag⟩ := hvb
        have hkeep : ∀ val : Bool, a j = val →
            ∀ u : Fin (tri h),
              match s.1.2 u with
              | none => ∀ j' : Fin 3, assignSet ρ q val (xor3Var N u j') = none
              | some bu => ∃ au : Fin 3 → Bool, xor3Val au = bu ∧
                  ∀ (j' : Fin 3) (val' : Bool),
                    assignSet ρ q val (xor3Var N u j') = some val' → au j' = val' := by
          intro val hval u
          by_cases huv : u = v
          · subst huv; rw [hvs]
            refine ⟨a, ha_xor, fun j' val' hget => ?_⟩
            by_cases hjj : xor3Var N v j' = q
            · rw [hjj] at hget
              simp only [assignSet, ↓reduceIte, Option.some.injEq] at hget
              have hj' : j' = j := (xor3Var_inj (hjj.trans hqeq.symm)).2
              subst hj'; rw [hval, hget]
            · dsimp only [assignSet] at hget
              rw [ite_eq_right_iff.mpr (fun h => False.elim (hjj h))] at hget
              exact ha_ag j' val' hget
          · have hu := hinv u
            have hne : ∀ j' : Fin 3, xor3Var N u j' ≠ q :=
              fun j' heq => huv (xor3Var_inj (heq.trans hqeq.symm)).1
            cases hsu : s.1.2 u with
            | none =>
                rw [hsu] at hu; dsimp only at hu ⊢
                intro j'; simp only [assignSet, hne j', ↓reduceIte]; exact hu j'
            | some bu =>
                rw [hsu] at hu; dsimp only at hu ⊢
                obtain ⟨au, hau_x, hau_ag⟩ := hu
                refine ⟨au, hau_x, fun j' val' hget => ?_⟩
                dsimp only [assignSet] at hget
                rw [ite_eq_right_iff.mpr (fun h => False.elim (hne j' h))] at hget
                exact hau_ag j' val' hget
        cases hval : a j with
        | false => exact Or.inl ⟨s, hkeep false hval, le_refl _⟩
        | true => exact Or.inr (Or.inl ⟨s, hkeep true hval, le_refl _⟩)
    | none =>
        right; right
        let k' := s.1.1 - 1
        have hk : s.1.1 = k' + 1 := by dsimp only [k']; omega
        let b := advBit (pebPyrCNF h (by omega)) s.1.2 k' v
        have hdt' : PNP.TreeCPDensityCore.hasDTBool (pebPyrCNF h (by omega))
            (updatePartial s.1.2 v b) k' = false :=
          advBit_spec (pebPyrCNF h (by omega)) s.1.2 k' v (hk ▸ s.2)
        let s' : { p : Nat × PartialAssign (tri h) //
            PNP.TreeCPDensityCore.hasDTBool (pebPyrCNF h (by omega)) p.2 p.1 = false } :=
          ⟨(k', updatePartial s.1.2 v b), hdt'⟩
        have hmk : ∀ val : Bool,
            ∃ a : Fin 3 → Bool, xor3Val a = b ∧
              ∀ (j' : Fin 3) (val' : Bool),
                assignSet ρ q val (xor3Var N v j') = some val' → a j' = val' := by
          intro val
          have hall_none : ∀ j' : Fin 3, ρ (xor3Var N v j') = none := by
            have hv := hinv v; rw [hvs] at hv; exact hv
          let j2 : Fin 3 := ⟨(j.val + 1) % 3, by omega⟩
          let a : Fin 3 → Bool := fun j' =>
            if j' = j then val else if j' = j2 then xor val b else false
          have hxor_aux : ∀ (j₀ : Fin 3) (v₀ b₀ : Bool),
              xor3Val (fun j' => if j' = j₀ then v₀ else
                if j' = ⟨(j₀.val + 1) % 3, by omega⟩ then xor v₀ b₀ else false) = b₀ := by
            intro j₀ v₀ b₀
            dsimp only [xor3Val]
            fin_cases j₀ <;> cases v₀ <;> cases b₀ <;> simp
          refine ⟨a, hxor_aux j val b, fun j' val' hget => ?_⟩
          by_cases hjj : xor3Var N v j' = q
          · rw [hjj] at hget
            simp only [assignSet, ↓reduceIte, Option.some.injEq] at hget
            have hj' : j' = j := (xor3Var_inj (hjj.trans hqeq.symm)).2
            subst hj'; simp [a, hget]
          · dsimp only [assignSet] at hget
            rw [ite_eq_right_iff.mpr (fun h => False.elim (hjj h)), hall_none j'] at hget
            cases hget
        have hinv_branch : ∀ val : Bool,
            ∀ u : Fin (tri h),
              match s'.1.2 u with
              | none => ∀ j' : Fin 3, assignSet ρ q val (xor3Var N u j') = none
              | some bu => ∃ a : Fin 3 → Bool, xor3Val a = bu ∧
                  ∀ (j' : Fin 3) (val' : Bool),
                    assignSet ρ q val (xor3Var N u j') = some val' → a j' = val' := by
          intro val u
          dsimp only [s', updatePartial]
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte]; exact hmk val
          · simp only [huv, ↓reduceIte]
            have hu := hinv u
            cases hsu : s.1.2 u with
            | none =>
                rw [hsu] at hu; dsimp only at hu ⊢
                intro j'
                have hne : xor3Var N u j' ≠ q := fun heq => huv (xor3Var_inj (heq.trans hqeq.symm)).1
                simp only [assignSet, hne, ↓reduceIte]; exact hu j'
            | some bu =>
                rw [hsu] at hu; dsimp only at hu ⊢
                obtain ⟨au, hau_x, hau_ag⟩ := hu
                refine ⟨au, hau_x, fun j' val' hget => ?_⟩
                have hne : xor3Var N u j' ≠ q := fun heq => huv (xor3Var_inj (heq.trans hqeq.symm)).1
                simp only [assignSet, hne, ↓reduceIte] at hget
                exact hau_ag j' val' hget
        exact ⟨s', s', hinv_branch false, hinv_branch true,
          by dsimp only [s', k']; omega, by dsimp only [s', k']; omega⟩

/-- **Exponential `TreeLSPlusBranchProof 1` Lower Bound on `pebPyr3XOR h`:**
for every `h ≥ 2`, every round-`1` semidefinite branch-and-project refutation
`π : TreeLSPlusBranchProof 1 (pebPyr3XOR h _)` requires at least `2 ^ (h - 2)` leaves and nodes. -/
theorem pebPyr3XOR_treeLSPlusBranch1_exp_lb (h : Nat) (hh : 2 ≤ h)
    (π : TreeLSPlusBranchProof 1 (pebPyr3XOR h (by omega))) :
    2 ^ (h - 2) ≤ π.tree.leaves ∧ 2 ^ (h - 2) ≤ π.tree.size :=
  protectionDelayer_treeLSPlusBranch_exp_lb (pebPyr3XORProtectionDelayer h hh) π

/-- **Unconditional Separation `TreeLSPlusBranch(1) ≰_p DAGRes` on `pebPyr3XOR h`.** -/
theorem treeLSPlusBranch1_cannot_p_simulate_dagRes :
    ¬ PSimulates (treeLSPlusBranchSystem 1) dagResSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨h, hh4, hbig⟩ := exp_beats_poly_cubic c k 1000 200
  obtain ⟨πDag, hπDag⟩ := pebPyr3XOR_dagRes_poly h (by omega)
  obtain ⟨πBr, hπBr⟩ := hsim πDag
  have hlb := (pebPyr3XOR_treeLSPlusBranch1_exp_lb h (by omega) πBr).2
  have hcnf := cnfSize_pebPyr3XOR_le h (by omega)
  have htri_le : tri h ≤ h * h := by
    have : ∀ t : Nat, tri t ≤ t * t := by
      intro t; induction t with | zero => rfl | succ r ih => rw [tri_succ]; nlinarith
    exact this h
  have harg : πDag.size + cnfSize (pebPyr3XOR h (by omega)) + 3 * tri h + 2 ≤ 1000 * (h + 2) ^ 3 + 200 := by
    have hh3 : h * h ≤ (h + 2) ^ 3 := by nlinarith
    have hh2 : h ^ 2 ≤ (h + 2) ^ 3 := by nlinarith
    nlinarith
  have hup := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg k)) hbig
  change πBr.tree.size ≤ c * (πDag.size + cnfSize (pebPyr3XOR h (by omega)) + 3 * tri h + 2) ^ k at hπBr
  have hpow : 2 ^ (h - 3) ≤ 2 ^ (h - 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  omega

/-- **Unconditional Separation `TreeLSPlusBranch(1) ≰_p DAG-LS₊` and Incomparability
`TreeLSPlusBranch(1) ⋈_p DAGRes`:**
round-`1` branch-and-project `LS₊` cannot polynomially simulate `DAGRes`, `DAG-LS₀`, `DAG-LS`, or
`DAG-LS₊` (on `pebPyr3XOR`), while `DAGRes` cannot polynomially simulate `TreeLSPlusBranch(1)`
(on `PHP_n`). -/
theorem treeLSPlusBranch1_dag_separations_and_incomparability :
    (¬ PSimulates (treeLSPlusBranchSystem 1) dagResSystem) ∧
    (¬ PSimulates (treeLSPlusBranchSystem 1) pureLS0DAGSystem) ∧
    (¬ PSimulates (treeLSPlusBranchSystem 1) lsDAGSystem) ∧
    (¬ PSimulates (treeLSPlusBranchSystem 1) lsPlusDAGSystem) ∧
    (¬ PSimulates dagResSystem (treeLSPlusBranchSystem 1)) := by
  have h1 := treeLSPlusBranch1_cannot_p_simulate_dagRes
  have h2 : ¬ PSimulates (treeLSPlusBranchSystem 1) pureLS0DAGSystem := fun h =>
    h1 (pSimulates_trans h dagRes_embeds_in_pureLS0DAG)
  have h3 : ¬ PSimulates (treeLSPlusBranchSystem 1) lsDAGSystem := fun h =>
    h2 (pSimulates_trans h pureLS0DAG_embeds_in_lsDAG)
  have h4 : ¬ PSimulates (treeLSPlusBranchSystem 1) lsPlusDAGSystem := fun h =>
    h3 (pSimulates_trans h lsDAG_embeds_in_lsPlusDAG)
  exact ⟨h1, h2, h3, h4, dagRes_cannot_p_simulate_treeLSPlusBranch1⟩

/-! ## Section 4: Unconditional Tree-Like `LS`/`LS₊` Integrality Gaps (`MAX-k-XOR` & Vertex Cover) -/

/-- Count of `false` coordinates of a Boolean vector `v : Fin m → Bool`. -/
private def zeroCount {m : Nat} (v : Fin m → Bool) : Nat :=
  ((List.finRange m).filter (fun i => v i == false)).length

private theorem sum_pow5_zeroCount :
    ∀ m : Nat, ∑ v : Fin m → Bool, 5 ^ (zeroCount v) = 6 ^ m
  | 0 => by
      have huniq : ∀ v : Fin 0 → Bool, zeroCount v = 0 := fun _ => rfl
      simp [huniq]
  | m + 1 => by
      let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨b, g⟩ => Prod.ext (by simp) (funext fun i => by simp)
          right_inv := fun f => funext fun i => Fin.cases (by simp) (fun j => by simp) i }
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      have hzc : ∀ (b : Bool) (g : Fin m → Bool),
          zeroCount (Fin.cons (α := fun _ => Bool) b g) = (if b == false then 1 else 0) + zeroCount g := by
        intro b g
        dsimp only [zeroCount]
        rw [List.finRange_succ, List.filter_cons, List.filter_map]
        have hmap : ((List.finRange m).filter
            ((fun i : Fin (m + 1) => Fin.cons (α := fun _ => Bool) b g i == false) ∘ Fin.succ)).length =
            ((List.finRange m).filter (fun x : Fin m => g x == false)).length :=
          congrArg List.length (List.filter_congr fun x _ => by simp)
        cases b
        · simp only [Fin.cons_zero, beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_map, hmap]; omega
        · have htf' : (true == false) = false := rfl
          simp only [Fin.cons_zero, htf', Bool.false_eq_true, ↓reduceIte, List.length_map, hmap]; omega
      simp only [e, Equiv.coe_fn_mk, hzc]
      rw [Fintype.sum_bool]
      have htf : ((true == false) = true) = False := by decide
      have hff : ((false == false) = true) = True := by decide
      simp only [htf, hff, ↓reduceIte]
      have h1 : ∑ g : Fin m → Bool, 5 ^ (1 + zeroCount g) =
          5 * ∑ g : Fin m → Bool, 5 ^ zeroCount g := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have h0 : ∑ g : Fin m → Bool, 5 ^ (0 + zeroCount g) =
          ∑ g : Fin m → Bool, 5 ^ zeroCount g := by
        refine Finset.sum_congr rfl fun g _ => by rw [Nat.zero_add]
      rw [h1, h0, sum_pow5_zeroCount m, Nat.pow_succ]
      ring

private theorem zeroCount_err_eq_satCount {m n : Nat} (M : F2Matrix m n) (a : Fin n → Bool)
    (b : Fin m → Bool) :
    zeroCount (fun i => xor (f2Dot (M i) a) (b i)) = satCountF2 M b a := by
  dsimp only [zeroCount, satCountF2, f2MatVec]
  congr 1
  refine List.filter_congr fun i _ => ?_
  cases f2Dot (M i) a <;> cases b i <;> rfl

/-- **Elementary Hard Right-Hand-Side Existence for `2n × n` `𝔽₂` Systems (`exists_hard_rhs_f2`):**
for every `n ≥ 1` and every matrix `M : F2Matrix (2 * n) n`, there exists `b : Fin (2 * n) → Bool`
such that every Boolean assignment `a : Fin n → Bool` satisfies at most `2 * n - n / 6` equations
(`satCountF2 M b a ≤ 2 * n - n / 6`, and in particular `f2LinearSystemCNF M b` is unsatisfiable). -/
theorem exists_hard_rhs_f2 {n : Nat} (hn : 1 ≤ n) (M : F2Matrix (2 * n) n) :
    ∃ b : Fin (2 * n) → Bool,
      (∀ a : Fin n → Bool, satCountF2 M b a ≤ 2 * n - n / 6) ∧
      (∀ a : Fin n → Bool, f2MatVec M a ≠ b) := by
  let t := n / 6
  let bad : (Fin n → Bool) → Finset (Fin (2 * n) → Bool) :=
    fun a => Finset.univ.filter (fun b => unsatCountF2 M b a ≤ t)
  have hbad_card : ∀ a : Fin n → Bool, 5 ^ (2 * n - t) * (bad a).card ≤ 6 ^ (2 * n) := by
    intro a
    let e : (Fin (2 * n) → Bool) ≃ (Fin (2 * n) → Bool) :=
      { toFun := fun b i => xor (f2Dot (M i) a) (b i)
        invFun := fun v i => xor (f2Dot (M i) a) (v i)
        left_inv := fun b => funext fun i => by dsimp only; cases f2Dot (M i) a <;> cases b i <;> rfl
        right_inv := fun v => funext fun i => by dsimp only; cases f2Dot (M i) a <;> cases v i <;> rfl }
    have hsum_all : ∑ b : Fin (2 * n) → Bool, 5 ^ (satCountF2 M b a) = 6 ^ (2 * n) := by
      have hrew : (∑ b : Fin (2 * n) → Bool, 5 ^ (satCountF2 M b a)) =
          ∑ b : Fin (2 * n) → Bool, 5 ^ (zeroCount (e b)) :=
        Finset.sum_congr rfl fun b _ => by dsimp only [e, Equiv.coe_fn_mk]; rw [zeroCount_err_eq_satCount]
      rw [hrew, Equiv.sum_comp e (fun v => 5 ^ zeroCount v), sum_pow5_zeroCount (2 * n)]
    have hle_sub : ∑ b ∈ bad a, 5 ^ (2 * n - t) ≤ ∑ b ∈ bad a, 5 ^ (satCountF2 M b a) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hmem : unsatCountF2 M b a ≤ t := (Finset.mem_filter.mp hb).2
      have hadd := satCountF2_add_unsatCountF2 M b a
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 5) (by omega)
    have hsub_all : ∑ b ∈ bad a, 5 ^ (satCountF2 M b a) ≤ ∑ b : Fin (2 * n) → Bool, 5 ^ (satCountF2 M b a) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hconst : ∑ _b ∈ bad a, 5 ^ (2 * n - t) = (bad a).card * 5 ^ (2 * n - t) := by simp
    rw [Nat.mul_comm, ← hconst]
    exact Nat.le_trans hle_sub (Nat.le_trans hsub_all (le_of_eq hsum_all))
  let allBad : Finset (Fin (2 * n) → Bool) := Finset.univ.biUnion bad
  have hall_le : 5 ^ (2 * n - t) * allBad.card ≤ 2 ^ n * 6 ^ (2 * n) := by
    have hbi : allBad.card ≤ ∑ a : Fin n → Bool, (bad a).card := Finset.card_biUnion_le
    calc 5 ^ (2 * n - t) * allBad.card
        ≤ 5 ^ (2 * n - t) * ∑ a : Fin n → Bool, (bad a).card := Nat.mul_le_mul_left _ hbi
      _ = ∑ a : Fin n → Bool, 5 ^ (2 * n - t) * (bad a).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _a : Fin n → Bool, 6 ^ (2 * n) := Finset.sum_le_sum fun a _ => hbad_card a
      _ = 2 ^ n * 6 ^ (2 * n) := by simp [Fintype.card_fun]
  have hstrict : 2 ^ n * 6 ^ (2 * n) < 5 ^ (2 * n - t) * 2 ^ (2 * n) := by
    have hpow6_lt : (2 ^ n * 6 ^ (2 * n)) ^ 6 < (5 ^ (2 * n - t) * 2 ^ (2 * n)) ^ 6 := by
      have hlhs : (2 ^ n * 6 ^ (2 * n)) ^ 6 = 139314069504 ^ n := by
        have h72 : 2 ^ n * 6 ^ (2 * n) = 72 ^ n := by
          rw [Nat.pow_mul, ← Nat.mul_pow]
        rw [h72, ← Nat.pow_mul, Nat.mul_comm n 6, Nat.pow_mul]
      have h11 : n * 11 ≤ (2 * n - t) * 6 := by dsimp only [t]; omega
      have hrhs : 200000000000 ^ n ≤ (5 ^ (2 * n - t) * 2 ^ (2 * n)) ^ 6 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        have h5 : (5 ^ 11) ^ n ≤ 5 ^ ((2 * n - t) * 6) := by
          rw [← Nat.pow_mul, Nat.mul_comm 11 n]
          exact Nat.pow_le_pow_right (by decide : 1 ≤ 5) h11
        have h2 : (4 ^ 6) ^ n = 2 ^ (2 * n * 6) := by
          rw [← Nat.pow_mul]
          have : (4 : Nat) = 2 ^ 2 := rfl
          rw [this, ← Nat.pow_mul]; congr 1; ring
        have h200 : (200000000000 : Nat) = 5 ^ 11 * 4 ^ 6 := by decide
        rw [h200, Nat.mul_pow, h2]
        exact Nat.mul_le_mul_right _ h5
      have hbase : 139314069504 ^ n < 200000000000 ^ n :=
        Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    by_contra hge
    have hle : 5 ^ (2 * n - t) * 2 ^ (2 * n) ≤ 2 ^ n * 6 ^ (2 * n) := Nat.le_of_not_lt hge
    have h6 := Nat.pow_le_pow_left hle 6
    omega
  have hall_lt : allBad.card < (Finset.univ : Finset (Fin (2 * n) → Bool)).card := by
    have huniv : (Finset.univ : Finset (Fin (2 * n) → Bool)).card = 2 ^ (2 * n) := by
      simp [Fintype.card_fun]
    rw [huniv]
    have hmul : 5 ^ (2 * n - t) * allBad.card < 5 ^ (2 * n - t) * 2 ^ (2 * n) :=
      Nat.lt_of_le_of_lt hall_le hstrict
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hex : ∃ b : Fin (2 * n) → Bool, b ∉ allBad := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (Fin (2 * n) → Bool)) ⊆ allBad := fun b _ => hnone b
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨b, hb_nin⟩ := hex
  refine ⟨b, fun a => ?_, fun a heq => ?_⟩
  · have hnot : ¬ (unsatCountF2 M b a ≤ t) := by
      intro hle
      exact hb_nin (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle⟩⟩)
    have hadd := satCountF2_add_unsatCountF2 M b a
    dsimp only [t] at hnot; omega
  · have hnot : ¬ (unsatCountF2 M b a ≤ t) := by
      intro hle
      exact hb_nin (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle⟩⟩)
    have hzero : unsatCountF2 M b a = 0 := by
      dsimp only [unsatCountF2]
      have hnil : (List.finRange (2 * n)).filter (fun i => f2MatVec M a i != b i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _
        have hi : f2MatVec M a i = b i := congrFun heq i
        simp [hi]
      rw [hnil]; rfl
    omega

/-- **Unconditional `12 / 11` `MAX-8-XOR` Tree-Like `LS₊` Integrality Gap (`n ≥ 48320`):**
on the explicit `8`-uniform expander matrix `explicitExpanderMat n`, there exists a right-hand
side `b : Fin (2 * n) → Bool` such that:
1. every integral assignment satisfies at most `2 * n - n / 6` of the `2 * n` equations;
2. for every `r ≤ n / 2416`, `LSPlusMatPolytope r` remains nonempty (fractionally satisfying all
   `2 * n` equations simultaneously, ratio `≥ 12 / 11` against the integral optimum);
3. every `TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)` requires at least
   `2 ^ (n / 4832)` leaves and nodes. -/
theorem expander_max8xor_treeLSPlus_integrality_gap (n : Nat) (hn : 48320 ≤ n) :
    ∃ b : Fin (2 * n) → Bool,
      (∀ a : Fin n → Bool, satCountF2 (explicitExpanderMat n) b a ≤ 2 * n - n / 6) ∧
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      (∀ r : Nat, r ≤ n / 2416 →
        (∃ x : Fin n → ℚ,
          LSPlusMatPolytope r (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b)) x) ∧
        (∀ π : TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / 4832) ≤ π.tree.leaves ∧ 2 ^ (n / 4832) ≤ π.tree.size)) := by
  obtain ⟨b, hmax, hunsat⟩ := exists_hard_rhs_f2 (by omega) (explicitExpanderMat n)
  refine ⟨b, hmax, ?_, fun r hr => ?_⟩
  · intro a
    by_cases hsat : (f2LinearSystemCNF (explicitExpanderMat n) b).eval a = true
    · exfalso
      have hlin : f2MatVec (explicitExpanderMat n) a = b := by
        funext i
        have hrow : (parityClausesAux (f2RowSupp (explicitExpanderMat n) i) (b i)).eval a = true := by
          refine List.all_eq_true.mpr fun cl hcl => (List.all_eq_true.mp hsat) cl ?_
          dsimp only [f2LinearSystemCNF]
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hcl⟩
        rw [parityClausesAux_eval] at hrow
        have hdot : xorList a (f2RowSupp (explicitExpanderMat n) i) = f2Dot (explicitExpanderMat n i) a := by
          dsimp only [f2RowSupp, f2Dot]
          have hgen : ∀ (xs : List (Fin n)) (acc : Bool),
              xor acc (xorList a (xs.filter fun j => explicitExpanderMat n i j)) =
              xs.foldl (fun acc' j => xor acc' (explicitExpanderMat n i j && a j)) acc := by
            intro xs
            induction xs with
            | nil => intro acc; simp [xorList]
            | cons j js ih =>
                intro acc
                simp only [List.filter_cons, List.foldl_cons]
                cases explicitExpanderMat n i j
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
                  exact ih acc
                · simp only [↓reduceIte, Bool.true_and, xorList]
                  rw [← ih (xor acc (a j))]
                  cases acc <;> cases a j <;>
                    cases xorList a (js.filter fun j => explicitExpanderMat n i j) <;> rfl
          simpa using hgen (List.finRange n) false
        rw [hdot] at hrow
        exact beq_iff_eq.mp hrow
      exact hunsat a hlin
    · exact Bool.eq_false_iff.mpr hsat
  · refine ⟨?_, fun π => explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb n r hn hr b π⟩
    have hsurv := (explicitExpander_treeLSPlus_round_lb n (by omega) b).1
    exact hsurv r (by omega)

/-- **Unconditional Tree-Like `LS₊` Vertex Cover Integrality Gap (`1 + 1 / 1530`, `n ≥ 100000`):**
on the `256 * n`-vertex FGLSS graph `G := fglssGraph (explicitExpanderMat n) b`:
1. `N = 256 * n` vertices;
2. every integral vertex cover `C` satisfies `254 * n + n / 6 ≤ C.card` (with
   `1531 * (254 * n) ≤ 1530 * (254 * n + n / 6)`, i.e. constant gap `≥ 1 + 1 / 1530`);
3. for every `r ≤ n / 40000` and every rational bound `B > 254 * n` (including the true integral
   optimum `254 * n + n / 6`), every `LSBranchOptProof r false (vcEdgeCNF G) (fun _ => 1) B`
   requires at least `2 ^ (n / 40000)` leaves and nodes. -/
theorem expander_fglss_vc_treeLSPlus_integrality_gap (n : Nat) (hn : 100000 ≤ n) :
    ∃ b : Fin (2 * n) → Bool,
      let M := explicitExpanderMat n
      let G := fglssGraph M b
      (fglssVerts M b).length = 256 * n ∧
      (∀ C : Finset (Fin (fglssVerts M b).length),
        IsVertexCoverSet G C → 254 * n + n / 6 ≤ C.card) ∧
      1531 * (254 * n) ≤ 1530 * (254 * n + n / 6) ∧
      (∀ (r : Nat) (_hr : r ≤ n / 40000) (B : ℚ), ((254 * n : Nat) : ℚ) < B →
        ∀ π : LSBranchOptProof r false (vcEdgeCNF G) (fun _ => 1) B,
          2 ^ (n / 40000) ≤ π.tree.leaves ∧ 2 ^ (n / 40000) ≤ π.tree.size) := by
  obtain ⟨b, hmax, _⟩ := exists_hard_rhs_f2 (by omega) (explicitExpanderMat n)
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · have hunif : ∀ i : Fin (2 * n), (f2RowSupp (explicitExpanderMat n) i).length = 8 :=
      explicitExpanderMat_exactRowWeight n (by omega)
    have hlen := fglssVerts_length_uniform (explicitExpanderMat n) b (by decide : 1 ≤ 8) hunif
    rw [hlen]; omega
  · intro C hC
    have hunif : ∀ i : Fin (2 * n), (f2RowSupp (explicitExpanderMat n) i).length = 8 :=
      explicitExpanderMat_exactRowWeight n (by omega)
    have hlen : (fglssVerts (explicitExpanderMat n) b).length = 256 * n := by
      have h := fglssVerts_length_uniform (explicitExpanderMat n) b (by decide : 1 ≤ 8) hunif
      rw [h]; omega
    have hlb := fglss_vertexCover_lb (explicitExpanderMat n) b hmax C hC
    omega
  · omega
  · intro r hr B hB π
    have hunif : ∀ i : Fin (2 * n), (f2RowSupp (explicitExpanderMat n) i).length = 8 :=
      explicitExpanderMat_exactRowWeight n (by omega)
    have hlen := fglssVerts_length_uniform (explicitExpanderMat n) b (by decide : 1 ≤ 8) hunif
    have hB' : ((fglssVerts (explicitExpanderMat n) b).length : ℚ) - ((2 * n : Nat) : ℚ) < B := by
      have hnat : (fglssVerts (explicitExpanderMat n) b).length = 256 * n := by rw [hlen]; omega
      rw [hnat]
      push_cast at hB ⊢
      linarith
    have hraw := fglss_treeLSPlusBranch_vc_gap_lb (explicitExpanderMat n) b (by decide : 1 ≤ 8)
      (explicitExpanderMat_rowWeight_le_8 n (by omega))
      (explicitExpander_sos_pseudoExpectation n (by omega) b) B hB' π
    have hexp : n / 40000 ≤ ((2 * ((n / 604 - 1) / 2) - 16) - 8 * (2 * r + 4)) / (2 * 8) := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
    exact ⟨Nat.le_trans hpow hraw.1, Nat.le_trans hpow hraw.2⟩

/-- **Pitassi–Segerlind Exact `7 / 6 - ε / 3` Vertex Cover & `2 - ε` `MAX-3-XOR` Transfer Theorem:**
for any `3`-uniform `𝔽₂` system `M : F2Matrix m n`, `b : Fin m → Bool` admitting a degree-`D`
`SoSPseudoExpectation D (f2LinearSystemCNF M b)` and integral `MAX-3-XOR` bound `satCountF2 M b a ≤ K`:
1. the FGLSS Vertex Cover graph `fglssGraph M b` has exact vertex count `4 * m`;
2. every integral vertex cover `C` has size at least `4 * m - K` (so `K ≤ (1/2 + ε) m` gives
   integral cover `≥ (7/2 - ε) m` vs fractional cover `3 * m`, exact ratio `7 / 6 - ε / 3`);
3. for every `r` and every `B > 3 * m`, every `LSBranchOptProof r false (vcEdgeCNF (fglssGraph M b)) (fun _ => 1) B`
   requires at least `2 ^ ((D - 3 * (2 * r + 4)) / 6)` leaves and nodes. -/
theorem pitassi_segerlind_7_6_vc_and_2_max3xor_transfer {m n D K : Nat}
    (M : F2Matrix m n) (b : Fin m → Bool)
    (hunif3 : ∀ i : Fin m, (f2RowSupp M i).length = 3)
    (E : SoSPseudoExpectation D (f2LinearSystemCNF M b))
    (hmax : ∀ a : Fin n → Bool, satCountF2 M b a ≤ K) :
    (fglssVerts M b).length = 4 * m ∧
    (∀ C : Finset (Fin (fglssVerts M b).length),
      IsVertexCoverSet (fglssGraph M b) C → 4 * m - K ≤ C.card) ∧
    (∀ (r : Nat) (B : ℚ), (3 * (m : ℚ)) < B →
      ∀ π : LSBranchOptProof r false (vcEdgeCNF (fglssGraph M b)) (fun _ => 1) B,
        2 ^ ((D - 3 * (2 * r + 4)) / 6) ≤ π.tree.leaves ∧
        2 ^ ((D - 3 * (2 * r + 4)) / 6) ≤ π.tree.size) := by
  have hlen : (fglssVerts M b).length = 4 * m := by
    have h := fglssVerts_length_uniform M b (by decide : 1 ≤ 3) hunif3
    rw [h]; ring
  refine ⟨hlen, fun C hC => ?_, fun r B hB π => ?_⟩
  · have hlb := fglss_vertexCover_lb M b hmax C hC
    omega
  · have hB' : ((fglssVerts M b).length : ℚ) - (m : ℚ) < B := by
      rw [hlen]; push_cast; linarith
    exact fglss_treeLSPlusBranch_vc_gap_lb M b (by decide : 1 ≤ 3)
      (fun i => le_of_eq (hunif3 i)) E B hB' π

/-! ### Complete Graph `K_n` Linear `LS` Vertex Cover Gap (`2 - 2 / n` at `r = 0`, `n - 2` Rounds) -/

/-- Complete graph `K_n` as a `SimpleGraphSpec n`. -/
def completeGraphSpec (n : Nat) : SimpleGraphSpec n where
  adj := fun u v => u != v
  symm := fun u v => by
    by_cases h : u = v
    · subst h; rfl
    · simp [bne, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  irrefl := fun u => bne_self_eq_false u

/-- Complement map `x ↦ (1 - x)` on `[0, 1]^n`. -/
private def complPt {n : Nat} (x : Fin n → ℚ) : Fin n → ℚ := fun i => 1 - x i

/-- Complement protection matrix transforming a protection witness for `K` into one for
`complSet K := { y | K (1 - y) }`. -/
private def complMat {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ) :
    Fin (n + 1) → Fin (n + 1) → ℚ :=
  fun r c =>
    Fin.cases
      (Fin.cases (Y 0 0) (fun j => Y 0 0 - Y 0 j.succ) c)
      (fun i => Fin.cases (Y 0 0 - Y i.succ 0)
        (fun j => Y 0 0 - Y i.succ 0 - Y 0 j.succ + Y i.succ j.succ) c)
      r

private theorem lsProtected_compl {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {x : Fin n → ℚ}
    (hY : LSProtected K Y x) :
    LSProtected (fun y => K (complPt y)) (complMat Y) (complPt x) := by
  have hsym := hY.symm
  have h00 := hY.norm_zero
  have hdiag := hY.diag_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c
    refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) c
    · rfl
    · simp [complMat, hsym 0 j.succ]
    · simp [complMat, hsym i.succ 0]
    · simp only [complMat, Fin.cases_succ]; rw [hsym i.succ j.succ, hsym i.succ 0, hsym 0 j.succ]; ring
  · simp [complMat, h00]
  · intro i
    have hi := hdiag i
    refine ⟨?_, ?_, ?_⟩
    · simp [complMat, h00, hi.1, complPt]
    · simp [complMat, h00, hi.2.1, complPt]
    · simp only [complMat, Fin.cases_zero, Fin.cases_succ, h00, hi.1, hi.2.1, hi.2.2, complPt]; ring
  · refine ⟨by simp [complMat, h00], fun i => ?_, fun _ => ?_⟩
    · simp only [complMat, Fin.cases_zero, Fin.cases_succ, h00, (hdiag i).2.1]
      have hcube := (lsProtected_mem_base hY).2 i
      constructor <;> linarith
    · have heq : (fun i : Fin n => complMat Y i.succ 0 / complMat Y 0 0) = complPt x := by
        funext i; simp [complMat, h00, (hdiag i).2.1, complPt]
      rw [heq]
      dsimp only
      have hinv : complPt (complPt x) = x := funext fun i => by dsimp only [complPt]; ring
      rw [hinv]
      exact (lsProtected_mem_base hY).1
  · intro j
    have hcn := hY.col_neg j
    have h0j : complMat Y 0 j.succ = 1 - Y 0 j.succ := by simp [complMat, h00]
    refine ⟨by rw [h0j]; exact hcn.1, fun i => ?_, fun hpos => ?_⟩
    · dsimp only
      have hij : complMat Y i.succ j.succ = (1 - Y 0 j.succ) - (Y i.succ 0 - Y i.succ j.succ) := by
        simp only [complMat, Fin.cases_succ, h00]; ring
      rw [hij, h0j]
      have hbi := hcn.2.1 i
      constructor <;> linarith
    · rw [h0j] at hpos
      have hcol := hcn.2.2 hpos
      have heq : complPt (fun i : Fin n => complMat Y i.succ j.succ / complMat Y 0 j.succ) =
          (fun i : Fin n => (Y i.succ 0 - Y i.succ j.succ) / (1 - Y 0 j.succ)) := by
        funext i
        dsimp only [complPt]
        have hij : complMat Y i.succ j.succ = (1 - Y 0 j.succ) - (Y i.succ 0 - Y i.succ j.succ) := by
          simp only [complMat, Fin.cases_succ, h00]; ring
        rw [hij, h0j]
        have hne : (1 : ℚ) - Y 0 j.succ ≠ 0 := ne_of_gt hpos
        field_simp [hne]; ring
      dsimp only; rw [heq]; exact hcol
  · intro j
    have hcp := hY.col_pos j
    have h0j : 1 - complMat Y 0 j.succ = Y 0 j.succ := by simp [complMat, h00]
    refine ⟨by rw [h0j]; exact hcp.1, fun i => ?_, fun hpos => ?_⟩
    · dsimp only
      have hij : complMat Y i.succ 0 - complMat Y i.succ j.succ = Y 0 j.succ - Y i.succ j.succ := by
        simp only [complMat, Fin.cases_zero, Fin.cases_succ, h00]; ring
      rw [hij, h0j]
      have hbi := hcp.2.1 i
      constructor <;> linarith
    · rw [h0j] at hpos
      have hcol := hcp.2.2 hpos
      have heq : complPt (fun i : Fin n => (complMat Y i.succ 0 - complMat Y i.succ j.succ) /
            (1 - complMat Y 0 j.succ)) =
          (fun i : Fin n => Y i.succ j.succ / Y 0 j.succ) := by
        funext i
        dsimp only [complPt]
        have hij : complMat Y i.succ 0 - complMat Y i.succ j.succ = Y 0 j.succ - Y i.succ j.succ := by
          simp only [complMat, Fin.cases_zero, Fin.cases_succ, h00]; ring
        rw [hij, h0j]
        have hne : Y 0 j.succ ≠ 0 := ne_of_gt hpos
        field_simp [hne]; ring
      dsimp only; rw [heq]; exact hcol

private theorem cpLhsQ_pairExclusion_eq {n : Nat} (u v : Fin n) (x : Fin n → ℚ) :
    cpLhsQ (pairExclusion u v) x = -x u - x v := by
  dsimp only [cpLhsQ, pairExclusion]
  have hsplit : PNP.ChvatalGomoryRankCore.ratSum (List.finRange n)
      (fun w => (((if w == u then (-1 : Int) else 0) + (if w == v then -1 else 0) : Int) : ℚ) * x w) =
      PNP.ChvatalGomoryRankCore.ratSum (List.finRange n) (fun w => if w = u then -x u else 0) +
      PNP.ChvatalGomoryRankCore.ratSum (List.finRange n) (fun w => if w = v then -x v else 0) := by
    rw [← PNP.ChvatalGomoryRankCore.ratSum_add]
    refine PNP.ChvatalGomoryRankCore.ratSum_congr fun w _ => ?_
    by_cases hu : w = u
    · subst hu
      by_cases hv : w = v
      · subst hv; simp; ring
      · simp [hv, beq_false_of_ne hv]
    · by_cases hv : w = v
      · subst hv; simp [hu, beq_false_of_ne hu]
      · simp [hu, hv, beq_false_of_ne hu, beq_false_of_ne hv]
  have h1 := PNP.ChvatalGomoryRankCore.ratSum_single_of_nodup (f := fun w => if w = u then -x u else 0)
    (List.nodup_finRange n) (List.mem_finRange u) (fun w _ hw => ite_eq_right_iff.mpr (fun h => False.elim (hw h)))
  have h2 := PNP.ChvatalGomoryRankCore.ratSum_single_of_nodup (f := fun w => if w = v then -x v else 0)
    (List.nodup_finRange n) (List.mem_finRange v) (fun w _ hw => ite_eq_right_iff.mpr (fun h => False.elim (hw h)))
  simp only [↓reduceIte] at h1 h2
  rw [hsplit, h1, h2]
  ring

private theorem clique_to_vc_lsPolytope {n : Nat} :
    ∀ (r : Nat) (x : Fin n → ℚ),
      LSPolytope r (cliquePolytope n) x →
      LSPolytope r (cnfToPolySystem (vcEdgeCNF (completeGraphSpec n))) (complPt x)
  | 0, x, hx => by
      refine ⟨fun i => ⟨sub_nonneg.mpr (hx.1 i).2, by dsimp only [complPt]; linarith [(hx.1 i).1]⟩, ?_⟩
      intro l hl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      dsimp only [vcEdgeCNF] at hc
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have huv_ne : u ≠ v := by
        have h := (List.mem_filter.mp hv).2
        simp only [completeGraphSpec, bne_iff_ne] at h
        exact h
      have hxy : -x u - x v ≥ -1 := by
        rcases Nat.lt_or_gt_of_ne (fun h => huv_ne (Fin.ext h)) with hlt | hgt
        · have hpe : pairExclusion u v ∈ cliquePolytope n := by
            dsimp only [cliquePolytope]
            exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
              List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hlt⟩, rfl⟩⟩
          have hhold := hx.2 (pairExclusion u v) hpe
          dsimp only [cpHoldsQ] at hhold; rw [cpLhsQ_pairExclusion_eq] at hhold
          dsimp only [pairExclusion] at hhold; push_cast at hhold; linarith
        · have hpe : pairExclusion v u ∈ cliquePolytope n := by
            dsimp only [cliquePolytope]
            exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
              List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hgt⟩, rfl⟩⟩
          have hhold := hx.2 (pairExclusion v u) hpe
          dsimp only [cpHoldsQ] at hhold; rw [cpLhsQ_pairExclusion_eq] at hhold
          dsimp only [pairExclusion] at hhold; push_cast at hhold; linarith
      dsimp only [cpHoldsQ]
      have hsum := PNP.ChvatalGomoryRankBounds.clauseToCPLineq_lhsQ_add_negs [⟨u, true⟩, ⟨v, true⟩] (complPt x)
      have hneg0 : intSum ([⟨u, true⟩, ⟨v, true⟩] : Clause n) (fun l => if l.sign then 0 else 1) = 0 := by
        simp [intSum_cons, intSum_nil]
      have hrhs1 : ((clauseToCPLineq ([⟨u, true⟩, ⟨v, true⟩] : Clause n)).rhs : ℚ) = 1 := by
        dsimp only [clauseToCPLineq]; rw [hneg0]; norm_num
      rw [hrhs1]
      rw [hneg0] at hsum
      simp only [PNP.ChvatalGomoryRankCore.ratSum_cons, PNP.ChvatalGomoryRankCore.ratSum_nil,
        ↓reduceIte, add_zero, Int.cast_zero] at hsum
      dsimp only [complPt] at hsum
      linarith
  | r + 1, x, ⟨Y, hY⟩ => by
      have hprot := lsProtected_compl hY
      refine ⟨complMat Y, ⟨hprot.symm, hprot.norm_zero, hprot.diag_eq, ?_, ?_, ?_⟩⟩
      · refine ⟨hprot.col_zero.1, hprot.col_zero.2.1, fun h => ?_⟩
        have hstep := clique_to_vc_lsPolytope r _ (hprot.col_zero.2.2 h)
        have hinv : complPt (complPt (fun i : Fin n => complMat Y i.succ 0 / complMat Y 0 0)) =
            (fun i : Fin n => complMat Y i.succ 0 / complMat Y 0 0) :=
          funext fun i => by dsimp only [complPt]; ring
        rwa [hinv] at hstep
      · intro j
        refine ⟨(hprot.col_pos j).1, (hprot.col_pos j).2.1, fun h => ?_⟩
        have hstep := clique_to_vc_lsPolytope r _ ((hprot.col_pos j).2.2 h)
        have hinv : complPt (complPt (fun i : Fin n => complMat Y i.succ j.succ / complMat Y 0 j.succ)) =
            (fun i : Fin n => complMat Y i.succ j.succ / complMat Y 0 j.succ) :=
          funext fun i => by dsimp only [complPt]; ring
        rwa [hinv] at hstep
      · intro j
        refine ⟨(hprot.col_neg j).1, (hprot.col_neg j).2.1, fun h => ?_⟩
        have hstep := clique_to_vc_lsPolytope r _ ((hprot.col_neg j).2.2 h)
        have hinv : complPt (complPt (fun i : Fin n =>
              (complMat Y i.succ 0 - complMat Y i.succ j.succ) / (1 - complMat Y 0 j.succ))) =
            (fun i : Fin n =>
              (complMat Y i.succ 0 - complMat Y i.succ j.succ) / (1 - complMat Y 0 j.succ)) :=
          funext fun i => by dsimp only [complPt]; ring
        rwa [hinv] at hstep

/-- **Complete Graph `K_n` Linear `LS` Vertex Cover Gap (`2 - 2 / n` LP Gap & `n - 2` Rounds):**
on `completeGraphSpec n`:
1. every integral vertex cover `C` satisfies `n - 1 ≤ C.card`;
2. for every `r : Nat`, the uniform point `y_u = 1 - 1 / (r + 2)` survives `r` rounds of linear
   `LS` (`LSPolytope r (cnfToPolySystem (vcEdgeCNF (completeGraphSpec n))) y`) with fractional
   cover value `n * (1 - 1 / (r + 2))` (`= n / 2` at `r = 0`, exact `2 - 2 / n` gap, and strictly
   below `n - 1` for all `r + 2 < n`). -/
theorem completeGraph_linear_ls_vc_gap (n : Nat) :
    (∀ C : Finset (Fin n), IsVertexCoverSet (completeGraphSpec n) C → n - 1 ≤ C.card) ∧
    (∀ r : Nat,
      let y : Fin n → ℚ := fun _ => 1 - 1 / ((r + 2 : Nat) : ℚ)
      LSPolytope r (cnfToPolySystem (vcEdgeCNF (completeGraphSpec n))) y ∧
      qSum (List.finRange n) (fun u => (1 : ℚ) * y u) = (n : ℚ) * (1 - 1 / ((r + 2 : Nat) : ℚ)) ∧
      (r + 2 < n → qSum (List.finRange n) (fun u => (1 : ℚ) * y u) < ((n - 1 : Nat) : ℚ))) := by
  refine ⟨fun C hC => ?_, fun r => ?_⟩
  · by_contra hlt
    have hcard_lt : C.card + 2 ≤ n := by omega
    have hcomp : 2 ≤ Cᶜ.card := by
      have hsum := Finset.card_add_card_compl C
      rw [Fintype.card_fin] at hsum; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < Cᶜ.card)
    have hadj : (completeGraphSpec n).adj u v = true := by
      dsimp only [completeGraphSpec]; exact bne_iff_ne.mpr huv
    rcases hC u v hadj with huC | hvC
    · exact (Finset.mem_compl.mp hu) huC
    · exact (Finset.mem_compl.mp hv) hvC
  · dsimp only
    have hsurv : LSPolytope r (cnfToPolySystem (vcEdgeCNF (completeGraphSpec n)))
        (fun _ => 1 - 1 / ((r + 2 : Nat) : ℚ)) :=
      clique_to_vc_lsPolytope r (fun _ => 1 / ((r + 2 : Nat) : ℚ)) (clique_lsPolytope_survives n r)
    have hsum : qSum (List.finRange n) (fun _ => (1 : ℚ) * (1 - 1 / ((r + 2 : Nat) : ℚ))) =
        (n : ℚ) * (1 - 1 / ((r + 2 : Nat) : ℚ)) := by
      have hconst : ∀ (xs : List (Fin n)) (c : ℚ), qSum xs (fun _ => c) = (xs.length : ℚ) * c := by
        intro xs c; induction xs with
        | nil => simp [qSum]
        | cons _ _ ih => rw [qSum_cons_local, ih, List.length_cons]; push_cast; ring
      rw [hconst, List.length_finRange, one_mul]
    refine ⟨hsurv, hsum, fun hlt => ?_⟩
    rw [hsum]
    have hpos : (0 : ℚ) < ((r + 2 : Nat) : ℚ) := by norm_cast; omega
    have hgt : ((r + 2 : Nat) : ℚ) < (n : ℚ) := by norm_cast
    have hdiv : (1 : ℚ) < (n : ℚ) / ((r + 2 : Nat) : ℚ) := (one_lt_div hpos).mpr hgt
    have hn1 : ((n - 1 : Nat) : ℚ) = (n : ℚ) - 1 := by
      have h1n : 1 ≤ n := by omega
      rw [Nat.cast_sub h1n, Nat.cast_one]
    rw [hn1]
    have hmul : (n : ℚ) * (1 - 1 / ((r + 2 : Nat) : ℚ)) = (n : ℚ) - (n : ℚ) / ((r + 2 : Nat) : ℚ) := by ring
    linarith

end PNP.PitassiSegerlindTreeLSExpLBAndGaps
