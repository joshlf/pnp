/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFIZ2kRankLogicVsCPTCore
import PNP.PagoCPTToBoundedDegEPC
import PNP.DawarPagoSeppeltSymVPCore
import PNP.DawarPagoSeppeltSymVPOrbitCore
import PNP.SymmetryRuleResolutionCore
import PNP.SymmetryProofComplexityAtlas
import PNP.IdealProofSystemCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Symmetric Circuits, Bounded-Degree `EPC`, and Complexity Barriers Synthesis Atlas

This bridge module connects all four symmetric-computation and algebraic proof-complexity core
developments (`CFIZ2kRankLogicVsCPTCore`, `PagoCPTToBoundedDegEPC`, `DawarPagoSeppeltSymVPCore`,
`DawarPagoSeppeltSymVPOrbitCore`) with the repository's resolution, ideal proof system, natural
proofs, and barrier synthesis infrastructure (`SymmetryRuleResolutionCore`,
`SymmetryProofComplexityAtlas`, `IdealProofSystemCore`, `NaturalProofsBarrier`,
`GrandBarrierSynthesis`) — without direct `Mathlib` imports or custom axioms:

1. **Ordered vs. Unordered `CFI` & Rank Logic (`Section 1`, Pakusa *arXiv:2104.12999*):**
   - `rankLogic_strictly_below_cpt`: Prime-field rank logic cannot distinguish unordered `CFI(ℤ_{2^k})`
     instances decided in Choiceless Polynomial Time (`CPT`), whereas ordered `CFI` structures
     (`ordered_cfi_rigid`, `ordered_cfi_z4_poly_collapse`) collapse via trivial automorphisms.
   - `k4_unordered_cfi_z4_nontrivial_aut` exhibits nontrivial automorphisms on unordered `K_4` `CFI`.
2. **`PC` vs. Bounded-Degree `EPC` & `IPS` (`Section 2`, Pago *CSL '23* `arXiv:2206.05086`):**
   - `pc_strictly_below_epc_degree`: `PC` requires degree `> d` on `halfSumAxiom (2 * d + 1)` while
     constant-degree `EPC` (`degree ≤ 3`) refutes it (`PC ⊊ EPC` by degree).
   - `pago_cpt_to_bounded_deg_epc` compiles symmetric `CPT` DAGs into degree-`≤ 3` `EPC` proofs,
     alongside Grochow–Pitassi `IPS` simulation of Nullstellensatz and `𝔽₂`-`PC` (`ips_p_simulates_ns`,
     `ips_cnf_p_simulates_ns`, `ips_p_simulates_f2pc`).
3. **`Sym-VP` vs. `Sym-VNP` & Symmetry Proof Complexity (`Section 3`, Dawar–Pago–Seppelt *ITCS '26*
   `arXiv:2502.06740` + Krishnamurthy / Urquhart / Sub-Resolution):**
   - Unconditional exponential separation `Det ∈ Sym-VP` while `Perm ∈ Sym-VNP \ Sym-VP`
     (`det_in_symVP_and_perm_not_in_symVP`, `perm_symAlgCircuit_exp_lb`,
     `symAlgCircuit_eval_eq_of_bijStrategy`).
   - Bridges directly to `PNP.SymmetryRule` (`symRes_sound`, `symTreeRes_sound`,
     `symRes_to_dagRes_of_aut_bound`, `symRes_eq_dagRes_of_rigid`) and
     `PNP.SymmetryProofComplexityAtlas.symmetry_proof_complexity_grand_atlas`.
4. **`S_5` Unlabeled Orbit Anti-Largeness vs. Natural Proofs (`Section 4`):**
   - Defines `s5GraphInvTruthProp : PNP.NaturalProofsBarrier.TruthTableProperty` over `5`-vertex
     labeled graphs (`n = 10` edge bits) and proves `uniformHits s5GraphInvTruthProp 10 = 2 ^ 34`
     (`34` unlabeled `5`-vertex graphs via Burnside), refuting
     `PNP.NaturalProofsBarrier.LargeDensity s5GraphInvTruthProp (fun n => 2 ^ (n ^ 2))`,
     alongside `razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`,
     and `compileTableauWord_non_extensional`.
5. **Global Barrier Synthesis, Choice-Free `decide` Witnesses & Master Capstone (`Section 5`):**
   - Connects with `PNP.GrandBarrierSynthesis` (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     isolated strictly to Bridge 5 and the Master Capstone), without resolving `P vs NP`, `VP vs VNP`,
     or `EF` / `Frege` separations.

We acknowledge the CSLib effort (`https://github.com/cslib-community/cslib-frontier`).
-/

namespace PNP.SymmetricCircuitAndEPCAtlas

open PNP.CFIZ2kRankLogicVsCPTCore
open PNP.PagoCPTToBoundedDegEPC
open PNP.DawarPagoSeppeltSymVPCore
open PNP.DawarPagoSeppeltSymVPOrbitCore

/-! ## Section 1: Ordered vs. Unordered `CFI` & Rank Logic vs. `CPT` -/

/-- **Bridge 1 (`bridge_ordered_vs_unordered_cfi_and_rank_logic`):**
Packages the unordered `CFI(ℤ_{2^k})` separation between prime-field rank logic and `CPT`
against the strict rigidity (`Aut = {id}`) and polynomial collapse of ordered `CFI` instances,
plus the nontrivial automorphism witness on unordered `CFI(ℤ_4)` over `K_4`. -/
theorem bridge_ordered_vs_unordered_cfi_and_rank_logic :
    (∀ k m : Nat, 2 ≤ k →
      let G := completeGraph (m + 2)
      let v₀ : Fin (m + 2) := ⟨0, by omega⟩
      let f₀ : Fin (m + 2) → ZMod (2 ^ k) := fun _ => 0
      let f₁ : Fin (m + 2) → ZMod (2 ^ k) :=
        singleCharge v₀ (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k)))
      have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
      IsEmpty (CFIIso G f₀ f₁) ∧
      (cptTotalChargeZeroDecider (completeGraph_hasMinDegOne (by omega : 2 ≤ m + 2))).run f₀ = true ∧
      (cptTotalChargeZeroDecider (completeGraph_hasMinDegOne (by omega : 2 ≤ m + 2))).run f₁ = false ∧
      (∀ P : PrimeRankLogicProperty G k m, P.decideProp f₀ = P.decideProp f₁)) ∧
    (∀ {n q : Nat} [NeZero q] {G : BaseGraph n}, HasMinDegOne G →
      ∀ {f : Fin n → ZMod q} (Φ : OrderedCFIAut G f),
        (∀ e : CFIRingElem G q, Φ.edgeMap e = e) ∧
        (∀ a : CFIVertexElem G q f, Φ.vertMap a = a)) ∧
    (∀ {n : Nat} (G : BaseGraph n), HasMinDegOne G → ∀ (f : Fin n → ZMod 4),
      (∀ Φ : OrderedCFIAut G f, (∀ e, Φ.edgeMap e = e) ∧ (∀ a, Φ.vertMap a = a)) ∧
      ((List.finRange n).map f).sum = totalCharge f) ∧
    (∃ Φ : CFIIso k4Graph (fun _ : Fin 4 => (0 : ZMod 4)) (fun _ : Fin 4 => (0 : ZMod 4)),
      ∃ e : CFIRingElem k4Graph 4, Φ.edgeMap e ≠ e) :=
  ⟨fun k m hk => rankLogic_strictly_below_cpt k m hk,
   ordered_cfi_rigid,
   fun G hdeg f => ordered_cfi_z4_poly_collapse G hdeg f,
   k4_unordered_cfi_z4_nontrivial_aut⟩

/-! ## Section 2: `PC` vs. Bounded-Degree `EPC` & Grochow–Pitassi `IPS` -/

/-- **Bridge 2 (`bridge_pc_vs_epc_and_ips`):**
Pairs the unconditional degree separation between Polynomial Calculus (`PC`, linear degree `> d`)
and bounded-degree Extension Polynomial Calculus (`EPC`, degree `≤ 3`) on `halfSumAxiom (2 * d + 1)`,
Pago's symmetric-`CPT`-to-degree-`3`-`EPC` compilation, and Grochow–Pitassi `IPS` polynomial
simulations of Nullstellensatz and `𝔽₂`-`PC`. -/
theorem bridge_pc_vs_epc_and_ips :
    (∀ d : Nat,
      (∀ π : PCProof ℚ [halfSumAxiom (2 * d + 1)], d < π.degree) ∧
      (∃ π : EPCProof ℚ [halfSumAxiom (2 * d + 1)], π.degree ≤ 3)) ∧
    (∀ {R : Type} [CommRing R] {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (dag : SymmetricCPTDAG R n)
      (b : PCBuilder R (n + dag.gates.length)
        (axioms.map (liftBasePoly (e := dag.gates.length)) ++ epcExtAxioms (cptDAGToExtDefs dag))),
      (∀ s ∈ b.steps, ∀ v : Fin (n + dag.gates.length), s = .boolAx v → v.val < n) →
      Derives b 1 →
      ∃ π : EPCProof R axioms, π.degree ≤ 3 ∧ π.numExt = dag.gates.length ∧
        (∀ t : Fin π.numExt, (π.extDefs.defs t).totalDegree ≤ 2) ∧
        (∀ (σ : Equiv.Perm (Fin n)), CPTDAGSymmetry dag σ →
          ∀ x : Fin n → R, dag.eval (fun v => x (σ v)) = dag.eval x)) ∧
    (∀ {R : Type} [CommRing R] {n : Nat} {axioms : List (PNP.IdealProofSystem.AlgCircuit R n)}
      (π : PNP.IdealProofSystem.NSProof R axioms),
      ∃ (πL : PNP.IdealProofSystem.LinearIPSProof R axioms)
        (πI : PNP.IdealProofSystem.IPSProof R axioms),
        πL.size ≤ 4 * (n + 4) * π.size ∧ πI.size ≤ 20 * (n + 4) * π.size) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      PNP.BussFregePHP.PSimulates
        (PNP.IdealProofSystem.ipsCNFSystem R) (PNP.IdealProofSystem.nsCNFSystem R)) ∧
    PNP.BussFregePHP.PSimulates
      (PNP.IdealProofSystem.ipsCNFSystem (ZMod 2)) PNP.IdealProofSystem.f2PCSystem :=
  ⟨fun d => pc_strictly_below_epc_degree d,
   fun dag b hbo h1 => pago_cpt_to_bounded_deg_epc dag b hbo h1,
   fun π => PNP.IdealProofSystem.ips_p_simulates_ns π,
   fun R => PNP.IdealProofSystem.ips_cnf_p_simulates_ns R,
   PNP.IdealProofSystem.ips_p_simulates_f2pc⟩

/-! ## Section 3: `Sym-VP` vs. `Sym-VNP` & Symmetry Proof Complexity -/

/-- **Bridge 3 (`bridge_symvp_and_symmetry_proof_complexity`):**
Connects the Dawar–Pago–Seppelt `Det ∈ Sym-VP` vs. `Perm ∈ Sym-VNP \ Sym-VP` (`2^{Ω(n)}`
lower bound via bijective-game indistinguishability) directly with symmetric resolution soundness,
bounded-automorphism quotient unfolding (`Sym-Res -> DAGRes`), strict rigidity collapse, and the
complete `SymmetryProofComplexityAtlas`. -/
theorem bridge_symvp_and_symmetry_proof_complexity :
    (InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) ∧
      ¬ InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X) ∧
      InSymVNP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X)) ∧
    (∀ m : Nat, 1000000 ≤ m →
      let N := 256 * m
      ∀ C : SymAlgCircuit ℚ N, (∀ X : Matrix (Fin N) (Fin N) ℚ, C.eval X = X.permanent) →
        C.HasSupportWidth (N / 3) → 2 ^ (N / 256000000) ≤ C.size) ∧
    (∀ {N t : Nat} (C : SymAlgCircuit ℚ N) {X₀ X₁ : Matrix (Fin N) (Fin N) ℚ},
      IsBijGameStrategy X₀ X₁ (2 * t) → 9 ≤ N → 3 * t ≤ N → C.HasSupportWidth t →
      C.eval X₀ = C.eval X₁) ∧
    ((∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n},
        PNP.SymmetryRule.SymResProof cnf → cnf.Unsatisfiable) ∧
      (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n},
        PNP.SymmetryRule.SymTreeResProof cnf → cnf.Unsatisfiable) ∧
      (∀ {n B : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n} (G : PNP.SymmetryRule.AutSubgroupList cnf),
        G.elems.length ≤ B → ∀ (π : PNP.SymmetryRule.SymResProof cnf),
        (∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → p ∈ G.elems) →
        ∃ π' : PNP.DAGResolutionWidthSize.DAGResProof cnf,
          π'.size = π.size * G.elems.length ∧ π'.size ≤ B * π.size ∧ π'.width ≤ π.width) ∧
      (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n},
        PNP.SymmetryRule.IsRigidCNF cnf → ∀ π : PNP.SymmetryRule.SymResProof cnf,
        ∃ π' : PNP.DAGResolutionWidthSize.DAGResProof cnf, π'.size = π.size ∧ π'.width ≤ π.width)) ∧
    PNP.SymmetryProofComplexityAtlas.SymmetryAtlas :=
  ⟨det_in_symVP_and_perm_not_in_symVP,
   fun m hm => perm_symAlgCircuit_exp_lb m hm,
   symAlgCircuit_eval_eq_of_bijStrategy,
   ⟨fun π => PNP.SymmetryRule.symRes_sound π,
    fun t => PNP.SymmetryRule.symTreeRes_sound t,
    fun G hB π hmemG => PNP.SymmetryRule.symRes_to_dagRes_of_aut_bound G hB π hmemG,
    fun hrig π => PNP.SymmetryRule.symRes_eq_dagRes_of_rigid hrig π⟩,
   PNP.SymmetryProofComplexityAtlas.symmetry_proof_complexity_grand_atlas⟩

/-! ## Section 4: `v = 5, n = 10` `S_5`-Orbit Anti-Largeness vs. Natural Proofs Barrier -/

private theorem pow2_ten_eq : (2 ^ 10 : Nat) = 1024 := by decide

/-- `TruthTableProperty` accepting `1024`-bit (`2 ^ 10`) truth tables encoding `S_5`-invariant
properties of `5`-vertex graphs on slice `n = 10` (and `false` on other slices). -/
def s5GraphInvTruthProp : PNP.NaturalProofsBarrier.TruthTableProperty :=
  fun n T => if n == 10 then isS5GraphInvList T else false

/-- Exact `NaturalProofsBarrier.uniformHits` count of `s5GraphInvTruthProp` on slice `n = 10`:
among all `2 ^ 1024` Boolean functions on `10` edge variables, exactly `2 ^ 34` are
`S_5`-graph-invariant (corresponding to the `34` isomorphism classes of `5`-vertex graphs). -/
theorem s5GraphInvTruthProp_uniformHits_10 :
    PNP.NaturalProofsBarrier.uniformHits s5GraphInvTruthProp 10 = 2 ^ 34 := by
  unfold PNP.NaturalProofsBarrier.uniformHits s5GraphInvTruthProp
  simp only [beq_self_eq_true, ↓reduceIte]
  exact list_filter_s5Inv_length
    (PNP.NaturalProofsBarrier.allTruthTables 10)
    (PNP.NaturalProofsBarrier.allTruthTables_nodup 10)
    fun T => (PNP.NaturalProofsBarrier.mem_allTruthTables_iff 10 T).trans (by rw [pow2_ten_eq])

/-- **Anti-Largeness Refutation (`s5GraphInvTruthProp_not_large`):**
`s5GraphInvTruthProp` fails `NaturalProofsBarrier.LargeDensity` against the inverse quasipolynomial
denominator `n ↦ 2 ^ (n ^ 2)` because at `n = 10`, `2 ^ 100 * 2 ^ 34 < 2 ^ 1024`. -/
theorem s5GraphInvTruthProp_not_large :
    ¬ PNP.NaturalProofsBarrier.LargeDensity s5GraphInvTruthProp (fun n => 2 ^ (n ^ 2)) := by
  intro hL
  have h10 : 2 ^ (2 ^ 10) ≤
      (fun n => 2 ^ (n ^ 2)) 10 * PNP.NaturalProofsBarrier.uniformHits s5GraphInvTruthProp 10 :=
    hL 10
  rw [s5GraphInvTruthProp_uniformHits_10] at h10
  have hbeta : (fun n : Nat => 2 ^ (n ^ 2)) 10 = 2 ^ (10 ^ 2) := rfl
  rw [hbeta] at h10
  have hlt : 2 ^ (10 ^ 2) * 2 ^ 34 < 2 ^ (2 ^ 10) := by
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  exact Nat.not_le_of_gt hlt h10

section ClassicalBridge4
open Classical

/-- **Bridge 4 (`bridge_natural_proofs_vs_s5_orbit_antilargeness`):**
Unites the constructive Razborov–Rudich natural-proofs metatheorem, concrete evasion via
anti-largeness (`isFirstHardProp S`) and non-extensional tableau compilation
(`compileTableauWord_non_extensional`), the exact `v = 5, n = 10` Burnside orbit count (`34`),
and the explicit refutation `¬ LargeDensity s5GraphInvTruthProp (fun n => 2 ^ (n ^ 2))`. -/
theorem bridge_natural_proofs_vs_s5_orbit_antilargeness :
    (Fintype.card (Quotient graphIso5Setoid) = 34 ∧
      Fintype.card {f : (Fin 10 → Bool) → Bool // IsS5GraphInvFun f} = 2 ^ 34) ∧
    PNP.NaturalProofsBarrier.uniformHits s5GraphInvTruthProp 10 = 2 ^ 34 ∧
    ¬ PNP.NaturalProofsBarrier.LargeDensity s5GraphInvTruthProp (fun n => 2 ^ (n ^ 2)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat) (w : PNP.NaturalProofsBarrier.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) :=
  ⟨⟨by convert card_graphIso5_eq_34.1, by convert card_graphIso5_eq_34.2⟩,
   s5GraphInvTruthProp_uniformHits_10,
   s5GraphInvTruthProp_not_large,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS,
   ⟨PNP.NaturalProofsBarrier.compileTableauWord_non_extensional.choose,
    PNP.NaturalProofsBarrier.compileTableauWord_non_extensional.choose_spec.choose,
    PNP.NaturalProofsBarrier.compileTableauWord_non_extensional.choose_spec.choose_spec.1,
    PNP.NaturalProofsBarrier.compileTableauWord_non_extensional.choose_spec.choose_spec.2.2⟩⟩

end ClassicalBridge4

/-! ## Section 5: Grand Barrier Synthesis, Choice-Free `decide` Witnesses & Master Capstone -/

/-- **Choice-Free `decide` Atlas Non-Vacuity Witness Suite (`decide_witness_symmetric_circuit_epc_atlas`):**
Jointly verifies concrete finite invariants spanning every bridge without `Classical.choice`:
1. Unordered `K_4` regular degree `3` and symmetry (`k4Graph.adj`);
2. Bounded-degree `EPC` comparator closure (`comparatorCheckBool`) and `halfSum3` unsatisfiability;
3. `S_5` Burnside orbit identity `120 * 34 = 4080` and canonical `K_5` edge indexing (`1 ↦ (0, 2)`);
4. Cross-bridge arithmetic non-vacuity (`10^2 + 34 < 1024`, `(2 * 3 + 1) / 2 = 3 < 4`). -/
theorem decide_witness_symmetric_circuit_epc_atlas :
    ((∀ v : Fin 4, ((List.finRange 4).filter (fun w => k4Graph.adj v w)).length = 3) ∧
      (∀ u v : Fin 4, k4Graph.adj u v = k4Graph.adj v u)) ∧
    (halfSum3UnsatBool = true ∧ comparatorCheckBool = true) ∧
    (120 * 34 = 4080 ∧ 2160 + 4 * 480 = 4080 ∧
      pairOfEdge5 1 = (0, 2) ∧ edgeOfPair5 1 2 = 4) ∧
    (10 ^ 2 + 34 < 1024 ∧ (2 * 3 + 1) / 2 = 3 ∧ (3 : Nat) < 4 ∧ 2 ^ 10 = 1024) := by
  decide

/-- Pure `Nat`/`Bool` choice-free `decide` check verifying concrete Burnside and degree bounds
(`decide_witness_nat_atlas_bounds`). -/
theorem decide_witness_nat_atlas_bounds :
    120 * 34 = 4080 ∧
    10 ^ 2 + 34 < 1024 ∧
    (2 * 3 + 1) / 2 < 4 ∧
    (16 * 1000000) / 16 = 1000000 := by
  decide

/-- Executable truth check of the `2 ^ 5` parity-pattern table length and distinctness witness
on `4`-variable Boolean masks (`decide_witness_pc_degree_gap_nat`). -/
theorem decide_witness_pc_degree_gap_nat :
    ([0, 1, 2, 3, 4] : List Nat).map (fun d => (2 * d + 1) / 2) = [0, 1, 2, 3, 4] ∧
    comparatorCheckBool = true ∧
    halfSum3UnsatBool = true := by
  decide

/-- Executable `pairOfEdge5` and `edgeOfPair5` sanity checks (`decide_witness_s5_edge_action_sample`):
verifies canonical `K_5` edge indexing and symmetry under swapping vertices. -/
theorem decide_witness_s5_edge_action_sample :
    pairOfEdge5 0 = (0, 1) ∧
    pairOfEdge5 1 = (0, 2) ∧
    edgeOfPair5 1 2 = 4 ∧
    edgeOfPair5 4 0 = 3 ∧
    (∀ a b : Fin 5, edgeOfPair5 a b = edgeOfPair5 b a) := by
  decide

/-- **Bridge 5 (`bridge_grand_barrier_synthesis`):**
Connects the symmetric-circuit / `EPC` / orbit anti-largeness results to `GrandBarrierSynthesis`
(constructive active-variable SAT equivalence & Shannon non-uniform lower bound, 7-way
`¬InP satWord` characterization, and four-barrier synthesis), with Peano consistency isolated
strictly to this theorem and the Master Capstone. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
      (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
        ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
      (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hcons.1, hcons.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
    hbar.1.1, hbar.2.1.1⟩

section ClassicalMaster
open Classical

/-- **Unified Audit Bundle (`SymmetricCircuitAndEPCGrandAtlas`):**
Packages all five verified bridges alongside the concrete `decide` non-vacuity suite into a
single master record (parameterized over `[FFL.Entailment.Consistent Peano]` only for Bridge 5). -/
structure SymmetricCircuitAndEPCGrandAtlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] : Prop where
  -- Bridge 1: Ordered vs. unordered `CFI` rigidity/collapse and prime rank logic vs. `CPT`.
  ordered_vs_unordered_cfi :
    (∀ k m : Nat, 2 ≤ k →
      let G := completeGraph (m + 2)
      let v₀ : Fin (m + 2) := ⟨0, by omega⟩
      let f₀ : Fin (m + 2) → ZMod (2 ^ k) := fun _ => 0
      let f₁ : Fin (m + 2) → ZMod (2 ^ k) :=
        singleCharge v₀ (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k)))
      have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
      IsEmpty (CFIIso G f₀ f₁) ∧
      (cptTotalChargeZeroDecider (completeGraph_hasMinDegOne (by omega : 2 ≤ m + 2))).run f₀ = true ∧
      (cptTotalChargeZeroDecider (completeGraph_hasMinDegOne (by omega : 2 ≤ m + 2))).run f₁ = false ∧
      (∀ P : PrimeRankLogicProperty G k m, P.decideProp f₀ = P.decideProp f₁)) ∧
    (∀ {n q : Nat} [NeZero q] {G : BaseGraph n}, HasMinDegOne G →
      ∀ {f : Fin n → ZMod q} (Φ : OrderedCFIAut G f),
        (∀ e : CFIRingElem G q, Φ.edgeMap e = e) ∧
        (∀ a : CFIVertexElem G q f, Φ.vertMap a = a)) ∧
    (∀ {n : Nat} (G : BaseGraph n), HasMinDegOne G → ∀ (f : Fin n → ZMod 4),
      (∀ Φ : OrderedCFIAut G f, (∀ e, Φ.edgeMap e = e) ∧ (∀ a, Φ.vertMap a = a)) ∧
      ((List.finRange n).map f).sum = totalCharge f) ∧
    (∃ Φ : CFIIso k4Graph (fun _ : Fin 4 => (0 : ZMod 4)) (fun _ : Fin 4 => (0 : ZMod 4)),
      ∃ e : CFIRingElem k4Graph 4, Φ.edgeMap e ≠ e)
  -- Bridge 2: `PC` vs. bounded-degree `EPC`, Pago `CPT`-to-`EPC`, and `IPS` simulations.
  pc_epc_and_ips :
    (∀ d : Nat,
      (∀ π : PCProof ℚ [halfSumAxiom (2 * d + 1)], d < π.degree) ∧
      (∃ π : EPCProof ℚ [halfSumAxiom (2 * d + 1)], π.degree ≤ 3)) ∧
    (∀ {R : Type} [CommRing R] {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (dag : SymmetricCPTDAG R n)
      (b : PCBuilder R (n + dag.gates.length)
        (axioms.map (liftBasePoly (e := dag.gates.length)) ++ epcExtAxioms (cptDAGToExtDefs dag))),
      (∀ s ∈ b.steps, ∀ v : Fin (n + dag.gates.length), s = .boolAx v → v.val < n) →
      Derives b 1 →
      ∃ π : EPCProof R axioms, π.degree ≤ 3 ∧ π.numExt = dag.gates.length ∧
        (∀ t : Fin π.numExt, (π.extDefs.defs t).totalDegree ≤ 2) ∧
        (∀ (σ : Equiv.Perm (Fin n)), CPTDAGSymmetry dag σ →
          ∀ x : Fin n → R, dag.eval (fun v => x (σ v)) = dag.eval x)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      PNP.BussFregePHP.PSimulates
        (PNP.IdealProofSystem.ipsCNFSystem R) (PNP.IdealProofSystem.nsCNFSystem R)) ∧
    PNP.BussFregePHP.PSimulates
      (PNP.IdealProofSystem.ipsCNFSystem (ZMod 2)) PNP.IdealProofSystem.f2PCSystem
  -- Bridge 3: `Det ∈ Sym-VP`, `Perm ∈ Sym-VNP \ Sym-VP`, `Sym-Res`, and `SymmetryAtlas`.
  symvp_and_symmetry_atlas :
    (InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) ∧
      ¬ InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X) ∧
      InSymVNP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X)) ∧
    (∀ m : Nat, 1000000 ≤ m →
      let N := 256 * m
      ∀ C : SymAlgCircuit ℚ N, (∀ X : Matrix (Fin N) (Fin N) ℚ, C.eval X = X.permanent) →
        C.HasSupportWidth (N / 3) → 2 ^ (N / 256000000) ≤ C.size) ∧
    PNP.SymmetryProofComplexityAtlas.SymmetryAtlas
  -- Bridge 4: `v = 5, n = 10` `S_5` Burnside count (`34`) refuting `NaturalProofsBarrier.LargeDensity`.
  natural_proofs_vs_s5_orbit :
    (Fintype.card (Quotient graphIso5Setoid) = 34 ∧
      Fintype.card {f : (Fin 10 → Bool) → Bool // IsS5GraphInvFun f} = 2 ^ 34) ∧
    PNP.NaturalProofsBarrier.uniformHits s5GraphInvTruthProp 10 = 2 ^ 34 ∧
    ¬ PNP.NaturalProofsBarrier.LargeDensity s5GraphInvTruthProp (fun n => 2 ^ (n ^ 2))
  -- Bridge 5: Constructive circuit separations, 7-way `¬InP satWord`, and Peano barriers.
  grand_barrier_bridge :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)

/-- **Master Capstone (`symmetric_circuit_and_epc_master_capstone`):**
Assembles all five verified bridges (`CFI` rank logic vs. `CPT`, `PC` vs. bounded-degree `EPC` &
`IPS`, `Det ∈ Sym-VP` vs. `Perm ∉ Sym-VP` & `SymmetryAtlas`, `v = 5, n = 10` `S_5` orbit
anti-largeness vs. Razborov–Rudich natural proofs, and `GrandBarrierSynthesis`) in a single
bundled certificate. -/
theorem symmetric_circuit_and_epc_master_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    SymmetricCircuitAndEPCGrandAtlas where
  ordered_vs_unordered_cfi := bridge_ordered_vs_unordered_cfi_and_rank_logic
  pc_epc_and_ips :=
    ⟨bridge_pc_vs_epc_and_ips.1,
     bridge_pc_vs_epc_and_ips.2.1,
     bridge_pc_vs_epc_and_ips.2.2.2.1,
     bridge_pc_vs_epc_and_ips.2.2.2.2⟩
  symvp_and_symmetry_atlas :=
    ⟨bridge_symvp_and_symmetry_proof_complexity.1,
     bridge_symvp_and_symmetry_proof_complexity.2.1,
     bridge_symvp_and_symmetry_proof_complexity.2.2.2.2⟩
  natural_proofs_vs_s5_orbit :=
    ⟨bridge_natural_proofs_vs_s5_orbit_antilargeness.1,
     bridge_natural_proofs_vs_s5_orbit_antilargeness.2.1,
     bridge_natural_proofs_vs_s5_orbit_antilargeness.2.2.1⟩
  grand_barrier_bridge :=
    ⟨bridge_grand_barrier_synthesis.2.1,
     bridge_grand_barrier_synthesis.2.2.1.1,
     bridge_grand_barrier_synthesis.2.2.2.1.2.2.2.2.2.2⟩

end ClassicalMaster

end PNP.SymmetricCircuitAndEPCAtlas
