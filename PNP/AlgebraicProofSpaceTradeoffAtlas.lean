/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicPebblingSpaceCore
import PNP.NullstellensatzSpaceDegreeTradeoff
import PNP.PCRSizeSpaceTradeoffAllFields
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.ResolutionSpaceTimeGrandAtlas
import PNP.PebblingDAGAndBWCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.BlackboardProofSpaceCore
import PNP.ResolutionBlackboardSpaceCore
import PNP.GalesiKolodziejczykThapenPCRSpace

/-!
# Grand Algebraic Proof-Space Complexity and Size–Space Trade-Off Atlas

This module synthesizes the full algebraic blackboard proof-space and size–space complexity
theory developed across `AlgebraicPebblingSpaceCore`, `NullstellensatzSpaceDegreeTradeoff`, and
`PCRSizeSpaceTradeoffAllFields` together with the semi-algebraic vs. algebraic blackboard atlas
(`AlgebraicVsSemiAlgebraicSpaceAtlas`) and Resolution space–time atlas (`ResolutionSpaceTimeGrandAtlas`):

1. **Pillar 1 (`blackboard_ns_pcr_simulation_foundations`)**: Soundness of blackboard
   Nullstellensatz (`NSSpaceProof F`), space- and degree-preserving simulation `NS_F → PCR_F`
   at additive `+ 6` monomial/term space overhead, Esteban–Torán logarithmic-space simulation
   `TreeRes → NS_F`, space-preserving `Res → PCR_F`, and `pebXorCNF` upper bounds (linear-size
   degree-`≤ 6` refutations for arbitrary pebbling DAGs and space-`≤ 22`, degree-`≤ 6`
   refutations on `csTradeoffDAG k L m`).
2. **Pillar 2 (`xor_pebbling_projection_degree_space_pillar`)**: Black–white XOR-pebbling
   projection from `PCR_F` and `NS_F` refutations (`pcrSpace_to_bwPebTrace`,
   `nsSpace_to_bwPebTrace`), unconditional `Ω(h)` monomial-space lower bounds on
   `pebXorCNF (treePebDAG h hh)` at constant degree `≤ 6` over every `[Field F]`
   (Beck–Nordström–Tang *STOC* 2013), and strict separation beyond the
   Galesi–Kołodziejczyk–Thapen width-to-space barrier on `6`-CNF XOR pebbling formulas.
3. **Pillar 3 (`unconditional_pcr_ns_size_space_tradeoff_pillar`)**: Direct length-preserving
   `NS_F → XORRefutation` extraction (`nsSpace_to_xorRefutation_len`) and unconditional
   all-field `PCR_F` and `NS_F` size–space trade-offs on `pebXorCNF (csTradeoffDAG k L m)`
   (Beame–Beck–Impagliazzo *SICOMP* 2016; de Rezende–Nordström–Risse *FOCS* 2021), including
   both general quotient bounds and explicit `csTradeoffDAG B B (B ^ 2)` superlinear gaps.
4. **Pillar 4 (`algebraic_proof_space_tradeoff_grand_atlas`)**: Master cross-system synthesis
   uniting Pillars 1–3 with `blackboard_proof_space_grand_atlas` and
   `resolution_space_time_width_grand_atlas` across `Res`, `CP`, `NS_F`, and `PCR_F`.
-/

namespace PNP.AlgebraicProofSpaceTradeoffAtlas

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiPudlakThapenCPSpace
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.ABSRWGenerator
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.AlgebraicPebblingSpaceCore
open PNP.NullstellensatzSpaceDegreeTradeoff
open PNP.PCRSizeSpaceTradeoffAllFields


/-! ## Pillar 1: Blackboard `NS` and `PCR` Simulation Foundations -/

/-- **Blackboard `NS` and `PCR` Space Simulation Foundations
(`blackboard_ns_pcr_simulation_foundations`):** Over every `[Field F]`:
1. Any `NSSpaceProof F cnf` certifies unsatisfiability (`nsSpaceProof_sound`);
2. Every `NSSpaceProof F cnf` has `nsTermSpace π ≤ nsMonomialSpace π` and simulates in
   `PCRSpaceProof F cnf` within `+ 6` monomial/term space and nonincreasing degree;
3. Every `TreeResProof cnf` compiles into `NSSpaceProof F cnf` with space `≤ Nat.clog 2 leaves + 8`
   and every `ResSpaceProof cnf` compiles into `PCRSpaceProof F cnf` within `+ 6` space;
4. On `pebXorCNF G`, linear-size degree-`≤ 6` `PCR_F` proofs exist unconditionally, and on
   `csTradeoffDAG k L m` constant-space (`≤ 22`), degree-`≤ 6` `PCR_F` proofs exist over every field. -/
theorem blackboard_ns_pcr_simulation_foundations :
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : NSSpaceProof F cnf),
      cnf.Unsatisfiable ∧ nsTermSpace π ≤ nsMonomialSpace π) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : NSSpaceProof F cnf),
      ∃ π' : PCRSpaceProof F cnf,
        pcrMonomialSpace π' ≤ nsMonomialSpace π + 6 ∧
        pcrTermSpace π' ≤ nsMonomialSpace π + 6 ∧
        pcrSpaceMaxDegree π' ≤ nsSpaceMaxDegree π) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (p : TreeResProof cnf),
      ∃ π : NSSpaceProof F cnf,
        nsMonomialSpace π ≤ Nat.clog 2 p.tree.leaves + 8 ∧
        nsMonomialSpace π ≤ Nat.clog 2 p.tree.size + 8) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
      ∃ π' : PCRSpaceProof F cnf,
        pcrMonomialSpace π' ≤ resClauseSpace π + 6 ∧
        pcrTermSpace π' ≤ resClauseSpace π + 6) ∧
    (∀ (F : Type) [Field F] (G : PebDAG),
      ∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
    (∀ (F : Type) [Field F] (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      ∃ p2 : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm)),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ n cnf π
    exact ⟨nsSpaceProof_sound π, nsTermSpace_le_nsMonomialSpace π⟩
  · intro F _ n cnf π
    let sim := nsSpace_to_pcrSpace π
    exact ⟨sim.1, sim.2⟩
  · intro F _ n cnf p
    let sim := treeRes_to_nsSpace F p
    exact ⟨sim.1, sim.2⟩
  · intro F _ n cnf π
    let sim := resSpace_to_pcrSpace F π
    exact ⟨sim.1, sim.2⟩
  · intro F _ G
    exact pcr_pebXorCNF_linear_size_const_degree F G
  · intro F _ k L m hk hL hm
    exact pcr_csTradeoff_const_space_const_degree F k L m hk hL hm


/-! ## Pillar 2: Degree–Space Separation via XOR-Pebbling Projection -/

/-- **XOR-Pebbling Projection & Degree–Space Separation Over Every Field
(`xor_pebbling_projection_degree_space_pillar`):** Over every `[Field F]`:
1. Every `PCRSpaceProof F (pebXorCNF G)` and `NSSpaceProof F (pebXorCNF G)` projects to a
   `BWPebTrace G` bounded by `4 * pcrMonomialSpace π + 6` and `4 * nsMonomialSpace π + 30`;
2. On `pebXorCNF (treePebDAG h hh)` (`2 ≤ h`), `PCR_F` degree stays `≤ 6` with linear size and
   Resolution width stays `≤ 6`, yet `PCR_F` monomial space satisfies `h / 2 ≤ 4 * s + 4` and
   `NS_F` monomial space satisfies `h / 2 ≤ 4 * s + 28`, bypassing the GKT width-to-space barrier. -/
theorem xor_pebbling_projection_degree_space_pillar :
    (∀ (F : Type) [Field F] {G : PebDAG} (π : PCRSpaceProof F (pebXorCNF G)),
      ∃ tr : BWPebTrace G, tr.peak ≤ 4 * pcrMonomialSpace π + 6) ∧
    (∀ (F : Type) [Field F] {G : PebDAG} (π : NSSpaceProof F (pebXorCNF G)),
      ∃ tr : BWPebTrace G, tr.peak ≤ 4 * nsMonomialSpace π + 30) ∧
    (∀ (F : Type) [Field F] (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * pcrMonomialSpace π + 4) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * nsMonomialSpace π + 28)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ G π
    exact pcrSpace_to_bwPebTrace π
  · intro F _ G π
    exact nsSpace_to_bwPebTrace π
  · intro F _ h hh hh2
    exact pebXorCNF_bypasses_gkt_width_barrier F h hh hh2


/-! ## Pillar 3: Unconditional `PCR_F` and `NS_F` Size–Space Trade-Offs Over Every Field -/

/-- **Unconditional All-Field `PCR_F` and `NS_F` Size–Space Trade-Off Pillar
(`unconditional_pcr_ns_size_space_tradeoff_pillar`):** Over every `[Field F]`:
1. Direct length-preserving extraction `NSSpaceProof F (pebXorCNF G) → XORRefutation G` achieves
   `ref.len = 2 * π.steps.length` and `ref.maxSpace ≤ 4 * nsMonomialSpace π + 3`;
2. Every `XORRefutation (csTradeoffDAG k L m)` obeys `q * ((k - 2 * s) * L - 1) < ref.len`
   whenever `q * (2 * s) < m`;
3. On `pebXorCNF (csTradeoffDAG k L m)`, both `PCR_F` and `NS_F` satisfy unconditional size–space
   trade-off lower bounds (`((m - 1) / (8 * s + 6)) * ((k - (8 * s + 6)) * L - 1) < 2 * len` and
   arbitrary `q * (8 * s + 6) < m` forms) alongside linear-size (`deg ≤ 6`) and constant-space
   (`≤ 22`, `deg ≤ 6`) `PCR_F` upper bounds, plus the explicit superlinear `csTradeoffDAG B B (B^2)`
   witness for all `B ≥ 4`. -/
theorem unconditional_pcr_ns_size_space_tradeoff_pillar :
    (∀ (F : Type) [Field F] {G : PebDAG} (π : NSSpaceProof F (pebXorCNF G)),
      ∃ ref : XORRefutation G,
        ref.len = 2 * π.steps.length ∧ ref.maxSpace ≤ 4 * nsMonomialSpace π + 3) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
      (ref : XORRefutation (csTradeoffDAG k L m hk hL hm)) (q : Nat),
      q * (2 * ref.maxSpace) < m →
      q * ((k - 2 * ref.maxSpace) * L - 1) < ref.len) ∧
    (∀ (F : Type) [Field F] (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      CNF.Unsatisfiable (pebXorCNF G) ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∃ p2 : PCRSpaceProof F (pebXorCNF G),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
      (∀ (π : PCRSpaceProof F (pebXorCNF G)) (q : Nat),
        q * (8 * pcrMonomialSpace π + 6) < m →
        q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) ∧
      (∀ (π : NSSpaceProof F (pebXorCNF G)) (q : Nat),
        q * (8 * nsMonomialSpace π + 6) < m →
        q * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G),
        ((m - 1) / (8 * pcrMonomialSpace π + 6)) * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) <
          2 * π.steps.length) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G),
        ((m - 1) / (8 * nsMonomialSpace π + 6)) * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) <
          2 * π.steps.length)) ∧
    (∀ (F : Type) [Field F] (B : Nat) (hB : 4 ≤ B),
      let G := csTradeoffDAG B B (B ^ 2) (by omega) (by omega) (Nat.pow_pos (by omega))
      G.numVerts = 1 + B * (B + 1) + B ^ 3 ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∃ p2 : PCRSpaceProof F (pebXorCNF G),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), 8 * pcrMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * pcrMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G), 8 * nsMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * nsMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ G π
    exact nsSpace_to_xorRefutation_len π
  · intro k L m hk hL hm ref q hq
    exact xorRefutation_csTradeoff_length_lb k L m hk hL hm ref q hq
  · intro F _ k L m hk hL hm
    have hp := pcr_size_space_tradeoff_all_fields F k L m hk hL hm
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      fun π q hq => ns_csTradeoff_length_space_lb_all_fields F k L m hk hL hm π q hq,
      hp.2.2.2.2.2,
      fun π => ns_csTradeoff_quotient_length_lb_all_fields F k L m hk hL hm π⟩
  · intro F _ B hB
    exact pcr_ns_explicit_superlinear_tradeoff F B hB


/-! ## Pillar 4: Grand Cross-System Proof-Space Trade-Off Atlas -/

/-- **Grand Algebraic Proof-Space and Size–Space Trade-Off Atlas
(`algebraic_proof_space_tradeoff_grand_atlas`):** Master synthesis uniting:
1. Blackboard `NS_F` and `PCR_F` soundness and space-preserving simulations (`NS_F → PCR_F`,
   `TreeRes → NS_F`, `Res → PCR_F`) alongside `pebXorCNF` linear-size and `csTradeoffDAG`
   constant-space degree-`≤ 6` upper bounds;
2. `PCR_F` and `NS_F` XOR-pebbling projection (`BWPebTrace`), unconditional `Ω(h)` monomial-space vs.
   constant-degree separation over every `[Field F]` on `pebXorCNF (treePebDAG h hh)`, and strict
   bypassing of the GKT width-to-space barrier;
3. Unconditional all-field `PCR_F` and `NS_F` size–space trade-offs on `pebXorCNF (csTradeoffDAG k L m)`
   and explicit superlinear `csTradeoffDAG B B (B ^ 2)` separation;
4. Full cross-system semi-algebraic vs. algebraic space complexity (`blackboard_proof_space_grand_atlas`)
   and Resolution space–time–width complexity (`resolution_space_time_width_grand_atlas`) across
   `Res`, `CP`, `NS_F`, and `PCR_F` on `phpCNF`, `expanderTseitin3CNF`, `cliqueColoringSplitCNF`,
   `treePebDAG`, and `csTradeoffDAG`. -/
theorem algebraic_proof_space_tradeoff_grand_atlas :
    -- Pillar 1: Blackboard NS_F & PCR_F simulations and pebXorCNF upper bounds
    ((∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : NSSpaceProof F cnf),
      cnf.Unsatisfiable ∧ nsTermSpace π ≤ nsMonomialSpace π) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : NSSpaceProof F cnf),
      ∃ π' : PCRSpaceProof F cnf,
        pcrMonomialSpace π' ≤ nsMonomialSpace π + 6 ∧
        pcrTermSpace π' ≤ nsMonomialSpace π + 6 ∧
        pcrSpaceMaxDegree π' ≤ nsSpaceMaxDegree π) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (p : TreeResProof cnf),
      ∃ π : NSSpaceProof F cnf,
        nsMonomialSpace π ≤ Nat.clog 2 p.tree.leaves + 8 ∧
        nsMonomialSpace π ≤ Nat.clog 2 p.tree.size + 8) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
      ∃ π' : PCRSpaceProof F cnf,
        pcrMonomialSpace π' ≤ resClauseSpace π + 6 ∧
        pcrTermSpace π' ≤ resClauseSpace π + 6) ∧
    (∀ (F : Type) [Field F] (G : PebDAG),
      ∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
    (∀ (F : Type) [Field F] (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      ∃ p2 : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm)),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6)) ∧
    -- Pillar 2: XOR-pebbling projection & degree-space separation (bypassing GKT width barrier)
    ((∀ (F : Type) [Field F] {G : PebDAG} (π : PCRSpaceProof F (pebXorCNF G)),
      ∃ tr : BWPebTrace G, tr.peak ≤ 4 * pcrMonomialSpace π + 6) ∧
    (∀ (F : Type) [Field F] {G : PebDAG} (π : NSSpaceProof F (pebXorCNF G)),
      ∃ tr : BWPebTrace G, tr.peak ≤ 4 * nsMonomialSpace π + 30) ∧
    (∀ (F : Type) [Field F] (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * pcrMonomialSpace π + 4) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * nsMonomialSpace π + 28))) ∧
    -- Pillar 3: Unconditional PCR_F & NS_F size-space trade-offs over every field
    ((∀ (F : Type) [Field F] {G : PebDAG} (π : NSSpaceProof F (pebXorCNF G)),
      ∃ ref : XORRefutation G,
        ref.len = 2 * π.steps.length ∧ ref.maxSpace ≤ 4 * nsMonomialSpace π + 3) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
      (ref : XORRefutation (csTradeoffDAG k L m hk hL hm)) (q : Nat),
      q * (2 * ref.maxSpace) < m →
      q * ((k - 2 * ref.maxSpace) * L - 1) < ref.len) ∧
    (∀ (F : Type) [Field F] (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      CNF.Unsatisfiable (pebXorCNF G) ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∃ p2 : PCRSpaceProof F (pebXorCNF G),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
      (∀ (π : PCRSpaceProof F (pebXorCNF G)) (q : Nat),
        q * (8 * pcrMonomialSpace π + 6) < m →
        q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) ∧
      (∀ (π : NSSpaceProof F (pebXorCNF G)) (q : Nat),
        q * (8 * nsMonomialSpace π + 6) < m →
        q * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G),
        ((m - 1) / (8 * pcrMonomialSpace π + 6)) * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) <
          2 * π.steps.length) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G),
        ((m - 1) / (8 * nsMonomialSpace π + 6)) * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) <
          2 * π.steps.length)) ∧
    (∀ (F : Type) [Field F] (B : Nat) (hB : 4 ≤ B),
      let G := csTradeoffDAG B B (B ^ 2) (by omega) (by omega) (Nat.pow_pos (by omega))
      G.numVerts = 1 + B * (B + 1) + B ^ 3 ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∃ p2 : PCRSpaceProof F (pebXorCNF G),
        pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), 8 * pcrMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * pcrMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G), 8 * nsMonomialSpace π + 6 ≤ B / 2 →
        ((B ^ 2 - 1) / (8 * nsMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
          2 * π.steps.length))) ∧
    -- Pillar 4: Cross-system CP / Res / PCR_F space & width synthesis
    ((∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) ∧
    (∀ (t n : Nat), 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∃ π : CPSpaceProof (MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        cpLineSpace π ≤ 5 ∧
        2 ^ t ≤ π.steps.length + 2 ∧
        (∀ π' : CPSpaceProof
            (MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ t - 2 ≤ π'.steps.length)) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (k s : Nat),
      cnfWidth cnf ≤ k →
      (∀ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ s →
        ∃ π_res : DAGResProof cnf, π_res.width ≤ 2 * s * (s + 1) + k)) ∧
    (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
      cnfWidth cnf ≤ k → k ≤ w → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
      ∀ π_res : ResSpaceProof cnf, (w - k) ^ 2 / 8 ≤ resTotalSpace π_res ∧
        w - k ≤ resClauseSpace π_res) ∧
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧ π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
        n / 4 < pcrMonomialSpace π_pcr)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∃ π_f2 : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_f2.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_f2 ≤ 3) ∧
        (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π_pcr * (pcrMonomialSpace π_pcr + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p1 : ResConfigProof (pebXorCNF G),
        p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∃ p2 : ResConfigProof (pebXorCNF G),
        p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
      (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length))) := by
  have hb := blackboard_proof_space_grand_atlas
  have hr := resolution_space_time_width_grand_atlas
  exact ⟨blackboard_ns_pcr_simulation_foundations,
    xor_pebbling_projection_degree_space_pillar,
    unconditional_pcr_ns_size_space_tradeoff_pillar,
    ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
     hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2, hr.2.2.2.2.1⟩⟩

end PNP.AlgebraicProofSpaceTradeoffAtlas
