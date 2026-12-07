/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeContractionAndRakeCompressCore
import PNP.BussTreeContractionFormulaEval
import PNP.BussBalancedFormulaAndFregeBridge
import PNP.FormulaEvalAndNC1Atlas
import PNP.FregeRobustnessAndInvarianceAtlas

/-!
# Grand Atlas: Buss (1993) Parallel Tree Contraction, `BFVP ∈ NC¹`, Formula Balancing, & Frege

This capstone atlas unifies our three-module formalization of Miller–Reif (1985/1989) and
Samuel R. Buss's (1993) deterministic parallel `RAKE`-and-`COMPRESS` tree contraction engine
with the repository's published `FormulaEvalAndNC1Atlas`, `FregeTreeAndLogDepthEquiv`, and
`FregeRobustnessAndInvarianceAtlas`:

1. **Parallel `RAKE` + `COMPRESS` Core (`treeContraction_core_pillar`):**
   - Exact 2-bit `LinearSummary` monoid algebra isomorphic to `UnaryBoolFn`, polymorphic binary
     expression trees `BinTree α β` and `ContractionAlg α β`, choice-free semantic preservation
     (`rakeCompress_eval_eq`), exact `3/4` geometric shrinking
     `4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1)` (`rakeCompress_size_shrink`),
     `≤ 3 * Nat.log2 T.size + 3` parallel round termination (`rakeCompress_terminates_log`),
     and strictly linear total node work `≤ 7 * T.size + 3` (`rakeCompressTotalWork_le`).
2. **Buss (1993) `BFVP` Evaluation & Linear-Size `O(log N)`-Depth Circuits
   (`buss93_bfvp_circuit_pillar`):**
   - Deterministic `O(log N)`-round, `O(N)`-work evaluator `evalByTreeContraction` verified on
     all unbalanced formulas (including the explicit depth-`n` `caterpillarFormula`).
   - Direct circuit compiler `treeContractionToNC1Circuit` achieving exact logarithmic depth
     `≤ 12 * Nat.log2 F.size + 12` and strictly linear gate count `≤ 10 * F.size`, unwound into
     `treeContractionToNC1Formula`, yielding unconditional `bfvp_in_nc1_via_tree_contraction` and
     exact semantic agreement with Buss (1987) and Spira (1971).
3. **Constructive Formula Balancing, Direct Frege Proofs, Pebble Games, & `VNC¹`
   (`buss93_formula_balancing_and_frege_pillar`):**
   - Choice-free symbolic `LinearSummary` contraction `balanceFormula φ` with depth
     `≤ 18 * Nat.log2 φ.bSize + 18` and size `≤ 12288 * φ.bSize ^ 12`.
   - Direct proof-carrying contraction `frege_proves_balanceFormula_iff` (`dagSize ≤ 2 * 10^16 *
     φ.bSize ^ 24`), `O(log |φ|)`-depth `DAG`/`Tree` equivalence
     `logDepthFrege_spiraBalance_iff_balanceFormula`, `NC¹`-Frege p-simulation targeting
     `balanceFormula φ`, alternating game `contractionEvalGame` & round pebble game
     `ContractionPebbleWins`, and `VNC¹ → tree-contraction-balanced NC¹-Frege` translation.
4. **Published `ALOGTIME` / `NC¹` / `CVP` / `KRW` & Frege Robustness Synthesis
   (`buss93_tree_contraction_bfvp_grand_atlas`):**
   - Bridges directly to `PNP.FormulaEvalAndNC1Atlas.alogtime_bfvp_nc1_grand_atlas`,
     `PNP.FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis`, and
     `PNP.FregeRobustnessAtlas.all_frege_geometries_and_bases_p_equiv`.

## Primary References

- S. R. Buss, *Algorithms for Boolean formula evaluation and for tree contraction*, in
  *Arithmetic, Proof Theory, and Computational Complexity* (P. Clote & J. Krajíček, eds.),
  Oxford University Press, 1993, pp. 96–115.
- G. L. Miller and J. H. Reif, *Parallel tree contraction and its application*, FOCS 1985;
  Adv. Comput. Res. 5 (1989), pp. 47–72.
- S. R. Buss, *The Boolean formula value problem is in ALOGTIME*, STOC 1987, pp. 123–131.
- M. L. Bonet and S. R. Buss, *Size-depth tradeoffs for Boolean formulae*,
  Inf. Process. Lett. 49(3):151–156, 1994.
- R. A. Reckhow, *On the Lengths of Proofs in the Propositional Calculus*, PhD Thesis, 1976.

All definitions are computable and all proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.TreeContractionAndBFVPAtlas

open PNP.OracleCircuit (Word lookup)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1 InUniformNC1 InBM_P VNC1Proof)
open PNP.VLVNLSecondOrder (NC2Circuit)
open PNP.ParisWilkieAC0FregeIndependence (SigmaB0Form)
open PNP.FregeTreeAndDepth (BForm DAGFregeProof TreeFregeProof)
open PNP.SpiraFormulaBalancing (spiraBalance)
open PNP.FregeTreeAndLogDepth (frege_tree_dag_logdepth_grand_synthesis)
open PNP.VNC1ToFregeTranslation (bSeqForm bformTranslate stdBFormEnv)
open PNP.AlogtimeAndBFVP (BoolFormula bfvpEval bfvpEvalWord AltTree AlogtimeAcc
  InAlogtime InUniformAlogtime InLogDepthCircuit bfvpWord cvpWord ProjReduces NC1Reduces
  bfvp_is_nc1_complete cvp_reduces_to_bfvp_iff_p_eq_nc1 alogtime_iff_uniform_nc1)
open PNP.BussFormulaPebbling (bussToCircuit bussToNC1Formula bussEvalGame)
open PNP.FormulaEvalAndNC1Atlas (alogtime_seven_tier_complexity_tower
  alogtime_bfvp_nc1_grand_atlas)
open PNP.GeneralFregeRobustness (ConnectiveSig FregeRule FregeSystem BasisOps)
open PNP.ReckhowBasisIndependence (CNFPEquiv fregeCNFSystem)
open PNP.BonetBussTreeFregeAndDeduction (treeFregeCNFSystem deductionFregeCNFSystem)
open PNP.FregeRobustnessAtlas (all_frege_geometries_and_bases_p_equiv)
open PNP.TreeContraction
open PNP.BussTreeContractionEval
open PNP.BussBalancedFormulaAndFrege

/-! ## Section 1: Pillar Packaging Theorems -/

/-- **Pillar 1 — Parallel `RAKE` + `COMPRESS` Core Theorem (`treeContraction_core_pillar`):**
Packages the `LinearSummary` monoid laws, choice-free semantic preservation, exact `3/4`
geometric shrinking, `≤ 3 * Nat.log2 |T| + 3` round termination, and linear total work `≤ 7 * |T| + 3`. -/
theorem treeContraction_core_pillar :
    ((∀ s₁ s₂ s₃ : LinearSummary, (s₁.comp s₂).comp s₃ = s₁.comp (s₂.comp s₃)) ∧
     (∀ s : LinearSummary, LinearSummary.id.comp s = s ∧ s.comp LinearSummary.id = s)) ∧
    (∀ T : BinTree Bool LinearSummary, (rakeCompressStep boolAlg T).eval = T.eval) ∧
    (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β),
      4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1)) ∧
    (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) {k : Nat},
      rakeCompressRounds T.size ≤ k → (rakeCompressIter alg k T).size = 1) ∧
    (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β),
      rakeCompressTotalWork alg (rakeCompressRounds T.size) T ≤ 7 * T.size + 3) :=
  ⟨⟨LinearSummary.comp_assoc, fun s => ⟨LinearSummary.id_comp s, LinearSummary.comp_id s⟩⟩,
   rakeCompress_eval_eq,
   fun alg T => rakeCompress_size_shrink alg T,
   fun {_ _} alg T {_} hk => rakeCompress_terminates_log alg T hk,
   fun alg T => rakeCompressTotalWork_le alg T⟩

/-- **Pillar 2 — Buss (1993) `BFVP` Evaluation & Linear-Size `O(log N)`-Depth Circuits
(`buss93_bfvp_circuit_pillar`):**
Packages `evalByTreeContraction`, the depth-`n` linear caterpillar witness, direct linear-size
(`≤ 10 * |F|`) `O(log |F|)`-depth (`≤ 12 * log₂ |F| + 12`) `treeContractionToNC1Circuit`,
`treeContractionToNC1Formula`, unconditional `bfvp_in_nc1_via_tree_contraction`, and exact
agreement with Buss (1987) and Spira (1971). -/
theorem buss93_bfvp_circuit_pillar :
    (∀ (ρ : Nat → Bool) (F : BoolFormula),
      evalByTreeContraction ρ F = bfvpEval ρ F ∧
      rakeCompressTotalWork boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F) ≤
        7 * F.size + 3) ∧
    (∀ (ρ : Nat → Bool) (n : Nat),
      (caterpillarFormula n).depth = n ∧
      evalByTreeContraction ρ (caterpillarFormula n) = bfvpEval ρ (caterpillarFormula n) ∧
      rakeCompressRounds (caterpillarFormula n).size = 3 * Nat.log2 (2 * n + 1) + 3) ∧
    (∀ (n : Nat) (F : BoolFormula), F.WellFormed n →
      let C := treeContractionToNC1Circuit n F
      let Φ := treeContractionToNC1Formula F
      C.WellFormed ∧ C.varCount = n ∧
      C.depth ≤ 12 * Nat.log2 F.size + 12 ∧ C.gates.length ≤ 10 * F.size ∧
      (∀ x : Word, C.eval x = bfvpEvalWord x F) ∧
      Φ.WellFormed n ∧ Φ.depth ≤ 12 * Nat.log2 F.size + 12 ∧
      Φ.size ≤ 2 ^ 14 * (F.size + 1) ^ 12 ∧
      (∀ x : Word, Φ.eval x = bfvpEvalWord x F)) ∧
    (∀ L : Word → Bool,
      (∃ (A k : Nat) (F : Nat → BoolFormula),
        (∀ n, (F n).WellFormed n) ∧
        (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
        (∀ n, ∀ x : Word, x.length = n → bfvpEvalWord x (F n) = L x)) →
      InLogDepthCircuit L ∧ InAlogtime L ∧ InNC1 L ∧
      ProjReduces L bfvpWord ∧ NC1Reduces L bfvpWord) ∧
    (∀ (n : Nat) (F : BoolFormula), F.WellFormed n → ∀ x : Word,
      evalByTreeContractionWord x F = (bussToCircuit n F).eval x ∧
      (treeContractionToNC1Circuit n F).eval x = (bussToCircuit n F).eval x ∧
      (treeContractionToNC1Formula F).eval x = (bussToNC1Formula F).eval x ∧
      (treeContractionToNC1Circuit n F).eval x = (bussEvalGame F).eval x ∧
      (treeContractionToNC1Circuit n F).eval x = (spiraBalance F.toBForm).bEval (lookup x)) := by
  refine ⟨fun ρ F => ⟨evalByTreeContraction_eq_eval ρ F, evalByTreeContraction_work_le_linear ρ F⟩,
    fun ρ n =>
      let h := caterpillar_eval_log_rounds ρ n
      ⟨h.1, h.2.1, h.2.2.1⟩,
    fun n F hv => ?_,
    fun _ hF => bfvp_in_nc1_via_tree_contraction hF,
    treeContraction_agrees_with_buss87_and_spira⟩
  obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ := treeContractionToNC1Circuit_spec n F hv
  obtain ⟨hF1, hF2, hF3, hF4⟩ := treeContractionToNC1Formula_spec n F hv
  exact ⟨hC1, hC2, hC3, hC4, hC5, hF1, hF2, hF3, hF4⟩

/-- **Pillar 3 — Constructive Formula Balancing, Direct Frege Proofs, Pebble Games, & `VNC¹`
(`buss93_formula_balancing_and_frege_pillar`):**
Packages choice-free `balanceFormula`, direct tree-contraction `DAGFregeProof (φ ↔ balanceFormula φ)`,
`O(log |φ|)`-depth `DAG`/`Tree` `spiraBalance φ ↔ balanceFormula φ`, `NC¹`-Frege p-simulation
targeting `balanceFormula φ`, alternating & round pebble games, and the `VNC¹` translation. -/
theorem buss93_formula_balancing_and_frege_pillar :
    (∀ φ : BForm,
      (∀ ρ : Nat → Bool, (balanceFormula φ).bEval ρ = φ.bEval ρ) ∧
      (balanceFormula φ).bDepth ≤ 18 * Nat.log2 φ.bSize + 18 ∧
      (balanceFormula φ).bSize ≤ 12288 * φ.bSize ^ 12 ∧
      (frege_proves_balanceFormula_iff φ).dagSize ≤ 2 * 10 ^ 16 * φ.bSize ^ 24) ∧
    (∀ φ : BForm,
      (∃ π : DAGFregeProof ((spiraBalance φ).iff (balanceFormula φ)),
        π.dagSize ≤ 10 ^ 200 * (φ.bSize + 1) ^ 240 ∧
        π.dagMaxDepth ≤ 400 * Nat.log2 (φ.bSize + 2) + 1400) ∧
      (∃ τ : TreeFregeProof ((spiraBalance φ).iff (balanceFormula φ)),
        τ.treeSize ≤ (10 ^ 200) ^ 3 * ((φ.bSize + 1) ^ 240) ^ 3 ∧
        τ.treeMaxDepth ≤ 1000 * Nat.log2 (φ.bSize + 2) + 3500)) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      (∃ π' : DAGFregeProof (balanceFormula φ),
        π'.dagSize ≤ 10 ^ 201 * (π.dagSize + 1) ^ 240 ∧
        π'.dagMaxDepth ≤ 400 * Nat.log2 (π.dagSize + 2) + 1450) ∧
      (∃ τ' : TreeFregeProof (balanceFormula φ),
        τ'.treeSize ≤ (10 ^ 204) ^ 3 * ((π.dagSize + 1) ^ 240) ^ 3 ∧
        τ'.treeMaxDepth ≤ 1000 * Nat.log2 (π.dagSize + 2) + 3400)) ∧
    ((∀ (n : Nat) (F : BoolFormula), F.WellFormed n →
        (contractionEvalGame F).valid n = true ∧
        (contractionEvalGame F).timeDepth ≤ 12 * Nat.log2 F.size + 12 ∧
        (∀ x : Word, AlogtimeAcc (contractionEvalGame F) x ↔ bfvpEvalWord x F = true)) ∧
     (∀ (T : BinTree Bool LinearSummary) (v : Bool),
        ContractionPebbleWins (rakeCompressRounds T.size) T v ↔ T.eval = v)) ∧
    (∀ (Γ Δ : List SigmaB0Form), VNC1Proof [] Γ (Δ.map .s0) →
      ∃ (c₁ c₂ k cT₁ cT₂ kT : Nat), ∀ n : Nat,
        let φn := bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                           (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
        (∃ D : DAGFregeProof (balanceFormula φn),
          D.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
          D.dagSize ≤ (n + 2) ^ k) ∧
        (∃ T : TreeFregeProof (balanceFormula φn),
          T.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
          T.treeSize ≤ (n + 2) ^ kT)) :=
  ⟨fun φ => ⟨fun ρ => balanceFormula_eval_eq ρ φ, balanceFormula_depth_le_log φ,
     balanceFormula_size_poly φ, frege_proves_balanceFormula_iff_size φ⟩,
   logDepthFrege_spiraBalance_iff_balanceFormula,
   fun π => logDepthFrege_p_simulates_via_balanceFormula π,
   ⟨contractionEvalGame_spec, contractionPebble_iff_eval⟩,
   vnc1_proof_translates_to_treeContraction_frege⟩

/-! ## Section 2: Grand Unified Capstone Atlas -/

/-- **Grand Atlas — Buss (1993) Parallel Tree Contraction, `BFVP ∈ NC¹`, Formula Balancing,
`NC¹`-Frege, & Published Robustness Synthesis (`buss93_tree_contraction_bfvp_grand_atlas`):**
Unifies all five verified pillars into one self-contained theorem:
1. Miller–Reif / Buss (1993) parallel `RAKE` + `COMPRESS` core (`LinearSummary` monoid, choice-free
   evaluation invariance, exact `3/4` shrinking, `3 * log₂ |T| + 3` rounds, `7 * |T| + 3` work);
2. Buss (1993) `BFVP` evaluation, linear-depth caterpillar collapse, direct linear-size
   (`≤ 10 * |F|`) `O(log |F|)`-depth circuit compiler, `BFVP ∈ NC¹ = ALOGTIME`, and exact agreement
   with Buss (1987) and Spira (1971);
3. Choice-free `balanceFormula`, direct proof-carrying contraction `DAGFregeProof (φ ↔ balanceFormula φ)`,
   `O(log |φ|)`-depth `DAG`/`Tree` Frege equivalence and `NC¹`-Frege simulation, alternating and
   round pebble games, and `VNC¹ → tree-contraction-balanced NC¹-Frege` translation;
4. Published `FormulaEvalAndNC1Atlas` (`BFVP` `NC¹`-completeness, `CVP` `P`-completeness and
   4-way `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹` collapse, uniform `ALOGTIME = NC¹`);
5. Published `FregeTreeAndLogDepthEquiv` and `FregeRobustnessAndInvarianceAtlas`
   (`Tree-Frege ≡_p DAG-Frege ≡_p Deduction-Frege ≡_p NC¹-Frege` across arbitrary complete bases). -/
theorem buss93_tree_contraction_bfvp_grand_atlas :
    -- (1) Parallel RAKE + COMPRESS core
    (((∀ s₁ s₂ s₃ : LinearSummary, (s₁.comp s₂).comp s₃ = s₁.comp (s₂.comp s₃)) ∧
      (∀ s : LinearSummary, LinearSummary.id.comp s = s ∧ s.comp LinearSummary.id = s)) ∧
     (∀ T : BinTree Bool LinearSummary, (rakeCompressStep boolAlg T).eval = T.eval) ∧
     (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β),
       4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1)) ∧
     (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) {k : Nat},
       rakeCompressRounds T.size ≤ k → (rakeCompressIter alg k T).size = 1) ∧
     (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β),
       rakeCompressTotalWork alg (rakeCompressRounds T.size) T ≤ 7 * T.size + 3)) ∧
    -- (2) Buss (1993) BFVP evaluation & linear-size O(log N)-depth circuits
    ((∀ (ρ : Nat → Bool) (F : BoolFormula),
       evalByTreeContraction ρ F = bfvpEval ρ F ∧
       rakeCompressTotalWork boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F) ≤
         7 * F.size + 3) ∧
     (∀ (ρ : Nat → Bool) (n : Nat),
       (caterpillarFormula n).depth = n ∧
       evalByTreeContraction ρ (caterpillarFormula n) = bfvpEval ρ (caterpillarFormula n) ∧
       rakeCompressRounds (caterpillarFormula n).size = 3 * Nat.log2 (2 * n + 1) + 3) ∧
     (∀ (n : Nat) (F : BoolFormula), F.WellFormed n →
       let C := treeContractionToNC1Circuit n F
       let Φ := treeContractionToNC1Formula F
       C.WellFormed ∧ C.varCount = n ∧
       C.depth ≤ 12 * Nat.log2 F.size + 12 ∧ C.gates.length ≤ 10 * F.size ∧
       (∀ x : Word, C.eval x = bfvpEvalWord x F) ∧
       Φ.WellFormed n ∧ Φ.depth ≤ 12 * Nat.log2 F.size + 12 ∧
       Φ.size ≤ 2 ^ 14 * (F.size + 1) ^ 12 ∧
       (∀ x : Word, Φ.eval x = bfvpEvalWord x F)) ∧
     (∀ L : Word → Bool,
       (∃ (A k : Nat) (F : Nat → BoolFormula),
         (∀ n, (F n).WellFormed n) ∧
         (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
         (∀ n, ∀ x : Word, x.length = n → bfvpEvalWord x (F n) = L x)) →
       InLogDepthCircuit L ∧ InAlogtime L ∧ InNC1 L ∧
       ProjReduces L bfvpWord ∧ NC1Reduces L bfvpWord) ∧
     (∀ (n : Nat) (F : BoolFormula), F.WellFormed n → ∀ x : Word,
       evalByTreeContractionWord x F = (bussToCircuit n F).eval x ∧
       (treeContractionToNC1Circuit n F).eval x = (bussToCircuit n F).eval x ∧
       (treeContractionToNC1Formula F).eval x = (bussToNC1Formula F).eval x ∧
       (treeContractionToNC1Circuit n F).eval x = (bussEvalGame F).eval x ∧
       (treeContractionToNC1Circuit n F).eval x = (spiraBalance F.toBForm).bEval (lookup x))) ∧
    -- (3) Formula balancing, direct Frege proofs, pebble games, & VNC¹
    ((∀ φ : BForm,
       (∀ ρ : Nat → Bool, (balanceFormula φ).bEval ρ = φ.bEval ρ) ∧
       (balanceFormula φ).bDepth ≤ 18 * Nat.log2 φ.bSize + 18 ∧
       (balanceFormula φ).bSize ≤ 12288 * φ.bSize ^ 12 ∧
       (frege_proves_balanceFormula_iff φ).dagSize ≤ 2 * 10 ^ 16 * φ.bSize ^ 24) ∧
     (∀ φ : BForm,
       (∃ π : DAGFregeProof ((spiraBalance φ).iff (balanceFormula φ)),
         π.dagSize ≤ 10 ^ 200 * (φ.bSize + 1) ^ 240 ∧
         π.dagMaxDepth ≤ 400 * Nat.log2 (φ.bSize + 2) + 1400) ∧
       (∃ τ : TreeFregeProof ((spiraBalance φ).iff (balanceFormula φ)),
         τ.treeSize ≤ (10 ^ 200) ^ 3 * ((φ.bSize + 1) ^ 240) ^ 3 ∧
         τ.treeMaxDepth ≤ 1000 * Nat.log2 (φ.bSize + 2) + 3500)) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
       (∃ π' : DAGFregeProof (balanceFormula φ),
         π'.dagSize ≤ 10 ^ 201 * (π.dagSize + 1) ^ 240 ∧
         π'.dagMaxDepth ≤ 400 * Nat.log2 (π.dagSize + 2) + 1450) ∧
       (∃ τ' : TreeFregeProof (balanceFormula φ),
         τ'.treeSize ≤ (10 ^ 204) ^ 3 * ((π.dagSize + 1) ^ 240) ^ 3 ∧
         τ'.treeMaxDepth ≤ 1000 * Nat.log2 (π.dagSize + 2) + 3400)) ∧
     ((∀ (n : Nat) (F : BoolFormula), F.WellFormed n →
         (contractionEvalGame F).valid n = true ∧
         (contractionEvalGame F).timeDepth ≤ 12 * Nat.log2 F.size + 12 ∧
         (∀ x : Word, AlogtimeAcc (contractionEvalGame F) x ↔ bfvpEvalWord x F = true)) ∧
      (∀ (T : BinTree Bool LinearSummary) (v : Bool),
         ContractionPebbleWins (rakeCompressRounds T.size) T v ↔ T.eval = v)) ∧
     (∀ (Γ Δ : List SigmaB0Form), VNC1Proof [] Γ (Δ.map .s0) →
       ∃ (c₁ c₂ k cT₁ cT₂ kT : Nat), ∀ n : Nat,
         let φn := bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                            (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
         (∃ D : DAGFregeProof (balanceFormula φn),
           D.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
           D.dagSize ≤ (n + 2) ^ k) ∧
         (∃ T : TreeFregeProof (balanceFormula φn),
           T.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
           T.treeSize ≤ (n + 2) ^ kT))) ∧
    -- (4) Published FormulaEvalAndNC1Atlas bridge
    ((∀ L : Word → Bool, InUniformAlogtime L ↔ InUniformNC1 L) ∧
     (InAlogtime bfvpWord ∧ InNC1 bfvpWord ∧
      (∀ L : Word → Bool, InNC1 L ↔ ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L ↔ NC1Reduces L bfvpWord)) ∧
     ((ProjReduces cvpWord bfvpWord ↔ NC1Reduces cvpWord bfvpWord) ∧
      (NC1Reduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L))) ∧
    -- (5) Published FregeTreeAndLogDepthEquiv & FregeRobustnessAndInvarianceAtlas bridge
    (((∀ {φ : BForm} (π : TreeFregeProof φ),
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
       CNFPEquiv (deductionFregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂))) := by
  have hB := bfvp_is_nc1_complete
  have hC := cvp_reduces_to_bfvp_iff_p_eq_nc1
  have hF := frege_tree_dag_logdepth_grand_synthesis
  refine ⟨treeContraction_core_pillar,
    buss93_bfvp_circuit_pillar,
    buss93_formula_balancing_and_frege_pillar,
    ⟨alogtime_iff_uniform_nc1,
     ⟨hB.1, hB.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩,
     ⟨hC.1, hC.2.1⟩⟩,
    ⟨hF.1, fun sys₁ ops₁ sys₂ ops₂ =>
      let hR := all_frege_geometries_and_bases_p_equiv sys₁ ops₁ sys₂ ops₂
      ⟨hR.1, hR.2.1, hR.2.2.1⟩⟩⟩

end PNP.TreeContractionAndBFVPAtlas
