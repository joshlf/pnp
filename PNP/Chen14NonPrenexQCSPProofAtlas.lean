/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Chen14QCSPJudgementProofCore
import PNP.Chen14ClauseJudgementAndQResCore
import PNP.Chen14JudgeConsistencyAndTracesTheorem

/-!
# Atlas: Non-Prenex QCSP Judgement Proofs, QCBF/Q-Res, Traces, and `k`-Consistency

This module collects the main theorems from `PNP.Chen14QCSPJudgementProofCore`,
`PNP.Chen14ClauseJudgementAndQResCore`, and `PNP.Chen14JudgeConsistencyAndTracesTheorem`
formalizing Hubie Chen (*Beyond Q-Resolution and Prenex Form: A Proof System for Quantified
Constraint Satisfaction*, *LMCS* 10(4:14):1–21, 2014), together with `decide`-verified and
explicitly constructed finite witnesses:

1. **Grand atlas (`chen14_nonprenex_qcsp_proof_atlas`):** Soundness and completeness of QCSP
   judgement proofs (`Theorem 3.6`), exact quantitative equivalence with QCBF clause judgements
   (`Theorems A.1`, repaired `A.2` with `s * 3^w` bound, and `4.3`), Q-Resolution simulation and
   first-order soundness (`Theorem 4.4`), exact bijection between `Detect_Falsity` traces and
   non-vacuous tree-like clause judgement proofs (`Theorems B.1`, `B.2`, and `4.5`),
   `k`-judgement-consistency duality (`Theorem 5.3`), fixed-point decider and polynomial-exponent
   bound (`Theorem 5.4`), quantifier-pushing invariance (`Lemma 5.6`), and completeness on
   bounded Q-width instances (`Theorem 5.5`).
2. **Worked finite witnesses:**
   - Chen's `Example 3.1` / `Example 3.4` (`sat` vs modified `unsat` edge relation), including
     derivable `(4, {x}, {x ↦ a})` and width-3 refutation of the falsified variant;
   - a non-prenex closed QCBF witness with `TreeClauseProof.nonFlowCount = 9` matched by an exact
     `DetectFalsityTrace.nodeCount = 9` trace (`Theorem 4.5`);
   - explicit boundary separations for every repaired guard/bound: nonempty sort universes,
     edge-intersection domain `V ⊆ free(i) ∩ free(j)`, the `(trivial)` base rule when
     `k < maxArity`, the `s * 3^w` clause-count bound vs `s * max(w * 2^(w-1), 1)` and
     `s * max(w * 3^(w-1), 1)` at `w = 1..3`, non-`y` clause retention in `(∀-removal)`, strict
     `nodeCount < nonFlowCount` drop under vacuous `(∀-removal)`, and the `Rule (2) ∃` reverse
     separation (`JudgeConsistent` fails at `k = 4` before pushing `∃` inward and holds at
     `k = 4` after pushing `∃` inward over `B = Bool`).
-/

namespace PNP.Chen14NonPrenexQCSPProofAtlas

open PNP.Chen14QCSPJudgementProofCore
open PNP.Chen14ClauseJudgementAndQResCore
open PNP.Chen14JudgeConsistencyAndTracesTheorem

/-! ## Section 1: Grand Formalization Atlas -/

/-- **Non-prenex QCSP proof complexity atlas (`chen14_nonprenex_qcsp_proof_atlas`):**
bundles all core theorems across the QCSP judgement system, propositional QCBF translation and
Q-Resolution simulation, `Detect_Falsity` trace equivalence, `k`-consistency duality,
fixed-point decider, and Q-width quantifier-pushing completeness. -/
theorem chen14_nonprenex_qcsp_proof_atlas :
    (type_of% @theorem36_soundness) ∧
    (type_of% @theorem36_completeness) ∧
    (type_of% @theorem36_empty_judgement_iff_false) ∧
    (type_of% @thmA1_clauseProof_to_constraintProof) ∧
    (type_of% @thmA2_constraintProof_to_clauseProof) ∧
    (type_of% @thmA2_empty_clause_of_empty_constraint) ∧
    (type_of% @theorem43_equivalence) ∧
    (type_of% @clauseJudgement_root_empty_iff_false) ∧
    (type_of% @PrenexQCBF.qres_sim_clauseJudgement) ∧
    (type_of% @PrenexQCBF.qres_sound) ∧
    (type_of% @thmB1_proof_to_trace) ∧
    (type_of% @thmB2_trace_to_proof) ∧
    (type_of% @thm45_trace_iff_treeClauseProof) ∧
    (type_of% @thm53_judgeConsistent_iff_kConstraintSystem) ∧
    (type_of% @thm54_decider_iff) ∧
    (type_of% @thm54_iteration_bound) ∧
    (type_of% @lemma56_exact_pushing_invariant) ∧
    (type_of% @lemma56_quantifier_pushing_monotone) ∧
    (type_of% @thm55_pushed_completeness) ∧
    (type_of% @thm55_qwidth_completeness) :=
  ⟨@theorem36_soundness, @theorem36_completeness, @theorem36_empty_judgement_iff_false,
    @thmA1_clauseProof_to_constraintProof, @thmA2_constraintProof_to_clauseProof,
    @thmA2_empty_clause_of_empty_constraint, @theorem43_equivalence,
    @clauseJudgement_root_empty_iff_false, @PrenexQCBF.qres_sim_clauseJudgement,
    @PrenexQCBF.qres_sound,
    @thmB1_proof_to_trace, @thmB2_trace_to_proof, @thm45_trace_iff_treeClauseProof,
    @thm53_judgeConsistent_iff_kConstraintSystem, @thm54_decider_iff, @thm54_iteration_bound,
    @lemma56_exact_pushing_invariant, @lemma56_quantifier_pushing_monotone,
    @thm55_pushed_completeness, @thm55_qwidth_completeness⟩

/-! ## Section 2: Worked Witness for Chen (2014) Examples 3.1 and 3.4 -/

/-- Two-sorted binary-relation signature for Chen (2014) Examples 3.1 and 3.4:
variable `0` (`x`) has sort `0`, variable `1` (`y`) has sort `1`, and `E` (`0`) has arity `[0, 1]`. -/
def ex34Sig : QCSignature where
  varSort := fun v => if v == 0 then 0 else 1
  relArity := fun _ => [0, 1]

/-- Sentence `φ = ∃ x ∀ y (E(x, y) ∧ ∃ x E(x, y))` from Chen (2014) Examples 3.1 and 3.4. -/
def ex34Phi : QCFormula :=
  .ex 0 (.all 1 (.conj [.atom 0 [0, 1], .ex 0 (.atom 0 [0, 1])]))

/-- Satisfiable 3-element edge structure from Example 3.4 (`0 → {0,1,2}`, `1 → {1}`, `2 → {2}`). -/
def ex34StrSat : QCStructure ex34Sig where
  domSize := fun _ => 3
  domSize_pos := fun _ => Nat.zero_lt_succ 2
  domBound := 3
  domSize_le := fun _ => Nat.le_refl 3
  relInterp := fun _ args =>
    match args with
    | [x, y] => x == 0 || (x == 1 && y == 1) || (x == 2 && y == 2)
    | _ => false

/-- Falsifiable variant of Example 3.4 omitting edge `(0, 2)` so no `x` reaches all `y`. -/
def ex34StrUnsat : QCStructure ex34Sig where
  domSize := fun _ => 3
  domSize_pos := fun _ => Nat.zero_lt_succ 2
  domBound := 3
  domSize_le := fun _ => Nat.le_refl 3
  relInterp := fun _ args =>
    match args with
    | [x, y] => (x == 0 && (y == 0 || y == 1)) || (x == 1 && y == 1) || (x == 2 && y == 2)
    | _ => false

/-- Example 3.4 derivations on `ex34StrSat`: `(4, {x}, {x ↦ 0})` and `(6, {x}, {x ↦ 0,1,2})`. -/
def ex34SatProof : List Judgement :=
  let v01 : VarSet := SortedSet.ofList [0, 1]
  let v0 : VarSet := SortedSet.singleton 0
  let fe := atomConstraint ex34Sig ex34StrSat 0 [0, 1]
  let g := univElimConstraint ex34Sig ex34StrSat 1 v01 fe
  let fe6 := atomConstraint ex34Sig ex34StrSat 0 [0, 1]
  let h := projConstraint ex34Sig ex34StrSat v0 fe6
  [⟨4, v01, fe⟩, ⟨3, v01, fe⟩, ⟨2, v0, g⟩, ⟨3, v0, g⟩, ⟨4, v0, g⟩, ⟨6, v01, fe6⟩, ⟨6, v0, h⟩]

/-- Example 3.4 `ex34StrSat` satisfies `ex34Phi` and validates both `(4, {x}, g)` (`|g| = 1`)
and `(6, {x}, h)` (`|h| = 3`). -/
theorem ex34_sat_witness :
    ModelsQC ex34Sig ex34StrSat ex34Phi ∧
    IsJudgementProof ex34Phi ex34Sig ex34StrSat ex34SatProof ∧
    (univElimConstraint ex34Sig ex34StrSat 1 (SortedSet.ofList [0, 1])
      (atomConstraint ex34Sig ex34StrSat 0 [0, 1])).card = 1 ∧
    (projConstraint ex34Sig ex34StrSat (SortedSet.singleton 0)
      (atomConstraint ex34Sig ex34StrSat 0 [0, 1])).card = 3 :=
  ⟨⟨defaultEnv ex34Sig, validEnv_defaultEnv ex34Sig ex34StrSat, by decide⟩,
    by decide, by decide, by decide⟩

/-- Explicit refutation proof deriving `(1, ∅, ∅)` on `ex34StrUnsat` in width `2`. -/
def ex34UnsatProof : List Judgement :=
  let v01 : VarSet := SortedSet.ofList [0, 1]
  let v0 : VarSet := SortedSet.singleton 0
  let fe := atomConstraint ex34Sig ex34StrUnsat 0 [0, 1]
  let g := univElimConstraint ex34Sig ex34StrUnsat 1 v01 fe
  let bot2 := projConstraint ex34Sig ex34StrUnsat SortedSet.empty g
  [⟨4, v01, fe⟩, ⟨3, v01, fe⟩, ⟨2, v0, g⟩, ⟨2, SortedSet.empty, bot2⟩,
    ⟨1, SortedSet.empty, SortedSet.empty⟩]

/-- Modified Example 3.4 structure `ex34StrUnsat` has a valid width-2 refutation and therefore
violates `ex34Phi` under every valid environment (`¬ ModelsQC`). -/
theorem ex34_unsat_witness :
    IsJudgementProof ex34Phi ex34Sig ex34StrUnsat ex34UnsatProof ∧
    proofWidth ex34UnsatProof ≤ 2 ∧
    ⟨1, SortedSet.empty, SortedSet.empty⟩ ∈ ex34UnsatProof ∧
    ¬ ModelsQC ex34Sig ex34StrUnsat ex34Phi := by
  have hpf : IsJudgementProof ex34Phi ex34Sig ex34StrUnsat ex34UnsatProof := by decide
  have hw : proofWidth ex34UnsatProof ≤ 2 := by decide
  have hmem : ⟨1, SortedSet.empty, SortedSet.empty⟩ ∈ ex34UnsatProof := by decide
  refine ⟨hpf, hw, hmem, fun ⟨env, henv, hev⟩ => ?_⟩
  have hf := theorem36_soundness hpf hmem rfl env henv
  rw [hev] at hf; contradiction

/-! ## Section 3: Exact `9 == 9` Non-Prenex QCBF & `Detect_Falsity` Witness (`Theorem 4.5`) -/

/-- Closed non-prenex false QCBF with 4 clauses, 3 resolutions, and 2 non-vacuous `(∀-removal)`
steps (`4 + 3 + 2 = 9` non-flow judgements). -/
def qcbfNine : QCBFFormula :=
  let c1 : Clause := ((Clause.empty.insert 0 true).insert 1 true).insert 2 true
  let c2 : Clause := ((Clause.empty.insert 0 true).insert 2 false).insert 3 true
  let c3 : Clause := ((Clause.empty.insert 0 true).insert 3 false).insert 4 true
  let c4 : Clause := (Clause.empty.insert 0 true).insert 4 false
  .all 0 (.ex 2 (.all 1 (.ex 3 (.ex 4 (.conj [.clause c1, .clause c2, .clause c3, .clause c4])))))

/-- Explicit non-vacuous `TreeClauseProof` refuting `qcbfNine` in `9` non-flow judgements. -/
def qcbfNineProof : TreeClauseProof qcbfNine ⟨1, Clause.empty⟩ :=
  let c1 : Clause := ((Clause.empty.insert 0 true).insert 1 true).insert 2 true
  let c2 : Clause := ((Clause.empty.insert 0 true).insert 2 false).insert 3 true
  let c3 : Clause := ((Clause.empty.insert 0 true).insert 3 false).insert 4 true
  let c4 : Clause := (Clause.empty.insert 0 true).insert 4 false
  let c12 : Clause := ((Clause.empty.insert 0 true).insert 1 true).insert 3 true
  let c123 : Clause := ((Clause.empty.insert 0 true).insert 1 true).insert 4 true
  let c01 : Clause := (Clause.empty.insert 0 true).insert 1 true
  let c0 : Clause := Clause.empty.insert 0 true
  let body0 := QCBFFormula.ex 2 (.all 1 (.ex 3 (.ex 4
    (.conj [.clause c1, .clause c2, .clause c3, .clause c4]))))
  let body1 := QCBFFormula.ex 3 (.ex 4 (.conj [.clause c1, .clause c2, .clause c3, .clause c4]))
  let l1 := TreeClauseProof.upwardFlow 6 7 c1 (by decide) (by decide)
    (.leaf 7 c1 (by decide) rfl)
  let l2 := TreeClauseProof.upwardFlow 6 8 c2 (by decide) (by decide)
    (.leaf 8 c2 (by decide) rfl)
  let r12 := TreeClauseProof.resolve 6 c1 c2 c12 2 (by decide) l1 l2
  let l3 := TreeClauseProof.upwardFlow 6 9 c3 (by decide) (by decide)
    (.leaf 9 c3 (by decide) rfl)
  let r123 := TreeClauseProof.resolve 6 c12 c3 c123 3 (by decide) r12 l3
  let l4 := TreeClauseProof.upwardFlow 6 10 c4 (by decide) (by decide)
    (.leaf 10 c4 (by decide) rfl)
  let r01 := TreeClauseProof.resolve 6 c123 c4 c01 4 (by decide) r123 l4
  let u5 := TreeClauseProof.upwardFlow 5 6 c01 (by decide) (by decide) r01
  let u4 := TreeClauseProof.upwardFlow 4 5 c01 (by decide) (by decide) u5
  let ue1 := TreeClauseProof.univElim 3 4 1 body1 c01 (by decide) rfl u4
  let u2 := TreeClauseProof.upwardFlow 2 3 c0 (by decide) (by decide) ue1
  TreeClauseProof.univElim 1 2 0 body0 c0 (by decide) rfl u2

/-- Exact `9 == 9` non-prenex QCBF / `Detect_Falsity` trace node-count witness (`Theorem 4.5`). -/
theorem qcbf_nine_trace_witness :
    qcbfNine.freeVars = SortedSet.empty ∧
    qcbfNineProof.IsNonVacuousUnivElim ∧
    qcbfNineProof.nonFlowCount = 9 ∧
    (∃ T : DetectFalsityTrace, T.IsValid qcbfNine ∧
      T.rootLabel = (SortedSet.empty, SortedMap.empty) ∧ T.nodeCount = 9) ∧
    (∀ ρ : Nat → Bool, qcbfNine.evalQCBF ρ = false) := by
  have hcl : qcbfNine.freeVars = SortedSet.empty := by decide
  have hnv : qcbfNineProof.IsNonVacuousUnivElim := by
    dsimp only [qcbfNineProof, TreeClauseProof.IsNonVacuousUnivElim]; decide
  have hcnt : qcbfNineProof.nonFlowCount = 9 := rfl
  obtain ⟨T, hTv, hTr, hTc⟩ := thmB1_proof_to_trace hcl qcbfNineProof hnv
  have hfalse : ∀ ρ : Nat → Bool, qcbfNine.evalQCBF ρ = false :=
    (clauseJudgement_root_empty_iff_false qcbfNine).mp
      ⟨qcbfNineProof.toProof, qcbfNineProof.isClauseJudgementProof_toProof,
        qcbfNineProof.root_mem_toProof⟩
  exact ⟨hcl, hnv, hcnt, ⟨T, hTv, hTr, hTc.trans hcnt⟩, hfalse⟩

/-! ## Section 4: Boundary Counterexamples & Repaired Guard/Bound Witnesses -/

/-- Witness showing why `0 < domSize s` (nonempty sorts) is necessary for soundness:
if sort `0` were allowed to be empty, `∀ y, R()` with empty `R` would be vacuously true
while deriving the empty judgement; with nonempty `domSize 0 = 1`, `evalQC = false` matches
empty-judgement derivability. -/
theorem emptySort_soundness_guard_witness :
    let sig : QCSignature := ⟨fun _ => 0, fun _ => []⟩
    let B : QCStructure sig :=
      ⟨fun _ => 1, fun _ => Nat.zero_lt_one, 1, fun _ => Nat.le_refl 1, fun _ _ => false⟩
    let φ : QCFormula := .all 0 (.atom 0 [])
    (∀ env : Nat → Nat, (∀ v, env v < 0) → QCFormula.evalQC sig B env φ = true) ∧
    (∃ P : List Judgement, IsJudgementProof φ sig B P ∧
      ⟨1, SortedSet.empty, SortedSet.empty⟩ ∈ P) ∧
    (∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env φ = false) := by
  intro sig B φ
  have hpf : IsJudgementProof φ sig B [⟨2, SortedSet.empty, SortedSet.empty⟩,
      ⟨1, SortedSet.empty, SortedSet.empty⟩] := by decide
  refine ⟨fun env h => False.elim (Nat.not_lt_zero _ (h 0)),
    ⟨_, hpf, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
    (theorem36_empty_judgement_iff_false φ sig B).mp
      ⟨_, hpf, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩⟩

/-- Witness showing `V ⊆ free(φ(j))` does not imply `V ⊆ free(φ(i))` across a parent
universal quantifier edge `(i, j)` (`V = {0} ⊆ free(2)` yet `0 ∉ free(1)`). -/
theorem edge_intersection_guard_witness :
    let φ : QCFormula := .all 0 (.atom 0 [0])
    let V : VarSet := SortedSet.singleton 0
    φ.isParent 1 2 = true ∧
    V.subset (φ.subformulaAt 2).freeVars ∧
    ¬ V.subset (φ.subformulaAt 1).freeVars :=
  ⟨by decide, by decide, by decide⟩

/-- Witness showing that when `k < φ.maxArity` (`1 < 2`), no `(atom)` step derives any
judgement at the binary atom node `(3, R(0, 1))`, whereas `(trivial)` supplies `(3, {1}, B^{1})`. -/
theorem trivial_rule_needed_when_k_lt_maxArity :
    let sig : QCSignature := ⟨fun _ => 0, fun r => if r == 0 then [0, 1] else [0]⟩
    let B : QCStructure sig :=
      ⟨fun _ => 2, fun _ => Nat.zero_lt_succ 1, 2, fun _ => Nat.le_refl 2, fun _ _ => true⟩
    let φ : QCFormula := .ex 0 (.ex 1 (.conj [.atom 0 [0, 1], .atom 1 [0]]))
    let jTriv : Judgement := ⟨4, SortedSet.singleton 1, allAssigns sig B (SortedSet.singleton 1)⟩
    φ.maxArity = 2 ∧ 1 < φ.maxArity ∧
    (∀ prev, ValidStep φ sig B prev jTriv) ∧
    (jTriv.vars.card ≤ 1) := by
  intro sig B φ jTriv
  refine ⟨by decide, by decide, fun prev => ?_, by decide⟩
  exact ValidStep.trivial 4 (SortedSet.singleton 1) (by decide) (by decide)

/-- Witness confirming exact non-tautological clause counts on `w = 1, 2` variables and why
`s * 3^w` strictly improves and repairs `s * max (w * 2^(w-1)) 1` and `s * max (w * 3^(w-1)) 1`:
at `w = 1`, `4 + 2*2 = 8 > 7 * 1` while `7 * 3^1 = 21`; at `w = 2`, `allClausesOn {0}` has
`3 > 2^(2-1) = 2` clauses; at `w = 3`, `allClausesOn {0, 1}` has `9 > 2^(3-1) = 4` clauses. -/
theorem thmA2_bound_tightness_witness :
    (Clause.allClausesOn (SortedSet.singleton 0)).length = 3 ∧
    (Clause.allClausesOn (SortedSet.ofList [0, 1])).length = 9 ∧
    (4 + 2 * 2 > 7 * max (1 * 3 ^ 0) 1) ∧
    (4 + 2 * 2 ≤ 7 * 3 ^ 1) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Witness showing that a child clause `α = {x ↦ false}` not mentioning universally bound `y`
still falsifies `g = {x ↦ false, y ↦ 0}` at child `j`, so dropping `y ∉ α.dom` clauses would
break `(∀-removal)` entailment. -/
theorem univElim_nonvar_clause_witness :
    let α : Clause := Clause.empty.insert 0 false
    let ρ : Nat → Bool := fun _ => true
    ¬ (1 ∈ α.dom) ∧ α.satFn ρ = false :=
  ⟨by decide, by decide⟩

/-- Witness showing vacuous `(∀-removal)` yields a strict `nodeCount < nonFlowCount` drop (`3 < 4`):
applying `thmB1_proof_to_trace_le` vs non-vacuous `thmB1_proof_to_trace` separates the two. -/
def vacuousGapFormula : QCBFFormula :=
  let cPos : Clause := Clause.empty.insert 0 true
  let cNeg : Clause := Clause.empty.insert 0 false
  .all 1 (.ex 0 (.conj [.clause cPos, .clause cNeg]))

/-- Proof using a vacuous `(∀-removal)` on variable `1` over the empty clause (`4` non-flow steps). -/
def vacuousGapProof : TreeClauseProof vacuousGapFormula ⟨1, Clause.empty⟩ :=
  let cPos : Clause := Clause.empty.insert 0 true
  let cNeg : Clause := Clause.empty.insert 0 false
  let body := QCBFFormula.ex 0 (.conj [.clause cPos, .clause cNeg])
  let l1 := TreeClauseProof.upwardFlow 3 4 cPos (by decide) (by decide)
    (.leaf 4 cPos (by decide) rfl)
  let l2 := TreeClauseProof.upwardFlow 3 5 cNeg (by decide) (by decide)
    (.leaf 5 cNeg (by decide) rfl)
  let r := TreeClauseProof.resolve 3 cPos cNeg Clause.empty 0 (by decide) l1 l2
  let u2 := TreeClauseProof.upwardFlow 2 3 Clause.empty (by decide) (by decide) r
  TreeClauseProof.univElim 1 2 1 body Clause.empty (by decide) rfl u2

private theorem vacGap_lv2 :
    IsLocatedVar vacuousGapFormula ⟨2, 0⟩ ∧
    followsLoc vacuousGapFormula ⟨2, 0⟩ 4 ∧
    followsLoc vacuousGapFormula ⟨2, 0⟩ 5 := by
  have hfl : ∀ j, j = 4 ∨ j = 5 → followsLoc vacuousGapFormula ⟨2, 0⟩ j := fun j hj => by
    refine ⟨by rcases hj with rfl | rfl <;> decide, fun m h2m hmj => ?_⟩
    obtain ⟨pm, _, hpm, _, _⟩ := isAncestor_eq_true_iff.mp hmj
    have hm_v := (validLoc_of_locToPath?_eq_some hpm).2
    have hle5 : ∀ {n : Nat}, 1 ≤ n → n ≤ 5 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by
      intro n h1 h2; omega
    have hm_le := hle5 (validLoc_of_locToPath?_eq_some hpm).1 (Nat.le_trans hm_v (by decide))
    rcases hm_le with rfl | rfl | rfl | rfl | rfl
    · exact absurd h2m (by decide)
    · exact absurd h2m (by decide)
    · decide
    · decide
    · decide
  exact ⟨⟨by decide, _, Or.inl rfl⟩, hfl 4 (Or.inl rfl), hfl 5 (Or.inr rfl)⟩

/-- Vacuous `(∀-removal)` strictly drops trace size from `nonFlowCount = 4` to `nodeCount = 3`. -/
theorem vacuous_univElim_strict_gap_witness :
    vacuousGapFormula.freeVars = SortedSet.empty ∧
    ¬ vacuousGapProof.IsNonVacuousUnivElim ∧
    vacuousGapProof.nonFlowCount = 4 ∧
    (∃ T : DetectFalsityTrace, T.IsValid vacuousGapFormula ∧
      T.rootLabel = (SortedSet.empty, SortedMap.empty) ∧
      T.nodeCount < vacuousGapProof.nonFlowCount) := by
  refine ⟨by decide, fun h => absurd h.1 (by decide), rfl, ?_⟩
  let T : DetectFalsityTrace :=
    .qbranch SortedSet.empty SortedMap.empty
      (.leaf (SortedSet.singleton ⟨2, 0⟩) (SortedMap.empty.insert 0 false) 4)
      (.leaf (SortedSet.singleton ⟨2, 0⟩) (SortedMap.empty.insert 0 true) 5)
  have hcoh_s : CoherentSet vacuousGapFormula (SortedSet.singleton ⟨2, 0⟩) :=
    ⟨fun lv h => by simp only [SortedSet.mem_singleton] at h; subst h; exact vacGap_lv2.1,
     fun lv₁ h₁ lv₂ h₂ hne => by
       simp only [SortedSet.mem_singleton] at h₁ h₂; subst h₁; subst h₂; exact False.elim (hne rfl)⟩
  have hcoh_ins : CoherentSet vacuousGapFormula (SortedSet.empty.insert ⟨2, 0⟩) :=
    ⟨fun lv h => by
       rw [SortedSet.mem_insert] at h
       rcases h with rfl | h
       · exact vacGap_lv2.1
       · exact False.elim (SortedSet.mem_empty _ h),
     fun lv₁ h₁ lv₂ h₂ hne => by
       rw [SortedSet.mem_insert] at h₁ h₂
       rcases h₁ with rfl | h1
       · exact False.elim (hne (by
           rcases h₂ with rfl | h2; exact rfl; exact False.elim (SortedSet.mem_empty _ h2)))
       · exact False.elim (SortedSet.mem_empty _ h1)⟩
  have hval : T.IsValid vacuousGapFormula := by
    refine ⟨⟨fun _ h => False.elim (SortedSet.mem_empty _ h),
        fun _ h => False.elim (SortedSet.mem_empty _ h)⟩, rfl, ?_, ?_, ?_⟩
    · refine ⟨hcoh_s, rfl, by decide, fun lv h => by
        simp only [SortedSet.mem_singleton] at h; subst h; exact vacGap_lv2.2.1,
        _, rfl, by decide, by decide⟩
    · refine ⟨hcoh_s, rfl, by decide, fun lv h => by
        simp only [SortedSet.mem_singleton] at h; subst h; exact vacGap_lv2.2.2,
        _, rfl, by decide, by decide⟩
    · exact ⟨⟨2, 0⟩, SortedSet.empty, SortedSet.empty, vacGap_lv2.1,
        fun h => SortedSet.mem_empty _ h, hcoh_ins, rfl, rfl, rfl, by decide, by decide⟩
  exact ⟨T, hval, rfl, by decide⟩

/-! ## Section 5: Reverse Separation of `Rule (2) ∃` at `k = 4` over `B = Bool` -/

/-- Boolean XOR parity signature (`R₀(a, b, c) ↔ a = b ⊕ c`, `R₁(a, b, c) ↔ a ≠ b ⊕ c`). -/
def sepSig : QCSignature where
  varSort := fun _ => 0
  relArity := fun _ => [0, 0, 0]

/-- Boolean structure `B = Bool` (`{0, 1}`) interpreting `R₀` and `R₁`. -/
def sepB : QCStructure sepSig where
  domSize := fun _ => 2
  domSize_pos := fun _ => Nat.zero_lt_succ 1
  domBound := 2
  domSize_le := fun _ => Nat.le_refl 2
  relInterp := fun r args =>
    match r, args with
    | 0, [a, b, c] => a == (b + c) % 2
    | 1, [a, b, c] => a != (b + c) % 2
    | _, _ => false

/-- Formula `θ₁ = ∃ x ((R₀(x, y₁, y₂) ∧ R₁(x, y₃, y₄)) ∧ R₀(z, y₁, y₂) ∧ R₀(z, y₃, y₄))`
with variable indices `x=0, y₁=1, y₂=2, y₃=3, y₄=4, z=5`. -/
def sepTheta1 : QCFormula :=
  .ex 0 (.conj [.conj [.atom 0 [0, 1, 2], .atom 1 [0, 3, 4]], .atom 0 [5, 1, 2], .atom 0 [5, 3, 4]])

/-- Formula `θ₂ = (∃ x (R₀(x, y₁, y₂) ∧ R₁(x, y₃, y₄))) ∧ R₀(z, y₁, y₂) ∧ R₀(z, y₃, y₄)`
obtained from `θ₁` by one `Rule (2) ∃` inward push step. -/
def sepTheta2 : QCFormula :=
  .conj [.ex 0 (.conj [.atom 0 [0, 1, 2], .atom 1 [0, 3, 4]]), .atom 0 [5, 1, 2], .atom 0 [5, 3, 4]]

/-- Explicit 17-step width-4 refutation of `sepTheta1`: joins `{x,y₁,y₂}` with `{z,y₁,y₂}` (width 4)
to project `x = z`, joins `{x,y₃,y₄}` with `{z,y₃,y₄}` (width 4) to project `x ≠ z`, and joins
on `{x, z}` to derive `∅` at root `1`. -/
def sepRefuteProof : List Judgement :=
  let v012 := SortedSet.ofList [0, 1, 2]
  let v512 := SortedSet.ofList [5, 1, 2]
  let v0125 := v012.union v512
  let v034 := SortedSet.ofList [0, 3, 4]
  let v534 := SortedSet.ofList [5, 3, 4]
  let v0345 := v034.union v534
  let v05 := SortedSet.ofList [0, 5]
  let f012 := atomConstraint sepSig sepB 0 [0, 1, 2]
  let f512 := atomConstraint sepSig sepB 0 [5, 1, 2]
  let j_eq4 := joinConstraint sepSig sepB v012 v512 f012 f512
  let j_eq := projConstraint sepSig sepB v05 j_eq4
  let f034 := atomConstraint sepSig sepB 1 [0, 3, 4]
  let f534 := atomConstraint sepSig sepB 0 [5, 3, 4]
  let j_ne4 := joinConstraint sepSig sepB v034 v534 f034 f534
  let j_ne := projConstraint sepSig sepB v05 j_ne4
  let j_bot05 := joinConstraint sepSig sepB v05 v05 j_eq j_ne
  let j_bot := projConstraint sepSig sepB SortedSet.empty j_bot05
  [⟨4, v012, f012⟩, ⟨3, v012, f012⟩, ⟨2, v012, f012⟩,
   ⟨6, v512, f512⟩, ⟨2, v512, f512⟩,
   ⟨2, v0125, j_eq4⟩, ⟨2, v05, j_eq⟩,
   ⟨5, v034, f034⟩, ⟨3, v034, f034⟩, ⟨2, v034, f034⟩,
   ⟨7, v534, f534⟩, ⟨2, v534, f534⟩,
   ⟨2, v0345, j_ne4⟩, ⟨2, v05, j_ne⟩,
   ⟨2, v05, j_bot05⟩, ⟨2, SortedSet.empty, j_bot⟩,
   ⟨1, SortedSet.empty, SortedSet.empty⟩]

private def sepKeepLeft (V : VarSet) (f : Assign) : Bool :=
  (if decide (0 ∈ V) && decide (1 ∈ V) && decide (2 ∈ V) then
    f.eval 0 == (f.eval 1 + f.eval 2) % 2 else true) &&
  (if decide (0 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V) then
    f.eval 0 != (f.eval 3 + f.eval 4) % 2 else true)

private def sepKeepRight (V : VarSet) (f : Assign) : Bool :=
  (if decide (5 ∈ V) && decide (1 ∈ V) && decide (2 ∈ V) then
    f.eval 5 == (f.eval 1 + f.eval 2) % 2 else true) &&
  (if decide (5 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V) then
    f.eval 5 == (f.eval 3 + f.eval 4) % 2 else true) &&
  (if decide (1 ∈ V) && decide (2 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V) then
    (f.eval 1 + f.eval 2) % 2 == (f.eval 3 + f.eval 4) % 2 else true)

private def sepKeep (i : LocIdx) (V : VarSet) (f : Assign) : Bool :=
  if (i == 3 || i == 4 || i == 5) && decide (0 ∈ V) then sepKeepLeft V f else sepKeepRight V f

private def sepF (i : LocIdx) (V : VarSet) : AssignSet :=
  (allAssigns sepSig sepB V).filter (sepKeep i V)

private theorem mem_sepF {i : LocIdx} {V : VarSet} {f : Assign} :
    f ∈ sepF i V ↔ Assign.Valid sepSig sepB V f ∧ sepKeep i V f = true := by
  rw [sepF, SortedSet.mem_filter, mem_allAssigns]

private theorem mod2_lt (n : Nat) : n % 2 < 2 := Nat.mod_lt n (by decide)

private theorem sep_eval_lt2 {V : VarSet} {g : Assign} (hg : Assign.Valid sepSig sepB V g)
    {v : Nat} : g.eval v < 2 := by
  by_cases hv : v ∈ V
  · exact Assign.valid_toEnv hg v
  · have hnone : g.lookup? v = none := by
      cases hlk : g.lookup? v with
      | none => rfl
      | some _ => exact False.elim (hv (hg.1 ▸ (g.isSome_lookup_iff_mem_dom v).mp (by simp [hlk])))
    change (g.lookup? v).getD 0 < 2; rw [hnone]; decide

private theorem sep_add_mod2_eq (a b : Nat) (_ha : a < 2) (hb : b < 2) :
    (a + (a + b) % 2) % 2 = b := by omega

private theorem sepKeepLeft_proj {V U : VarSet} {f : Assign} (hUV : U.subset V)
    (h : sepKeepLeft V f = true) : sepKeepLeft U (f.restrict U) = true := by
  have hev : ∀ v ∈ U, Assign.eval (f.restrict U) v = f.eval v := fun v hv => by
    dsimp only [Assign.eval]; rw [SortedMap.evalNat_restrict_of_mem hv]
  dsimp only [sepKeepLeft] at h ⊢; rw [Bool.and_eq_true] at h ⊢; refine ⟨?_, ?_⟩
  · by_cases h0 : 0 ∈ U <;> by_cases h1 : 1 ∈ U <;> by_cases h2 : 2 ∈ U
    · have hL := h.1
      simp only [hUV 0 h0, hUV 1 h1, hUV 2 h2, decide_true, Bool.and_self, ↓reduceIte] at hL
      simp only [h0, h1, h2, decide_true, Bool.and_self, ↓reduceIte, hev 0 h0, hev 1 h1, hev 2 h2]
      exact hL
    all_goals simp [h0, h1, h2]
  · by_cases h0 : 0 ∈ U <;> by_cases h3 : 3 ∈ U <;> by_cases h4 : 4 ∈ U
    · have hR := h.2
      simp only [hUV 0 h0, hUV 3 h3, hUV 4 h4, decide_true, Bool.and_self, ↓reduceIte] at hR
      simp only [h0, h3, h4, decide_true, Bool.and_self, ↓reduceIte, hev 0 h0, hev 3 h3, hev 4 h4]
      exact hR
    all_goals simp [h0, h3, h4]

private theorem sepKeepRight_proj {V U : VarSet} {f : Assign} (hUV : U.subset V)
    (h : sepKeepRight V f = true) : sepKeepRight U (f.restrict U) = true := by
  have hev : ∀ v ∈ U, Assign.eval (f.restrict U) v = f.eval v := fun v hv => by
    dsimp only [Assign.eval]; rw [SortedMap.evalNat_restrict_of_mem hv]
  dsimp only [sepKeepRight] at h ⊢; rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h5 : 5 ∈ U <;> by_cases h1 : 1 ∈ U <;> by_cases h2 : 2 ∈ U
    · have hA := h.1.1
      simp only [hUV 5 h5, hUV 1 h1, hUV 2 h2, decide_true, Bool.and_self, ↓reduceIte] at hA
      simp only [h5, h1, h2, decide_true, Bool.and_self, ↓reduceIte, hev 5 h5, hev 1 h1, hev 2 h2]
      exact hA
    all_goals simp [h5, h1, h2]
  · by_cases h5 : 5 ∈ U <;> by_cases h3 : 3 ∈ U <;> by_cases h4 : 4 ∈ U
    · have hB := h.1.2
      simp only [hUV 5 h5, hUV 3 h3, hUV 4 h4, decide_true, Bool.and_self, ↓reduceIte] at hB
      simp only [h5, h3, h4, decide_true, Bool.and_self, ↓reduceIte, hev 5 h5, hev 3 h3, hev 4 h4]
      exact hB
    all_goals simp [h5, h3, h4]
  · by_cases h1 : 1 ∈ U <;> by_cases h2 : 2 ∈ U <;> by_cases h3 : 3 ∈ U <;> by_cases h4 : 4 ∈ U
    · have hC := h.2
      simp only [hUV 1 h1, hUV 2 h2, hUV 3 h3, hUV 4 h4, decide_true, Bool.and_self, ↓reduceIte] at hC
      simp only [h1, h2, h3, h4, decide_true, Bool.and_self, ↓reduceIte, hev 1 h1, hev 2 h2, hev 3 h3, hev 4 h4]
      exact hC
    all_goals simp [h1, h2, h3, h4]

private theorem sep_card_contra {V : VarSet} (hV : V.card ≤ 4) (s : List Nat)
    (_ : s.length = 5) (hnodup : (SortedSet.ofList s).card = 5) (hsub : ∀ v ∈ s, v ∈ V) : False := by
  have hS : (SortedSet.ofList s).subset V := fun v hv => hsub v ((SortedSet.mem_ofList s v).mp hv)
  have hle := SortedSet.card_le_of_subset hS
  omega

private theorem sep_not_five_of_left {i : LocIdx} {V : VarSet}
    (hi : (i == 3 || i == 4 || i == 5) = true)
    (hV_free : V.subset (sepTheta2.subformulaAt i).freeVars) : ¬ (5 ∈ V) := fun h5 => by
  have h5f := hV_free 5 h5
  simp only [Bool.or_eq_true, beq_iff_eq] at hi
  rcases hi with (rfl | rfl) | rfl
  · exact absurd h5f (by decide)
  · exact absurd h5f (by decide)
  · exact absurd h5f (by decide)

private theorem sepKeep_proj {i : LocIdx} {V U : VarSet} {f : Assign}
    (hV_free : V.subset (sepTheta2.subformulaAt i).freeVars) (hV_card : V.card ≤ 4)
    (hUV : U.subset V) (h : sepKeep i V f = true) : sepKeep i U (f.restrict U) = true := by
  dsimp only [sepKeep] at h ⊢
  by_cases hi : (i == 3 || i == 4 || i == 5) = true
  · simp only [hi, Bool.true_and] at h ⊢
    by_cases h0U : 0 ∈ U
    · have h0V : 0 ∈ V := hUV 0 h0U
      simp only [h0V, h0U, decide_true, ↓reduceIte] at h ⊢
      exact sepKeepLeft_proj hUV h
    · by_cases h0V : 0 ∈ V
      · have h5n : ¬ (5 ∈ U) := fun h5 => sep_not_five_of_left hi hV_free (hUV 5 h5)
        have h14n : ¬ (1 ∈ U ∧ 2 ∈ U ∧ 3 ∈ U ∧ 4 ∈ U) := fun ⟨h1, h2, h3, h4⟩ =>
          sep_card_contra hV_card [0, 1, 2, 3, 4] rfl (by decide) fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;>
              first | exact h0V | exact hUV 1 h1 | exact hUV 2 h2 | exact hUV 3 h3 | exact hUV 4 h4
        have h5f : decide (5 ∈ U) = false := decide_eq_false h5n
        have h4f : (decide (1 ∈ U) && decide (2 ∈ U) && decide (3 ∈ U) && decide (4 ∈ U)) = false :=
          Bool.eq_false_iff.mpr fun hc => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h14n ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
        simp only [h0U, decide_false, ↓reduceIte, sepKeepRight, h5f, h4f, Bool.false_and,
          Bool.false_eq_true, Bool.and_true]
      · simp only [h0V, h0U, decide_false] at h ⊢
        exact sepKeepRight_proj hUV h
  · simp only [hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact sepKeepRight_proj hUV h

private theorem sep_ofEnvOn_ok {V U : VarSet} {g : Assign} (hUV : U.subset V)
    (hgV : Assign.Valid sepSig sepB U g) (env : Nat → Nat) (hlt : ∀ v, env v < 2)
    (heq : ∀ v ∈ U, env v = g.eval v) :
    Assign.Valid sepSig sepB V (Assign.ofEnvOn env V) ∧
    (Assign.ofEnvOn env V).restrict U = g ∧
    ∀ v ∈ V, (Assign.ofEnvOn env V).eval v = env v := by
  let f := Assign.ofEnvOn env V
  have hvf : Assign.Valid sepSig sepB V f := Assign.valid_ofEnvOn (fun v => hlt v) V
  have hres : f.restrict U = g := by
    apply Assign.eval_ext
    · rw [SortedMap.dom_restrict, hvf.1, hgV.1]
      exact SortedSet.ext fun v => by rw [SortedSet.mem_inter]; exact ⟨(·.2), fun hv => ⟨hUV v hv, hv⟩⟩
    · intro v hv
      have hvU : v ∈ U := by rw [SortedMap.dom_restrict, hvf.1, SortedSet.mem_inter] at hv; exact hv.2
      dsimp only [Assign.eval]
      rw [SortedMap.evalNat_restrict_of_mem hvU]
      exact (Assign.eval_ofEnvOn_of_mem (hUV v hvU)).trans (heq v hvU)
  exact ⟨hvf, hres, fun v hv => Assign.eval_ofEnvOn_of_mem hv⟩

private theorem sep_surj_left {V U : VarSet} {g : Assign}
    (hV_card : V.card ≤ 4) (hUV : U.subset V) (h0V : 0 ∈ V)
    (hgV : Assign.Valid sepSig sepB U g) (hgK : sepKeepLeft U g = true) :
    ∃ f, Assign.Valid sepSig sepB V f ∧ sepKeepLeft V f = true ∧ f.restrict U = g := by
  let base : Nat → Nat := fun v => if v ∈ U then g.eval v else 0
  have hbase_lt : ∀ v, base v < 2 := fun v => by
    dsimp only [base]; split; exact sep_eval_lt2 hgV; decide
  have mk (env : Nat → Nat) (hlt : ∀ v, env v < 2) (heq : ∀ v ∈ U, env v = g.eval v)
      (hok : sepKeepLeft V (Assign.ofEnvOn env V) = true) :
      ∃ f, Assign.Valid sepSig sepB V f ∧ sepKeepLeft V f = true ∧ f.restrict U = g :=
    let ⟨h1, h2, _⟩ := sep_ofEnvOn_ok hUV hgV env hlt heq; ⟨_, h1, hok, h2⟩
  by_cases h12 : 1 ∈ V ∧ 2 ∈ V
  · have h34n : ¬ (3 ∈ V ∧ 4 ∈ V) := fun ⟨h3, h4⟩ =>
      sep_card_contra hV_card [0, 1, 2, 3, 4] rfl (by decide) fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;>
          first | exact h0V | exact h12.1 | exact h12.2 | exact h3 | exact h4
    have h34f : (decide (0 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V)) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h34n ⟨hc.1.2, hc.2⟩
    by_cases h0U : 0 ∈ U
    · by_cases h1U : 1 ∈ U
      · by_cases h2U : 2 ∈ U
        · refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
          have hL := hgK; dsimp only [sepKeepLeft] at hL ⊢
          simp only [h0U, h1U, h2U, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hL
          rw [h34f]
          simp only [h0V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
            Bool.and_true, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h12.1,
            Assign.eval_ofEnvOn_of_mem h12.2, base, h0U, h1U, h2U]
          exact hL.1
        · let env := fun v => if v == 2 then (base 0 + base 1) % 2 else base v
          refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
            (fun v hv => by
              have hv2 : v ≠ 2 := fun e => h2U (e ▸ hv)
              dsimp only [env, base]; rw [ite_eq_right (by simp [hv2]), ite_eq_left hv]) ?_
          dsimp only [sepKeepLeft]; rw [h34f]
          simp only [h0V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
            Bool.and_true, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h12.1,
            Assign.eval_ofEnvOn_of_mem h12.2, beq_iff_eq]
          have ha := hbase_lt 1; have hb := hbase_lt 0; dsimp only [env]; simp; omega
      · let env := fun v => if v == 1 then (base 0 + base 2) % 2 else base v
        refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
          (fun v hv => by
            have hv1 : v ≠ 1 := fun e => h1U (e ▸ hv)
            dsimp only [env, base]; rw [ite_eq_right (by simp [hv1]), ite_eq_left hv]) ?_
        dsimp only [sepKeepLeft]; rw [h34f]
        simp only [h0V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_true, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h12.1,
          Assign.eval_ofEnvOn_of_mem h12.2, beq_iff_eq]
        have ha := hbase_lt 2; have hb := hbase_lt 0; dsimp only [env]; simp; omega
    · let env := fun v => if v == 0 then (base 1 + base 2) % 2 else base v
      refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
        (fun v hv => by
          have hv0 : v ≠ 0 := fun e => h0U (e ▸ hv)
          dsimp only [env, base]; rw [ite_eq_right (by simp [hv0]), ite_eq_left hv]) ?_
      dsimp only [sepKeepLeft]; rw [h34f]
      simp only [h0V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h12.1,
        Assign.eval_ofEnvOn_of_mem h12.2, beq_iff_eq]
      dsimp only [env]; simp
  · have h12f : (decide (0 ∈ V) && decide (1 ∈ V) && decide (2 ∈ V)) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h12 ⟨hc.1.2, hc.2⟩
    by_cases h34 : 3 ∈ V ∧ 4 ∈ V
    · by_cases h0U : 0 ∈ U
      · by_cases h3U : 3 ∈ U
        · by_cases h4U : 4 ∈ U
          · refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
            have hR := hgK; dsimp only [sepKeepLeft] at hR ⊢
            simp only [h0U, h3U, h4U, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hR
            rw [h12f]
            simp only [h0V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
              Bool.true_and, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h34.1,
              Assign.eval_ofEnvOn_of_mem h34.2, base, h0U, h3U, h4U]
            exact hR.2
          · let env := fun v => if v == 4 then (base 0 + base 3 + 1) % 2 else base v
            refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
              (fun v hv => by
                have hv4 : v ≠ 4 := fun e => h4U (e ▸ hv)
                dsimp only [env, base]; rw [ite_eq_right (by simp [hv4]), ite_eq_left hv]) ?_
            dsimp only [sepKeepLeft]; rw [h12f]
            simp only [h0V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
              Bool.true_and, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h34.1,
              Assign.eval_ofEnvOn_of_mem h34.2, bne_iff_ne, ne_eq]
            have ha := hbase_lt 3; have hb := hbase_lt 0; dsimp only [env]; simp; omega
        · let env := fun v => if v == 3 then (base 0 + base 4 + 1) % 2 else base v
          refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
            (fun v hv => by
              have hv3 : v ≠ 3 := fun e => h3U (e ▸ hv)
              dsimp only [env, base]; rw [ite_eq_right (by simp [hv3]), ite_eq_left hv]) ?_
          dsimp only [sepKeepLeft]; rw [h12f]
          simp only [h0V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
            Bool.true_and, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h34.1,
            Assign.eval_ofEnvOn_of_mem h34.2, bne_iff_ne, ne_eq]
          have ha := hbase_lt 4; have hb := hbase_lt 0; dsimp only [env]; simp; omega
      · let env := fun v => if v == 0 then (base 3 + base 4 + 1) % 2 else base v
        refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
          (fun v hv => by
            have hv0 : v ≠ 0 := fun e => h0U (e ▸ hv)
            dsimp only [env, base]; rw [ite_eq_right (by simp [hv0]), ite_eq_left hv]) ?_
        dsimp only [sepKeepLeft]; rw [h12f]
        simp only [h0V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and, Assign.eval_ofEnvOn_of_mem h0V, Assign.eval_ofEnvOn_of_mem h34.1,
          Assign.eval_ofEnvOn_of_mem h34.2, bne_iff_ne, ne_eq]
        dsimp only [env]; simp; omega
    · have h34f : (decide (0 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V)) = false :=
        Bool.eq_false_iff.mpr fun hc => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h34 ⟨hc.1.2, hc.2⟩
      refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
      dsimp only [sepKeepLeft]; rw [h12f, h34f]; simp

private theorem sep_surj_right {V U : VarSet} {g : Assign}
    (hV_card : V.card ≤ 4) (hUV : U.subset V)
    (hgV : Assign.Valid sepSig sepB U g) (hgK : sepKeepRight U g = true) :
    ∃ f, Assign.Valid sepSig sepB V f ∧ sepKeepRight V f = true ∧ f.restrict U = g := by
  let base : Nat → Nat := fun v => if v ∈ U then g.eval v else 0
  have hbase_lt : ∀ v, base v < 2 := fun v => by
    dsimp only [base]; split; exact sep_eval_lt2 hgV; decide
  have mk (env : Nat → Nat) (hlt : ∀ v, env v < 2) (heq : ∀ v ∈ U, env v = g.eval v)
      (hok : sepKeepRight V (Assign.ofEnvOn env V) = true) :
      ∃ f, Assign.Valid sepSig sepB V f ∧ sepKeepRight V f = true ∧ f.restrict U = g :=
    let ⟨h1, h2, _⟩ := sep_ofEnvOn_ok hUV hgV env hlt heq; ⟨_, h1, hok, h2⟩
  by_cases h5V : 5 ∈ V
  · have hno5 : ¬ (1 ∈ V ∧ 2 ∈ V ∧ 3 ∈ V ∧ 4 ∈ V) := fun ⟨h1, h2, h3, h4⟩ =>
      sep_card_contra hV_card [1, 2, 3, 4, 5] rfl (by decide) fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5V
    have h14f : (decide (1 ∈ V) && decide (2 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V)) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hno5 ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
    by_cases h12 : 1 ∈ V ∧ 2 ∈ V
    · have h34n : ¬ (3 ∈ V ∧ 4 ∈ V) := fun ⟨h3, h4⟩ => hno5 ⟨h12.1, h12.2, h3, h4⟩
      have h34f : (decide (5 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V)) = false :=
        Bool.eq_false_iff.mpr fun hc => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h34n ⟨hc.1.2, hc.2⟩
      by_cases h5U : 5 ∈ U
      · by_cases h1U : 1 ∈ U
        · by_cases h2U : 2 ∈ U
          · refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
            have hA := hgK; dsimp only [sepKeepRight] at hA ⊢
            simp only [h5U, h1U, h2U, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hA
            rw [h34f, h14f]
            simp only [h5V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true,
              ↓reduceIte, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V, Assign.eval_ofEnvOn_of_mem h12.1,
              Assign.eval_ofEnvOn_of_mem h12.2, base, h5U, h1U, h2U]
            exact hA.1.1
          · let env := fun v => if v == 2 then (base 5 + base 1) % 2 else base v
            refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
              (fun v hv => by
                have hv2 : v ≠ 2 := fun e => h2U (e ▸ hv)
                dsimp only [env, base]; rw [ite_eq_right (by simp [hv2]), ite_eq_left hv]) ?_
            dsimp only [sepKeepRight]; rw [h34f, h14f]
            simp only [h5V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true,
              ↓reduceIte, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V, Assign.eval_ofEnvOn_of_mem h12.1,
              Assign.eval_ofEnvOn_of_mem h12.2, beq_iff_eq]
            have ha := hbase_lt 1; have hb := hbase_lt 5; dsimp only [env]; simp; omega
        · let env := fun v => if v == 1 then (base 5 + base 2) % 2 else base v
          refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
            (fun v hv => by
              have hv1 : v ≠ 1 := fun e => h1U (e ▸ hv)
              dsimp only [env, base]; rw [ite_eq_right (by simp [hv1]), ite_eq_left hv]) ?_
          dsimp only [sepKeepRight]; rw [h34f, h14f]
          simp only [h5V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V, Assign.eval_ofEnvOn_of_mem h12.1,
            Assign.eval_ofEnvOn_of_mem h12.2, beq_iff_eq]
          have ha := hbase_lt 2; have hb := hbase_lt 5; dsimp only [env]; simp; omega
      · let env := fun v => if v == 5 then (base 1 + base 2) % 2 else base v
        refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
          (fun v hv => by
            have hv5 : v ≠ 5 := fun e => h5U (e ▸ hv)
            dsimp only [env, base]; rw [ite_eq_right (by simp [hv5]), ite_eq_left hv]) ?_
        dsimp only [sepKeepRight]; rw [h34f, h14f]
        simp only [h5V, h12.1, h12.2, decide_true, Bool.and_self, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V, Assign.eval_ofEnvOn_of_mem h12.1,
          Assign.eval_ofEnvOn_of_mem h12.2, beq_iff_eq]
        dsimp only [env]; simp
    · have h12f : (decide (5 ∈ V) && decide (1 ∈ V) && decide (2 ∈ V)) = false :=
        Bool.eq_false_iff.mpr fun hc => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h12 ⟨hc.1.2, hc.2⟩
      by_cases h34 : 3 ∈ V ∧ 4 ∈ V
      · by_cases h5U : 5 ∈ U
        · by_cases h3U : 3 ∈ U
          · by_cases h4U : 4 ∈ U
            · refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
              have hB := hgK; dsimp only [sepKeepRight] at hB ⊢
              simp only [h5U, h3U, h4U, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hB
              rw [h12f, h14f]
              simp only [h5V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true,
                ↓reduceIte, Bool.true_and, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V,
                Assign.eval_ofEnvOn_of_mem h34.1, Assign.eval_ofEnvOn_of_mem h34.2, base, h5U, h3U, h4U]
              exact hB.1.2
            · let env := fun v => if v == 4 then (base 5 + base 3) % 2 else base v
              refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
                (fun v hv => by
                  have hv4 : v ≠ 4 := fun e => h4U (e ▸ hv)
                  dsimp only [env, base]; rw [ite_eq_right (by simp [hv4]), ite_eq_left hv]) ?_
              dsimp only [sepKeepRight]; rw [h12f, h14f]
              simp only [h5V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true,
                ↓reduceIte, Bool.true_and, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V,
                Assign.eval_ofEnvOn_of_mem h34.1, Assign.eval_ofEnvOn_of_mem h34.2, beq_iff_eq]
              have ha := hbase_lt 3; have hb := hbase_lt 5; dsimp only [env]; simp; omega
          · let env := fun v => if v == 3 then (base 5 + base 4) % 2 else base v
            refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
              (fun v hv => by
                have hv3 : v ≠ 3 := fun e => h3U (e ▸ hv)
                dsimp only [env, base]; rw [ite_eq_right (by simp [hv3]), ite_eq_left hv]) ?_
            dsimp only [sepKeepRight]; rw [h12f, h14f]
            simp only [h5V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true,
              ↓reduceIte, Bool.true_and, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V,
              Assign.eval_ofEnvOn_of_mem h34.1, Assign.eval_ofEnvOn_of_mem h34.2, beq_iff_eq]
            have ha := hbase_lt 4; have hb := hbase_lt 5; dsimp only [env]; simp; omega
        · let env := fun v => if v == 5 then (base 3 + base 4) % 2 else base v
          refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
            (fun v hv => by
              have hv5 : v ≠ 5 := fun e => h5U (e ▸ hv)
              dsimp only [env, base]; rw [ite_eq_right (by simp [hv5]), ite_eq_left hv]) ?_
          dsimp only [sepKeepRight]; rw [h12f, h14f]
          simp only [h5V, h34.1, h34.2, decide_true, Bool.and_self, Bool.false_eq_true,
            ↓reduceIte, Bool.true_and, Bool.and_true, Assign.eval_ofEnvOn_of_mem h5V,
            Assign.eval_ofEnvOn_of_mem h34.1, Assign.eval_ofEnvOn_of_mem h34.2, beq_iff_eq]
          dsimp only [env]; simp
      · have h34f : (decide (5 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V)) = false :=
          Bool.eq_false_iff.mpr fun hc => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h34 ⟨hc.1.2, hc.2⟩
        refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
        dsimp only [sepKeepRight]; rw [h12f, h34f, h14f]; simp
  · have h5f : decide (5 ∈ V) = false := decide_eq_false h5V
    by_cases h1234 : 1 ∈ V ∧ 2 ∈ V ∧ 3 ∈ V ∧ 4 ∈ V
    · rcases h1234 with ⟨h1V, h2V, h3V, h4V⟩
      by_cases h1U : 1 ∈ U
      · by_cases h2U : 2 ∈ U
        · by_cases h3U : 3 ∈ U
          · by_cases h4U : 4 ∈ U
            · refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
              have hC := hgK; dsimp only [sepKeepRight] at hC ⊢
              simp only [h1U, h2U, h3U, h4U, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hC
              simp only [h5f, h1V, h2V, h3V, h4V, decide_true, Bool.and_self, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, Bool.true_and, Assign.eval_ofEnvOn_of_mem h1V,
                Assign.eval_ofEnvOn_of_mem h2V, Assign.eval_ofEnvOn_of_mem h3V,
                Assign.eval_ofEnvOn_of_mem h4V, base, h1U, h2U, h3U, h4U]
              exact hC.2
            · let env := fun v => if v == 4 then (base 1 + base 2 + base 3) % 2 else base v
              refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
                (fun v hv => by
                  have hv4 : v ≠ 4 := fun e => h4U (e ▸ hv)
                  dsimp only [env, base]; rw [ite_eq_right (by simp [hv4]), ite_eq_left hv]) ?_
              dsimp only [sepKeepRight]
              simp only [h5f, h1V, h2V, h3V, h4V, decide_true, Bool.and_self, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, Bool.true_and, Assign.eval_ofEnvOn_of_mem h1V,
                Assign.eval_ofEnvOn_of_mem h2V, Assign.eval_ofEnvOn_of_mem h3V,
                Assign.eval_ofEnvOn_of_mem h4V, beq_iff_eq]
              have ha := hbase_lt 1; have hb := hbase_lt 2; have hc := hbase_lt 3
              dsimp only [env]; simp; omega
          · let env := fun v => if v == 3 then (base 1 + base 2 + base 4) % 2 else base v
            refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
              (fun v hv => by
                have hv3 : v ≠ 3 := fun e => h3U (e ▸ hv)
                dsimp only [env, base]; rw [ite_eq_right (by simp [hv3]), ite_eq_left hv]) ?_
            dsimp only [sepKeepRight]
            simp only [h5f, h1V, h2V, h3V, h4V, decide_true, Bool.and_self, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, Bool.true_and, Assign.eval_ofEnvOn_of_mem h1V,
              Assign.eval_ofEnvOn_of_mem h2V, Assign.eval_ofEnvOn_of_mem h3V,
              Assign.eval_ofEnvOn_of_mem h4V, beq_iff_eq]
            have ha := hbase_lt 1; have hb := hbase_lt 2; have hd := hbase_lt 4
            dsimp only [env]; simp; omega
        · let env := fun v => if v == 2 then (base 1 + base 3 + base 4) % 2 else base v
          refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
            (fun v hv => by
              have hv2 : v ≠ 2 := fun e => h2U (e ▸ hv)
              dsimp only [env, base]; rw [ite_eq_right (by simp [hv2]), ite_eq_left hv]) ?_
          dsimp only [sepKeepRight]
          simp only [h5f, h1V, h2V, h3V, h4V, decide_true, Bool.and_self, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.true_and, Assign.eval_ofEnvOn_of_mem h1V,
            Assign.eval_ofEnvOn_of_mem h2V, Assign.eval_ofEnvOn_of_mem h3V,
            Assign.eval_ofEnvOn_of_mem h4V, beq_iff_eq]
          have ha := hbase_lt 1; have hc := hbase_lt 3; have hd := hbase_lt 4
          dsimp only [env]; simp; omega
      · let env := fun v => if v == 1 then (base 2 + base 3 + base 4) % 2 else base v
        refine mk env (fun v => by dsimp only [env]; split; exact mod2_lt _; exact hbase_lt v)
          (fun v hv => by
            have hv1 : v ≠ 1 := fun e => h1U (e ▸ hv)
            dsimp only [env, base]; rw [ite_eq_right (by simp [hv1]), ite_eq_left hv]) ?_
        dsimp only [sepKeepRight]
        simp only [h5f, h1V, h2V, h3V, h4V, decide_true, Bool.and_self, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Bool.true_and, Assign.eval_ofEnvOn_of_mem h1V,
          Assign.eval_ofEnvOn_of_mem h2V, Assign.eval_ofEnvOn_of_mem h3V,
          Assign.eval_ofEnvOn_of_mem h4V, beq_iff_eq]
        have hb := hbase_lt 2; have hc := hbase_lt 3; have hd := hbase_lt 4
        dsimp only [env]; simp; omega
    · have h14f : (decide (1 ∈ V) && decide (2 ∈ V) && decide (3 ∈ V) && decide (4 ∈ V)) = false :=
        Bool.eq_false_iff.mpr fun hc => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1234 ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
      refine mk base hbase_lt (fun _ hv => ite_eq_left hv) ?_
      dsimp only [sepKeepRight]; rw [h5f, h14f]; simp

private theorem sepKeep_surj {i : LocIdx} {V U : VarSet} {g : Assign}
    (hV_card : V.card ≤ 4) (hUV : U.subset V)
    (hgV : Assign.Valid sepSig sepB U g) (hgK : sepKeep i U g = true) :
    ∃ f, Assign.Valid sepSig sepB V f ∧ sepKeep i V f = true ∧ f.restrict U = g := by
  dsimp only [sepKeep] at hgK ⊢
  by_cases hi : (i == 3 || i == 4 || i == 5) = true
  · simp only [hi, Bool.true_and] at hgK ⊢
    by_cases h0V : 0 ∈ V
    · simp only [h0V, decide_true, ↓reduceIte]
      by_cases h0U : 0 ∈ U
      · simp only [h0U, decide_true, ↓reduceIte] at hgK
        exact sep_surj_left hV_card hUV h0V hgV hgK
      · have hgL0 : sepKeepLeft U g = true := by
          dsimp only [sepKeepLeft]; simp [h0U]
        exact sep_surj_left hV_card hUV h0V hgV hgL0
    · have h0U : ¬ (0 ∈ U) := fun h => h0V (hUV 0 h)
      simp only [h0V, h0U, decide_false] at hgK ⊢
      exact sep_surj_right hV_card hUV hgV hgK
  · simp only [hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hgK ⊢
    exact sep_surj_right hV_card hUV hgV hgK

private theorem sepTheta2_validLoc_cases {i : LocIdx} (hi : sepTheta2.ValidLoc i) :
    i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have h : ∀ {n : Nat}, 1 ≤ n → n ≤ 7 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
    intro n h1 h2; omega
  exact h hi.1 (Nat.le_trans hi.2 (by decide))

private theorem sepTheta2_edge_keep_eq {i j : LocIdx} {V : VarSet}
    (hpar : sepTheta2.isParent i j = true)
    (hVi : V.subset (sepTheta2.subformulaAt i).freeVars) :
    sepKeep i V = sepKeep j V := by
  obtain ⟨_, _, _, hpi, hpj, _⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  have hi := validLoc_of_locToPath?_eq_some hpi
  have hj := validLoc_of_locToPath?_eq_some hpj
  rcases sepTheta2_validLoc_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases sepTheta2_validLoc_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hpar (by decide)
    | rfl
    | (have h0n : ¬ (0 ∈ V) := fun h0 => absurd (hVi 0 h0) (by decide)
       funext f; simp [sepKeep, h0n])

/-- Explicit `4`-constraint system witnessing `JudgeConsistent sepTheta2 sepSig sepB 4`. -/
def sepKSystem : KConstraintSystem sepTheta2 sepSig sepB 4 where
  F := sepF
  valid_mem := fun _ hf => (mem_sepF.mp hf).1
  nonempty := fun {i V} hidx hemp => by
    have hbot : Assign.Valid sepSig sepB SortedSet.empty SortedMap.empty :=
      ⟨SortedMap.dom_empty, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    have hkeep0 : sepKeep i SortedSet.empty SortedMap.empty = true := by
      have hL : sepKeepLeft SortedSet.empty SortedMap.empty = true := by decide
      have hR : sepKeepRight SortedSet.empty SortedMap.empty = true := by decide
      dsimp only [sepKeep]; split <;> first | exact hL | exact hR
    obtain ⟨f, hfV, hfK, _⟩ :=
      sepKeep_surj hidx.2.2 (fun _ h => False.elim (SortedSet.mem_empty _ h)) hbot hkeep0
    exact SortedSet.mem_empty f (hemp ▸ mem_sepF.mpr ⟨hfV, hfK⟩)
  atom_sat := fun {i r args} hi hatom _ f hf => by
    obtain ⟨hfV, hfK⟩ := mem_sepF.mp hf
    rcases sepTheta2_validLoc_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hatom
    · cases hatom
    · cases hatom
    · have hsub : sepTheta2.subformulaAt 4 = .atom 0 [0, 1, 2] := rfl
      rw [hatom] at hsub; injection hsub with er ea; subst er; subst ea
      have hk := hfK; dsimp only [sepKeep, sepKeepLeft] at hk
      have h0 : 0 ∈ SortedSet.ofList [0, 1, 2] := by decide
      have h1 : 1 ∈ SortedSet.ofList [0, 1, 2] := by decide
      have h2 : 2 ∈ SortedSet.ofList [0, 1, 2] := by decide
      simp only [show (4 == 3 || 4 == 4 || 4 == 5) = true from rfl, Bool.true_and,
        h0, h1, h2, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hk
      exact hk.1
    · have hsub : sepTheta2.subformulaAt 5 = .atom 1 [0, 3, 4] := rfl
      rw [hatom] at hsub; injection hsub with er ea; subst er; subst ea
      have hk := hfK; dsimp only [sepKeep, sepKeepLeft] at hk
      have h0 : 0 ∈ SortedSet.ofList [0, 3, 4] := by decide
      have h3 : 3 ∈ SortedSet.ofList [0, 3, 4] := by decide
      have h4 : 4 ∈ SortedSet.ofList [0, 3, 4] := by decide
      simp only [show (5 == 3 || 5 == 4 || 5 == 5) = true from rfl, Bool.true_and,
        h0, h3, h4, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hk
      exact hk.2
    · have hsub : sepTheta2.subformulaAt 6 = .atom 0 [5, 1, 2] := rfl
      rw [hatom] at hsub; injection hsub with er ea; subst er; subst ea
      have hk := hfK; dsimp only [sepKeep, sepKeepRight] at hk
      have h5 : 5 ∈ SortedSet.ofList [5, 1, 2] := by decide
      have h1 : 1 ∈ SortedSet.ofList [5, 1, 2] := by decide
      have h2 : 2 ∈ SortedSet.ofList [5, 1, 2] := by decide
      simp only [show (6 == 3 || 6 == 4 || 6 == 5) = false from rfl, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, h5, h1, h2, decide_true, Bool.and_self,
        Bool.and_eq_true] at hk
      exact hk.1.1
    · have hsub : sepTheta2.subformulaAt 7 = .atom 0 [5, 3, 4] := rfl
      rw [hatom] at hsub; injection hsub with er ea; subst er; subst ea
      have hk := hfK; dsimp only [sepKeep, sepKeepRight] at hk
      have h5 : 5 ∈ SortedSet.ofList [5, 3, 4] := by decide
      have h3 : 3 ∈ SortedSet.ofList [5, 3, 4] := by decide
      have h4 : 4 ∈ SortedSet.ofList [5, 3, 4] := by decide
      simp only [show (7 == 3 || 7 == 4 || 7 == 5) = false from rfl, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, h5, h3, h4, decide_true, Bool.and_self,
        Bool.and_eq_true] at hk
      exact hk.1.2
  proj_closed := fun hidx hUV f hf => by
    obtain ⟨hfV, hfK⟩ := mem_sepF.mp hf
    exact mem_sepF.mpr ⟨Assign.valid_restrict hfV hUV, sepKeep_proj hidx.2.1 hidx.2.2 hUV hfK⟩
  proj_surj := fun hidx hUV g hg => by
    obtain ⟨hgV, hgK⟩ := mem_sepF.mp hg
    obtain ⟨f, hfV, hfK, hres⟩ := sepKeep_surj hidx.2.2 hUV hgV hgK
    exact ⟨f, mem_sepF.mpr ⟨hfV, hfK⟩, hres⟩
  edge_eq := fun hpar hVi _ _ => by
    have he := sepTheta2_edge_keep_eq hpar hVi
    apply SortedSet.ext; intro f
    simp only [mem_sepF, he]
  univ_closed := fun {i _ _ _ _} hpar hall _ _ _ _ _ _ => by
    obtain ⟨_, _, _, hpi, _, _⟩ := QCFormula.isParent_eq_true_iff.mp hpar
    have hi := validLoc_of_locToPath?_eq_some hpi
    rcases sepTheta2_validLoc_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hall

/-- **Reverse separation of `Rule (2) ∃` at `k = 4` over `B = Bool`:**
`sepTheta2` is reachable from `sepTheta1` by a single `Rule (2) ∃` inward push step and is
semantically equivalent (both unsatisfiable), yet `sepTheta1` is refuted at width `4`
(`¬ JudgeConsistent sepTheta1 sepSig sepB 4`) while `sepTheta2` remains `4`-consistent
(`JudgeConsistent sepTheta2 sepSig sepB 4`). -/
theorem rule2_existential_reverse_separation :
    SyntacticPushReachable sepTheta1 sepTheta2 ∧
    (ModelsQC sepSig sepB sepTheta1 ↔ ModelsQC sepSig sepB sepTheta2) ∧
    ¬ JudgeConsistent sepTheta1 sepSig sepB 4 ∧
    JudgeConsistent sepTheta2 sepSig sepB 4 := by
  have hpush : SyntacticPushReachable sepTheta1 sepTheta2 :=
    .step (.exPush 0 (.conj [.atom 0 [0, 1, 2], .atom 1 [0, 3, 4]])
      [.atom 0 [5, 1, 2], .atom 0 [5, 3, 4]] (by decide)) (.refl _)
  have hmon := lemma56_quantifier_pushing_monotone hpush sepSig sepB 4
  have hpf : IsJudgementProof sepTheta1 sepSig sepB sepRefuteProof := by decide
  have hw : proofWidth sepRefuteProof ≤ 4 := by decide
  have hmem : ⟨1, SortedSet.empty, SortedSet.empty⟩ ∈ sepRefuteProof := by decide
  have hnot : ¬ JudgeConsistent sepTheta1 sepSig sepB 4 := fun hc => hc ⟨sepRefuteProof, hpf, hw, hmem⟩
  have hyes : JudgeConsistent sepTheta2 sepSig sepB 4 :=
    (thm53_judgeConsistent_iff_kConstraintSystem sepTheta2 sepSig sepB 4).mpr ⟨sepKSystem⟩
  exact ⟨hpush, hmon.2, hnot, hyes⟩

end PNP.Chen14NonPrenexQCSPProofAtlas
