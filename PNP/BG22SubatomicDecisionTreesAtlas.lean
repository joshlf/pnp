/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeepInferenceCalculusOfStructuresCore
import PNP.BG22SubatomicDecisionTreeCore
import PNP.BG22DTsaProjectionAndCutElimCore
import PNP.BG22StatmanPolyAndOrderedDTTheorem

/-!
# Barrett–Guglielmi Atlas: Complete Subatomic Decision-Tree Theorem Suite

This module consolidates and witnesses the entire formalization of Chris Barrett and Alessio
Guglielmi (*A Subatomic Proof System for Decision Trees*, ACM TOCL / arXiv:2105.01382v2),
spanning Sections 2–7 in pure `Nat`/`Bool`/`List` without Mathlib imports:

1. **Concrete Paper Witnesses (Figures 2, 4, 5, 6, 7, 8):** explicit checked derivations for
   contextual weakening, cut-free projection merging, top-down cut elimination on an actual
   atomic cut, polynomial Statman tautologies `S_1..S_3`, and reduced ordered decision tree
   `apply`.
2. **Complete `27/27` Deep-Inference Compilation & Errata Witnesses (`[BG22-E1..E8, P2-1]`):**
   verified embedding of all `27` constructors of `CoSLocalRule` into `SKSsa`, together with the
   negative-control and errata theorems covering symmetric unit `=` normalization, `Def 3.5`,
   contextual pushing, weakening, complete projections, bottom-up cut generation, and `O(1)`
   structural rules.
3. **Master Atlas (`BG22SubatomicDecisionTreesPackage`):** unified Prop-level bundle certifying
   every main proposition, lemma, remark, and theorem across Sections 2–7.
-/

set_option autoImplicit false

namespace PNP.BG22SubatomicDecisionTreesAtlas

open PNP.DeepInference
open PNP.BG22SubatomicDecisionTreeCore
open PNP.BG22DTsaProjectionAndCutElimCore
open PNP.BG22StatmanPolyAndOrderedDTTheorem

/-! ## Section 1: Concrete Checked Figure Witnesses -/

/-- Figure 2 left weakening witness `dtWeakL`: cut-free derivation of
`(.atom 0 (.atom 1 .zero .one) .one) ⊢ (.atom 0 (.atom 0 (.atom 1 .zero .one) .zero) .one)`
in `DTsa` (`a = 0`, `A = .atom 1 .zero .one`, `B = .zero`, `C = .one`). -/
def fig2WeakLWitness :
    DTsaDeriv (.atom 0 (.atom 1 .zero .one) .one)
      (.atom 0 (.atom 0 (.atom 1 .zero .one) .zero) .one) :=
  dtWeakL .hole 0 (.atom 1 .zero .one) .zero .one

/-- Figure 2 right weakening witness `dtWeakR`: cut-free derivation
`(.atom 0 .one (.atom 1 .zero .one)) ⊢ (.atom 0 .one (.atom 0 .zero (.atom 1 .zero .one)))`
in `DTsa` (`a = 0`, `C = .one`, `B = .zero`, `A = .atom 1 .zero .one`). -/
def fig2WeakRWitness :
    DTsaDeriv (.atom 0 .one (.atom 1 .zero .one))
      (.atom 0 .one (.atom 0 .zero (.atom 1 .zero .one))) :=
  dtWeakR .hole 0 .one .zero (.atom 1 .zero .one)

/-- Verified properties of the Figure 2 left/right weakening witnesses (`hasCut = false`,
semantic soundness). -/
theorem fig2_dtWeak_witness :
    fig2WeakLWitness.hasCut = false ∧
    fig2WeakRWitness.hasCut = false ∧
    DTForm.Implies (.atom 0 (.atom 1 .zero .one) .one)
      (.atom 0 (.atom 0 (.atom 1 .zero .one) .zero) .one) ∧
    DTForm.Implies (.atom 0 .one (.atom 1 .zero .one))
      (.atom 0 .one (.atom 0 .zero (.atom 1 .zero .one))) := by
  exact ⟨hasCut_dtWeakL .hole 0 (.atom 1 .zero .one) .zero .one,
    hasCut_dtWeakR .hole 0 .one .zero (.atom 1 .zero .one),
    fig2WeakLWitness.sound, fig2WeakRWitness.sound⟩

/-- Figure 4 / Lemma 5.8 cut-free projection merge witness on `(0 a 1) ∨ (1 a 0)` (`a = 0`). -/
def fig4MergeWitness :
    DTsaDeriv
      (.atom 0 (lproj 0 (.or (.atom 0 .zero .one) (.atom 0 .one .zero)))
               (rproj 0 (.or (.atom 0 .zero .one) (.atom 0 .one .zero))))
      (.or (.atom 0 .zero .one) (.atom 0 .one .zero)) :=
  mergeProjCutFree 0 (.or (.atom 0 .zero .one) (.atom 0 .one .zero))

/-- Verified cut-freeness, soundness, and linear size bounds on the Figure 4 merge witness. -/
theorem fig4_mergeProj_witness :
    fig4MergeWitness.hasCut = false ∧
    DTForm.Implies
      (.atom 0 (lproj 0 (.or (.atom 0 .zero .one) (.atom 0 .one .zero)))
               (rproj 0 (.or (.atom 0 .zero .one) (.atom 0 .one .zero))))
      (.or (.atom 0 .zero .one) (.atom 0 .one .zero)) ∧
    fig4MergeWitness.width ≤ 2 * (DTForm.or (.atom 0 .zero .one) (.atom 0 .one .zero)).unitSize ∧
    fig4MergeWitness.height ≤
      (DTForm.or (.atom 0 .zero .one) (.atom 0 .one .zero)).astDepth + 1 := by
  have hnn : (DTForm.or (.atom 0 .zero .one) (.atom 0 .one .zero)).hasNestedAtomOf 0 = false := by
    decide
  exact ⟨hasCut_mergeProjCutFree 0 _, fig4MergeWitness.sound,
    width_mergeProjCutFree_of_noNested 0 _ hnn,
    height_mergeProjCutFree_of_noNested 0 _ hnn⟩

/-- Explicit cut-containing Figure 5 proof `1 ⊢ (1 a 0) ∨ (0 a 1)` (`a = 0`) using `aiDown`,
`switch`, and the atomic cut rule `aiUp 0`. -/
def fig5CutDeriv : DTsaDeriv .one (.or (.atom 0 .one .zero) (.atom 0 .zero .one)) :=
  let pos0 := DTForm.atom 0 .zero .one
  let neg0 := DTForm.atom 0 .one .zero
  let dId1 : DTsaDeriv .one (.or pos0 neg0) := sksToDT (compileCoSLocalRule (.aiDown 0))
  let dId2 : DTsaDeriv .one (.or neg0 pos0) := dId1.vcomp (sksToDT (dtOrComm pos0 neg0))
  let dPrep : DTsaDeriv .one (.and (.or pos0 neg0) (.or neg0 pos0)) :=
    (DTDeriv.eqStep (.symm (.andOneL .one))).vcomp (.hcompAnd dId1 dId2)
  let dSwitch : DTsaDeriv (.and (.or pos0 neg0) (.or neg0 pos0))
      (.or (.and pos0 neg0) (.or neg0 pos0)) :=
    dtRuleStep (.down .or .and) pos0 neg0 neg0 pos0
  let dCut : DTsaDeriv (.and pos0 neg0) .zero := sksToDT (compileCoSLocalRule (.aiUp 0))
  (dPrep.vcomp dSwitch).vcomp
    ((DTDeriv.hcompOr dCut (.form (.or neg0 pos0))).vcomp (DTDeriv.eqStep (.orZeroL (.or neg0 pos0))))

/-- Figure 5 / Theorem 5.9 cut-elimination witness: `fig5CutDeriv` contains an active cut
(`hasCut = true`), and `theorem5_9_cut_elimination` eliminates it to a cut-free derivation of
the exact same conclusion. -/
theorem fig5_cut_elim_witness :
    fig5CutDeriv.hasCut = true ∧
    ∃ dCF : DTsaDeriv .one (.or (.atom 0 .one .zero) (.atom 0 .zero .one)),
      dCF.hasCut = false ∧
      DTForm.Implies .one (.or (.atom 0 .one .zero) (.atom 0 .zero .one)) := by
  have hcut : fig5CutDeriv.hasCut = true := by
    simp [fig5CutDeriv, DTDeriv.hasCut_vcomp, DTDeriv.hasCut, DTDeriv.eqStep, dtRuleStep,
      DTDeriv.ruleStep, DTRuleKind.isCut, hasCut_sksToDT, hasCut_compileCoSLocalRule]
  obtain ⟨dCF, hcf⟩ := theorem5_9_cut_elimination fig5CutDeriv
  exact ⟨hcut, dCF, hcf, dCF.sound⟩

/-- Concrete Figure 6 / Theorem 6.2 Statman tautology witnesses for `n = 1, 2, 3`, verifying
exact unit sizes `8, 20, 40`, zero nested atoms (`InProp`), cut-freeness, and the `O(m^2)` size
polynomial bounds. -/
theorem fig6_statman_witness :
    (statmanS 1).unitSize = 8 ∧
    (statmanS 2).unitSize = 20 ∧
    (statmanS 3).unitSize = 40 ∧
    InProp (statmanS 1) ∧ InProp (statmanS 2) ∧ InProp (statmanS 3) ∧
    (statmanProof 1).hasCut = false ∧
    (statmanProof 2).hasCut = false ∧
    (statmanProof 3).hasCut = false ∧
    (∀ n : Nat, 1 ≤ n →
      let m := (statmanS n).unitSize
      ∃ π : DTsaDeriv .one (statmanS n),
        π.hasCut = false ∧
        π.width ≤ 16 * m ∧
        π.height ≤ 15 * m ∧
        π.size ≤ 256 * m * m ∧
        π.size * π.size ≤ (256 * 256) * (m * m * m * m * m)) := by
  refine ⟨?_, ?_, ?_, inProp_statmanS 1, inProp_statmanS 2, inProp_statmanS 3,
    hasCut_statmanProof 1, hasCut_statmanProof 2, hasCut_statmanProof 3,
    fun n hn => theorem6_2_statman_poly_cutFree n hn⟩
  · simpa using unitSize_statmanS 1 (by omega)
  · simpa using unitSize_statmanS 2 (by omega)
  · simpa using unitSize_statmanS 3 (by omega)

/-- Concrete Figure 8 / Remark 7.5 RODT `apply` witness (`a = 2, b = 1, c = 0` under `natAscOrder`)
together with a concrete cut-free `apply ∨` witness on two distinct-atom RODTs. -/
theorem fig8_rodt_witness :
    ((fig8ApplyDeriv 2 1 0).hasId = false ∧
     DTForm.SemEquiv
       (.and (.atom 0 (.atom 1 (.atom 2 .zero .one) (.atom 2 .one .zero)) (.atom 2 .zero .one))
             (.atom 0 (.atom 2 .zero .one) (.atom 2 .one .zero)))
       (.atom 0 (.atom 1 (.atom 2 .zero .one) .zero) .zero) ∧
     isReducedODT natAscOrder.lt
       (.atom 0 (.atom 1 (.atom 2 .zero .one) (.atom 2 .one .zero)) (.atom 2 .zero .one)) = true ∧
     isReducedODT natAscOrder.lt (.atom 0 (.atom 2 .zero .one) (.atom 2 .one .zero)) = true ∧
     isReducedODT natAscOrder.lt (.atom 0 (.atom 1 (.atom 2 .zero .one) .zero) .zero) = true) ∧
    (∃ C : DTForm, isReducedODT natAscOrder.lt C = true ∧
      (DTForm.conn .or (.atom 0 .zero .one) (.atom 1 .one .zero)).SemEquiv C ∧
      ∃ d : DTsaDeriv (DTForm.conn .or (.atom 0 .zero .one) (.atom 1 .one .zero)) C,
        d.hasCut = false) := by
  refine ⟨fig8ApplyDeriv_spec 2 1 0 natAscOrder (by decide) (by decide), ?_⟩
  obtain ⟨C, hred, hsem, d, hd⟩ := remark7_5_rodt_apply natAscOrder .or (Or.inl rfl)
    (by decide : isOrderedDT natAscOrder.lt (.atom 0 .zero .one) = true)
    (by decide : isOrderedDT natAscOrder.lt (.atom 1 .one .zero) = true)
  exact ⟨C, hred, hsem, d, hd rfl⟩

/-! ## Section 2: `27/27` Deep-Inference Rules & `[BG22-E1..E8, P2-1]` Errata Verification -/

/-- Explicit list instantiating all `27` constructors of `CoSLocalRule` on concrete formulas. -/
def cosAll27SampleRules : List CoSLocalRule :=
  let A := KSForm.pos 0
  let B := KSForm.neg 0
  let C := KSForm.pos 1
  let D := KSForm.neg 1
  [ .orComm A B,
    .andComm A B,
    .orAssocL A B C,
    .orAssocR A B C,
    .andAssocL A B C,
    .andAssocR A B C,
    .orUnitIntro A,
    .orUnitElim A,
    .andUnitIntro A,
    .andUnitElim A,
    .ttOrIntro,
    .ttOrElim,
    .ffAndIntro,
    .ffAndElim,
    .switch A B C,
    .medial A B C D,
    .aiDown 0,
    .awDownPos 0,
    .awDownNeg 0,
    .uwDown,
    .acDownPos 0,
    .acDownNeg 0,
    .acUpPos 0,
    .acUpNeg 0,
    .awUpPos 0,
    .awUpNeg 0,
    .aiUp 0 ]

/-- All `27/27` `CoSLocalRule` constructors compile to sound `SKSsa` derivations (`26/27`
cut-free; `aiUp` yields a cut), verified both on the concrete 27-rule sample list and
universally over every `r : CoSLocalRule`. -/
theorem cos_all_27_rules_witness :
    cosAll27SampleRules.length = 27 ∧
    (∀ r ∈ cosAll27SampleRules,
      (compileCoSLocalRule r).hasCut = (match r with | .aiUp _ => true | _ => false) ∧
      (ksToDT r.prem).Implies (ksToDT r.concl)) ∧
    (∀ r : CoSLocalRule,
      (compileCoSLocalRule r).hasCut = (match r with | .aiUp _ => true | _ => false) ∧
      (ksToDT r.prem).Implies (ksToDT r.concl)) := by
  refine ⟨rfl, ?_, fun r => ⟨hasCut_compileCoSLocalRule r, (compileCoSLocalRule r).sound⟩⟩
  intro r _
  exact ⟨hasCut_compileCoSLocalRule r, (compileCoSLocalRule r).sound⟩

/-- Complete errata and negative-control verification suite covering `[BG22-E1]`..`[BG22-E8]`
and `[BG22-P2-1]`:
- `[BG22-E1]` (`NC-B1`): unguarded Lemma 5.3 cut witness vs cut-free `pushAndCtx` / `pullOrCtx`;
- `[BG22-E2]`: `Def 3.5` omissions vs full `inSKSsa = DTsa \ {ab^, abv}`;
- `[BG22-E3]`: refutation of right-unit-only `=` vs `dtEq_iff_dtNorm_eq`;
- `[BG22-P2-1]`: refutation of 8-rule left-only rewrite system vs 10-rule `dtNorm`;
- `[BG22-E4]`: complete `l_a`/`r_a` projections eliminating `a` and preserving `DTEq` and semantics;
- `[BG22-E5]`: cut-free `mergeProjCutFree` and identity-free `splitProjIdFree` with linear bounds;
- `[BG22-E6]`: explicit `O(1)` assoc/comm derivations and linear-width `atomIntroLeftPoly`;
- `[BG22-E7]`: cut-free contextual weakening `dtWeakL` / `dtWeakR` (Lemma 5.4);
- `[BG22-E8]` (`NC-B5`): bottom-up projection cut witness and repaired top-down `elimCuts` (`Thm 5.9`). -/
theorem errata_e1_to_e8_p2_1_witness :
    (∀ a : Nat,
      (let dBroken : DTsaDeriv (.and (.atom a .one .zero) .zero) (.atom a (.and .one .zero) .zero) :=
         .hcompAnd (.form (.atom a .one .zero)) (atomIntroRight a .zero) ≫ᵥ
           dtRuleStep (.up .and (.atom a)) .one .zero .zero .one ≫ᵥ
           .hcompAtom a (.form (.and .one .zero)) (.eqStep (.andOneR .zero))
       dBroken.hasCutOn a = true ∧ dBroken.hasCut = true ∧
       (pushAndCtx (.atomL a .hole .zero) .one .zero).hasCut = false)) ∧
    (∀ a : Nat,
      DTRuleKind.inSKSsa (.down .and .and) = true ∧
      DTRuleKind.inSKSsaDef35 (.down .and .and) = false ∧
      DTRuleKind.inSKSsa (.up (.atom a) .or) = true ∧
      DTRuleKind.inSKSsaDef35 (.up (.atom a) .or) = false ∧
      DTRuleKind.inSKSsa (.down (.atom a) .and) = true ∧
      DTRuleKind.inSKSsaDef35 (.down (.atom a) .and) = false ∧
      DTRuleKind.inSKSsa (.down (.atom a) .or) = true ∧
      DTRuleKind.inSKSsaDef35 (.down (.atom a) .or) = false) ∧
    (¬ DTEqRightOnly (.or .zero .one) .one ∧ ¬ DTEqRightOnly (.and .one .zero) .zero ∧
     DTEq (.or .zero .one) .one ∧ DTEq (.and .one .zero) .zero) ∧
    (leftOnly8Step (.or .one .zero) = none ∧
     leftOnly8Step (.and .zero .one) = none ∧
     leftOnly8Step (.and .zero (.or .one .zero)) = none ∧
     dtNorm (.or .one .zero) = .one ∧
     dtNorm (.and .zero .one) = .zero ∧
     dtNorm (.and .zero (.or .one .zero)) = .zero) ∧
    (∀ (a : Nat) (A : DTForm),
      (lproj a A).hasAtom a = false ∧ (rproj a A).hasAtom a = false) ∧
    (∀ (a : Nat) (A : DTForm),
      (mergeProjCutFree a A).hasCut = false ∧ (splitProjIdFree a A).hasId = false) ∧
    (∀ A B C : DTForm,
      (dtOrCommDT A B).hasCut = false ∧ (dtOrCommDT A B).hasId = false ∧
      (dtAndCommDT A B).hasCut = false ∧ (dtAndCommDT A B).hasId = false ∧
      (dtOrAssocLDT A B C).hasCut = false ∧ (dtOrAssocLDT A B C).hasId = false ∧
      (dtOrAssocRDT A B C).hasCut = false ∧ (dtOrAssocRDT A B C).hasId = false ∧
      (dtAndAssocLDT A B C).hasCut = false ∧ (dtAndAssocLDT A B C).hasId = false ∧
      (dtAndAssocRDT A B C).hasCut = false ∧ (dtAndAssocRDT A B C).hasId = false) ∧
    (∀ (K : DTCtx) (a : Nat) (A B C : DTForm),
      (dtWeakL K a A B C).hasCut = false ∧ (dtWeakR K a C B A).hasCut = false) ∧
    (∀ a b : Nat, b ≠ a →
      let P := DTForm.atom a .zero .one
      let Q := DTForm.atom a .one .zero
      let dStep : DTsaDeriv ((DTRuleKind.up .and (.atom b)).prem P Q Q P)
          ((DTRuleKind.up .and (.atom b)).concl P Q Q P) :=
        dtRuleStep (.up .and (.atom b)) P Q Q P
      dStep.hasCut = false ∧ (projL a dStep).hasCutOn b = true ∧
      (projR a dStep).hasCutOn b = true) := by
  refine ⟨erratum_e1_lem53_cut_witness, ?_, erratum_e3_rightOnly_unprovable,
    erratum_p2_1_leftOnly8_stuck, ?_, ?_, structural_rules_dt_cut_id_free, ?_,
    erratum_e8_bottomUp_projection_new_cut⟩
  · intro a
    have h := DTRuleKind.erratum_e2_def35_omissions a
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · intro a A
    constructor
    · by_cases h : (lproj a A).hasAtom a = true
      · exact absurd rfl (hasAtom_lproj_imp a a A h).2
      · cases hb : (lproj a A).hasAtom a <;> simp_all
    · by_cases h : (rproj a A).hasAtom a = true
      · exact absurd rfl (hasAtom_rproj_imp a a A h).2
      · cases hb : (rproj a A).hasAtom a <;> simp_all
  · intro a A
    exact ⟨hasCut_mergeProjCutFree a A, hasId_splitProjIdFree a A⟩
  · intro K a A B C
    exact ⟨hasCut_dtWeakL K a A B C, hasCut_dtWeakR K a C B A⟩

/-! ## Section 3: Master Barrett–Guglielmi Atlas Bundle (`Sections 2–7`) -/

/-- Master formalization bundle aggregating 100% of Barrett and Guglielmi (Sections 2–7),
errata fixes `[BG22-E1..E8, P2-1]`, and concrete checked figure witnesses:
- `sec2_eq_iff_norm`: symmetric 10-rule unit `=` coincides with `dtNorm` equality;
- `sec2_eval_eq`: soundness of `DTEq` under Boolean evaluations;
- `sec2_errata_e3_p2_1`: refutations of right-unit-only `=` and 8-rule left-only TRS;
- `sec3_rule_sound`: semantic soundness of every `DTRuleKind` instance;
- `sec3_deriv_sound`: Proposition 3.8 soundness of `DTDeriv`;
- `sec3_deriv_dual`: Remark 3.9 De Morgan duality preserves width/height and swaps cuts/identities;
- `sec3_cos_27_rules`: compilation of all `27/27` `CoSLocalRule` constructors to `SKSsa`;
- `sec3_cos_cut_free_frag`: cut-free `CoSDeriv` fragments compile to cut-free `SKSsa`;
- `sec3_skssa_complete_prop`: Proposition 3.12 implicational & cut-free completeness of `SKSsa`;
- `sec3_erratum_e2`: explicit `Def 3.5` vs `SKSsa` witnesses (`[BG22-E2]`);
- `sec4_ks_embeddings`: Proposition 4.1 embeddings `KSForm ↔ Prop` (`ksToDT`);
- `sec4_prop_equiv_dt`: Lemma 4.5 cut-free inter-derivability between `DT` and `Prop`;
- `sec4_dtsa_complete`: Propositions 4.6–4.7 implicational & cut-free completeness of `DTsa`;
- `sec5_push_pull`: repaired cut-free Lemma 5.3 contextual pushing/pulling (`[BG22-E1]`);
- `sec5_weak_lr`: cut-free Lemma 5.4 contextual weakening `dtWeakL`/`dtWeakR` (`[BG22-E7]`);
- `sec5_proj_eval`: complete `l_a`/`r_a` projections match `(a := false)`/`(a := true)` (`[BG22-E4]`);
- `sec5_proj_deriv`: Lemma 5.7 cut-free projection of derivations eliminating `a`-cuts;
- `sec5_merge_split`: Lemma 5.8 cut-free `mergeProjCutFree` & id-free `splitProjIdFree` (`[BG22-E5]`);
- `sec5_cut_elim`: Theorem 5.9 top-down `DTsa` cut elimination (`elimCuts`);
- `sec5_errata_e1_e8`: `[BG22-E1]` & `[BG22-E8]` cut-injection negative controls;
- `sec6_atom_intro_poly`: `[BG22-E6]` linear-width left atom introduction & `O(1)` assoc/comm;
- `sec6_statman_def`: Definition 6.1 Statman tautologies `S_n` (`InProp`, size `4n^2+4`, linear depth);
- `sec6_statman_poly_cutFree`: Theorem 6.2 `O(m^2)` (`O(m^{2.5})` square-area) cut-free `DTsa` proofs;
- `sec7_ordered_dt`: Lemma 7.1 & Remark 7.2 canonical ordered decision tree extraction;
- `sec7_odt_complete`: Remark 7.3 direct cut-free completeness via `B = 1` on ordered tautologies;
- `sec7_prop_sdt_equiv`: Theorem 7.4 `Prop ↔ SDT` equivalence inside `DTsa`;
- `sec7_rodt_reduce`: cut-free RODT reduction preserving ordering and semantics;
- `sec7_rodt_apply`: Remark 7.5 RODT `apply` over arbitrary strict atom orders (`cut-free` for `∨`);
- `sec7_fig8_witness`: explicit Figure 8 RODT `apply ∧` derivation (`hasId = false`, `SemEquiv`, RODT);
- `fig_2_4_5_6_8_witnesses`: concrete checked witnesses for Figures 2, 4, 5, 6, 8 and all 27 rules. -/
structure BG22SubatomicDecisionTreesPackage : Prop where
  sec2_eq_iff_norm : ∀ A B : DTForm, DTEq A B ↔ dtNorm A = dtNorm B
  sec2_eval_eq : ∀ {A B : DTForm}, DTEq A B → ∀ X : Nat → Bool, A.eval X = B.eval X
  sec2_errata_e3_p2_1 :
    (¬ DTEqRightOnly (.or .zero .one) .one ∧ ¬ DTEqRightOnly (.and .one .zero) .zero ∧
     DTEq (.or .zero .one) .one ∧ DTEq (.and .one .zero) .zero) ∧
    (leftOnly8Step (.or .one .zero) = none ∧ leftOnly8Step (.and .zero .one) = none ∧
     leftOnly8Step (.and .zero (.or .one .zero)) = none ∧
     dtNorm (.or .one .zero) = .one ∧ dtNorm (.and .zero .one) = .zero ∧
     dtNorm (.and .zero (.or .one .zero)) = .zero)
  sec3_rule_sound : ∀ (r : DTRuleKind) (A B C D : DTForm) (X : Nat → Bool),
    (r.prem A B C D).eval X = true → (r.concl A B C D).eval X = true
  sec3_deriv_sound : ∀ {S : DTRuleKind → Bool} {A B : DTForm}, DTDeriv S A B → A.Implies B
  sec3_deriv_dual : ∀ {S : DTRuleKind → Bool} (hS : ∀ r, S r = true → S r.dual = true)
    {A B : DTForm} (d : DTDeriv S A B),
    (d.dual hS).width = d.width ∧ (d.dual hS).height = d.height ∧
    (d.dual hS).hasCut = d.hasId ∧ (d.dual hS).hasId = d.hasCut
  sec3_cos_27_rules : cosAll27SampleRules.length = 27 ∧
    (∀ r : CoSLocalRule,
      (compileCoSLocalRule r).hasCut = (match r with | .aiUp _ => true | _ => false) ∧
      (ksToDT r.prem).Implies (ksToDT r.concl))
  sec3_cos_cut_free_frag : ∀ {frag : CoSFrag}, CoSFrag.le frag .ksUp →
    ∀ {A B : KSForm} (d : CoSDeriv frag A B), (compileCoSDeriv d).hasCut = false
  sec3_skssa_complete_prop :
    (∀ {A B : DTForm}, InProp A → InProp B → A.Implies B → Nonempty (SKSsaDeriv A B)) ∧
    (∀ {A : DTForm}, InProp A → A.IsTaut → ∃ d : SKSsaDeriv .one A, d.hasCut = false)
  sec3_erratum_e2 : ∀ a : Nat,
    DTRuleKind.inSKSsa (.down .and .and) = true ∧
    DTRuleKind.inSKSsaDef35 (.down .and .and) = false ∧
    DTRuleKind.inSKSsa (.down .or (.atom a)) = true ∧
    DTRuleKind.inSKSsa (.up (.atom a) .or) = true ∧
    DTRuleKind.inSKSsaDef35 (.up (.atom a) .or) = false ∧
    DTRuleKind.inSKSsa (.down (.atom a) .and) = true ∧
    DTRuleKind.inSKSsaDef35 (.down (.atom a) .and) = false ∧
    DTRuleKind.inSKSsa (.down (.atom a) .or) = true ∧
    DTRuleKind.inSKSsaDef35 (.down (.atom a) .or) = false
  sec4_ks_embeddings :
    (∀ A : DTForm, A.hasAnyAtom = false → DTEq (ksToDT (atomFreeToKS A)) A) ∧
    (∀ A : DTForm, A.hasNestedAtom = false → DTEq (ksToDT (dtNoNestedToKS A)) A) ∧
    (∀ {A : DTForm}, InProp A → ∃ φ : KSForm, DTEq A (ksToDT φ))
  sec4_prop_equiv_dt : ∀ A : DTForm,
    ∃ B : DTForm, InProp B ∧ A.SemEquiv B ∧
      (∃ d₁ : DTsaDeriv A B, d₁.hasCut = false) ∧
      (∃ d₂ : DTsaDeriv B A, d₂.hasCut = false)
  sec4_dtsa_complete :
    (∀ {A B : DTForm}, A.Implies B → Nonempty (DTsaDeriv A B)) ∧
    (∀ {A : DTForm}, A.IsTaut → ∃ d : DTsaDeriv .one A, d.hasCut = false)
  sec5_push_pull : ∀ (K : DTCtx) (A B : DTForm),
    (pushAndCtx K A B).hasCut = false ∧ (pushAndCtx K A B).hasId = false ∧
    (pullOrCtx K A B).hasCut = false ∧ (pullOrCtx K A B).hasId = false
  sec5_weak_lr : ∀ (K : DTCtx) (a : Nat) (A B C : DTForm),
    (dtWeakL K a A B C).hasCut = false ∧ (dtWeakR K a C B A).hasCut = false
  sec5_proj_eval : ∀ (a : Nat) (X : Nat → Bool) (A : DTForm),
    (lproj a A).eval X = A.eval (fun x => if x = a then false else X x) ∧
    (rproj a A).eval X = A.eval (fun x => if x = a then true else X x)
  sec5_proj_deriv : ∀ (a : Nat) {A B : DTForm} (d : DTsaDeriv A B),
    (projL a d).hasCutOn a = false ∧ (projR a d).hasCutOn a = false ∧
    (∀ x, (projL a d).hasAtomDeriv x = true → d.hasAtomDeriv x = true ∧ x ≠ a) ∧
    (∀ x, (projR a d).hasAtomDeriv x = true → d.hasAtomDeriv x = true ∧ x ≠ a)
  sec5_merge_split : ∀ (a : Nat) (A : DTForm),
    (mergeProjCutFree a A).hasCut = false ∧ (splitProjIdFree a A).hasId = false
  sec5_cut_elim : ∀ {A : DTForm}, DTsaDeriv .one A →
    ∃ c : DTsaDeriv .one A, c.hasCut = false
  sec5_errata_e1_e8 :
    (∀ a : Nat,
      (let dBroken : DTsaDeriv (.and (.atom a .one .zero) .zero) (.atom a (.and .one .zero) .zero) :=
         .hcompAnd (.form (.atom a .one .zero)) (atomIntroRight a .zero) ≫ᵥ
           dtRuleStep (.up .and (.atom a)) .one .zero .zero .one ≫ᵥ
           .hcompAtom a (.form (.and .one .zero)) (.eqStep (.andOneR .zero))
       dBroken.hasCutOn a = true ∧ dBroken.hasCut = true ∧
       (pushAndCtx (.atomL a .hole .zero) .one .zero).hasCut = false)) ∧
    (∀ a b : Nat, b ≠ a →
      let P := DTForm.atom a .zero .one
      let Q := DTForm.atom a .one .zero
      let dStep : DTsaDeriv ((DTRuleKind.up .and (.atom b)).prem P Q Q P)
          ((DTRuleKind.up .and (.atom b)).concl P Q Q P) :=
        dtRuleStep (.up .and (.atom b)) P Q Q P
      dStep.hasCut = false ∧ (projL a dStep).hasCutOn b = true ∧
      (projR a dStep).hasCutOn b = true)
  sec6_atom_intro_poly : ∀ (a : Nat) (A B C : DTForm),
    (atomIntroLeftPoly a A).hasCut = false ∧
    (atomIntroLeftPoly a A).width ≤ 6 * A.unitSize ∧
    (atomIntroLeftPoly a A).height ≤ 2 * A.astDepth + 4 ∧
    (dtOrCommDT A B).hasCut = false ∧ (dtAndCommDT A B).hasCut = false ∧
    (dtOrAssocLDT A B C).hasCut = false ∧ (dtOrAssocRDT A B C).hasCut = false ∧
    (dtAndAssocLDT A B C).hasCut = false ∧ (dtAndAssocRDT A B C).hasCut = false
  sec6_statman_def : ∀ n : Nat,
    InProp (statmanS n) ∧ (statmanS n).astDepth ≤ 2 * n + 3 ∧ (statmanS n).IsTaut ∧
    (1 ≤ n → (statmanS n).unitSize = 4 * n * n + 4)
  sec6_statman_poly_cutFree : ∀ n : Nat, 1 ≤ n →
    let m := (statmanS n).unitSize
    ∃ π : DTsaDeriv .one (statmanS n),
      π.hasCut = false ∧
      π.width ≤ 16 * m ∧
      π.height ≤ 15 * m ∧
      π.size ≤ 256 * m * m ∧
      π.size * π.size ≤ (256 * 256) * (m * m * m * m * m)
  sec7_ordered_dt : ∀ (ord : StrictAtomOrder) (A : DTForm),
    let B := toOrderedDT ord A
    isOrderedDT ord.lt B = true ∧ InSDT B ∧ A.SemEquiv B ∧
      (∃ d₁ : DTsaDeriv B A, d₁.hasCut = false) ∧
      (∃ d₂ : DTsaDeriv A B, d₂.hasId = false)
  sec7_odt_complete : ∀ (ord : StrictAtomOrder) {A : DTForm},
    (isOrderedDT ord.lt A = true → A.IsTaut → DTEq A .one) ∧
    (A.IsTaut → ∃ d : DTsaDeriv .one A, d.hasCut = false)
  sec7_prop_sdt_equiv :
    (∀ A : DTForm, InProp A →
      ∃ B : DTForm, InSDT B ∧ A.SemEquiv B ∧
        (∃ d₁ : DTsaDeriv A B, d₁.hasId = false) ∧
        (∃ d₂ : DTsaDeriv B A, d₂.hasCut = false)) ∧
    (∀ C : DTForm, InSDT C →
      ∃ D : DTForm, InProp D ∧ C.SemEquiv D ∧
        (∃ d₁ : DTsaDeriv C D, d₁.hasCut = false) ∧
        (∃ d₂ : DTsaDeriv D C, d₂.hasCut = false))
  sec7_rodt_reduce : ∀ (ord : StrictAtomOrder) (A : DTForm),
    (rodtReduceDeriv A).hasCut = false ∧
    (isOrderedDT ord.lt A = true → isReducedODT ord.lt (rodtReduceForm A) = true)
  sec7_rodt_apply : ∀ (ord : StrictAtomOrder) (op : DTConn), (op = .or ∨ op = .and) →
    ∀ {A B : DTForm}, isOrderedDT ord.lt A = true → isOrderedDT ord.lt B = true →
      ∃ C : DTForm, isReducedODT ord.lt C = true ∧ (DTForm.conn op A B).SemEquiv C ∧
        ∃ d : DTsaDeriv (DTForm.conn op A B) C, (op = .or → d.hasCut = false)
  sec7_fig8_witness : ∀ (a b c : Nat) (ord : StrictAtomOrder),
    ord.lt c b = true → ord.lt b a = true →
    (fig8ApplyDeriv a b c).hasId = false ∧
    DTForm.SemEquiv
      (.and (.atom c (.atom b (.atom a .zero .one) (.atom a .one .zero)) (.atom a .zero .one))
            (.atom c (.atom a .zero .one) (.atom a .one .zero)))
      (.atom c (.atom b (.atom a .zero .one) .zero) .zero) ∧
    isReducedODT ord.lt
      (.atom c (.atom b (.atom a .zero .one) (.atom a .one .zero)) (.atom a .zero .one)) = true ∧
    isReducedODT ord.lt (.atom c (.atom a .zero .one) (.atom a .one .zero)) = true ∧
    isReducedODT ord.lt (.atom c (.atom b (.atom a .zero .one) .zero) .zero) = true
  fig_2_4_5_6_8_witnesses :
    (fig2WeakLWitness.hasCut = false ∧ fig2WeakRWitness.hasCut = false) ∧
    fig4MergeWitness.hasCut = false ∧
    (fig5CutDeriv.hasCut = true ∧
      ∃ dCF : DTsaDeriv .one (.or (.atom 0 .one .zero) (.atom 0 .zero .one)), dCF.hasCut = false) ∧
    ((statmanS 1).unitSize = 8 ∧ (statmanS 2).unitSize = 20 ∧ (statmanS 3).unitSize = 40) ∧
    (fig8ApplyDeriv 2 1 0).hasId = false

/-- Master atlas theorem certifying all theorems, errata fixes, negative controls, and concrete
witnesses of Barrett and Guglielmi (Sections 2–7) with zero Mathlib imports. -/
theorem bg22_subatomic_decision_trees_atlas : BG22SubatomicDecisionTreesPackage := by
  refine
    { sec2_eq_iff_norm := fun _ _ => dtEq_iff_dtNorm_eq
      sec2_eval_eq := fun h X => h.eval_eq X
      sec2_errata_e3_p2_1 := ⟨erratum_e3_rightOnly_unprovable, erratum_p2_1_leftOnly8_stuck⟩
      sec3_rule_sound := DTRuleKind.eval_sound
      sec3_deriv_sound := fun d => d.sound
      sec3_deriv_dual := fun {S} hS {A B} d =>
        ⟨DTDeriv.width_dual hS d, DTDeriv.height_dual hS d,
          DTDeriv.hasCut_dual hS d, DTDeriv.hasId_dual hS d⟩
      sec3_cos_27_rules := ⟨cos_all_27_rules_witness.1, cos_all_27_rules_witness.2.2⟩
      sec3_cos_cut_free_frag := fun {frag} hcf {A B} d => hasCut_compileCoSDeriv_of_cutFree hcf d
      sec3_skssa_complete_prop :=
        ⟨fun hA hB h => sksSa_implicational_complete_prop hA hB h,
         fun hA h => sksSa_cutFree_complete_prop hA h⟩
      sec3_erratum_e2 := DTRuleKind.erratum_e2_def35_omissions
      sec4_ks_embeddings :=
        ⟨ksToDT_atomFreeToKS, ksToDT_dtNoNestedToKS, fun h => inProp_exists_ksForm h⟩
      sec4_prop_equiv_dt := lemma4_5_dt_prop_equiv
      sec4_dtsa_complete :=
        ⟨fun h => prop4_6_dtsa_implicational_complete h,
         fun h => prop4_7_dtsa_cutFree_complete h⟩
      sec5_push_pull := fun K A B =>
        ⟨hasCut_pushAndCtx K A B, hasId_pushAndCtx K A B,
         hasCut_pullOrCtx K A B, hasId_pullOrCtx K A B⟩
      sec5_weak_lr := fun K a A B C => ⟨hasCut_dtWeakL K a A B C, hasCut_dtWeakR K a C B A⟩
      sec5_proj_eval := fun a X A => ⟨eval_lproj a X A, eval_rproj a X A⟩
      sec5_proj_deriv := fun a {A B} d =>
        ⟨hasCutOn_projL_self a d, hasCutOn_projR_self a d,
         fun x hx => hasAtomDeriv_projL_imp a x d hx,
         fun x hx => hasAtomDeriv_projR_imp a x d hx⟩
      sec5_merge_split := fun a A => ⟨hasCut_mergeProjCutFree a A, hasId_splitProjIdFree a A⟩
      sec5_cut_elim := fun d => theorem5_9_cut_elimination d
      sec5_errata_e1_e8 := ⟨erratum_e1_lem53_cut_witness, erratum_e8_bottomUp_projection_new_cut⟩
      sec6_atom_intro_poly := fun a A B C => by
        have hsr := structural_rules_dt_cut_id_free A B C
        exact ⟨hasCut_atomIntroLeftPoly a A, width_atomIntroLeftPoly a A,
          height_atomIntroLeftPoly a A, hsr.1, hsr.2.2.1, hsr.2.2.2.2.1,
          hsr.2.2.2.2.2.2.1, hsr.2.2.2.2.2.2.2.2.1, hsr.2.2.2.2.2.2.2.2.2.2.1⟩
      sec6_statman_def := fun n =>
        ⟨inProp_statmanS n, astDepth_statmanS n, isTaut_statmanS n,
         fun hn => unitSize_statmanS n hn⟩
      sec6_statman_poly_cutFree := theorem6_2_statman_poly_cutFree
      sec7_ordered_dt := lemma7_1_remark7_2_ordered_dt
      sec7_odt_complete := fun ord {A} =>
        ⟨fun h1 h2 => orderedDT_taut_dtEq_one ord A h1 h2,
         fun h => remark7_3_odt_cutFree_complete ord h⟩
      sec7_prop_sdt_equiv := theorem7_4_prop_sdt_equiv
      sec7_rodt_reduce := fun ord A =>
        ⟨hasCut_rodtReduceDeriv A, fun h => isReducedODT_rodtReduceForm ord A h⟩
      sec7_rodt_apply := fun ord op hop {A B} hA hB => remark7_5_rodt_apply ord op hop hA hB
      sec7_fig8_witness := fun a b c ord hcb hba => fig8ApplyDeriv_spec a b c ord hcb hba
      fig_2_4_5_6_8_witnesses := ?_ }
  refine ⟨⟨fig2_dtWeak_witness.1, fig2_dtWeak_witness.2.1⟩, fig4_mergeProj_witness.1,
    ⟨fig5_cut_elim_witness.1, ?_⟩,
    ⟨fig6_statman_witness.1, fig6_statman_witness.2.1, fig6_statman_witness.2.2.1⟩,
    fig8_rodt_witness.1.1⟩
  obtain ⟨dCF, hcf, _⟩ := fig5_cut_elim_witness.2
  exact ⟨dCF, hcf⟩

end PNP.BG22SubatomicDecisionTreesAtlas
