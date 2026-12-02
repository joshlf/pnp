/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedReplacementSchemaCore
import PNP.CookThapenKPTWitnessingCore
import PNP.CookThapenPVReplacementBarrier
import PNP.SecondOrderTFNPWitnessingAtlas

/-!
# Atlas: Bounded Replacement in Weak Arithmetic (Cook–Thapen 2006)

This module assembles into a single unified atlas (`replacement_in_weak_arithmetic_atlas`) the
bounded replacement / collection formalization of `PNP.BoundedReplacementSchemaCore`,
`PNP.CookThapenKPTWitnessingCore`, and `PNP.CookThapenPVReplacementBarrier` (after Stephen Cook &
Neil Thapen, *The Strength of Replacement in Weak Arithmetic*, *ACM Transactions on Computational
Logic* **7(4)**:749–764, 2006, `doi:10.1145/1183278.1183283`, and Jan Krajíček, Pavel Pudlák, &
Gaisi Takeuti, *Annals of Pure and Applied Logic* 52(1–2):143–153, 1991), together with direct
bridges to `PNP.KPTStudentTeacherCore` and `PNP.SecondOrderTFNPWitnessingAtlas`.

## Proved vs. Conditional Scope

- **Unconditional separations:** Both the second-order separation
  `V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1) ⊆ V¹` (via the `AC⁰` running-parity lower bound) and the
  relativized first-order separation
  `PV₁(α) ⊊ PV₁(α) + BB(Σ^b_0(α)) ⊆ PV₁(α) + BB(Σ^b_1(α)) ⊆ S¹₂(α)` (via a black-box adaptive
  oracle adversary) are proved unconditionally with zero non-standard axioms.
- **Conditional unrelativized `PV₁` barrier:** Unconditional `PV₁ ⊬ BB(Σ^b_0)` remains open
  relative to cryptographic hardness. Here every unrelativized `PV₁` barrier is stated explicitly as
  a conditional reduction: a `K`-round `BB(Σ^b_0)` KPT student for a `OneWayBijection` yields a
  zero-error `ZPP` and `FP/poly` inverter succeeding on a `1 / (K + 1)` fraction of targets, and for
  any `RandomSelfReducibleBijection` (instantiated concretely for RSA, discrete logarithm, and
  modulus factoring) Adleman amplification boosts this to `100%` worst-case deterministic `FP/poly`
  inversion.

Every conjunct below packages an already-proved theorem or inhabited syntactic derivation; no new
axioms are introduced.
-/

namespace PNP.ReplacementInWeakArithmeticAtlas

open PNP.CookThapenReplacement
open PNP.CookThapenKPTWitnessing
open PNP.CookThapenPVReplacementBarrier
open PNP.RelativizedBoundedArithmetic
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.KPTStudentTeacherAndT12PLS

/-- **First-Order Replacement Lattice & Prenex Equivalence (`first_order_replacement_lattice`):**
Assembles the first-order bounded-replacement hierarchy, prenex normal form equivalences, and
counting-replacement boundary:
1. Unconditional relativized separation
   `PV₁(α) ⊊ PV₁(α) + BB(Σ^b_0(α)) ⊆ PV₁(α) + BB(Σ^b_1(α)) ⊆ S¹₂(α)`
   (`pv1Alpha_strictly_below_bb0_to_s12Alpha`);
2. Syntactic provability `S¹₂(α) ⊢ BB(Σ^b_1(α))` (`s12Alpha_proves_bbSigma1b`) and pure
   `S¹₂ ⊢ BB(Σ^b_1)` (`pureS12_proves_bbSigma1b`);
3. Syntactic prenex equivalence `relPV1BB_prenex_equiv` and closure of `Σ^b_1(α)` under sharply
   bounded universal quantification (`sharpClosedSigma1b_prenex_normal_form`,
   `PrenexSharpSigma1b.isRelSigma1b_toPrenex`);
4. The `C⁰_2` vs. `Δ^b_1-CR` (`TC⁰` counting-replacement) boundary
   (`counting_replacement_boundary_summary`). -/
theorem first_order_replacement_lattice :
    (type_of% pv1Alpha_strictly_below_bb0_to_s12Alpha) ∧
    (∀ {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)),
      IsRelSigma1b φ = true →
      Nonempty (S12AlphaProof ctx [relBBPremise a b φ] [relBBConclusion a b φ])) ∧
    (∀ {ctx : Nat} (a b : PV1Term false ctx) (φ : BussForm (ctx + 2)),
      IsSigma1b φ = true →
      Nonempty (S12AlphaProof ctx
        [relBBPremise (liftPureTermToRel a) (liftPureTermToRel b) (liftPureBussForm φ)]
        [relBBConclusion (liftPureTermToRel a) (liftPureTermToRel b) (liftPureBussForm φ)])) ∧
    (∀ {lvl : RelBBLevel} {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)),
      lvl.Allows φ →
      Nonempty (RelPV1BBProof lvl ctx [relBBPremise a b φ] [relBBConclusion a b φ] ×
        RelPV1BBProof lvl ctx [relBBConclusion a b φ] [relBBPremise a b φ])) ∧
    (∀ {ctx : Nat} (F : PrenexSharpSigma1b ctx),
      IsRelSigma1b F.toPrenexSigma1b = true ∧
      Nonempty (PV1AlphaBB1Proof ctx [F.toRelBussForm] [F.toPrenexSigma1b] ×
        PV1AlphaBB1Proof ctx [F.toPrenexSigma1b] [F.toRelBussForm])) ∧
    (type_of% counting_replacement_boundary_summary) :=
  ⟨pv1Alpha_strictly_below_bb0_to_s12Alpha,
   fun a b φ hφ => ⟨s12Alpha_proves_bbSigma1b a b φ hφ⟩,
   fun a b φ hφ => ⟨pureS12_proves_bbSigma1b a b φ hφ⟩,
   fun a b φ hok => ⟨relPV1BB_prenex_equiv a b φ hok⟩,
   fun F => ⟨F.isRelSigma1b_toPrenex, ⟨sharpClosedSigma1b_prenex_normal_form F⟩⟩,
   counting_replacement_boundary_summary⟩

/-- **Second-Order Replacement Lattice & Unconditional `V⁰` Separation
(`second_order_replacement_lattice`):**
Assembles the second-order bounded-replacement hierarchy over `V⁰` and `V¹`:
1. Unconditional strict separation `V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1) ⊆ V¹` via the multi-row
   running-parity lower bound (`v0_strictly_below_v0BB0_to_v1`);
2. Syntactic provability `V¹ ⊢ BB(Σ^B_0)` (`v1_proves_bbSigmaB0`) and `V¹ ⊢ BB(Σ^B_1)`
   (`v1_proves_bbSigmaB1`);
3. Semantic prenex normal form equivalence (`so_prenex_normal_form_iff_bb`);
4. Uniform `AC⁰`-witness sufficiency: syntactic provability in `V⁰`
   (`v0_proves_bbSigmaB0_of_uniform_ac0_witness`) and `1`-round `ParallelKPT` witnessing
   (`sat_bbSOForm_of_uniform_ac0_witness`). -/
theorem second_order_replacement_lattice :
    (type_of% v0_strictly_below_v0BB0_to_v1) ∧
    (∀ {L Γ Δ W iVar Y jVar aTerm bTerm φ},
      SOBB0SideCond L Γ Δ W iVar Y jVar aTerm bTerm φ →
      Nonempty (V1Proof L (.lt (.var iVar) aTerm :: Γ) (.bExStr Y bTerm φ :: Δ)) →
      Nonempty (V1Proof L Γ (bbSOForm W iVar Y jVar aTerm bTerm φ :: Δ))) ∧
    (∀ {L Γ Δ W iVar P jVar aTerm bTerm cTerm φPair},
      SOBB0SideCond L Γ Δ W iVar P jVar aTerm (.add bTerm cTerm) φPair →
      Nonempty (V1Proof L (.lt (.var iVar) aTerm :: Γ)
        (.bExStr P (.add bTerm cTerm) φPair :: Δ)) →
      Nonempty (V1Proof L Γ (bb1SOForm W iVar P jVar aTerm bTerm cTerm φPair :: Δ))) ∧
    (type_of% @so_prenex_normal_form_iff_bb) ∧
    (∀ {L Γ Δ W iVar Y jVar aTerm bTerm φ} (F : SigmaB0StrDef),
      F.lenTerm = .mul aTerm bTerm →
      Nonempty (V0CalcProof L Γ
        (.s0 ((SigmaB0Form.bAll iVar aTerm
          (φ.substStr Y (rowStrDef W (.var iVar) bTerm jVar))).substStr W F) :: Δ)) →
      Nonempty (V0CalcProof L Γ (bbSOForm W iVar Y jVar aTerm bTerm φ :: Δ))) ∧
    (type_of% @sat_bbSOForm_of_uniform_ac0_witness) :=
  ⟨v0_strictly_below_v0BB0_to_v1,
   fun sc ⟨hPrem⟩ => ⟨v1_proves_bbSigmaB0 sc hPrem⟩,
   fun sc ⟨hPrem⟩ => ⟨v1_proves_bbSigmaB1 sc hPrem⟩,
   @so_prenex_normal_form_iff_bb,
   fun F hlen ⟨hVer⟩ => ⟨v0_proves_bbSigmaB0_of_uniform_ac0_witness F hlen hVer⟩,
   @sat_bbSOForm_of_uniform_ac0_witness⟩

/-- **Cook–Thapen KPT Witnessing & Conditional Cryptographic `PV₁` Barrier
(`cook_thapen_kpt_and_cryptographic_barrier`):**
Combines the Student–Teacher witnessing refinements with the conditional cryptographic reductions
blocking `PV₁ ⊢ BB(Σ^b_0)`:
1. Refined `k`-round `PV₁` KPT witnessing (`pv1_kpt_witnessing_refinement`) and `V⁰` `AC⁰`-student
   KPT witnessing (`v0_kpt_ac0_student_refinement`);
2. Exact equivalence between prenex `BB` KPT games and `ParallelKPT` parallel-batch query games
   (`bb_kpt_iff_parallelKPT`);
3. `OneWayBijection` zero-error `ZPP` and `FP/poly` `1 / (K + 1)`-fraction inversion from any
   `K`-round `BB(Σ^b_0)` student (`bb_kpt_student_inverts_bijection_zpp_and_fppoly`);
4. `RandomSelfReducibleBijection` worst-case `ZPP` and Adleman-amplified `100%` worst-case
   deterministic `FP/poly` inversion (`rsr_kpt_student_worst_case_zpp_and_fppoly`);
5. Unified cryptographic barrier summary covering RSA, discrete logarithm, modulus factoring,
   `Δ^b_1-CR`, and `DiffieHellmanBitHardness` (`pv1_cryptographic_replacement_barrier_summary`). -/
theorem cook_thapen_kpt_and_cryptographic_barrier :
    (type_of% @pv1_kpt_witnessing_refinement) ∧
    (type_of% @v0_kpt_ac0_student_refinement) ∧
    (type_of% @bb_kpt_iff_parallelKPT) ∧
    (type_of% @bb_kpt_student_inverts_bijection_zpp_and_fppoly) ∧
    (type_of% @rsr_kpt_student_worst_case_zpp_and_fppoly) ∧
    (type_of% pv1_cryptographic_replacement_barrier_summary) :=
  ⟨@pv1_kpt_witnessing_refinement,
   @v0_kpt_ac0_student_refinement,
   @bb_kpt_iff_parallelKPT,
   @bb_kpt_student_inverts_bijection_zpp_and_fppoly,
   @rsr_kpt_student_worst_case_zpp_and_fppoly,
   pv1_cryptographic_replacement_barrier_summary⟩

/-- **Unified Capstone Atlas: Bounded Replacement in Weak Arithmetic
(`replacement_in_weak_arithmetic_atlas`):**
Joins all five pillars in one kernel-checked statement:
1. First-order replacement lattice, relativized separation `PV₁(α) ⊊ PV₁(α) + BB(Σ^b_0(α)) ⊆ S¹₂(α)`,
   prenex normal form closure, and `C⁰_2` / `Δ^b_1-CR` boundary (`first_order_replacement_lattice`);
2. Second-order replacement lattice `V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1) ⊆ V¹`, prenex equivalence,
   and uniform `AC⁰`-witness sufficiency (`second_order_replacement_lattice`);
3. Cook–Thapen KPT refinements, `ParallelKPT` characterization, and conditional cryptographic
   `PV₁ ⊬ BB(Σ^b_0)` reductions (`cook_thapen_kpt_and_cryptographic_barrier`);
4. Bridge to `PNP.KPTStudentTeacherCore` (`kpt_pv1_extracts_bm_student`,
   `kpt_pv1_unprovable_of_no_bm_student`);
5. Bridge to `PNP.SecondOrderTFNPWitnessingAtlas` (`second_order_tfnp_witnessing_atlas`). -/
theorem replacement_in_weak_arithmetic_atlas :
    (type_of% first_order_replacement_lattice) ∧
    (type_of% second_order_replacement_lattice) ∧
    (type_of% cook_thapen_kpt_and_cryptographic_barrier) ∧
    (type_of% @kpt_pv1_extracts_bm_student) ∧
    (type_of% @kpt_pv1_unprovable_of_no_bm_student) ∧
    (type_of% PNP.KNTSecondOrder.second_order_tfnp_witnessing_atlas) :=
  ⟨first_order_replacement_lattice,
   second_order_replacement_lattice,
   cook_thapen_kpt_and_cryptographic_barrier,
   @kpt_pv1_extracts_bm_student,
   @kpt_pv1_unprovable_of_no_bm_student,
   PNP.KNTSecondOrder.second_order_tfnp_witnessing_atlas⟩

end PNP.ReplacementInWeakArithmeticAtlas
