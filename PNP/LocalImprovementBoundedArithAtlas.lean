/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannBussImprovedWitnessing
import PNP.SecondOrderTFNPWitnessingAtlas
import PNP.SubPSPACEGameHierarchyAtlas

/-!
# Local Improvement & Second-Order Bounded Arithmetic Grand Atlas

This capstone atlas unites the formalization of Arnold Beckmann & Samuel R. Buss's local
improvement principles and improved witnessing theorems (*ACM Trans. Comput. Logic* 15(1):Article 2,
2014, `doi:10.1145/2559950`) with the `KNT` second-order `TFNP` witnessing atlas
(`PNP.SecondOrderTFNPWitnessingAtlas`), the Skelley–Thapen sub-`PSPACE` game-induction hierarchy
atlas (`PNP.SubPSPACEGameHierarchyAtlas`), and the Krajíček–Skelley–Thapen `T²₂ ↔ PV₁ + CPLS`
characterization (`PNP.T22WitnessingCPLS`):

1. **Pillar 1 — Choice-Free Local-Improvement Totality, Exact `PV₁` Reductions, & `AC⁰` Principles
   (`pillar1_local_improvement_totality_and_reductions_atlas`):**
   - Choice-free finite-descent totality for `LMIN`, `LLI`, 2D `LI`, parametric `PLI`, and
     `k`-dimensional `LI_k`.
   - Exact `PV₁` many-one equivalence chains `PLS ≡_m LMIN ≡_m LLI ≡_m GI_1 ≡_m LI_1`,
     `CPLS ≡_m LI ≡_m PLI ≡_m GI_2 ≡_m LI_2`, upward monotonicity `∀ k, LI_k ≤_m LI_{k+1}`,
     `∀ k, LI_k ≡_m GI_k`, and physical `BinaryMachine` `FPSPACE` containment `∀ k, LI_k ⊆ FPSPACE`.
   - Second-order `AC⁰` totality (`LLIAC0Instance.total`) and `AC⁰` reductions
     `LOCAL-SEARCH ≡_{AC⁰} LMIN` and `LLI ≤_{AC⁰} LI`.
2. **Pillar 2 — First- and Second-Order Bounded-Arithmetic Provability Hierarchy
   (`pillar2_bounded_arith_provability_and_upward_chain_atlas`):**
   - First-order totality proofs `T¹₂ / S²₂ ⊢ LMIN, LLI`, `T²₂ / S³₂ ⊢ LI`, and
     `∀ k ≥ 1, T^k_2 / S^{k+1}_2 ⊢ LI_k`, with upward theory containments `PV₁ + LMIN ⊆ T¹₂`,
     `PV₁ + LLI ⊆ T¹₂`, `PV₁ + LI ⊆ T²₂ ⊆ S³₂`, and `∀ k ≥ 1, PV₁ + LI_k ⊆ T^k_2 ⊆ S^{k+1}_2`.
   - Second-order totality proofs `V¹ ⊢ LMIN, LLI`, `V² ⊢ LI`, and `∀ k ≥ 1, V^k ⊢ LI_k`, with
     upward theory containments `V⁰ + LMIN ⊆ V¹`, `V⁰ + LLI ⊆ V¹`, `V⁰ + LI ⊆ V²`, and
     `∀ k ≥ 1, V⁰ + LI_k ⊆ V^k`.
3. **Pillar 3 — Improved Witnessing & Bidirectional Characterizations
   (`pillar3_improved_witnessing_and_cpls_bridge_atlas`):**
   - Bidirectional first-order characterizations `T¹₂ ↔ PV₁ + LLI`, `T²₂ ↔ PV₁ + LI`, and
     `T²₂ ↔ PV₁ + CPLS` for arbitrary multi-cut proofs.
   - Direct second-order `AC⁰` witnessing compilation from explicit `V⁰`-backed single-induction
     derivations (`BBV1IndSpec` → `LLIAC0Instance`, `BBV2IndSpec` → `LIAC0Instance`), alongside
     unconditional `FP^{Σᵖ_{k-1}}` witnessing for arbitrary multi-cut `V^k` derivations (`k ≥ 1`).
4. **Pillar 4 — Black-Box Relativized Strict Hierarchy & Cross-Atlas Bridges
   (`pillar4_blackbox_hierarchy_and_cross_atlas_bridges`):**
   - Relativized oracle separations `LI_1^O ⊊ LI_2^O`, `∀ k ≥ 1, LI_k^O ⊊ LI_{k+1}^O`, exponential
     `2^n` query lower bounds, and `∀ k ≥ 1, LI_k^O ⊊ PSPACE^O`.
   - Direct bridges to `second_order_tfnp_witnessing_atlas` (`KNT`) and
     `sub_pspace_game_induction_grand_atlas` (Skelley–Thapen `GI_k` & parity games).

## Scope Note

Every conjunct in this atlas is a direct composition of already-proved theorems from the imported
modules. In Pillar 3, first-order `T¹₂`/`T²₂` witnessing applies to arbitrary multi-cut sequent
derivations, while direct second-order `AC⁰` local-improvement compilation (`BBV1IndSpec`,
`BBV2IndSpec`) applies to explicit `V⁰`-backed single-induction `Σ^B_1`-IND and `Σ^B_2`-IND
derivations and arbitrary multi-cut `V^k` derivations (`k ≥ 1`) are witnessed unconditionally in
`FP^{Σᵖ_{k-1}}` via `vi_sigmaB_i_witnessing`.

## References

- A. Beckmann and S. R. Buss, *Improved witnessing and local improvement principles for
  second-order bounded arithmetic*, ACM Trans. Comput. Logic 15(1), Article 2, 35 pp. (2014),
  `doi:10.1145/2559950`.
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*, Proc.
  London Math. Soc. 103(1), 106–138 (2011).
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, J. Symbolic Logic 72(2), 649–672 (2007).
- L. Kołodziejczyk, P. Nguyen, and N. Thapen, *The provably total NP search problems of weak
  second order bounded arithmetic*, Ann. Pure Appl. Logic 162(6), 419–445 (2011).
-/

namespace PNP.LocalImprovementBoundedArithAtlas

open PNP.BeckmannBussLocalImprovement
open PNP.KNTSecondOrder
open PNP.SubPSPACEGameHierarchyAtlas
open PNP.T22WitnessingCPLS
open PNP.TFNPBoundedArithLattice
open PNP.KPTStudentTeacherAndT12PLS
open PNP.ColoredPLSAndT22Core
open PNP.GameInductionAndKTurnSearchCore
open PNP.SkelleyThapenGIHierarchyBounds
open PNP.BussS12Witnessing
open PNP.BoundedArithHierarchyCore
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPHHierarchy

/-- **Pillar 1 Atlas (`pillar1_local_improvement_totality_and_reductions_atlas`):**
Packages constructive choice-free totality for `LMIN`, `LLI`, `LI`, `PLI`, and `LI_k`, the exact
`PV₁` many-one equivalence chains `PLS ≡_m LMIN ≡_m LLI ≡_m LI_1` and
`CPLS ≡_m LI ≡_m PLI ≡_m GI_2 ≡_m LI_2`, monotonicity `LI_k ≤_m LI_{k+1}`, equivalence
`LI_k ≡_m GI_k`, physical `FPSPACE` containment, and second-order `AC⁰` totality and reductions. -/
theorem pillar1_local_improvement_totality_and_reductions_atlas :
    (∀ I : LMinInstance, Nonempty (LMinSolution I)) ∧
    (∀ I : LLIInstance, Nonempty (LLISolution I)) ∧
    (∀ I : LIInstance, Nonempty (LISolution I)) ∧
    (∀ I : PLIInstance, Nonempty (PLISolution I)) ∧
    (∀ {k : Nat} (I : LIKInstance k), Nonempty (LIKSolution I)) ∧
    (∀ {ctx : Nat} (P : PV1PLSInstance ctx),
      Nonempty (ManyOneReduces (plsToSearchProblem P) (plsToLMin P).toSearchProblem) ∧
      Nonempty (ManyOneReduces (plsToSearchProblem P) (lminToLLI (plsToLMin P)).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1LLIInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (plsToSearchProblem (lliToPLS I))) ∧
      Nonempty (ManyOneReduces I.toSearchProblem (lliToLI I).toSearchProblem)) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1LIInstance ctx,
        ∃ C : PV1CPLSInstance ctx, Nonempty (ManyOneReduces I.toSearchProblem C.toSearchProblem)) ∧
      (∀ C : PV1CPLSInstance ctx,
        Nonempty (ManyOneReduces C.toSearchProblem (cplsToLI C).toSearchProblem))) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1LIInstance ctx,
        Nonempty (ManyOneReduces I.toSearchProblem (liToGI2 I).toSearchProblem)) ∧
      (∀ G : PV1GIKInstance 2 ctx,
        Nonempty (ManyOneReduces G.toSearchProblem (gi2ToLI G).toSearchProblem))) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1PLIInstance ctx,
        Nonempty (ManyOneReduces I.toSearchProblem I.selectedSlice.toSearchProblem)) ∧
      (∀ I : PV1LIInstance ctx,
        Nonempty (ManyOneReduces I.toSearchProblem (liToPLI I).toSearchProblem))) ∧
    (∀ (k : Nat) {ctx : Nat},
      (∀ I : PV1LIKInstance k ctx,
        Nonempty (ManyOneReduces I.toSearchProblem I.toPV1GIK.toSearchProblem)) ∧
      (∀ G : PV1GIKInstance k ctx,
        Nonempty (ManyOneReduces G.toSearchProblem (pv1GIKToLIK G).toSearchProblem))) ∧
    (∀ {k ctx : Nat} (I : PV1LIKInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem I.liftSucc.toSearchProblem)) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1LIKInstance k ctx), InBM_FPSPACE_Search I.toSearchProblem) ∧
    (∀ I : LLIAC0Instance, I.toSearchProblem.IsTotal) ∧
    (∀ L : LocalSearchAC0Instance,
      Nonempty (AC0ManyOneReduces L.toSearchProblem (localSearchToLMinAC0 L).toLocalSearch.toSearchProblem)) ∧
    (∀ I : LLIAC0Instance,
      Nonempty (AC0ManyOneReduces I.toSearchProblem (lliAC0ToLIAC0 I).toSearchProblem)) :=
  ⟨fun I => ⟨lmin_total I⟩,
   fun I => ⟨lli_total I⟩,
   fun I => ⟨li_total I⟩,
   fun I => ⟨pli_total I⟩,
   fun I => ⟨liK_total I⟩,
   fun P => ⟨⟨pls_reduces_to_lmin P⟩, ⟨pls_reduces_to_lli P⟩⟩,
   fun I => ⟨⟨lli_reduces_to_pls I⟩, ⟨lli_reduces_to_li I⟩⟩,
   fun {_ctx} => li_equiv_cpls,
   fun {_ctx} => li_equiv_gi2,
   fun {_ctx} => ⟨fun I => ⟨pli_reduces_to_li I⟩, fun I => ⟨li_reduces_to_pli I⟩⟩,
   fun k {_ctx} => liK_equiv_giK k,
   fun I => ⟨liK_reduces_to_succ I⟩,
   fun k {_ctx} I => liK_in_bm_fpspace k I,
   fun I => I.total,
   fun L => ⟨localSearchAC0_reduces_to_lminAC0 L⟩,
   fun I => ⟨lliAC0_reduces_to_liAC0 I⟩⟩

/-- **Pillar 2 Atlas (`pillar2_bounded_arith_provability_and_upward_chain_atlas`):**
Packages the complete first-order (`T¹₂`/`S²₂`, `T²₂`/`S³₂`, `T^k_2`/`S^{k+1}_2`) and second-order
(`V¹`, `V²`, `V^k`) totality proofs and upward theory containment chains for `LMIN`, `LLI`, 2D
`LI`, and arbitrary-dimension `LI_k`. -/
theorem pillar2_bounded_arith_provability_and_upward_chain_atlas :
    (∀ {ctx : Nat} (I : PV1LMinInstance ctx),
      Ti2Proof 1 [] [I.totalityBussForm] ∧ Si2Proof 2 [] [I.totalityBussForm]) ∧
    (∀ {ctx : Nat} (I : PV1LLIInstance ctx),
      Ti2Proof 1 [] [I.totalityBussForm] ∧ Si2Proof 2 [] [I.totalityBussForm]) ∧
    (∀ {ctx : Nat} (I : PV1LIInstance ctx),
      Ti2Proof 2 [] [I.totalityBussForm] ∧ Si2Proof 3 [] [I.totalityBussForm]) ∧
    (∀ {k ctx : Nat} (_hk : 1 ≤ k) (I : PV1LIKInstance k ctx),
      Ti2Proof k [] [I.totalityBussForm] ∧ Si2Proof (k + 1) [] [I.totalityBussForm]) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      (PV1PlusLIProof .lmin Γ Δ → Ti2Proof 1 Γ Δ) ∧
      (PV1PlusLIProof .lli Γ Δ → Ti2Proof 1 Γ Δ) ∧
      (PV1PlusLIProof .li Γ Δ → Ti2Proof 2 Γ Δ ∧ Si2Proof 3 Γ Δ)) ∧
    (∀ {k ctx : Nat} (_hk : 1 ≤ k) {Γ Δ : List (BussForm ctx)},
      PV1PlusLIKProof k Γ Δ → Ti2Proof k Γ Δ ∧ Si2Proof (k + 1) Γ Δ) ∧
    (∀ L : LMinAC0Instance,
      Nonempty (V1Proof [] [] [.bExStr 1 L.stateLen L.toLocalSearch.exactLenVer]) ∧
      Nonempty (ViProof 1 [] [] [.exStr 1 L.stateLen (.s0 L.toLocalSearch.exactLenVer)])) ∧
    (∀ I : LLIAC0Instance, Nonempty (ViProof 1 [] [] [.exStr 1 I.stateLen (.s0 I.exactLenVer)])) ∧
    (∀ I : LIAC0Instance, Nonempty (ViProof 2 [] [] [I.totalitySO])) ∧
    (∀ {k : Nat} (_hk : 1 ≤ k) (I : LIKAC0Instance k), Nonempty (ViProof k [] [] [I.totalitySO])) ∧
    (∀ {L Γ Δ},
      (V0PlusLIProof .lmin L Γ Δ → Nonempty (ViProof 1 L Γ Δ)) ∧
      (V0PlusLIProof .lli L Γ Δ → Nonempty (ViProof 1 L Γ Δ)) ∧
      (V0PlusLIProof .li L Γ Δ → Nonempty (ViProof 2 L Γ Δ))) ∧
    (∀ {k : Nat} (_hk : 1 ≤ k) {L Γ Δ},
      V0PlusLIKProof k L Γ Δ → Nonempty (ViProof k L Γ Δ)) :=
  ⟨fun I => ⟨t12_proves_lmin I, s22_proves_lmin I⟩,
   fun I => ⟨t12_proves_lli I, s22_proves_lli I⟩,
   fun I => ⟨t22_proves_li I, s32_proves_li I⟩,
   fun hk I => ⟨tk2_proves_liK hk I, sk12_proves_liK hk I⟩,
   fun {_ctx _Γ _Δ} => ⟨pv1PlusLMin_to_t12, pv1PlusLLI_to_t12,
     fun π => ⟨pv1PlusLI_to_t22 π, pv1PlusLI_to_s32 π⟩⟩,
   fun {_k _ctx} hk {_Γ _Δ} π => ⟨pv1PlusLIK_to_tk2 hk π, pv1PlusLIK_to_sk12 hk π⟩,
   fun L => ⟨⟨v1_proves_lmin L⟩, ⟨vi1_proves_lmin L⟩⟩,
   fun I => ⟨v1_proves_lli_exact I⟩,
   fun I => ⟨v2_proves_li_exact I⟩,
   fun hk I => ⟨vk_proves_liK_exact hk I⟩,
   fun {_L _Γ _Δ} => ⟨fun π => ⟨v0PlusLMin_subseteq_v1 π⟩, fun π => ⟨v0PlusLLI_subseteq_v1 π⟩,
     fun π => ⟨v0PlusLI_subseteq_v2 π⟩⟩,
   fun {_k} hk {_L _Γ _Δ} π => ⟨v0PlusLIK_subseteq_vk hk π⟩⟩

/-- **Pillar 3 Atlas (`pillar3_improved_witnessing_and_cpls_bridge_atlas`):**
Packages the bidirectional first-order witnessing characterizations (`T¹₂ ↔ PV₁ + LLI`,
`T²₂ ↔ PV₁ + LI`, `T²₂ ↔ PV₁ + CPLS`, `GI_2 ≡_m CPLS`), direct second-order `AC⁰` compilation for
explicit `V⁰`-backed single-induction `Σ^B_1`-IND (`BBV1IndSpec → LLI`) and `Σ^B_2`-IND
(`BBV2IndSpec → LI`), and arbitrary multi-cut `V^k` witnessing in `FP^{Σᵖ_{k-1}}`. -/
theorem pillar3_improved_witnessing_and_cpls_bridge_atlas :
    (type_of% t12_iff_pv1_plus_lli_sigma1b) ∧
    (type_of% t22_iff_pv1_plus_li_sigma1b) ∧
    (type_of% t22_iff_pv1_plus_cpls_sigma1b) ∧
    (∀ {ctx : Nat},
      (∀ G : PV1GIKInstance 2 ctx,
        ∃ C : PV1CPLSInstance ctx, Nonempty (ManyOneReduces G.toSearchProblem C.toSearchProblem)) ∧
      (∀ C : PV1CPLSInstance ctx,
        Nonempty (ManyOneReduces C.toSearchProblem (cplsToGI2 C).toSearchProblem))) ∧
    (∀ S : BBV1IndSpec,
      Nonempty (AC0ManyOneReduces S.targetProblem S.toLLIAC0.toSearchProblem) ∧
      S.toLLIAC0.toSearchProblem.IsTotal ∧
      Nonempty (ViProof 1 [] [] [.exStr 1 S.stateLen (.s0 S.toLLIAC0.exactLenVer)])) ∧
    (∀ S : BBV2IndSpec,
      Nonempty (AC0ManyOneReduces S.targetProblem S.toLIAC0.toSearchProblem) ∧
      Nonempty (ViProof 2 [] [] [S.toLIAC0.totalitySO])) ∧
    (∀ {k : Nat} (hk : 1 ≤ k), type_of% (vk_multicut_sigmaB_witnessing hk)) :=
  ⟨t12_iff_pv1_plus_lli_sigma1b,
   t22_iff_pv1_plus_li_sigma1b,
   t22_iff_pv1_plus_cpls_sigma1b,
   fun {_ctx} => gi2_equiv_cpls,
   fun S => ⟨⟨bb_v1_ind_witnessed_by_lliAC0 S⟩, S.toLLIAC0.total, ⟨v1_proves_lli_exact S.toLLIAC0⟩⟩,
   fun S => ⟨⟨bb_v2_ind_witnessed_by_liAC0 S⟩, ⟨v2_proves_li_exact S.toLIAC0⟩⟩,
   fun hk => vk_multicut_sigmaB_witnessing hk⟩

/-- **Pillar 4 Atlas (`pillar4_blackbox_hierarchy_and_cross_atlas_bridges`):**
Packages the black-box relativized strict hierarchy `LI_1^O ⊊ LI_2^O`, `∀ k, LI_k^O ⊊ LI_{k+1}^O`,
exponential `2^n` query lower bounds, and `∀ k, LI_k^O ⊊ PSPACE^O`, united directly with
`second_order_tfnp_witnessing_atlas` (`KNT`) and `sub_pspace_game_induction_grand_atlas`
(Skelley–Thapen `GI_k` & parity games). -/
theorem pillar4_blackbox_hierarchy_and_cross_atlas_bridges :
    (∀ N q : Nat, (hN : 0 < N) → (hq : q < N) → type_of% (li1_strictly_below_li2_oracle N q hN hq)) ∧
    (∀ k N q : Nat, (hN : 0 < N) → (hq : q < N) → type_of% (liK_strictly_below_succ_oracle k N q hN hq)) ∧
    (∀ k n q : Nat, (hq : q < 2 ^ n) → type_of% (liK_exponential_query_separation k n q hq)) ∧
    (type_of% liK_strictly_below_pspace_oracle) ∧
    (type_of% second_order_tfnp_witnessing_atlas) ∧
    (type_of% sub_pspace_game_induction_grand_atlas) :=
  ⟨fun N q hN hq => li1_strictly_below_li2_oracle N q hN hq,
   fun k N q hN hq => liK_strictly_below_succ_oracle k N q hN hq,
   fun k n q hq => liK_exponential_query_separation k n q hq,
   liK_strictly_below_pspace_oracle,
   second_order_tfnp_witnessing_atlas,
   sub_pspace_game_induction_grand_atlas⟩

/-- **Grand Capstone Atlas (`local_improvement_bounded_arith_grand_atlas`):**
Master synthesis uniting all four pillars of Beckmann & Buss's local improvement principles and
improved witnessing theorems for first- and second-order bounded arithmetic (`LMIN`, `LLI`, `LI`,
`PLI`, `LI_k`), the `T^k_2`/`S^{k+1}_2`/`V^k` provability hierarchy, the `CPLS ≡_m LI ≡_m PLI ≡_m GI_2`
and `PLS ≡_m LMIN ≡_m LLI ≡_m GI_1` equivalences, the black-box strict hierarchy
`∀ k ≥ 1, LI_k^O ⊊ LI_{k+1}^O ⊊ PSPACE^O`, `second_order_tfnp_witnessing_atlas`, and
`sub_pspace_game_induction_grand_atlas`. -/
theorem local_improvement_bounded_arith_grand_atlas :
    (type_of% pillar1_local_improvement_totality_and_reductions_atlas) ∧
    (type_of% pillar2_bounded_arith_provability_and_upward_chain_atlas) ∧
    (type_of% pillar3_improved_witnessing_and_cpls_bridge_atlas) ∧
    (type_of% pillar4_blackbox_hierarchy_and_cross_atlas_bridges) :=
  ⟨pillar1_local_improvement_totality_and_reductions_atlas,
   pillar2_bounded_arith_provability_and_upward_chain_atlas,
   pillar3_improved_witnessing_and_cpls_bridge_atlas,
   pillar4_blackbox_hierarchy_and_cross_atlas_bridges⟩

end PNP.LocalImprovementBoundedArithAtlas
