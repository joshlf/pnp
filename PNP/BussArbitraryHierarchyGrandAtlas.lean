/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyArbitraryLevelFreeCut
import PNP.BussHierarchyConservationBB
import PNP.RelativizedBussSi2VsTi2Separation
import PNP.RelativizedBussTi2VsSiSuccSeparation
import PNP.RelativizedT12VsT22Separation

/-!
# Arbitrary-Level Relativized Buss Bounded Arithmetic Hierarchy Grand Atlas

This module unites the entire arbitrary-level single-sorted relativized Buss bounded arithmetic
hierarchy (`S^i_2(α)` and `T^i_2(α)` for every `i : Nat`) into a single master theorem
`buss_arbitrary_hierarchy_grand_atlas` together with the standalone infinite strict ladder
`relativized_ba_infinite_strict_ladder`:

1. **Syntactic Inclusions & Hierarchy Union (`∀ i : Nat`):**
   - Both free-cut-free (`S2iProof i ⊆ T2iProof i ⊆ S2iProof (i + 1)`, `S2Alpha = ⋃ᵢ Tⁱ₂`)
     and unrestricted-cut (`FullS2iProof i ⊆ FullT2iProof i ⊆ FullS2iProof (i + 1)`) calculi.
2. **Free-Cut Elimination, `BBΣ^b_i` Collection & `FP^{Σᵖ_{i-1}(α)}` Witnessing (`∀ i ≥ 1`):**
   - `s2i_free_cut_elim`, `t2i_free_cut_elim`, `ti2Conserv_free_cut_elim`,
     `fullS2i_proves_bbSigmaB_i`, `fullS2i_succ_proves_bbPiB_i`, and
     `fullS2i_witnessing_fp_sigma_pred`.
3. **Buss (`Contemp. Math.` 106, 1990) Conservation & `PLS^{Σᵖ_{i-1}(α)}` Totality (`∀ i ≥ 1`):**
   - `buss_relativized_si2_succ_conservative_over_ti2`, `relTi2_and_si2_succ_same_sigma_i_b`,
     and `fullRelPls_i_totality_in_t2i`.
4. **Krajíček–Pudlák–Takeuti (`APAL` 52, 1991) Collapses (`∀ i ≥ 1`):**
   - `kpt_s2i_eq_t2i_implies_pls_i_in_fp_i`, `kpt_s2i_eq_s2i_succ_implies_oracle_collapse`,
     and `kpt_t2i_eq_s2i_succ_collapses_ph`.
5. **Unconditional Relativized Infinite Strict Separation (`∀ i ≥ 1`, `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)`):**
   - Combines `s2i_strictly_below_t2i_alpha` (`maxSipserForm i`) and
     `t2i_strictly_below_s2i_succ_alpha` (`bbPiSipserForm i`, Krajíček–Pudlák–Takeuti *APAL* 52,
     1991; Zambella *JSL* 61, 1996).
6. **Low-Hierarchy Anchor (`V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`, `T¹₂(α) ⊊ T²₂(α)`):**
   - Subsumes `five_level_relativized_ba_strict_chain` (Krajíček–Skelley–Thapen *JSL* 72, 2007).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussArbitraryHierarchyGrandAtlas

open PNP.PV1BoundedArithmetic
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.RelativizedS22AndT22Calculi
open PNP.RelativizedT12VsT22Separation
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing
open PNP.BussHierarchyBBAndMax
open PNP.BussHierarchyConservationBB
open PNP.RelativizedSipserCollapseCore
open PNP.RelativizedBussSi2VsTi2Core
open PNP.RelativizedBussSi2VsTi2Separation
open PNP.RelativizedBussTi2VsSiSuccSeparation

/-- **Unconditional Relativized Infinite Strict Bounded Arithmetic Ladder (`∀ i ≥ 1`):**
At every level `i ≥ 1`, `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` holds unconditionally over the
unrestricted-cut calculi `FullS2iProof` and `FullT2iProof`, separated constructively by
`maxSipserForm i` and `bbPiSipserForm i`. -/
theorem relativized_ba_infinite_strict_ladder :
    ∀ i : Nat, 1 ≤ i →
      (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (FullS2iProof i Γ Δ) → Nonempty (FullT2iProof i Γ Δ)) ∧
      (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (FullT2iProof i Γ Δ) → Nonempty (FullS2iProof (i + 1) Γ Δ)) ∧
      Nonempty (FullT2iProof i [] [maxSipserForm i]) ∧
      ¬ Nonempty (FullS2iProof i [] [maxSipserForm i]) ∧
      Nonempty (FullS2iProof (i + 1) [] [bbPiSipserForm i]) ∧
      ¬ Nonempty (FullT2iProof i [] [bbPiSipserForm i]) := by
  intro i hi
  rcases s2i_strictly_below_t2i_alpha hi with ⟨hST, hT_max, hS_notMax⟩
  rcases t2i_strictly_below_s2i_succ_alpha hi with ⟨hTS, hS_bb, hT_notBb⟩
  exact ⟨hST, hTS, hT_max, hS_notMax, hS_bb, hT_notBb⟩

/-- **Grand Atlas of the Arbitrary-Level Relativized Buss Bounded Arithmetic Hierarchy:**
Unites:
1. Arbitrary-level inclusions (`S^i_2 ⊆ T^i_2 ⊆ S^{i+1}_2`, `S_2 = ⋃ᵢ T^i_2`) for both
   free-cut-free and unrestricted-cut calculi.
2. Constructive free-cut elimination (`s2i_free_cut_elim`, `t2i_free_cut_elim`,
   `ti2Conserv_free_cut_elim`), `S^i_2(α) ⊢ BBΣ^b_i(α)`, `S^{i+1}_2(α) ⊢ BBΠ^b_i(α)`, and
   `FP^{Σᵖ_{i-1}(α)}` witnessing (`∀ i ≥ 1`).
3. Buss (*Contemp. Math.* 106, 1990) `∀Σ^b_{i+1}(α)`-conservation and `PLS^{Σᵖ_{i-1}(α)}`
   totality in `T^i_2(α)` (`∀ i ≥ 1`).
4. Krajíček–Pudlák–Takeuti (*APAL* 52, 1991) collapse theorems (`∀ i ≥ 1`).
5. Unconditional relativized infinite strict separation `∀ i ≥ 1, S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)`.
6. Five-level concrete low-hierarchy chain `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`
   and `T¹₂(α) ⊊ T²₂(α)`. -/
theorem buss_arbitrary_hierarchy_grand_atlas :
    -- (1) Inclusions & union (`∀ i : Nat`)
    ((∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (S2iProof i Γ Δ) → Nonempty (T2iProof i Γ Δ)) ∧
      (∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (T2iProof i Γ Δ) → Nonempty (S2iProof (i + 1) Γ Δ)) ∧
      (∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (FullS2iProof i Γ Δ) → Nonempty (FullT2iProof i Γ Δ)) ∧
      (∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (FullT2iProof i Γ Δ) → Nonempty (FullS2iProof (i + 1) Γ Δ)) ∧
      (∀ {ctx : Nat} (Γ Δ : List (RelBussForm ctx)),
        Nonempty (S2AlphaProof Γ Δ) ↔ Nonempty (Σ i : Nat, T2iProof i Γ Δ))) ∧
    -- (2) Free-cut elimination, `BBΣ^b_i`, `BBΠ^b_i`, & `FP^{Σᵖ_{i-1}(α)}` witnessing
    ((∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        AllRelSigmaKb i Γ → AllRelSigmaKb i Δ →
        Nonempty (FullS2iProof i Γ Δ) → Nonempty (S2iProof i Γ Δ)) ∧
      (∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        AllRelSigmaKb i Γ → AllRelSigmaKb i Δ →
        Nonempty (FullT2iProof i Γ Δ) → Nonempty (T2iProof i Γ Δ)) ∧
      (∀ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        AllRelSigmaKb (i + 1) Γ → AllRelSigmaKb (i + 1) Δ →
        Nonempty (FullT2iProof i Γ Δ) → Nonempty (Ti2ConservProof i Γ Δ)) ∧
      (∀ {i ctx : Nat} (_ : 1 ≤ i) (tN tB : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)),
        IsRelSigmaKb i φ = true →
        Nonempty (FullS2iProof i []
          [.impl (.allSharp tN (.exB (tB.rename Fin.succ) φ)) (relBBCollectionForm tN tB φ)])) ∧
      (∀ {i ctx : Nat} (tN tB : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)),
        IsRelPiKb i φ = true →
        Nonempty (FullS2iProof (i + 1) []
          [.impl (.allSharp tN (.exB (tB.rename Fin.succ) φ)) (relBBCollectionForm tN tB φ)])) ∧
      (∀ {i ctx : Nat} (_ : 1 ≤ i) {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
        IsRelSigmaKb i φ = true → FullS2iProof i [] [.exB t φ] →
        ∃ f : RelOraclePV1Func_i (i - 1) ctx,
          ∀ (α : Oracle) (ρ : Fin ctx → Nat),
            evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
            RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ)) ∧
    -- (3) Buss (`Contemp. Math.` 106, 1990) conservation & `PLS^{Σᵖ_{i-1}(α)}` totality
    ((∀ (i : Nat), 1 ≤ i →
        (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
          Ti2ConservProof i Γ Δ → Nonempty (S2iProof (i + 1) Γ Δ)) ∧
        (∀ {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)),
          IsRelSigmaKb i φ = true →
          Nonempty (Ti2ConservProof i [.exB t φ] [relMaxWitnessForm_i t φ])) ∧
        (∀ {ctx : Nat} (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)),
          IsRelSigmaKb i Q = true →
          Nonempty (Ti2ConservProof i [] [.exB (relAllOnesTerm t) (relExactTranscript t Q)])) ∧
        (∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
          S2iProof (i + 1) [] [.exB t φ] →
          ∃ f : RelOraclePV1Func_i i ctx,
            ∀ (α : Oracle) (ρ : Fin ctx → Nat),
              evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
              RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ)) ∧
      (∀ (i : Nat), 1 ≤ i →
        (∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
          T2iProof i [] [.exB t φ] →
          Nonempty (S2iProof (i + 1) [] [.exB t φ]) ∧
          (∃ f : RelOraclePV1Func_i i ctx,
            ∀ (α : Oracle) (ρ : Fin ctx → Nat),
              evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
              RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ)) ∧
        (∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
          Ti2ConservProof i [] [.exB t φ] →
          ∃ f : RelOraclePV1Func_i i ctx,
            ∀ (α : Oracle) (ρ : Fin ctx → Nat),
              evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
              RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ)) ∧
      (∀ {i ctx : Nat}, 1 ≤ i → ∀ (inst : RelSyntacticPLSInstance i ctx),
        Nonempty (FullT2iProof i [] [.exB inst.solBound inst.localOpt]))) ∧
    -- (4) Krajíček–Pudlák–Takeuti (`APAL` 52, 1991) collapse theorems (`∀ i ≥ 1`)
    ((∀ {i : Nat}, 1 ≤ i →
        (∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
          T2iProof i [] [.exB t φ] → Nonempty (S2iProof i [] [.exB t φ])) →
        ∀ {ctx : Nat} (inst : RelSyntacticPLSInstance i ctx),
          ∃ f : RelOraclePV1Func_i (i - 1) ctx,
            ∀ (α : Oracle) (ρ : Fin ctx → Nat), inst.IsLocalOptimum α ρ (evalRelOPV1_i α f ρ)) ∧
      (∀ {i : Nat}, 1 ≤ i →
        ((∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
            S2iProof (i + 1) [] [.exB t φ] → Nonempty (S2iProof i [] [.exB t φ])) →
          ∀ {ctx : Nat} (inst : RelSyntacticPLSInstance i ctx),
            ∃ f : RelOraclePV1Func_i (i - 1) ctx,
              ∀ (α : Oracle) (ρ : Fin ctx → Nat),
                inst.IsLocalOptimum α ρ (evalRelOPV1_i α f ρ)) ∧
        ((∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
            {ψ : RelBussForm (ctx + 2)},
            S2iProof (i + 1) [] [.exB t (.allB u ψ)] → Nonempty (RelS2iKPTProof i [] t u ψ)) →
          ∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
            {ψ : RelBussForm (ctx + 2)},
            S2iProof (i + 1) [] [.exB t (.allB u ψ)] →
            ∃ (r : Nat) (P : RelKPTProtocol_i (i - 1) t u ψ r),
              ∀ (α : Oracle) (ρ : Fin ctx → Nat), P.Wins α ρ)) ∧
      (∀ {i : Nat}, 1 ≤ i →
        ((∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
            T2iProof i [] [.exB t φ] → Nonempty (S2iProof i [] [.exB t φ])) →
          ∀ {ctx : Nat} (inst : RelSyntacticPLSInstance i ctx),
            ∃ f : RelOraclePV1Func_i (i - 1) ctx,
              ∀ (α : Oracle) (ρ : Fin ctx → Nat),
                inst.IsLocalOptimum α ρ (evalRelOPV1_i α f ρ)) ∧
        ((∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
            {ψ : RelBussForm (ctx + 2)},
            Ti2ConservProof i [] [.exB t (.allB u ψ)] →
            Nonempty (RelS2iKPTProof (i + 1) [] t u ψ)) →
          ∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
            {ψ : RelBussForm (ctx + 2)},
            Ti2ConservProof i [] [.exB t (.allB u ψ)] →
            ∃ (r : Nat) (P : RelKPTProtocol_i i t u ψ r),
              ∀ (α : Oracle) (ρ : Fin ctx → Nat), P.Wins α ρ) ∧
        (∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
          Ti2ConservProof i [] [.exB t φ] →
          ∃ f : RelOraclePV1Func_i i ctx,
            ∀ (α : Oracle) (ρ : Fin ctx → Nat),
              evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
              RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ))) ∧
    -- (5) Unconditional relativized infinite strict separation `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)`
    (∀ i : Nat, 1 ≤ i →
      (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (FullS2iProof i Γ Δ) → Nonempty (FullT2iProof i Γ Δ)) ∧
      (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
        Nonempty (FullT2iProof i Γ Δ) → Nonempty (FullS2iProof (i + 1) Γ Δ)) ∧
      Nonempty (FullT2iProof i [] [maxSipserForm i]) ∧
      ¬ Nonempty (FullS2iProof i [] [maxSipserForm i]) ∧
      Nonempty (FullS2iProof (i + 1) [] [bbPiSipserForm i]) ∧
      ¬ Nonempty (FullT2iProof i [] [bbPiSipserForm i])) ∧
    -- (6) Concrete low-hierarchy chain `V⁰ ⊊ PV₁ ⊊ S¹₂ ⊊ T¹₂ ⊆ S²₂ ⊆ T²₂` and `T¹₂ ⊊ T²₂`
    (((∀ (α : Oracle) (x : List Bool),
        evalRelPV1 α parityNatFunc (fun _ => encodeWordParity x) =
          if PNP.AC0ParityLowerBound.parityWord x then 1 else 0) ∧
      (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x))) ∧
      ((∀ {ctx Γ Δ}, Nonempty (PV1AlphaSeqProof ctx Γ Δ) → Nonempty (S12AlphaProof ctx Γ Δ)) ∧
        (∀ {ctx} (t : RelPV1Term ctx) (θ : RelBussForm (ctx + 1)),
          IsRelSigma1b θ = true → S12AlphaProof ctx [] [.exB t θ] →
          ∃ w : RelPV1Func ctx, ∀ α ρ,
            evalRelPV1 α w ρ ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv (evalRelPV1 α w ρ) ρ) θ) ∧
        Nonempty (S12AlphaProof 1 [] [maxRowForm]) ∧
        ¬ Nonempty (PV1AlphaSeqProof 1 [] [maxRowForm])) ∧
      ((∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (T12AlphaProof ctx Γ Δ)) ∧
        Nonempty (T12AlphaProof 1 [] [relIterForm]) ∧
        ¬ Nonempty (S12AlphaProof 1 [] [relIterForm])) ∧
      ((∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelS22AlphaProof ctx Γ Δ)) ∧
        (∀ {ctx Γ Δ}, Nonempty (RelS22AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
        Nonempty (RelS22AlphaProof 1 [] [relLogCplsForm])) ∧
      ((∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
        Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
        ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm]))) :=
  ⟨⟨fun ⟨π⟩ => ⟨s2i_le_t2i π⟩,
    fun ⟨π⟩ => ⟨t2i_le_s2i_succ π⟩,
    fun ⟨π⟩ => ⟨fullS2i_le_fullT2i π⟩,
    fun ⟨π⟩ => ⟨fullT2i_le_fullS2i_succ π⟩,
    s2Alpha_eq_union_ti2⟩,
   ⟨fun hΓ hΔ ⟨π⟩ => ⟨s2i_free_cut_elim hΓ hΔ π⟩,
    fun hΓ hΔ ⟨π⟩ => ⟨t2i_free_cut_elim hΓ hΔ π⟩,
    fun hΓ hΔ ⟨π⟩ => ⟨ti2Conserv_free_cut_elim hΓ hΔ π⟩,
    fun hi tN tB φ hφ => ⟨fullS2i_proves_bbSigmaB_i hi tN tB φ hφ⟩,
    fun tN tB φ hφ => ⟨fullS2i_succ_proves_bbPiB_i tN tB φ hφ⟩,
    fun {_ _} hi {_ _} hφ π => fullS2i_witnessing_fp_sigma_pred hi hφ π⟩,
   ⟨buss_relativized_si2_succ_conservative_over_ti2,
    relTi2_and_si2_succ_same_sigma_i_b,
    fun hi inst => ⟨fullRelPls_i_totality_in_t2i hi inst⟩⟩,
   ⟨fun {_} hi hEq {_} inst => kpt_s2i_eq_t2i_implies_pls_i_in_fp_i hi hEq inst,
    fun hi => kpt_s2i_eq_s2i_succ_implies_oracle_collapse hi,
    fun hi => kpt_t2i_eq_s2i_succ_collapses_ph hi⟩,
   relativized_ba_infinite_strict_ladder,
   five_level_relativized_ba_strict_chain⟩

end PNP.BussArbitraryHierarchyGrandAtlas
