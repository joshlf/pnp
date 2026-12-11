/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune
import PNP.MergeResolutionLowerBound
import PNP.MergeResolutionSeparation
import PNP.MergeResolutionConsequences
import PNP.MergeResolutionAppA
import PNP.MergeResolutionHierarchyBase
import PNP.MergeResolutionHierarchyPart
import PNP.MergeResolutionHierarchyBound

import PNP.MergeResolutionHierarchyF1
/-!
# Full Merge Resolution Sub-System Hierarchy (`[VLFK23, Section 6 & Figure 1]`)

This module formalizes the complete sub-system separation hierarchy of Vinyals, Li, Fleming,
Kolokolova, and Ganesh (*SAT 2023*, `https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint
`arXiv:2304.09422v1`, `https://doi.org/10.48550/arXiv.2304.09422`):

1. **Shared `ExtChainCNF` `X`-Chain & Block-Structure Tools (`Section 1`):**
   - `finishExtChainFromWBridges`: completes any strong or non-SR `W`-bridge block prefix into a
     full `O(n log n)` refutation of `ExtChainCNF spec`.
   - `ext_wDeriv_singleBlock`, `lemma_6_3_opposite_pairs`, `no_reuse_of_unique_extra_clause`, and
     `AtMostOneWPol`: shared single-block polarity/regularity engine for `W`-only blocks.
2. **`Proposition 6.1` (`RMA` `O(n log n)` vs `LRMA` `Omega(n^2 log n)` on `FormulaF1`):**
   Proves `lemma_6_2_f1_rma`, `lemma_6_4_f1_lrma_noWBlock`, and `proposition_6_1_rma_vs_lrma`.
3. **`Proposition 6.5` (`RML`/`LRMA` `O(n log n)` vs `LRML` `Omega(n^2 log n)` on `FormulaF2`):**
   Proves `lemma_6_6_f2_rml`, `lemma_6_7_f2_lrma`, `lemma_6_8_f2_lrml_wBlock_in_cnf`, and
   `proposition_6_5_rml_lrma_vs_lrml`.
4. **`Proposition 6.9` (`LRML` `O(n log n)` vs `REL` `Omega(n^2 log n)` on `FormulaF3`):**
   Proves `lemma_6_10_f3_lrml`, `lemma_6_11_f3_rel_noWBlock`, and `proposition_6_9_lrml_vs_rel`.
5. **`[VLFK23-E7]` (`Figure 1` Lattice Synthesis):**
   Assembles `vlfk23_figure1_hierarchy_lattice` witnessing all `PSimulates` inclusions,
   `DAGRes` polynomial equivalences, and unconditional `O(n log n)` vs `Omega(n^2 log n)`
   separations across the full Merge Resolution lattice.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionHierarchy

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLClauseLearning1UIPCore (upAbsorbed_iff_absorbed_and_not_empowering)
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG
open PNP.MergeResolutionPrune
open PNP.MergeResolutionLowerBound
open PNP.MergeResolutionSeparation
open PNP.MergeResolutionConsequences
open PNP.MergeResolutionAppA
open PNP.MergeResolutionHierarchyBase
open PNP.MergeResolutionHierarchyPart
open PNP.MergeResolutionHierarchyBound
open PNP.MergeResolutionHierarchyF1

/-! ## Section 1: `Proposition 6.5` (`RML` & `LRMA` `O(n log n)` vs `LRML` `Ω(n^2 log n)` on `FormulaF2`) -/
/-- Extra `W`-clause specification for **`FormulaF2`** (`[VLFK23, Section 6.2]`):
`(C1) = [+z, ¬w0, +w1]`, `(C2) = [¬z, ¬w0, +w1]`, `(C3) = [+y, +w0, ¬w1]`, `(C4) = [¬y, +w0, ¬w1]`. -/
def specF2 : ExtSpec 2 2 where
  clauses :=
    [[(.inr 0, true), (.inl 0, false), (.inl 1, true)],
     [(.inr 0, false), (.inl 0, false), (.inl 1, true)],
     [(.inr 1, true), (.inl 0, true), (.inl 1, false)],
     [(.inr 1, false), (.inl 0, true), (.inl 1, false)]]
  nonempty := by decide
  nonTaut := by decide
  clausesNodup := by decide
  trueAssign := fun _ => true
  falseAssign := fun _ => false
  extraDistinct := by decide
  trueSat := by decide
  falseSat := by decide
  adjFlip := fun _ => false
  adjPosNeg := by decide

/-- Separating formula family **`FormulaF2`** (`[VLFK23, Section 6.2]`) separating both `RML`
and `LRMA` (`O(n log n)`) from `LRML` (`Ω(n^2 log n)`). -/
abbrev FormulaF2 (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n) :
    CNF (extNumVars k m n false 2) :=
  ExtChainCNF specF2 k m n hk hm (by omega) (by omega) false

private theorem ext_wAxiom_atMostOneWPol_f2 {k m n : Nat} (hn : 4 ≤ n)
    {j : Fin k} {c : Clause (extNumVars k m n false 2)}
    (hax : IsBlockWAxiom specF2 (by omega : 2 ≤ n) j c) :
    AtMostOneWPol true j c ∧ AtMostOneWPol false j c := by
  rcases hax with ⟨q, hq, b, rfl⟩ | ⟨c_s, hcs, rfl⟩
  · exact ⟨atMostOneWPol_wEqClause j q hq b true, atMostOneWPol_wEqClause j q hq b false⟩
  · have hspec : specF2.clauses.all (fun c_s =>
        c_s.all (fun p₁ => c_s.all (fun p₂ =>
          match p₁.1, p₂.1 with
          | .inl _, .inl _ => decide (p₁.2 = p₂.2 → p₁ = p₂)
          | _, _ => true))) = true := by decide
    have hall_cs := List.all_eq_true.mp hspec c_s hcs
    constructor <;>
    · intro l₁ h1 l₂ h2 hq1 hq2 hs1 hs2
      obtain ⟨p₁, hp1m, rfl⟩ := List.mem_map.mp h1
      obtain ⟨p₂, hp2m, rfl⟩ := List.mem_map.mp h2
      have hp_dec := List.all_eq_true.mp (List.all_eq_true.mp hall_cs p₁ hp1m) p₂ hp2m
      rcases p₁ with ⟨q₁ | e₁, s₁⟩ <;> rcases p₂ with ⟨q₂ | e₂, s₂⟩
      · simp only [instExtLit] at hs1 hs2
        have hs_eq : s₁ = s₂ := hs1.trans hs2.symm
        have hpeq : ((Sum.inl q₁ : Sum (Fin 2) (Fin 2)), s₁) = (Sum.inl q₂, s₂) := by
          simpa using (of_decide_eq_true hp_dec) hs_eq
        cases hpeq; rfl
      · obtain ⟨q, hq⟩ := hq2
        exact False.elim (h_wVarExtIdx_ne_extra j j q e₂ (by simpa [instExtLit] using hq.symm))
      · obtain ⟨q, hq⟩ := hq1
        exact False.elim (h_wVarExtIdx_ne_extra j j q e₁ (by simpa [instExtLit] using hq.symm))
      · obtain ⟨q, hq⟩ := hq1
        exact False.elim (h_wVarExtIdx_ne_extra j j q e₁ (by simpa [instExtLit] using hq.symm))

private theorem conseq_lastIsMerge_app_s {N : Nat} (cur0 : Clause N)
    (ls : List (InputStep N)) (st : InputStep N)
    (hmg : IsMergePremises ((ls.getLast?.map InputStep.conclusion).getD cur0) st.side st.pivot) :
    inputStepsLastIsMerge cur0 (ls ++ [st]) := by
  induction ls generalizing cur0 with
  | nil => exact hmg
  | cons a as ih =>
      cases as with
      | nil => exact hmg
      | cons a' as' => exact ih a.conclusion hmg

/-- **`Lemma 6.6` (`[VLFK23]`):** From `FormulaF2`, `RML` derives the `2 * k` cross-block bridge
clauses `[±w_{j, 0}, ∓w_{j, n-1}]` in `2 * k * (2 * n - 3)` steps, yielding an `RML` refutation
of size `2 * k * (2 * n - 3) + 4 * m * k - 1`. -/
theorem lemma_6_6_f2_rml {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n)
    (hmkt : 2 ≤ m * k) :
    ∃ π : RMLRefutation (FormulaF2 k m n hk hm hn),
      π.deriv.size = 2 * k * (2 * n - 3) + 4 * m * k - 1 := by
  let F := FormulaF2 k m n hk hm hn
  let mkBridge : ∀ (j : Fin k) (b : Bool)
      (db0 : List (Clause (extNumVars k m n false 2))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ ι : InputDeriv (extNumVars k m n false 2),
        ι.ValidFrom db0 ∧ ι.LastIsMerge ∧ ι.len = 2 * n - 3 ∧
        ι.final = [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] := by
    intro j b db0 hF0
    let w0 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨0, by omega⟩
    let w1 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨1, by omega⟩
    let wn2 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨n - 2, by omega⟩
    let wn1 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨n - 1, by omega⟩
    let zV : Fin (extNumVars k m n false 2) := extraVarExtIdx j ⟨0, by omega⟩
    let yV : Fin (extNumVars k m n false 2) := extraVarExtIdx j ⟨1, by omega⟩
    have hw_inj : ∀ a c : Fin n, a ≠ c → wVarExtIdx (k := k) (m := m) (n := n)
        (hasTail := false) (extra := 2) j a ≠ wVarExtIdx j c := fun a c hne h =>
      hne (h_wVarExt_inj_q h)
    have hrun : ∀ (e : Fin 2) (G1 C1 C2 : Clause (extNumVars k m n false 2)),
        let ev := extraVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 2) j e
        let G2 : Clause (extNumVars k m n false 2) := [⟨w0, b⟩, ⟨wn1, !b⟩]
        C1 ∈ F → C2 ∈ F →
        C1 = G1 ++ [⟨w1, !b⟩] →
        G1 = [⟨ev, true⟩, ⟨w0, b⟩] →
        C2 = [⟨ev, false⟩, ⟨w0, b⟩, ⟨w1, !b⟩] →
        ∃ ι : InputDeriv (extNumVars k m n false 2),
          ι.ValidFrom db0 ∧ ι.LastIsMerge ∧ ι.len = 2 * n - 3 ∧
          ι.final = [⟨w0, b⟩, ⟨wn1, !b⟩] := by
      intro e G1 C1 C2 ev G2 hC1_F hC2_F hC1_eq hG1_eq hC2_eq
      have hnt_C1 := extChainCNF_isNonTaut specF2 k m n hk hm (by omega) (by omega) false hC1_F
      have hnt_C2 := extChainCNF_isNonTaut specF2 k m n hk hm (by omega) (by omega) false hC2_F
      have hev0 : ev ≠ w0 := (h_wVarExtIdx_ne_extra j j ⟨0, by omega⟩ e).symm
      have hev1 : ev ≠ w1 := (h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ e).symm
      have hevn1 : ev ≠ wn1 := (h_wVarExtIdx_ne_extra j j ⟨n - 1, by omega⟩ e).symm
      have hw0n1 : w0 ≠ wn1 := hw_inj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hw0n2 : w0 ≠ wn2 := hw_inj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hwn2n1 : wn2 ≠ wn1 := hw_inj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hnt_G1 : IsNonTaut G1 := fun ⟨lt, h1, h2⟩ => by
        rw [hG1_eq] at h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · cases congrArg Lit.sign h2
        · exact hev0 (congrArg Lit.var h2)
        · exact hev0 (congrArg Lit.var h2).symm
        · cases b <;> cases congrArg Lit.sign h2
      have hG1_disj : ∀ lt ∈ G1, ∀ q : Nat, ∀ hq : q < n, 1 ≤ q → q ≤ 1 + (n - 2) →
          lt.var ≠ wVarExtIdx j ⟨q, hq⟩ := fun lt hlt q hq hq1 _ heq => by
        rw [hG1_eq] at hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact h_wVarExtIdx_ne_extra j j ⟨q, hq⟩ e heq.symm
        · have hv := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hv; omega
      obtain ⟨ss1, hv1, hlen1, hfin1, _⟩ :=
        ext_wChainSteps_prepend specF2 hk hm (by omega) (by omega) db0 hF0 j b G1 hnt_G1
          1 (n - 2) (by omega) (by omega) hG1_disj
      have hq1_eq : (⟨1 + (n - 2), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      let mid1 := G1 ++ [⟨wn1, !b⟩]
      have hfin1' : (ss1.getLast?.map InputStep.conclusion).getD C1 = mid1 := by
        rw [hC1_eq]; simpa [mid1, hq1_eq] using hfin1
      let mid2 := G2 ++ [⟨w1, !b⟩]
      have hnt_mid2 : IsNonTaut mid2 := fun ⟨lt, h1, h2⟩ => by
        simp only [mid2, G2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with (rfl | rfl) | rfl <;> rcases h2 with (h2 | h2) | h2
        · cases b <;> cases congrArg Lit.sign h2
        · exact hw0n1 (congrArg Lit.var h2)
        · exact hw_inj ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
            (congrArg Lit.var h2)
        · exact hw0n1 (congrArg Lit.var h2).symm
        · cases b <;> cases congrArg Lit.sign h2
        · exact hw_inj ⟨n - 1, by omega⟩ ⟨1, by omega⟩
            (by intro h; have := congrArg Fin.val h; simp at this; omega) (congrArg Lit.var h2)
        · exact hw_inj ⟨1, by omega⟩ ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
            (congrArg Lit.var h2)
        · exact hw_inj ⟨1, by omega⟩ ⟨n - 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; simp at this; omega) (congrArg Lit.var h2)
        · cases b <;> cases congrArg Lit.sign h2
      have hres_mid : IsExactResolveEither mid1 C2 ev mid2 := by
        refine Or.inl ⟨by simp [mid1, hG1_eq], by simp [hC2_eq], fun lt => ?_⟩
        simp only [mid2, G2, mid1, hG1_eq, hC2_eq, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ⟨Or.inr (Or.inl rfl), fun h => hev0 (congrArg Lit.var h).symm⟩
          · exact Or.inl ⟨Or.inr (Or.inr rfl), fun h => hevn1 (congrArg Lit.var h).symm⟩
          · exact Or.inr ⟨Or.inr (Or.inr rfl), fun h => hev1 (congrArg Lit.var h).symm⟩
        · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
            first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr rfl)
      have hv12 : inputStepsValid db0 C1 (ss1 ++ [⟨C2, ev, mid2⟩]) := by
        refine inputStepsValid_append (by rw [hC1_eq]; exact hv1) ?_
        rw [hfin1']
        exact ⟨hF0 _ hC2_F, hnt_C2, hres_mid, hnt_mid2, trivial⟩
      have hnt_G2 : IsNonTaut G2 := h_isNonTaut_wBridge j 0 (n - 1) (by omega) (by omega) (by omega) b (!b)
      have hG2_disj : ∀ lt ∈ G2, ∀ q : Nat, ∀ hq : q < n, 1 ≤ q → q ≤ 1 + (n - 3) →
          lt.var ≠ wVarExtIdx j ⟨q, hq⟩ := fun lt hlt q hq hq1 hq2 heq => by
        simp only [G2, List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl <;>
        · have hv := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hv; omega
      obtain ⟨ss2, hv2, hlen2, hfin2, _⟩ :=
        ext_wChainSteps_prepend specF2 hk hm (by omega) (by omega) db0 hF0 j b G2 hnt_G2
          1 (n - 3) (by omega) (by omega) hG2_disj
      have hq2_eq : (⟨1 + (n - 3), by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      let penC := G2 ++ [⟨wn2, !b⟩]
      have hfin2' : (ss2.getLast?.map InputStep.conclusion).getD mid2 = penC := by
        simpa [penC, mid2, hq2_eq] using hfin2
      let lastSide := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 2)
        j (n - 2) (by omega) b
      have hlast_F : lastSide ∈ F :=
        ext_wEqClause_mem specF2 hk hm (by omega) (by omega) j (n - 2) (by omega) b
      have hlast_nt : IsNonTaut lastSide :=
        extChainCNF_isNonTaut specF2 k m n hk hm (by omega) (by omega) false hlast_F
      have hqn1_eq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hres_last : IsExactResolveEither penC lastSide wn2 G2 := by
        have hord : ∀ b0 : Bool, b = b0 → IsExactResolveEither
            ([⟨w0, b0⟩, ⟨wn1, !b0⟩, ⟨wn2, !b0⟩] : Clause _) (wEqClauseExt j (n - 2) (by omega) b0)
            wn2 ([⟨w0, b0⟩, ⟨wn1, !b0⟩] : Clause _) := by
          intro b0 hb0
          cases b0 with
          | false =>
              refine Or.inl ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                List.mem_cons_self, fun lt => ?_⟩
              simp only [wEqClauseExt, Bool.not_false, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (rfl | rfl)
                · exact Or.inl ⟨Or.inl rfl, fun h => hw0n2 (congrArg Lit.var h)⟩
                · exact Or.inl ⟨Or.inr (Or.inl rfl), fun h => hwn2n1 (congrArg Lit.var h).symm⟩
              · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
                  first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl |
                    (rw [hqn1_eq]; exact Or.inr rfl)
          | true =>
              refine Or.inr ⟨List.mem_cons_self,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun lt => ?_⟩
              simp only [wEqClauseExt, Bool.not_true, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (rfl | rfl)
                · exact Or.inr ⟨Or.inl rfl, fun h => hw0n2 (congrArg Lit.var h)⟩
                · exact Or.inr ⟨Or.inr (Or.inl rfl), fun h => hwn2n1 (congrArg Lit.var h).symm⟩
              · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
                  first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl |
                    (rw [hqn1_eq]; exact Or.inr rfl)
        simpa [penC, G2, lastSide] using hord b rfl
      have hmg_last : IsMergePremises penC lastSide wn2 := by
        refine ⟨⟨wn1, !b⟩, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
          ?_, fun h => hwn2n1 (congrArg Lit.var h).symm, fun h => hwn2n1 (congrArg Lit.var h).symm⟩
        cases b <;>
        · simp only [lastSide, wEqClauseExt, hqn1_eq, List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inr rfl
      let ssPref := (ss1 ++ [⟨C2, ev, mid2⟩]) ++ ss2
      let stLast : InputStep (extNumVars k m n false 2) := ⟨lastSide, wn2, G2⟩
      have hfin_pref : (ssPref.getLast?.map InputStep.conclusion).getD C1 = penC := by
        dsimp only [ssPref]
        have hne1 : ss1 ++ [⟨C2, ev, mid2⟩] ≠ [] :=
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        cases ss2 with
        | nil => simp at hlen2; omega
        | cons s2 ss2' =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s2 ss2')]
            exact hfin2'
      have hv_all : inputStepsValid db0 C1 (ssPref ++ [stLast]) := by
        refine inputStepsValid_append (inputStepsValid_append hv12 (by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hv2)) ?_
        rw [hfin_pref]
        exact ⟨hF0 _ hlast_F, hlast_nt, hres_last, hnt_G2, trivial⟩
      have hlm_all : inputStepsLastIsMerge C1 (ssPref ++ [stLast]) := by
        refine conseq_lastIsMerge_app_s C1 ssPref stLast ?_
        rw [hfin_pref]; exact hmg_last
      refine ⟨⟨C1, ssPref ++ [stLast]⟩, ⟨hF0 _ hC1_F, hnt_C1, hv_all⟩, hlm_all, ?_, ?_⟩
      · dsimp only [InputDeriv.len, ssPref]
        simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
        omega
      · dsimp only [InputDeriv.final]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
    cases b with
    | false =>
        let c1S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 0, true), (.inl 0, false), (.inl 1, true)]
        let c2S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 0, false), (.inl 0, false), (.inl 1, true)]
        let C1 := c1S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        let C2 := c2S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        exact hrun ⟨0, by omega⟩ [⟨zV, true⟩, ⟨w0, false⟩] C1 C2
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c1S]))
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c2S]))
          rfl rfl rfl
    | true =>
        let c3S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 1, true), (.inl 0, true), (.inl 1, false)]
        let c4S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 1, false), (.inl 0, true), (.inl 1, false)]
        let C3 := c3S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        let C4 := c4S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        exact hrun ⟨1, by omega⟩ [⟨yV, true⟩, ⟨w0, true⟩] C3 C4
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c3S]))
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c4S]))
          rfl rfl rfl
  have hacc : ∀ (ps : List (Fin k × Bool)) (db0 : List (Clause (extNumVars k m n false 2))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ bsW : List (InputDeriv (extNumVars k m n false 2)),
        inputStructBlocksValid (fun _ _ => True) db0 bsW ∧
        (∀ db' ι, ι ∈ bsW → ι.ValidFrom db' → RMLAdmissible db' ι) ∧
        (bsW.map InputDeriv.len).sum = ps.length * (2 * n - 3) ∧
        ∀ p ∈ ps, ([⟨wVarExtIdx p.1 ⟨0, by omega⟩, p.2⟩,
          ⟨wVarExtIdx p.1 ⟨n - 1, by omega⟩, !p.2⟩] : Clause _) ∈ execBlocksDB db0 bsW := by
    intro ps
    induction ps with
    | nil =>
        intro db0 _
        exact ⟨[], trivial, fun _ _ h => False.elim (List.not_mem_nil h), by simp,
          fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons p ps ih =>
        intro db0 hF0
        obtain ⟨ι, hv_ι, hm_ι, hl_ι, hf_ι⟩ := mkBridge p.1 p.2 db0 hF0
        obtain ⟨bs, hbs_v, hbs_adm, hbs_len, hbs_cov⟩ :=
          ih (db0 ++ [ι.final]) (fun c hc => List.mem_append_left _ (hF0 c hc))
        have hv_cons : inputStructBlocksValid (fun _ _ => True) db0 (ι :: bs) := by
          cases bs with
          | nil => exact hv_ι
          | cons b0 bs0 => exact ⟨hv_ι, trivial, hbs_v⟩
        refine ⟨ι :: bs, hv_cons, fun db' ι' hi hv' => ?_, ?_, fun p' hp' => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact hm_ι
          · exact hbs_adm db' ι' hi' hv'
        · simp only [List.map_cons, List.sum_cons, List.length_cons, hl_ι, hbs_len]
          simp only [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · refine mem_execBlocksDB_of_mem bs ?_
            rw [hf_ι]; exact List.mem_append_right _ List.mem_cons_self
          · exact hbs_cov p' hp''
  let pairs := (List.finRange k).flatMap (fun j => [(j, true), (j, false)])
  obtain ⟨bsW, hW_val, hW_adm, hW_len, hW_cov⟩ := hacc pairs F (fun _ hc => hc)
  have hcov_all : ∀ (j : Fin k) (b : Bool),
      ([⟨wVarExtIdx j ⟨0, by omega⟩, b⟩,
        ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause _) ∈ execBlocksDB F bsW :=
    fun j b => hW_cov (j, b) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by cases b <;> simp⟩)
  obtain ⟨bsAll, hne, hvAll, _, hnilAll, hsumAll⟩ :=
    finishExtChainFromWBridges specF2 hk hm (by omega) (by omega) hmkt RMLAdmissible
      (fun _ _ h => h.2) bsW hW_val hW_adm hcov_all
  refine ⟨⟨⟨bsAll⟩, hne, hvAll, hnilAll⟩, ?_⟩
  have hplen : pairs.length = 2 * k := by
    dsimp [pairs]; simp [List.length_flatMap, List.length_finRange, Nat.mul_comm]
  dsimp only [InputStructDeriv.size]
  rw [hsumAll, hW_len, hplen]

/-- **`Lemma 6.7` (`[VLFK23]`):** From `FormulaF2`, `LRMA` derives the `2 * k` cross-block bridge
clauses `[±w_{j, 0}, ∓w_{j, n-1}]` in `2 * k * (n - 1)` steps, yielding an `LRMA` strong refutation
of size `2 * k * (n - 1) + 4 * m * k - 1`. -/
theorem lemma_6_7_f2_lrma {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n)
    (hmkt : 2 ≤ m * k) :
    ∃ π : LRMAStrongRefutation (FormulaF2 k m n hk hm hn),
      π.deriv.size = 2 * k * (n - 1) + 4 * m * k - 1 := by
  let F := FormulaF2 k m n hk hm hn
  let mkBridge : ∀ (j : Fin k) (b : Bool)
      (db0 : List (Clause (extNumVars k m n false 2))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ ι : InputDeriv (extNumVars k m n false 2),
        ι.ValidFrom db0 ∧ ι.IsStronglyRegular ∧ ι.HasMerge ∧ ι.len = n - 1 ∧
        ι.final = [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] := by
    intro j b db0 hF0
    let w0 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨0, by omega⟩
    let w1 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨1, by omega⟩
    have hrun' : ∀ (e : Fin 2) (C1 C2 : Clause (extNumVars k m n false 2)),
        let ev := extraVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 2) j e
        C1 ∈ F → C2 ∈ F →
        C1 = [⟨ev, true⟩, ⟨w0, b⟩, ⟨w1, !b⟩] →
        C2 = [⟨ev, false⟩, ⟨w0, b⟩, ⟨w1, !b⟩] →
        ∃ ι : InputDeriv (extNumVars k m n false 2),
          ι.ValidFrom db0 ∧ ι.IsStronglyRegular ∧ ι.HasMerge ∧ ι.len = n - 1 ∧
          ι.final = [⟨w0, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] := by
      intro e C1 C2 ev hC1_F hC2_F hC1_eq hC2_eq
      let out01 : Clause (extNumVars k m n false 2) := [⟨w0, b⟩, ⟨w1, !b⟩]
      have hnt_C1 := extChainCNF_isNonTaut specF2 k m n hk hm (by omega) (by omega) false hC1_F
      have hnt_C2 := extChainCNF_isNonTaut specF2 k m n hk hm (by omega) (by omega) false hC2_F
      have hev0 : ev ≠ w0 := (h_wVarExtIdx_ne_extra j j ⟨0, by omega⟩ e).symm
      have hev1 : ev ≠ w1 := (h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ e).symm
      have hnt_out : IsNonTaut out01 :=
        h_isNonTaut_wBridge j 0 1 (by omega) (by omega) (by omega) b (!b)
      have hres0 : IsExactResolveEither C1 C2 ev out01 := by
        refine Or.inl ⟨by simp [hC1_eq], by simp [hC2_eq], fun lt => ?_⟩
        simp only [out01, hC1_eq, hC2_eq, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl ⟨Or.inr (Or.inl rfl), fun h => hev0 (congrArg Lit.var h).symm⟩
          · exact Or.inl ⟨Or.inr (Or.inr rfl), fun h => hev1 (congrArg Lit.var h).symm⟩
        · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
            first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
      have hmg0 : IsMergePremises C1 C2 ev :=
        ⟨⟨w0, b⟩, by simp [hC1_eq], by simp [hC2_eq],
          fun h => hev0 (congrArg Lit.var h).symm, fun h => hev0 (congrArg Lit.var h).symm⟩
      let ss0 : List (InputStep (extNumVars k m n false 2)) := [⟨C2, ev, out01⟩]
      have hv0 : inputStepsValid db0 C1 ss0 := ⟨hF0 _ hC2_F, hnt_C2, hres0, hnt_out, trivial⟩
      have hsr0 : inputStepsStronglyRegular ss0 :=
        ⟨fun l hl heq => by
          simp only [out01, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> first | exact hev0 heq.symm | exact hev1 heq.symm,
         fun _ h => False.elim (List.not_mem_nil h), trivial⟩
      obtain ⟨ss, hv_ss, hlen_ss, hfin_ss, hmg_ss, hsr_ss⟩ :=
        ext_wBridge_from_w01 hk hm hn (by omega) db0 hF0 j b C1 ss0 hv0 rfl
      have hsr_all : inputStepsStronglyRegular ss := hsr_ss hsr0
        (fun s hs l hl => by
          obtain rfl := List.mem_singleton.mp hs
          simp only [out01, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [w0, w1])
        (fun s hs => by obtain rfl := List.mem_singleton.mp hs; exact ⟨e, rfl⟩)
      refine ⟨⟨C1, ss⟩, ⟨hF0 _ hC1_F, hnt_C1, hv_ss⟩, hsr_all, hmg_ss (Or.inl hmg0),
        by dsimp only [InputDeriv.len]; rw [hlen_ss]; simp [ss0]; omega, ?_⟩
      dsimp only [InputDeriv.final]; rw [← hfin_ss]; cases ss.getLast? <;> rfl
    cases b with
    | false =>
        let c1S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 0, true), (.inl 0, false), (.inl 1, true)]
        let c2S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 0, false), (.inl 0, false), (.inl 1, true)]
        exact hrun' ⟨0, by omega⟩
          (c1S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j))
          (c2S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j))
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c1S]))
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c2S]))
          rfl rfl
    | true =>
        let c3S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 1, true), (.inl 0, true), (.inl 1, false)]
        let c4S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inr 1, false), (.inl 0, true), (.inl 1, false)]
        exact hrun' ⟨1, by omega⟩
          (c3S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j))
          (c4S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j))
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c3S]))
          (ext_extraClause_mem specF2 hk hm (by omega) (by omega) j (by simp [specF2, c4S]))
          rfl rfl
  have hacc : ∀ (ps : List (Fin k × Bool)) (db0 : List (Clause (extNumVars k m n false 2))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ bsW : List (InputDeriv (extNumVars k m n false 2)),
        inputStructBlocksValid (fun _ _ => True) db0 bsW ∧
        (∀ db' ι, ι ∈ bsW → ι.ValidFrom db' → LRMAAdmissible db' ι) ∧
        (∀ ι ∈ bsW, ι.IsStronglyRegular) ∧
        (bsW.map InputDeriv.len).sum = ps.length * (n - 1) ∧
        ∀ p ∈ ps, ([⟨wVarExtIdx p.1 ⟨0, by omega⟩, p.2⟩,
          ⟨wVarExtIdx p.1 ⟨n - 1, by omega⟩, !p.2⟩] : Clause _) ∈ execBlocksDB db0 bsW := by
    intro ps
    induction ps with
    | nil =>
        intro db0 _
        exact ⟨[], trivial, fun _ _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h), by simp,
          fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons p ps ih =>
        intro db0 hF0
        obtain ⟨ι, hv_ι, hsr_ι, hm_ι, hl_ι, hf_ι⟩ := mkBridge p.1 p.2 db0 hF0
        obtain ⟨bs, hbs_v, hbs_adm, hbs_sr, hbs_len, hbs_cov⟩ :=
          ih (db0 ++ [ι.final]) (fun c hc => List.mem_append_left _ (hF0 c hc))
        have hv_cons : inputStructBlocksValid (fun _ _ => True) db0 (ι :: bs) := by
          cases bs with
          | nil => exact hv_ι
          | cons b0 bs0 => exact ⟨hv_ι, trivial, hbs_v⟩
        refine ⟨ι :: bs, hv_cons, fun db' ι' hi hv' => ?_, fun ι' hi => ?_, ?_, fun p' hp' => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact ⟨hsr_ι, hm_ι⟩
          · exact hbs_adm db' ι' hi' hv'
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact hsr_ι
          · exact hbs_sr ι' hi'
        · simp only [List.map_cons, List.sum_cons, List.length_cons, hl_ι, hbs_len]
          simp only [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · refine mem_execBlocksDB_of_mem bs ?_
            rw [hf_ι]; exact List.mem_append_right _ List.mem_cons_self
          · exact hbs_cov p' hp''
  let pairs := (List.finRange k).flatMap (fun j => [(j, true), (j, false)])
  obtain ⟨bsW, hW_val, hW_adm, hW_sr, hW_len, hW_cov⟩ := hacc pairs F (fun _ hc => hc)
  have hcov_all : ∀ (j : Fin k) (b : Bool),
      ([⟨wVarExtIdx j ⟨0, by omega⟩, b⟩,
        ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause _) ∈ execBlocksDB F bsW :=
    fun j b => hW_cov (j, b) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by cases b <;> simp⟩)
  obtain ⟨bsAll, hne, hvAll, hsrRest, hnilAll, hsumAll⟩ :=
    finishExtChainFromWBridges specF2 hk hm (by omega) (by omega) hmkt LRMAAdmissible
      (fun _ _ h => ⟨h.1, inputDeriv_hasMerge_of_lastIsMerge h.2⟩) bsW hW_val hW_adm hcov_all
  refine ⟨⟨⟨bsAll⟩, hne, hvAll, fun ι hi => ?_, hnilAll⟩, ?_⟩
  · by_cases hmem : ι ∈ bsW
    · exact hW_sr ι hmem
    · exact hsrRest ι hi hmem
  · have hplen : pairs.length = 2 * k := by
      dsimp [pairs]; simp [List.length_flatMap, List.length_finRange, Nat.mul_comm]
    dsimp only [InputStructDeriv.size]
    rw [hsumAll, hW_len, hplen]

/-- **`Lemma 6.8` (`[VLFK23]`):** Any valid `LRML` `W`-only derivation from `FormulaF2` derives
a clause set-equivalent to `[¬w0, +w1]` or `[+w0, ¬w1]` already in `FormulaF2`. -/
theorem lemma_6_8_f2_lrml_wBlock_in_cnf {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n)
    (hmkt : 2 ≤ m * k) {db : List (Clause (extNumVars k m n false 2))}
    {ι : InputDeriv (extNumVars k m n false 2)}
    (hv : ι.ValidFrom db) (hsr : ι.IsStronglyRegular) (hlm : ι.LastIsMerge)
    (hall : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      c ∈ FormulaF2 k m n hk hm hn ∧ isWClauseBool isWExtVar c = true) :
    ∃ a ∈ FormulaF2 k m n hk hm hn, IsNonTaut a ∧ ClauseSetEq ι.final a := by
  obtain ⟨j, htop_ax, hs_ax, _⟩ :=
    ext_wDeriv_singleBlock specF2 hk hm (by omega) (by omega) hmkt hv hall
  have hax_all : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      IsBlockWAxiom specF2 (by omega : 2 ≤ n) j c := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hs
    · exact htop_ax
    · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hs; exact hs_ax s hsm
  let c1S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inr 0, true), (.inl 0, false), (.inl 1, true)]
  let c2S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inr 0, false), (.inl 0, false), (.inl 1, true)]
  let c3S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inr 1, true), (.inl 0, true), (.inl 1, false)]
  let c4S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inr 1, false), (.inl 0, true), (.inl 1, false)]
  let C1 := c1S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  let C2 := c2S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  let C3 := c3S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  let C4 := c4S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  have h_extra_uniq : ∀ (c : Clause (extNumVars k m n false 2)) (e : Fin 2) (b : Bool),
      IsBlockWAxiom specF2 (by omega : 2 ≤ n) j c →
      ⟨extraVarExtIdx j e, b⟩ ∈ c →
      c = if e.1 == 0 then (if b then C1 else C2) else (if b then C3 else C4) := by
    intro c e b hax hm
    rcases hax with ⟨q, hq, b', rfl⟩ | ⟨c_s, hcs, rfl⟩
    · cases b' <;>
      · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm <;>
          exact False.elim (h_wVarExtIdx_ne_extra j j _ e (congrArg Lit.var hm).symm)
    · obtain ⟨p, hpm, hp_eq⟩ := List.mem_map.mp hm
      have hdec : (List.finRange 2).all (fun e0 : Fin 2 =>
          [false, true].all (fun b0 =>
            specF2.clauses.all (fun cs =>
              !(cs.any (fun r => decide (r = (.inr e0, b0)))) ||
              decide (cs = if e0.1 == 0 then (if b0 then c1S else c2S)
                else (if b0 then c3S else c4S))))) = true := by decide
      rcases p with ⟨pe, s'⟩
      cases pe with
      | inl q =>
          have hv : wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 2)
              j ⟨q.1, Nat.lt_of_lt_of_le q.2 (by omega)⟩ = extraVarExtIdx j e := by
            simpa [instExtLit] using congrArg Lit.var hp_eq
          exact False.elim (h_wVarExtIdx_ne_extra j j ⟨q.1, Nat.lt_of_lt_of_le q.2 (by omega)⟩ e hv)
      | inr e' =>
          have he_eq : e' = e := (h_extraVarExtIdx_inj_pair (congrArg Lit.var hp_eq)).2
          have hs_eq : s' = b := congrArg Lit.sign hp_eq
          rw [he_eq, hs_eq] at hpm
          have h1 := List.all_eq_true.mp hdec e (List.mem_finRange e)
          have h2 := List.all_eq_true.mp h1 b (by cases b <;> simp)
          have h3 := List.all_eq_true.mp h2 c_s hcs
          have hany : c_s.any (fun r => decide (r = (.inr e, b))) = true :=
            List.any_eq_true.mpr ⟨(.inr e, b), hpm, by simp⟩
          simp only [hany, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
          rw [h3]
          rcases e with ⟨_ | _ | _, he⟩ <;> cases b <;> rfl
  have hsteps_ne : ι.steps ≠ [] := fun hnil => by
    have h0 := hlm; dsimp [InputDeriv.LastIsMerge] at h0; rw [hnil] at h0; exact False.elim h0
  let lastIdx := ι.steps.length - 1
  have hlast_lt : lastIdx < ι.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil hsteps_ne) Nat.one_pos
  have hlast_mg : IsMergePremises
      (if _h0 : lastIdx = 0 then ι.top else (ι.steps[lastIdx - 1]'(by omega)).conclusion)
      ι.steps[lastIdx].side ι.steps[lastIdx].pivot := by
    suffices hlast : ∀ (cur : Clause _) (ss : List (InputStep _)) (hne : ss ≠ []),
        inputStepsLastIsMerge cur ss →
        IsMergePremises
          (if _h0 : ss.length - 1 = 0 then cur else (ss[ss.length - 1 - 1]'(by omega)).conclusion)
          (ss[ss.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).side
          (ss[ss.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).pivot from
      hlast ι.top ι.steps hsteps_ne hlm
    intro cur ss hne hm_ss
    induction ss generalizing cur with
    | nil => exact absurd rfl hne
    | cons u us ih =>
        cases us with
        | nil => exact hm_ss
        | cons u' us' =>
            have hrec := ih u.conclusion (List.cons_ne_nil u' us') hm_ss
            cases us' with
            | nil => exact hrec
            | cons _ _ => exact hrec
  have h_has_extra_piv : ∃ i, ∃ hi : i < ι.steps.length, ∃ e : Fin 2,
      ι.steps[i].pivot = extraVarExtIdx j e := by
    by_contra hnone
    have hw_piv : ∀ s ∈ ι.steps, ∃ qw : Fin n, s.pivot = wVarExtIdx j qw := by
      intro s hs
      have hres : ∃ l ∈ s.side, l.var = s.pivot := by
        have : ∀ (cur : Clause _) (ss : List (InputStep _)),
            inputStepsValid db cur ss → s ∈ ss → ∃ l ∈ s.side, l.var = s.pivot := by
          intro cur ss hvs hsm
          induction ss generalizing cur with
          | nil => cases hsm
          | cons u us ih =>
              rcases List.mem_cons.mp hsm with rfl | hsm'
              · rcases hvs.2.2.1 with hL | hR
                · exact ⟨⟨s.pivot, false⟩, hL.2.1, rfl⟩
                · exact ⟨⟨s.pivot, true⟩, hR.1, rfl⟩
              · exact ih u.conclusion hvs.2.2.2.2 hsm'
        exact this ι.top ι.steps hv.2.2 hs
      obtain ⟨l, hl_s, hlv⟩ := hres
      rcases hax_all s.side (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩)) with
        ⟨q, hq, b, hEq⟩ | ⟨c_s, hcs, hEq⟩
      · rw [hEq] at hl_s
        cases b <;>
        · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hl_s
          rcases hl_s with rfl | rfl <;> exact ⟨_, hlv.symm⟩
      · rw [hEq] at hl_s
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl_s
        rcases p with ⟨pe, sg⟩
        cases pe with
        | inl q => exact ⟨⟨q.1, by omega⟩, hlv.symm⟩
        | inr e =>
            obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hs
            exact False.elim (hnone ⟨i, hi, e, by rw [his, ← hlv]; rfl⟩)
    obtain ⟨lt, hlt_c, hlt_s, hnt, hnf⟩ := hlast_mg
    have hlt_blk : InBlockExt j lt := by
      rcases hax_all ι.steps[lastIdx].side
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem hlast_lt, rfl⟩)) with
        ⟨q, hq, b, hEq⟩ | ⟨c_s, hcs, hEq⟩
      · rw [hEq] at hlt_s
        cases b <;>
        · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hlt_s
          rcases hlt_s with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
      · rw [hEq] at hlt_s
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt_s
        rcases p with ⟨pe, sg⟩
        cases pe with
        | inl q => exact Or.inl ⟨⟨q.1, by omega⟩, rfl⟩
        | inr e => exact Or.inr ⟨e, rfl⟩
    rcases hlt_blk with ⟨qw, hqw⟩ | ⟨e, he⟩
    · have h_step_pol : ∀ (ss : List (InputStep (extNumVars k m n false 2)))
          (cur : Clause (extNumVars k m n false 2)),
          inputStepsValid db cur ss →
          (∀ s ∈ ss, IsBlockWAxiom specF2 (by omega : 2 ≤ n) j s.side) →
          (∀ s ∈ ss, ∃ q0 : Fin n, s.pivot = wVarExtIdx j q0) →
          AtMostOneWPol true j cur → AtMostOneWPol false j cur →
          ∀ (idx : Nat) (hidx : idx < ss.length) (l : Lit (extNumVars k m n false 2)),
            l ∈ (if _h0 : idx = 0 then cur else (ss[idx - 1]'(by omega)).conclusion) →
            l ∈ ss[idx].side → (∃ q0 : Fin n, l.var = wVarExtIdx j q0) →
            l ≠ ⟨ss[idx].pivot, true⟩ → l ≠ ⟨ss[idx].pivot, false⟩ → False := by
        intro ss
        induction ss with
        | nil => intro _ _ _ _ _ _ idx hidx; cases hidx
        | cons u us ih =>
            intro cur hvs hss hpivs hT hF idx hidx l hl1 hl2 hql ht hf
            obtain ⟨q0, hq0⟩ := hpivs u List.mem_cons_self
            have ⟨hsT, hsF⟩ := ext_wAxiom_atMostOneWPol_f2 hn (hss u List.mem_cons_self)
            have hres_u := hvs.2.2.1
            rw [hq0] at hres_u
            obtain ⟨hcT, hcF, hnom⟩ := atMostOneWPol_resolve_w hres_u hT hF hsT hsF
            cases idx with
            | zero =>
                simp only [List.getElem_cons_zero] at ht hf hl2
                rw [hq0] at ht hf
                exact hnom l hl1 hl2 hql ht hf
            | succ idx' =>
                have hih := ih u.conclusion hvs.2.2.2.2
                  (fun s hs => hss s (List.mem_cons_of_mem _ hs))
                  (fun s hs => hpivs s (List.mem_cons_of_mem _ hs))
                  hcT hcF idx' (Nat.lt_of_succ_lt_succ hidx) l
                cases idx' with
                | zero => exact hih hl1 hl2 hql ht hf
                | succ _ => exact hih hl1 hl2 hql ht hf
      obtain ⟨htT, htF⟩ := ext_wAxiom_atMostOneWPol_f2 hn htop_ax
      exact h_step_pol ι.steps ι.top hv.2.2 (fun s hs => hs_ax s hs) hw_piv htT htF
        lastIdx hlast_lt lt hlt_c hlt_s ⟨qw, hqw⟩ hnt hnf
    · have hlt_eq : lt = ⟨extraVarExtIdx j e, lt.sign⟩ := by rcases lt with ⟨v, sg⟩; cases he; rfl
      let A := if e.1 == 0 then (if lt.sign then C1 else C2) else (if lt.sign then C3 else C4)
      have huniq : ∀ c ∈ ι.top :: ι.steps.map InputStep.side, lt ∈ c → c = A := fun c hc hm => by
        rw [hlt_eq] at hm
        exact h_extra_uniq c e lt.sign (hax_all c hc) hm
      exact no_merge_on_unique_lit hv hsr A lt huniq lastIdx hlast_lt ⟨hlt_c, hlt_s⟩
  obtain ⟨k0, hk0, e, hpiv_k0⟩ := h_has_extra_piv
  have hc_vars_3 : ∀ (c : Clause (extNumVars k m n false 2)) (b' : Bool),
      ⟨extraVarExtIdx j e, b'⟩ ∈ c → IsBlockWAxiom specF2 (by omega : 2 ≤ n) j c →
      ∀ lt ∈ c, lt.var = extraVarExtIdx j e ∨
        lt.var = wVarExtIdx j ⟨0, by omega⟩ ∨ lt.var = wVarExtIdx j ⟨1, by omega⟩ := by
    intro c b' hmem hax lt hlt
    have heq := h_extra_uniq c e b' hax hmem
    rw [heq] at hlt
    rcases e with ⟨_ | _ | _, he⟩
    · cases b' <;>
      · simp [C1, C2, c1S, c2S, instExtLit] at hlt
        rcases hlt with rfl | rfl | rfl <;> simp
    · cases b' <;>
      · simp [C3, C4, c3S, c4S, instExtLit] at hlt
        rcases hlt with rfl | rfl | rfl <;> simp
    · omega
  have hside_k0_has : ∃ b_s : Bool, ⟨extraVarExtIdx j e, b_s⟩ ∈ ι.steps[k0].side := by
    have hres_k0 : IsExactResolveEither
        (if _h0 : k0 = 0 then ι.top else (ι.steps[k0 - 1]'(by omega)).conclusion)
        ι.steps[k0].side ι.steps[k0].pivot ι.steps[k0].conclusion := by
      have hsub : ∀ (cur : Clause _) (ss : List (InputStep _)) (t : Nat) (ht : t < ss.length),
          inputStepsValid db cur ss → IsExactResolveEither
            (if _h0 : t = 0 then cur else (ss[t - 1]'(by omega)).conclusion)
            ss[t].side ss[t].pivot ss[t].conclusion := by
        intro cur ss t ht hvs
        induction t generalizing cur ss with
        | zero =>
            cases ss with
            | nil => cases ht
            | cons a as => simpa using hvs.2.2.1
        | succ t' iht =>
            cases ss with
            | nil => cases ht
            | cons a as =>
                have hr := iht a.conclusion as (Nat.lt_of_succ_lt_succ ht) hvs.2.2.2.2
                cases t' with
                | zero => exact hr
                | succ _ => exact hr
      exact hsub ι.top ι.steps k0 hk0 hv.2.2
    rw [hpiv_k0] at hres_k0
    rcases hres_k0 with hL | hR
    · exact ⟨false, hL.2.1⟩
    · exact ⟨true, hR.1⟩
  obtain ⟨bs_k0, hbs_k0⟩ := hside_k0_has
  have hk0_zero : k0 = 0 := by
    by_contra hk0_nz
    have hk0_pos : 0 < k0 := Nat.pos_of_ne_zero hk0_nz
    have hk0_side_3 : ∀ v, (v = extraVarExtIdx j e ∨ v = wVarExtIdx j ⟨0, by omega⟩ ∨
        v = wVarExtIdx j ⟨1, by omega⟩) → ∃ lt ∈ ι.steps[k0].side, lt.var = v := by
      have heq_sk := h_extra_uniq ι.steps[k0].side e bs_k0
        (hs_ax _ (List.getElem_mem hk0)) hbs_k0
      intro v hv_eq
      rw [heq_sk]
      rcases e with ⟨_ | _ | _, he⟩
      · cases bs_k0 <;>
        · simp [C1, C2, c1S, c2S, instExtLit]
          rcases hv_eq with rfl | rfl | rfl
          · left; simp
          · right; left; simp
          · right; right; simp
      · cases bs_k0 <;>
        · simp [C3, C4, c3S, c4S, instExtLit]
          rcases hv_eq with rfl | rfl | rfl
          · left; simp
          · right; left; simp
          · right; right; simp
      · omega
    have hcur_has_opp : ∃ a_idx : Option (Nat), (match a_idx with
        | none => ⟨extraVarExtIdx j e, !bs_k0⟩ ∈ ι.top
        | some a => ∃ ha : a < k0, ⟨extraVarExtIdx j e, !bs_k0⟩ ∈ ι.steps[a].side) := by
      have hres_k0 : IsExactResolveEither
          (if _h0 : k0 = 0 then ι.top else (ι.steps[k0 - 1]'(by omega)).conclusion)
          ι.steps[k0].side (extraVarExtIdx j e) ι.steps[k0].conclusion := by
        have hsub : ∀ (cur : Clause _) (ss : List (InputStep _)) (t : Nat) (ht : t < ss.length),
            inputStepsValid db cur ss → IsExactResolveEither
              (if _h0 : t = 0 then cur else (ss[t - 1]'(by omega)).conclusion)
              ss[t].side ss[t].pivot ss[t].conclusion := by
          intro cur ss t ht hvs
          induction t generalizing cur ss with
          | zero => cases ss with | nil => cases ht | cons _ _ => simpa using hvs.2.2.1
          | succ t' iht =>
              cases ss with
              | nil => cases ht
              | cons a as =>
                  have hr := iht a.conclusion as (Nat.lt_of_succ_lt_succ ht) hvs.2.2.2.2
                  cases t' with | zero => exact hr | succ _ => exact hr
        rw [← hpiv_k0]; exact hsub ι.top ι.steps k0 hk0 hv.2.2
      have hopp_in_prev : ⟨extraVarExtIdx j e, !bs_k0⟩ ∈
          (ι.steps[k0 - 1]'(by omega)).conclusion := by
        have hnt_k0 : IsNonTaut ι.steps[k0].side := by
          have hsub : ∀ (cur : Clause _) (ss : List (InputStep _)) (t : Nat) (ht : t < ss.length),
              inputStepsValid db cur ss → IsNonTaut ss[t].side := by
            intro cur ss t ht hvs
            induction t generalizing cur ss with
            | zero => cases ss with | nil => cases ht | cons _ _ => exact hvs.2.1
            | succ t' iht =>
                cases ss with
                | nil => cases ht
                | cons a as => exact iht a.conclusion as (Nat.lt_of_succ_lt_succ ht) hvs.2.2.2.2
          exact hsub ι.top ι.steps k0 hk0 hv.2.2
        have hn_k0_neg : ⟨extraVarExtIdx j e, !bs_k0⟩ ∉ ι.steps[k0].side := fun h =>
          hnt_k0 ⟨⟨extraVarExtIdx j e, bs_k0⟩, hbs_k0, by cases bs_k0 <;> exact h⟩
        have hprev_eq : (if _h0 : k0 = 0 then ι.top else (ι.steps[k0 - 1]'(by omega)).conclusion) =
            (ι.steps[k0 - 1]'(by omega)).conclusion := by simp [hk0_nz]
        rw [hprev_eq] at hres_k0
        cases hbs : bs_k0
        · simp only [hbs, Bool.not_false] at hn_k0_neg
          rcases hres_k0 with hL | hR
          · exact hL.1
          · exact False.elim (hn_k0_neg hR.1)
        · simp only [hbs, Bool.not_true] at hn_k0_neg
          rcases hres_k0 with hL | hR
          · exact False.elim (hn_k0_neg hL.2.1)
          · exact hR.2.1
      have htrace : ∀ (cur : Clause _) (ss : List (InputStep _)) (t : Nat) (ht : t < ss.length),
          inputStepsValid db cur ss →
          ∀ l : Lit _, l ∈ ss[t].conclusion →
            l ∈ cur ∨ ∃ a, ∃ _ : a ≤ t, l ∈ ss[a].side := by
        intro cur ss t ht hvs l hl
        induction t generalizing cur ss with
        | zero =>
            cases ss with
            | nil => cases ht
            | cons a as =>
                dsimp only [inputStepsValid] at hvs
                rcases hvs.2.2.1 with hL | hR
                · rcases (hL.2.2 l).mp hl with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨0, Nat.le_refl _, h2⟩
                · rcases (hR.2.2 l).mp hl with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact Or.inr ⟨0, Nat.le_refl _, h1⟩
                  · exact Or.inl h2
        | succ t' iht =>
            cases ss with
            | nil => cases ht
            | cons a as =>
                dsimp only [inputStepsValid] at hvs
                rcases iht a.conclusion as (Nat.lt_of_succ_lt_succ ht) hvs.2.2.2.2 hl with
                  hlc | ⟨a', ha', hla'⟩
                · rcases hvs.2.2.1 with hL | hR
                  · rcases (hL.2.2 l).mp hlc with ⟨h1, _⟩ | ⟨h2, _⟩
                    · exact Or.inl h1
                    · exact Or.inr ⟨0, Nat.zero_le _, h2⟩
                  · rcases (hR.2.2 l).mp hlc with ⟨h1, _⟩ | ⟨h2, _⟩
                    · exact Or.inr ⟨0, Nat.zero_le _, h1⟩
                    · exact Or.inl h2
                · exact Or.inr ⟨a' + 1, Nat.succ_le_succ ha', hla'⟩
      rcases htrace ι.top ι.steps (k0 - 1) (by omega) hv.2.2 _ hopp_in_prev with
        htop_opp | ⟨a, ha, ha_opp⟩
      · exact ⟨none, htop_opp⟩
      · exact ⟨some a, by omega, ha_opp⟩
    rcases hcur_has_opp with ⟨_ | a, ha_m⟩
    · have hp0_in_top : ∃ l ∈ ι.top, l.var = ι.steps[0].pivot := by
        obtain ⟨u0, us0, hs0⟩ := List.exists_cons_of_ne_nil hsteps_ne
        have hvs0 := hv.2.2; rw [hs0] at hvs0
        dsimp only [inputStepsValid] at hvs0
        have hp_eq : ι.steps[0].pivot = u0.pivot := by simp [hs0]
        rw [hp_eq]
        rcases hvs0.2.2.1 with hL | hR
        · exact ⟨⟨u0.pivot, true⟩, hL.1, rfl⟩
        · exact ⟨⟨u0.pivot, false⟩, hR.2.1, rfl⟩
      obtain ⟨l0, hl0_m, hl0_p⟩ := hp0_in_top
      have h_in_side_k0 := hc_vars_3 ι.top (!bs_k0) ha_m htop_ax l0 hl0_m
      obtain ⟨lt_k0, hlt_k0_m, hlt_k0_v⟩ := hk0_side_3 ι.steps[0].pivot (hl0_p ▸ h_in_side_k0)
      have hnv := stronglyRegular_pivot_not_in_later_side hv.2.2 hsr 0 k0
        (Nat.lt_trans hk0_pos hk0) hk0 hk0_pos
      exact hnv lt_k0 hlt_k0_m hlt_k0_v
    · obtain ⟨ha_lt, ha_opp⟩ := ha_m
      have hp_a_in_side : ∃ l ∈ ι.steps[a].side, l.var = ι.steps[a].pivot := by
        have hsub : ∀ (cur : Clause _) (ss : List (InputStep _)) (t : Nat) (ht : t < ss.length),
            inputStepsValid db cur ss → ∃ l ∈ ss[t].side, l.var = ss[t].pivot := by
          intro cur ss t ht hvs
          induction t generalizing cur ss with
          | zero =>
              cases ss with
              | nil => cases ht
              | cons u _ =>
                  rcases hvs.2.2.1 with hL | hR
                  · exact ⟨⟨u.pivot, false⟩, hL.2.1, rfl⟩
                  · exact ⟨⟨u.pivot, true⟩, hR.1, rfl⟩
          | succ t' iht =>
              cases ss with
              | nil => cases ht
              | cons u us => exact iht u.conclusion us (Nat.lt_of_succ_lt_succ ht) hvs.2.2.2.2
        exact hsub ι.top ι.steps a (by omega) hv.2.2
      obtain ⟨la, hla_m, hla_p⟩ := hp_a_in_side
      have h_in_side_k0 := hc_vars_3 ι.steps[a].side (!bs_k0) ha_opp
        (hs_ax _ (List.getElem_mem (by omega))) la hla_m
      obtain ⟨lt_k0, hlt_k0_m, hlt_k0_v⟩ := hk0_side_3 ι.steps[a].pivot (hla_p ▸ h_in_side_k0)
      have hnv := stronglyRegular_pivot_not_in_later_side hv.2.2 hsr a k0 (by omega) hk0 ha_lt
      exact hnv lt_k0 hlt_k0_m hlt_k0_v
  subst hk0_zero
  cases hss : ι.steps with
  | nil => rw [hss] at hsteps_ne; exact absurd rfl hsteps_ne
  | cons u us =>
      have hu_piv : u.pivot = extraVarExtIdx j e := by simpa [hss] using hpiv_k0
      have hu_side_has : ⟨extraVarExtIdx j e, bs_k0⟩ ∈ u.side := by simpa [hss] using hbs_k0
      have hvs_u := hv.2.2; rw [hss] at hvs_u
      dsimp only [inputStepsValid] at hvs_u
      have hres_u := hvs_u.2.2.1; rw [hu_piv] at hres_u
      have htop_opp : ⟨extraVarExtIdx j e, !bs_k0⟩ ∈ ι.top := by
        have hnt_u : IsNonTaut u.side := hvs_u.2.1
        have hn_u : ⟨extraVarExtIdx j e, !bs_k0⟩ ∉ u.side := fun h =>
          hnt_u ⟨⟨extraVarExtIdx j e, bs_k0⟩, hu_side_has, by cases bs_k0 <;> exact h⟩
        cases hbs : bs_k0
        · simp only [hbs, Bool.not_false] at hn_u
          rcases hres_u with hL | hR
          · exact hL.1
          · exact False.elim (hn_u hR.1)
        · simp only [hbs, Bool.not_true] at hn_u
          rcases hres_u with hL | hR
          · exact False.elim (hn_u hL.2.1)
          · exact hR.2.1
      let b0 : Bool := if e.1 == 0 then false else true
      let targ : Clause (extNumVars k m n false 2) :=
        wEqClauseExt j 0 (by omega) b0
      have hnt_top : IsNonTaut ι.top := hv.2.1
      have hnt_side : IsNonTaut u.side := hvs_u.2.1
      have hmem_iff : ∀ l, l ∈ u.conclusion ↔
          (l ∈ ι.top ∧ l.var ≠ extraVarExtIdx j e) ∨
          (l ∈ u.side ∧ l.var ≠ extraVarExtIdx j e) := by
        intro l
        rcases hres_u with hL | hR
        · refine (hL.2.2 l).trans ⟨?_, ?_⟩
          · rintro (⟨hm, hn_l⟩ | ⟨hm, hn_l⟩)
            · exact Or.inl ⟨hm, fun heq => by
                have hfl : l ≠ ⟨extraVarExtIdx j e, false⟩ := fun hf => by
                  rw [hf] at hm; exact hnt_top ⟨_, hL.1, hm⟩
                rcases l with ⟨v, sg⟩; cases sg <;> simp only at heq <;> subst heq
                · exact hfl rfl
                · exact hn_l rfl⟩
            · exact Or.inr ⟨hm, fun heq => by
                have htr : l ≠ ⟨extraVarExtIdx j e, true⟩ := fun ht => by
                  rw [ht] at hm; exact hnt_side ⟨_, hL.2.1, hm⟩
                rcases l with ⟨v, sg⟩; cases sg <;> simp only at heq <;> subst heq
                · exact hn_l rfl
                · exact htr rfl⟩
          · rintro (⟨hm, hnv⟩ | ⟨hm, hnv⟩)
            · exact Or.inl ⟨hm, fun h => hnv (congrArg Lit.var h)⟩
            · exact Or.inr ⟨hm, fun h => hnv (congrArg Lit.var h)⟩
        · refine (hR.2.2 l).trans ⟨?_, ?_⟩
          · rintro (⟨hm, hn_l⟩ | ⟨hm, hn_l⟩)
            · exact Or.inr ⟨hm, fun heq => by
                have hfl : l ≠ ⟨extraVarExtIdx j e, false⟩ := fun hf => by
                  rw [hf] at hm; exact hnt_side ⟨_, hR.1, hm⟩
                rcases l with ⟨v, sg⟩; cases sg <;> simp only at heq <;> subst heq
                · exact hfl rfl
                · exact hn_l rfl⟩
            · exact Or.inl ⟨hm, fun heq => by
                have htr : l ≠ ⟨extraVarExtIdx j e, true⟩ := fun ht => by
                  rw [ht] at hm; exact hnt_top ⟨_, hR.2.1, hm⟩
                rcases l with ⟨v, sg⟩; cases sg <;> simp only at heq <;> subst heq
                · exact hn_l rfl
                · exact htr rfl⟩
          · rintro (⟨hm, hnv⟩ | ⟨hm, hnv⟩)
            · exact Or.inr ⟨hm, fun h => hnv (congrArg Lit.var h)⟩
            · exact Or.inl ⟨hm, fun h => hnv (congrArg Lit.var h)⟩
      have he01 : wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 2)
          j ⟨0, by omega⟩ ≠ extraVarExtIdx j e :=
        h_wVarExtIdx_ne_extra j j ⟨0, by omega⟩ e
      have he11 : wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 2)
          j ⟨1, by omega⟩ ≠ extraVarExtIdx j e :=
        h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ e
      have h1 := h_extra_uniq ι.top e (!bs_k0) htop_ax htop_opp
      have h2 := h_extra_uniq u.side e bs_k0
        (hs_ax u (by rw [hss]; exact List.mem_cons_self)) hu_side_has
      have hu_concl_eq : ClauseSetEq u.conclusion targ := fun l => by
        rw [hmem_iff l, h1, h2]
        rcases e with ⟨_ | _ | _, he⟩
        · cases bs_k0 <;>
          · simp [C1, C2, c1S, c2S, targ, b0, wEqClauseExt, instExtLit]
            constructor
            · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
                first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact Or.inl ⟨Or.inr (Or.inl rfl), he01⟩
              · exact Or.inl ⟨Or.inr (Or.inr rfl), he11⟩
        · cases bs_k0 <;>
          · simp [C3, C4, c3S, c4S, targ, b0, wEqClauseExt, instExtLit]
            constructor
            · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
                first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact Or.inl ⟨Or.inr (Or.inl rfl), he01⟩
              · exact Or.inl ⟨Or.inr (Or.inr rfl), he11⟩
        · omega
      have hus_nil : us = [] := by
        by_contra hus_ne
        cases hus_eq : us with
        | nil => exact absurd hus_eq hus_ne
        | cons u1 us1 =>
            have hnt_u : IsNonTaut u.conclusion := hvs_u.2.2.2.1
            have hus_val : inputStepsValid db u.conclusion (u1 :: us1) := by
              rw [hus_eq] at hvs_u; exact hvs_u.2.2.2.2
            have hus_sr : inputStepsStronglyRegular (u1 :: us1) := by
              have hsr' : inputStepsStronglyRegular ι.steps := hsr
              rw [hss, hus_eq] at hsr'; exact hsr'.2.2
            have hno_c12 : ∀ s ∈ u1 :: us1, ∀ b' : Bool,
                ⟨extraVarExtIdx j e, b'⟩ ∉ s.side := fun s hs b' hsm => by
              obtain ⟨k1, hk1, hsk1⟩ := List.mem_iff_getElem.mp hs
              have hnv := stronglyRegular_pivot_not_in_later_side hv.2.2 hsr 0 (k1 + 1)
                (by rw [hss, hus_eq]; exact Nat.zero_lt_succ _)
                (by rw [hss, hus_eq]; exact Nat.succ_lt_succ hk1)
                (Nat.zero_lt_succ _)
              have hnv' : VarNotInClause u.pivot s.side := by
                simpa [hss, hus_eq, hsk1] using hnv
              exact hnv' ⟨extraVarExtIdx j e, b'⟩ hsm hu_piv.symm
            have hno_c34 : ∀ s ∈ u1 :: us1, ∀ b' : Bool,
                ⟨extraVarExtIdx j ⟨1 - e.1, by omega⟩, b'⟩ ∉ s.side := fun s hs b' hsm => by
              let e' : Fin 2 := ⟨1 - e.1, by omega⟩
              have hl0_targ : ⟨wVarExtIdx j ⟨0, by omega⟩, b0⟩ ∈ targ := by
                cases hb0 : b0 <;> simp [targ, wEqClauseExt, hb0]
              have hl1_targ : ⟨wVarExtIdx j ⟨1, by omega⟩, !b0⟩ ∈ targ := by
                cases hb0 : b0 <;> simp [targ, wEqClauseExt, hb0]
              have hl0_u : ⟨wVarExtIdx j ⟨0, by omega⟩, b0⟩ ∈ u.conclusion :=
                (hu_concl_eq _).mpr hl0_targ
              have hl1_u : ⟨wVarExtIdx j ⟨1, by omega⟩, !b0⟩ ∈ u.conclusion :=
                (hu_concl_eq _).mpr hl1_targ
              have hs_ax' := hs_ax s (by rw [hss, hus_eq]; exact List.mem_cons_of_mem u hs)
              have hs_eq := h_extra_uniq s.side e' b' hs_ax' hsm
              have hopp_s : litNeg ⟨wVarExtIdx j ⟨0, by omega⟩, b0⟩ ∈ s.side ∧
                  litNeg ⟨wVarExtIdx j ⟨1, by omega⟩, !b0⟩ ∈ s.side := by
                rw [hs_eq]
                rcases e with ⟨_ | _ | _, he⟩
                · cases b' <;> simp [e', b0, C3, C4, c3S, c4S, instExtLit, litNeg]
                · cases b' <;> simp [e', b0, C1, C2, c1S, c2S, instExtLit, litNeg]
                · omega
              exact lemma_6_3_cur_vs_later hus_val hus_sr hl0_u hl1_u
                (fun h => by have hv0 := congrArg Fin.val (h_wVarExt_inj_q h); dsimp at hv0; omega)
                s hs hopp_s
            have hus_lm : inputStepsLastIsMerge u.conclusion (u1 :: us1) := by
              have := hlm; dsimp [InputDeriv.LastIsMerge] at this; rw [hss, hus_eq] at this; exact this
            have hT_u : AtMostOneWPol true j u.conclusion := fun l1 h1 l2 h2 =>
              atMostOneWPol_wEqClause j 0 (by omega) b0 true l1 ((hu_concl_eq l1).mp h1)
                l2 ((hu_concl_eq l2).mp h2)
            have hF_u : AtMostOneWPol false j u.conclusion := fun l1 h1 l2 h2 =>
              atMostOneWPol_wEqClause j 0 (by omega) b0 false l1 ((hu_concl_eq l1).mp h1)
                l2 ((hu_concl_eq l2).mp h2)
            have hus_w_ax : ∀ s ∈ u1 :: us1, ∃ q, ∃ hq : q + 1 < n, ∃ b',
                s.side = wEqClauseExt j q hq b' := fun s hs => by
              rcases hs_ax s (by rw [hss, hus_eq]; exact List.mem_cons_of_mem u hs) with
                hW | ⟨c_s, hcs, hEq⟩
              · exact hW
              · have hspec : specF2.clauses.all (fun cs =>
                    cs.any fun p => match p.1 with | .inr _ => true | _ => false) = true := by decide
                obtain ⟨p, hpm, hp_ex⟩ := List.any_eq_true.mp (List.all_eq_true.mp hspec c_s hcs)
                rcases p with ⟨pe, sg⟩
                cases pe with
                | inl _ => cases hp_ex
                | inr e_p =>
                    have hm_s : ⟨extraVarExtIdx j e_p, sg⟩ ∈ s.side := by
                      rw [hEq]; exact List.mem_map.mpr ⟨(.inr e_p, sg), hpm, rfl⟩
                    have h_or : e_p = e ∨ e_p = ⟨1 - e.1, by omega⟩ := by
                      rcases e with ⟨_ | _ | _, he⟩ <;> rcases e_p with ⟨_ | _ | _, hep⟩ <;>
                        first | (left; exact Fin.ext rfl) | (right; exact Fin.ext rfl) | omega
                    rcases h_or with rfl | rfl
                    · exact absurd hm_s (hno_c12 s hs sg)
                    · exact absurd hm_s (hno_c34 s hs sg)
            suffices hno_mg : ∀ (cur : Clause _) (ss : List (InputStep _)),
                inputStepsValid db cur ss →
                (∀ s ∈ ss, ∃ q, ∃ hq : q + 1 < n, ∃ b', s.side = wEqClauseExt j q hq b') →
                AtMostOneWPol true j cur → AtMostOneWPol false j cur →
                ¬ inputStepsLastIsMerge cur ss from
              hno_mg u.conclusion (u1 :: us1) hus_val hus_w_ax hT_u hF_u hus_lm
            intro cur ss
            induction ss generalizing cur with
            | nil => intro _ _ _ _ h; exact h
            | cons x xs ihx =>
                intro hvs hx_w hT hF hlm_x
                obtain ⟨q, hq, b', hx_eq⟩ := hx_w x List.mem_cons_self
                have hres_x := hvs.2.2.1
                have hpiv_x : ∃ qw : Fin n, x.pivot = wVarExtIdx j qw := by
                  have hx_pv : ∃ l ∈ x.side, l.var = x.pivot := by
                    rcases hres_x with hL | hR
                    · exact ⟨⟨x.pivot, false⟩, hL.2.1, rfl⟩
                    · exact ⟨⟨x.pivot, true⟩, hR.1, rfl⟩
                  obtain ⟨l, hl, hlv⟩ := hx_pv
                  rw [hx_eq] at hl
                  cases b' <;>
                  · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hl
                    rcases hl with rfl | rfl <;> exact ⟨_, hlv.symm⟩
                obtain ⟨qw, hqw⟩ := hpiv_x
                rw [hqw] at hres_x
                have hxsT : AtMostOneWPol true j x.side := by
                  rw [hx_eq]; exact atMostOneWPol_wEqClause j q hq b' true
                have hxsF : AtMostOneWPol false j x.side := by
                  rw [hx_eq]; exact atMostOneWPol_wEqClause j q hq b' false
                obtain ⟨hcT, hcF, hnom⟩ := atMostOneWPol_resolve_w hres_x hT hF hxsT hxsF
                cases xs with
                | nil =>
                    obtain ⟨l, h1, h2, hnt, hnf⟩ := hlm_x
                    rw [hqw] at hnt hnf
                    have hl_w : ∃ q', l.var = wVarExtIdx j q' := by
                      rw [hx_eq] at h2
                      cases b' <;>
                      · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at h2
                        rcases h2 with rfl | rfl <;> exact ⟨_, rfl⟩
                    exact hnom l h1 h2 hl_w hnt hnf
                | cons x' xs' =>
                    exact ihx x.conclusion hvs.2.2.2.2
                      (fun s hs => hx_w s (List.mem_cons_of_mem _ hs)) hcT hcF hlm_x
      subst hus_nil
      have hfin_u : ι.final = u.conclusion := by dsimp [InputDeriv.final]; rw [hss]; rfl
      refine ⟨targ, ext_wEqClause_mem specF2 hk hm (by omega) (by omega) j 0 (by omega) b0,
        extChainCNF_isNonTaut specF2 k m n hk hm (by omega) (by omega) false
          (ext_wEqClause_mem specF2 hk hm (by omega) (by omega) j 0 (by omega) b0), ?_⟩
      rwa [hfin_u]

/-- **`Proposition 6.5` (`[VLFK23]`):** On `FormulaF2 (60 * ceilLog2Exact n) n n` (`4 ≤ n`),
both `RML` and `LRMA` admit `O(n log n)` refutations while every `LRML` strong refutation
requires `Ω(n^2 log n)` steps. -/
theorem proposition_6_5_rml_lrma_vs_lrml (n : Nat) (hn : 4 ≤ n) :
    let l := 60 * ceilLog2Exact n
    let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
    let F := FormulaF2 l n n hl (by omega) hn
    (∃ π_rml : RMLRefutation F, π_rml.deriv.size = 2 * l * (2 * n - 3) + 4 * n * l - 1) ∧
    (∃ π_lrma : LRMAStrongRefutation F,
      π_lrma.deriv.size = 2 * l * (n - 1) + 4 * n * l - 1) ∧
    (∀ π_lrml : LRMLStrongRefutation F,
      15 * n * (n - 3) * ceilLog2Exact n ≤ 16 * π_lrml.deriv.size) := by
  intro l hl F
  have hle : 1 ≤ ceilLog2Exact n := one_le_ceilLog2Exact (by omega : 2 ≤ n)
  have hmkt : 2 ≤ n * l := by
    have h60 : 60 ≤ l := by omega
    calc 2 ≤ 4 * 60 := by omega
      _ ≤ n * l := Nat.mul_le_mul hn h60
  refine ⟨lemma_6_6_f2_rml hl (by omega) hn hmkt,
    lemma_6_7_f2_lrma hl (by omega) hn hmkt, fun π_lrml => ?_⟩
  have hne_cnf : ∀ a ∈ F, a ≠ [] := fun _ ha =>
    ext_wAxiom_nonempty_f specF2 hl (by omega) (by omega) (by omega) ha
  have hno_nil : ∀ (db : List (Clause (extNumVars l n n false 2)))
      (ι : InputDeriv (extNumVars l n n false 2)),
      ι.ValidFrom db →
      (∀ c ∈ ι.top :: ι.steps.map InputStep.side,
        c ∈ F ∧ isWClauseBool isWExtVar c = true) →
      ι.final = [] → False := fun _ ι hv_w hall_w hfin => by
    have hev := ext_wDeriv_eval_const specF2 hl (by omega) (by omega) (by omega) hmkt
      true hv_w hall_w
    rw [hfin] at hev; cases hev
  obtain ⟨bs', hne', hv', hnil', hsum', hno_w'⟩ :=
    elimSetEqWBlocks_lrml isWExtVar hne_cnf hno_nil
      (fun _ _ hsub hv_w hsr hlm _ hall_w =>
        lemma_6_8_f2_lrml_wBlock_in_cnf hl (by omega) hn hmkt hv_w hsr hlm hall_w)
      π_lrml.deriv.blocks F π_lrml.nonempty (fun _ hc _ => hc) π_lrml.valid π_lrml.refuted
  let noWPred : List (Clause (extNumVars l n n false 2)) →
      InputDeriv (extNumVars l n n false 2) → Prop :=
    fun db ι => LRMLAdmissible db ι ∧
      ¬ (isWClauseBool isWExtVar ι.top = true ∧
        ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
          c ∈ F ∧ isWClauseBool isWExtVar c = true)
  have hnoW_valid : inputStructBlocksValid noWPred F bs' := by
    have hgen : ∀ (db0 : List (Clause (extNumVars l n n false 2)))
        (bs0 : List (InputDeriv (extNumVars l n n false 2))),
        inputStructBlocksValid LRMLAdmissible db0 bs0 →
        (∀ db1 ι1, ι1 ∈ bs0 → ι1.ValidFrom db1 → LRMLAdmissible db1 ι1 →
          isWClauseBool isWExtVar ι1.top = true →
          (∀ c ∈ ι1.top :: ι1.steps.map InputStep.side,
            c ∈ F ∧ isWClauseBool isWExtVar c = true) → False) →
        inputStructBlocksValid noWPred db0 bs0 := by
      intro db0 bs0
      induction bs0 generalizing db0 with
      | nil => intro h _; exact h
      | cons b bs ih =>
          intro hvb hno
          cases bs with
          | nil => exact hvb
          | cons b2 bs2 =>
              refine ⟨hvb.1, ⟨hvb.2.1, fun ⟨htop, hall⟩ =>
                hno db0 b List.mem_cons_self hvb.1 hvb.2.1 htop hall⟩,
                ih (db0 ++ [b.final]) hvb.2.2 (fun db1 ι1 hm1 =>
                  hno db1 ι1 (List.mem_cons_of_mem _ hm1))⟩
    exact hgen F bs' hv' hno_w'
  obtain ⟨π', hcnt, hnoW⟩ := inputStructRefutation_to_exactGeneralRMADAG_noWReuse isWExtVar
    (fun _ _ _ h => inputDeriv_hasMerge_of_lastIsMerge h.1.2)
    (fun _ _ _ _ hadm htop hall_w => False.elim (hadm.2 ⟨htop, hall_w⟩))
    ⟨⟨bs'⟩, hne', hnoW_valid, hnil'⟩
  have hlow := theorem_6_ext_exactGeneralRMADAG_lower_bound specF2 (by omega) (by omega)
    (by omega : 1 ≤ 2) (by omega : 2 ≤ n) (le_pow_ceilLog2Exact n) π' hnoW
  have hsub : (n - 1 - 2) = n - 3 := by omega
  rw [hsub] at hlow
  have hle_sz : exactDAGResolveCount π' ≤ π_lrml.deriv.size := by
    calc exactDAGResolveCount π' ≤ (bs'.map InputDeriv.len).sum := hcnt
      _ ≤ (π_lrml.deriv.blocks.map InputDeriv.len).sum := hsum'
      _ = π_lrml.deriv.size := rfl
  exact Nat.le_trans hlow (Nat.mul_le_mul_left 16 hle_sz)

/-! ## Section 2: `Proposition 6.9` (`LRML` `O(n log n)` vs `REL` `Ω(n^2 log n)` on `FormulaF3`) -/

/-- Extra `W`-clause specification for **`FormulaF3`** (`[VLFK23, Section 6.3]`):
`(C1) = [¬w0, ¬w1, +w2]`, `(C2) = [+w0, +w1, ¬w2]`, with `0` extra variables (`minQ = 3`). -/
def specF3 : ExtSpec 0 3 where
  clauses :=
    [[(.inl 0, false), (.inl 1, false), (.inl 2, true)],
     [(.inl 0, true), (.inl 1, true), (.inl 2, false)]]
  nonempty := by decide
  nonTaut := by decide
  clausesNodup := by decide
  trueAssign := Fin.elim0
  falseAssign := Fin.elim0
  extraDistinct := by decide
  trueSat := by decide
  falseSat := by decide
  adjFlip := Fin.elim0
  adjPosNeg := by decide

/-- Separating formula family **`FormulaF3`** (`[VLFK23, Section 6.3]`) separating `LRML`
(`O(n log n)`) from `REL` (`Ω(n^2 log n)`). -/
abbrev FormulaF3 (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 5 ≤ n) :
    CNF (extNumVars k m n false 0) :=
  ExtChainCNF specF3 k m n hk hm (by omega) (by omega) false

/-- **`Lemma 6.10` (`[VLFK23]`):** From `FormulaF3`, `LRML` derives the `2 * k` cross-block
bridge clauses `[±w_{j, 0}, ∓w_{j, n-1}]` in `2 * k * (n - 2)` steps, yielding an `LRML` strong
refutation of size `2 * k * (n - 2) + 4 * m * k - 1`. -/
theorem lemma_6_10_f3_lrml {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 5 ≤ n)
    (hmkt : 2 ≤ m * k) :
    ∃ π : LRMLStrongRefutation (FormulaF3 k m n hk hm hn),
      π.deriv.size = 2 * k * (n - 2) + 4 * m * k - 1 := by
  let F := FormulaF3 k m n hk hm hn
  let mkBridge : ∀ (j : Fin k) (b : Bool)
      (db0 : List (Clause (extNumVars k m n false 0))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ ι : InputDeriv (extNumVars k m n false 0),
        ι.ValidFrom db0 ∧ ι.IsStronglyRegular ∧ ι.LastIsMerge ∧ ι.len = n - 2 ∧
        ι.final = [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] := by
    intro j b db0 hF0
    let w0 : Fin (extNumVars k m n false 0) := wVarExtIdx j ⟨0, by omega⟩
    let w1 : Fin (extNumVars k m n false 0) := wVarExtIdx j ⟨1, by omega⟩
    let w2 : Fin (extNumVars k m n false 0) := wVarExtIdx j ⟨2, by omega⟩
    let wn1 : Fin (extNumVars k m n false 0) := wVarExtIdx j ⟨n - 1, by omega⟩
    have hw_inj : ∀ a c : Fin n, a ≠ c → wVarExtIdx (k := k) (m := m) (n := n)
        (hasTail := false) (extra := 0) j a ≠ wVarExtIdx j c := fun a c hne h =>
      hne (h_wVarExt_inj_q h)
    have hw01 : w0 ≠ w1 := hw_inj _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    have hw0n1 : w0 ≠ wn1 := hw_inj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hw1n1 : w1 ≠ wn1 := hw_inj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    let C0 : Clause (extNumVars k m n false 0) := [⟨w0, b⟩, ⟨w1, b⟩, ⟨w2, !b⟩]
    have hC0_F : C0 ∈ F := by
      cases b with
      | false =>
          let c1S : List (Sum (Fin 3) (Fin 0) × Bool) :=
            [(.inl 0, false), (.inl 1, false), (.inl 2, true)]
          simpa [C0, c1S, instExtLit, w0, w1, w2] using
            ext_extraClause_mem specF3 hk hm (by omega : 2 ≤ n) (by omega : 3 ≤ n) j
              (c_s := c1S) List.mem_cons_self
      | true =>
          let c2S : List (Sum (Fin 3) (Fin 0) × Bool) :=
            [(.inl 0, true), (.inl 1, true), (.inl 2, false)]
          simpa [C0, c2S, instExtLit, w0, w1, w2] using
            ext_extraClause_mem specF3 hk hm (by omega : 2 ≤ n) (by omega : 3 ≤ n) j
              (c_s := c2S) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hnt_C0 : IsNonTaut C0 :=
      extChainCNF_isNonTaut specF3 k m n hk hm (by omega) (by omega) false hC0_F
    let G : Clause (extNumVars k m n false 0) := [⟨w0, b⟩, ⟨w1, b⟩]
    have hnt_G : IsNonTaut G := fun ⟨lt, h1, h2⟩ => by
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · cases b <;> cases congrArg Lit.sign h2
      · exact hw01 (congrArg Lit.var h2)
      · exact hw01 (congrArg Lit.var h2).symm
      · cases b <;> cases congrArg Lit.sign h2
    have hG_disj : ∀ lt ∈ G, ∀ q : Nat, ∀ hq : q < n, 2 ≤ q → q ≤ 2 + (n - 3) →
        lt.var ≠ wVarExtIdx j ⟨q, hq⟩ := fun lt hlt q hq hq2 _ heq => by
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hlt
      rcases hlt with rfl | rfl <;>
      · have hv := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hv; omega
    obtain ⟨ss1, hv1, hlen1, hfin1, hsr1, hpivs1⟩ :=
      ext_wChainSteps_prepend specF3 hk hm (by omega) (by omega) db0 hF0 j b G hnt_G
        2 (n - 3) (by omega) (by omega) hG_disj
    have hq_eq : (⟨2 + (n - 3), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    let mid : Clause (extNumVars k m n false 0) := [⟨w0, b⟩, ⟨w1, b⟩, ⟨wn1, !b⟩]
    have hC0_eq : C0 = G ++ [⟨w2, !b⟩] := rfl
    have hfin1' : (ss1.getLast?.map InputStep.conclusion).getD C0 = mid := by
      rw [hC0_eq]; simpa [mid, G, hq_eq] using hfin1
    let side0 := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 0)
      j 0 (by omega) b
    have hside0_F : side0 ∈ F :=
      ext_wEqClause_mem specF3 hk hm (by omega) (by omega) j 0 (by omega) b
    have hside0_nt : IsNonTaut side0 :=
      extChainCNF_isNonTaut specF3 k m n hk hm (by omega) (by omega) false hside0_F
    let out : Clause (extNumVars k m n false 0) := [⟨w0, b⟩, ⟨wn1, !b⟩]
    have hnt_out : IsNonTaut out :=
      h_isNonTaut_wBridge j 0 (n - 1) (by omega) (by omega) (by omega) b (!b)
    have hres_last : IsExactResolveEither mid side0 w1 out := by
      have hord : ∀ b0 : Bool, b = b0 → IsExactResolveEither
          ([⟨w0, b0⟩, ⟨w1, b0⟩, ⟨wn1, !b0⟩] : Clause _)
          (wEqClauseExt j 0 (by omega) b0) w1 ([⟨w0, b0⟩, ⟨wn1, !b0⟩] : Clause _) := by
        intro b0 _
        cases b0 with
        | false =>
            refine Or.inr ⟨List.mem_cons_of_mem _ List.mem_cons_self,
              List.mem_cons_of_mem _ List.mem_cons_self, fun lt => ?_⟩
            simp only [wEqClauseExt, Bool.not_false, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | rfl)
              · exact Or.inl ⟨Or.inl rfl, fun h => hw01 (congrArg Lit.var h)⟩
              · exact Or.inr ⟨Or.inr (Or.inr rfl), fun h => hw1n1 (congrArg Lit.var h).symm⟩
            · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
                first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
        | true =>
            refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self,
              List.mem_cons_of_mem _ List.mem_cons_self, fun lt => ?_⟩
            simp only [wEqClauseExt, Bool.not_true, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | rfl)
              · exact Or.inl ⟨Or.inl rfl, fun h => hw01 (congrArg Lit.var h)⟩
              · exact Or.inl ⟨Or.inr (Or.inr rfl), fun h => hw1n1 (congrArg Lit.var h).symm⟩
            · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
                first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
      exact hord b rfl
    have hmg_last : IsMergePremises mid side0 w1 := by
      refine ⟨⟨w0, b⟩, List.mem_cons_self, ?_, fun h => hw01 (congrArg Lit.var h),
        fun h => hw01 (congrArg Lit.var h)⟩
      cases b <;> simp [side0, wEqClauseExt, w0]
    let stLast : InputStep (extNumVars k m n false 0) := ⟨side0, w1, out⟩
    have hv_all : inputStepsValid db0 C0 (ss1 ++ [stLast]) := by
      refine inputStepsValid_append (by rw [hC0_eq]; exact hv1) ?_
      rw [hfin1']; exact ⟨hF0 _ hside0_F, hside0_nt, hres_last, hnt_out, trivial⟩
    have hsr_all : inputStepsStronglyRegular (ss1 ++ [stLast]) := by
      have hst_nc : VarNotInClause stLast.pivot stLast.conclusion := fun lt hlt heq => by
        simp only [stLast, out, List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact hw01 heq
        · exact hw1n1 heq.symm
      have hstep_app : ∀ {us : List (InputStep (extNumVars k m n false 0))},
          inputStepsStronglyRegular us →
          (∀ s ∈ us, ∃ q, ∃ _ : 2 ≤ q, ∃ _ : q < 2 + (n - 3), s.pivot = wVarExtIdx j ⟨q, by omega⟩) →
          inputStepsStronglyRegular (us ++ [stLast]) := by
        intro us hsru hpu
        induction us with
        | nil => exact ⟨hst_nc, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
        | cons u us' ihu =>
            simp only [List.cons_append, inputStepsStronglyRegular] at hsru ⊢
            refine ⟨hsru.1, fun s' hs' => ?_,
              ihu hsru.2.2 (fun s1 hs1 => hpu s1 (List.mem_cons_of_mem _ hs1))⟩
            rcases List.mem_append.mp hs' with h1 | h2
            · exact hsru.2.1 s' h1
            · obtain rfl := List.mem_singleton.mp h2
              obtain ⟨q0, hqa, hqb, hp0⟩ := hpu u List.mem_cons_self
              intro lt hlt heq
              rw [hp0] at heq
              simp only [stLast, out, List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl <;>
              · have hvq := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hvq; omega
      exact hstep_app hsr1 hpivs1
    have hlm_all : inputStepsLastIsMerge C0 (ss1 ++ [stLast]) := by
      refine conseq_lastIsMerge_app_s C0 ss1 stLast ?_
      rw [hfin1']; exact hmg_last
    refine ⟨⟨C0, ss1 ++ [stLast]⟩, ⟨hF0 _ hC0_F, hnt_C0, hv_all⟩, hsr_all, hlm_all, ?_, ?_⟩
    · dsimp only [InputDeriv.len]
      simp only [List.length_append, List.length_cons, List.length_nil, hlen1]
      omega
    · dsimp only [InputDeriv.final]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
  have hacc : ∀ (ps : List (Fin k × Bool)) (db0 : List (Clause (extNumVars k m n false 0))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ bsW : List (InputDeriv (extNumVars k m n false 0)),
        inputStructBlocksValid (fun _ _ => True) db0 bsW ∧
        (∀ db' ι, ι ∈ bsW → ι.ValidFrom db' → LRMLAdmissible db' ι) ∧
        (∀ ι ∈ bsW, ι.IsStronglyRegular) ∧
        (bsW.map InputDeriv.len).sum = ps.length * (n - 2) ∧
        ∀ p ∈ ps, ([⟨wVarExtIdx p.1 ⟨0, by omega⟩, p.2⟩,
          ⟨wVarExtIdx p.1 ⟨n - 1, by omega⟩, !p.2⟩] : Clause _) ∈ execBlocksDB db0 bsW := by
    intro ps
    induction ps with
    | nil =>
        intro db0 _
        exact ⟨[], trivial, fun _ _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h), by simp,
          fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons p ps ih =>
        intro db0 hF0
        obtain ⟨ι, hv_ι, hsr_ι, hlm_ι, hl_ι, hf_ι⟩ := mkBridge p.1 p.2 db0 hF0
        obtain ⟨bs, hbs_v, hbs_adm, hbs_sr, hbs_len, hbs_cov⟩ :=
          ih (db0 ++ [ι.final]) (fun c hc => List.mem_append_left _ (hF0 c hc))
        have hv_cons : inputStructBlocksValid (fun _ _ => True) db0 (ι :: bs) := by
          cases bs with
          | nil => exact hv_ι
          | cons b0 bs0 => exact ⟨hv_ι, trivial, hbs_v⟩
        refine ⟨ι :: bs, hv_cons, fun db' ι' hi hv' => ?_, fun ι' hi => ?_, ?_, fun p' hp' => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact ⟨hsr_ι, hlm_ι⟩
          · exact hbs_adm db' ι' hi' hv'
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact hsr_ι
          · exact hbs_sr ι' hi'
        · simp only [List.map_cons, List.sum_cons, List.length_cons, hl_ι, hbs_len]
          simp only [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · refine mem_execBlocksDB_of_mem bs ?_
            rw [hf_ι]; exact List.mem_append_right _ List.mem_cons_self
          · exact hbs_cov p' hp''
  let pairs := (List.finRange k).flatMap (fun j => [(j, true), (j, false)])
  obtain ⟨bsW, hW_val, hW_adm, hW_sr, hW_len, hW_cov⟩ := hacc pairs F (fun _ hc => hc)
  have hcov_all : ∀ (j : Fin k) (b : Bool),
      ([⟨wVarExtIdx j ⟨0, by omega⟩, b⟩,
        ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause _) ∈ execBlocksDB F bsW :=
    fun j b => hW_cov (j, b) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by cases b <;> simp⟩)
  obtain ⟨bsAll, hne, hvAll, hsrRest, hnilAll, hsumAll⟩ :=
    finishExtChainFromWBridges specF3 hk hm (by omega) (by omega) hmkt LRMLAdmissible
      (fun _ _ h => h) bsW hW_val hW_adm hcov_all
  refine ⟨⟨⟨bsAll⟩, hne, hvAll, fun ι hi => ?_, hnilAll⟩, ?_⟩
  · by_cases hmem : ι ∈ bsW
    · exact hW_sr ι hmem
    · exact hsrRest ι hi hmem
  · have hplen : pairs.length = 2 * k := by
      dsimp [pairs]; simp [List.length_flatMap, List.length_finRange, Nat.mul_comm]
    dsimp only [InputStructDeriv.size]
    rw [hsumAll, hW_len, hplen]

/-- **`Lemma 6.11` (`[VLFK23]`):** From `FormulaF3`, **NO** valid `REL` derivation uses only
`W`-clauses, because any valid `W`-only derivation yields a clause containing both a positive and
a negative `W`-literal in the same block, which is `UPAbsorbed` by the block's equivalence chain
and hence not `1`-empowering. -/
theorem lemma_6_11_f3_rel_noWBlock {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 5 ≤ n)
    (hmkt : 2 ≤ m * k) {db : List (Clause (extNumVars k m n false 0))}
    (hsub : ∀ c ∈ FormulaF3 k m n hk hm hn, IsNonTaut c → c ∈ db)
    {ι : InputDeriv (extNumVars k m n false 0)}
    (hv : ι.ValidFrom db) (hrel : RELAdmissible db ι)
    (hall : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      c ∈ FormulaF3 k m n hk hm hn ∧ isWClauseBool isWExtVar c = true) : False := by
  obtain ⟨j, htop_ax, hs_ax, _⟩ :=
    ext_wDeriv_singleBlock specF3 hk hm (by omega) (by omega) hmkt hv hall
  have hax_onlyW : ∀ {c : Clause (extNumVars k m n false 0)},
      IsBlockWAxiom specF3 (by omega : 3 ≤ n) j c →
      ∀ lt ∈ c, ∃ q : Fin n, lt.var = wVarExtIdx j q := by
    intro c hax lt hlt
    rcases hax with ⟨q, hq, b, rfl⟩ | ⟨c_s, _, rfl⟩
    · cases b <;>
      · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl <;> exact ⟨_, rfl⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
      rcases p with ⟨pe, _⟩
      cases pe with
      | inl q => exact ⟨⟨q.1, by omega⟩, rfl⟩
      | inr e => exact Fin.elim0 e
  have hall_w : ∀ lt ∈ ι.final, ∃ q : Fin n, lt.var = wVarExtIdx j q := by
    have hinv : ∀ (cur : Clause (extNumVars k m n false 0))
        (ss : List (InputStep (extNumVars k m n false 0))),
        inputStepsValid db cur ss →
        (∀ lt ∈ cur, ∃ q : Fin n, lt.var = wVarExtIdx j q) →
        (∀ s ∈ ss, ∀ lt ∈ s.side, ∃ q : Fin n, lt.var = wVarExtIdx j q) →
        ∀ lt ∈ (ss.getLast?.map InputStep.conclusion).getD cur,
          ∃ q : Fin n, lt.var = wVarExtIdx j q := by
      intro cur ss
      induction ss generalizing cur with
      | nil => intro _ hcur _; exact hcur
      | cons s ss' ih =>
          intro hvs hcur hsides
          have hconcl : ∀ lt ∈ s.conclusion, ∃ q : Fin n, lt.var = wVarExtIdx j q := by
            intro lt hlt
            rcases hvs.2.2.1 with hL | hR
            · rcases (hL.2.2 lt).mp hlt with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact hcur lt h1
              · exact hsides s List.mem_cons_self lt h2
            · rcases (hR.2.2 lt).mp hlt with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact hsides s List.mem_cons_self lt h1
              · exact hcur lt h2
          have hres := ih s.conclusion hvs.2.2.2.2 hconcl
            (fun s' hs' => hsides s' (List.mem_cons_of_mem _ hs'))
          cases ss' with
          | nil => exact hres
          | cons a as =>
              have hcons : ((s :: a :: as).getLast?.map InputStep.conclusion).getD cur =
                  ((a :: as).getLast?.map InputStep.conclusion).getD s.conclusion := by
                simp only [List.getLast?_cons_cons]; rfl
              rw [hcons]; exact hres
    have hfin_eq : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
      dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
    rw [← hfin_eq]
    exact hinv ι.top ι.steps hv.2.2 (hax_onlyW htop_ax)
      (fun s hs => hax_onlyW (hs_ax s hs))
  have ha_w : ∀ (wBool : Bool) (q : Fin n),
      (let off := ((wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 0) j q).1 -
        xVarCount k m false) % (n + 0)
      if _h : off < n then wBool
      else if h2 : off - n < 0 then
        if wBool then specF3.trueAssign ⟨off - n, h2⟩
        else specF3.falseAssign ⟨off - n, h2⟩
      else false) = wBool := by
    intro wBool q
    dsimp only
    have h1 : (wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 0) j q).1 -
        xVarCount k m false = q.1 + j.1 * (n + 0) := by
      dsimp only [wVarExtIdx]; omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q.1 < n + 0)]
    simp [q.2]
  have has_pos : ∃ pPos ∈ ι.final, pPos.sign = true := by
    have hev := ext_wDeriv_eval_const specF3 hk hm (by omega) (by omega) hmkt true hv hall
    obtain ⟨lt, hlt, hlt_t⟩ := List.any_eq_true.mp hev
    obtain ⟨q, hqv⟩ := hall_w lt hlt
    refine ⟨lt, hlt, ?_⟩
    dsimp only [Lit.eval] at hlt_t
    rw [hqv] at hlt_t
    have hval := ha_w true q
    dsimp only at hlt_t hval
    rw [hval] at hlt_t
    cases hs : lt.sign <;> simp [hs] at hlt_t; rfl
  have has_neg : ∃ pNeg ∈ ι.final, pNeg.sign = false := by
    have hev := ext_wDeriv_eval_const specF3 hk hm (by omega) (by omega) hmkt false hv hall
    obtain ⟨lt, hlt, hlt_t⟩ := List.any_eq_true.mp hev
    obtain ⟨q, hqv⟩ := hall_w lt hlt
    refine ⟨lt, hlt, ?_⟩
    dsimp only [Lit.eval] at hlt_t
    rw [hqv] at hlt_t
    have hval := ha_w false q
    dsimp only at hlt_t hval
    rw [hval] at hlt_t
    cases hs : lt.sign <;> simp [hs] at hlt_t; rfl
  obtain ⟨pPos, hpPos_m, hpPos_s⟩ := has_pos
  obtain ⟨pNeg, hpNeg_m, hpNeg_s⟩ := has_neg
  obtain ⟨qPos, hqPos_v⟩ := hall_w pPos hpPos_m
  obtain ⟨qNeg, hqNeg_v⟩ := hall_w pNeg hpNeg_m
  have hwEq_db : ∀ (q : Nat) (hq : q + 1 < n) (b : Bool),
      wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 0) j q hq b ∈ db :=
    fun q hq b =>
      let cF := ext_wEqClause_mem specF3 hk hm (by omega) (by omega) j q hq b
      hsub _ cF (extChainCNF_isNonTaut specF3 k m n hk hm (by omega) (by omega) false cF)
  have hchain_eq : ∀ {ρ : PartialAssign (extNumVars k m n false 0)},
      IsUPQuiescentAssign db ρ →
      ∀ (q₁ q₂ : Fin n) (b : Bool),
        ρ (wVarExtIdx j q₁) = some b → ρ (wVarExtIdx j q₂) = some b := by
    intro ρ hq_up
    have hstep_fwd : ∀ (q : Nat) (hq : q + 1 < n) (b : Bool),
        ρ (wVarExtIdx j ⟨q, by omega⟩) = some b →
        ρ (wVarExtIdx j ⟨q + 1, hq⟩) = some b := by
      intro q hq b hq_val
      let c := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 0) j q hq (!b)
      have hc := hwEq_db q hq (!b)
      have hw_ne : wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := 0)
          j ⟨q, by omega⟩ ≠ wVarExtIdx j ⟨q + 1, hq⟩ := fun h => by
        have := congrArg Fin.val (h_wVarExt_inj_q h); dsimp at this; omega
      have hc_l1 : ⟨wVarExtIdx j ⟨q, by omega⟩, !b⟩ ∈ c := by
        cases b <;> simp [c, wEqClauseExt]
      have hc_l2 : ⟨wVarExtIdx j ⟨q + 1, hq⟩, b⟩ ∈ c := by
        cases b <;> simp [c, wEqClauseExt]
      cases hnext : ρ (wVarExtIdx j ⟨q + 1, hq⟩) with
      | none =>
          obtain ⟨p, hp, hpne, hpnf⟩ := hq_up.2 c hc ⟨wVarExtIdx j ⟨q + 1, hq⟩, b⟩ hc_l2 hnext
          have hp_eq : p = ⟨wVarExtIdx j ⟨q, by omega⟩, !b⟩ := by
            cases b <;>
            · simp only [c, wEqClauseExt, Bool.not_false, Bool.not_true, List.mem_cons,
                List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · rfl
              · exact absurd rfl hpne
          rw [hp_eq] at hpnf
          simp only [Lit.falsifiedBy, Bool.not_not, hq_val, beq_self_eq_true] at hpnf
          cases hpnf
      | some b' =>
          cases hb' : (b' == b) with
          | true => simp [beq_iff_eq.mp hb']
          | false =>
              have hf := hq_up.1 c hc
              have hb'eq : b' = !b := by
                cases b <;> cases b' <;> first | rfl | exact False.elim (by cases hb')
              have hcf : c.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c).mpr fun p hp => by
                cases b <;>
                · simp only [c, wEqClauseExt, Bool.not_false, Bool.not_true, List.mem_cons,
                    List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl <;>
                    simp [hq_val, hnext, hb'eq]
              rw [hcf] at hf; cases hf
    have hstep_bwd : ∀ (q : Nat) (hq : q + 1 < n) (b : Bool),
        ρ (wVarExtIdx j ⟨q + 1, hq⟩) = some b →
        ρ (wVarExtIdx j ⟨q, by omega⟩) = some b := by
      intro q hq b hq_val
      let c := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 0) j q hq b
      have hc := hwEq_db q hq b
      have hc_l1 : ⟨wVarExtIdx j ⟨q, by omega⟩, b⟩ ∈ c := by
        cases b <;> simp [c, wEqClauseExt]
      have hc_l2 : ⟨wVarExtIdx j ⟨q + 1, hq⟩, !b⟩ ∈ c := by
        cases b <;> simp [c, wEqClauseExt]
      cases hprev : ρ (wVarExtIdx j ⟨q, by omega⟩) with
      | none =>
          obtain ⟨p, hp, hpne, hpnf⟩ := hq_up.2 c hc ⟨wVarExtIdx j ⟨q, by omega⟩, b⟩ hc_l1 hprev
          have hp_eq : p = ⟨wVarExtIdx j ⟨q + 1, hq⟩, !b⟩ := by
            cases b <;>
            · simp only [c, wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact absurd rfl hpne
              · rfl
          rw [hp_eq] at hpnf
          simp only [Lit.falsifiedBy, Bool.not_not, hq_val, beq_self_eq_true] at hpnf
          cases hpnf
      | some b' =>
          cases hb' : (b' == b) with
          | true => simp [beq_iff_eq.mp hb']
          | false =>
              have hf := hq_up.1 c hc
              have hb'eq : b' = !b := by
                cases b <;> cases b' <;> first | rfl | exact False.elim (by cases hb')
              have hcf : c.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c).mpr fun p hp => by
                cases b <;>
                · simp only [c, wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl <;>
                    simp [hq_val, hprev, hb'eq]
              rw [hcf] at hf; cases hf
    have hadd : ∀ (d q : Nat) (hqd : q + d < n) (b : Bool),
        ρ (wVarExtIdx j ⟨q, by omega⟩) = some b →
        ρ (wVarExtIdx j ⟨q + d, hqd⟩) = some b := by
      intro d
      induction d with
      | zero => intro q _ b h; exact h
      | succ d' ih =>
          intro q hqd b h
          have h1 := ih q (by omega) b h
          exact hstep_fwd (q + d') (by omega) b h1
    have hsub_dn : ∀ (d q : Nat) (hq : q < n) (b : Bool),
        ρ (wVarExtIdx j ⟨q, hq⟩) = some b →
        ρ (wVarExtIdx j ⟨q - d, by omega⟩) = some b := by
      intro d
      induction d with
      | zero => intro q _ b h; exact h
      | succ d' ih =>
          intro q hq b h
          have h1 := ih q hq b h
          by_cases hz : q - d' = 0
          · have heq : (⟨q - (d' + 1), by omega⟩ : Fin n) = ⟨q - d', by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]; exact h1
          · have hlt : q - d' < n := by omega
            have h2 := hstep_bwd (q - (d' + 1)) (by omega) b
            have heq : (⟨q - (d' + 1) + 1, by omega⟩ : Fin n) = ⟨q - d', by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq] at h2
            exact h2 h1
    intro q₁ q₂ b hq1
    by_cases hle : q₁.1 ≤ q₂.1
    · have heq : q₂ = ⟨q₁.1 + (q₂.1 - q₁.1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hadd (q₂.1 - q₁.1) q₁.1 (by omega) b hq1
    · have heq : q₂ = ⟨q₁.1 - (q₁.1 - q₂.1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hsub_dn (q₁.1 - q₂.1) q₁.1 q₁.2 b hq1
  have hup_final : UPAbsorbed db ι.final := by
    refine ⟨fun ρ hq_up => ?_, fun lt hlt ρ hq_up hall_f => ?_⟩
    · cases hf : ι.final.falsifiedBy ρ with
      | false => rfl
      | true =>
          have hp := (Clause.falsifiedBy_iff ρ ι.final).mp hf pPos hpPos_m
          have hn' := (Clause.falsifiedBy_iff ρ ι.final).mp hf pNeg hpNeg_m
          rw [hqPos_v, hpPos_s] at hp
          rw [hqNeg_v, hpNeg_s] at hn'
          simp only [Bool.not_true, Bool.not_false] at hp hn'
          have h3 := hchain_eq hq_up qPos qNeg false hp
          rw [h3] at hn'; cases hn'
    · obtain ⟨q_lt, hq_lt⟩ := hall_w lt hlt
      cases hs_lt : lt.sign with
      | false =>
          have hne : pPos ≠ lt := fun heq => by
            have := congrArg Lit.sign heq; rw [hpPos_s, hs_lt] at this; cases this
          have hpf := hall_f pPos hpPos_m hne
          dsimp only [Lit.falsifiedBy] at hpf
          rw [hqPos_v, hpPos_s] at hpf
          have h1 := hchain_eq hq_up qPos q_lt false (beq_iff_eq.mp hpf)
          rw [hq_lt]; exact h1
      | true =>
          have hne : pNeg ≠ lt := fun heq => by
            have := congrArg Lit.sign heq; rw [hpNeg_s, hs_lt] at this; cases this
          have hnf := hall_f pNeg hpNeg_m hne
          dsimp only [Lit.falsifiedBy] at hnf
          rw [hqNeg_v, hpNeg_s] at hnf
          have h1 := hchain_eq hq_up qNeg q_lt true (beq_iff_eq.mp hnf)
          rw [hq_lt]; exact h1
  obtain ⟨l_emp, hl_emp, hemp⟩ := hrel
  exact ((upAbsorbed_iff_absorbed_and_not_empowering.mp hup_final).2 l_emp hl_emp) hemp

/-- **`Proposition 6.9` (`[VLFK23]`):** On `FormulaF3 (60 * ceilLog2Exact n) n n` (`5 ≤ n`),
`LRML` admits an `O(n log n)` strong refutation while every `REL` refutation requires
`Ω(n^2 log n)` steps. -/
theorem proposition_6_9_lrml_vs_rel (n : Nat) (hn : 5 ≤ n) :
    let l := 60 * ceilLog2Exact n
    let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
    let F := FormulaF3 l n n hl (by omega) hn
    (∃ π_lrml : LRMLStrongRefutation F, π_lrml.deriv.size = 2 * l * (n - 2) + 4 * n * l - 1) ∧
    (∀ π_rel : RELRefutation F,
      15 * n * (n - 4) * ceilLog2Exact n ≤ 16 * π_rel.deriv.size) := by
  intro l hl F
  have hle : 1 ≤ ceilLog2Exact n := one_le_ceilLog2Exact (by omega : 2 ≤ n)
  have hmkt : 2 ≤ n * l := by
    have h60 : 60 ≤ l := by omega
    calc 2 ≤ 5 * 60 := by omega
      _ ≤ n * l := Nat.mul_le_mul hn h60
  refine ⟨lemma_6_10_f3_lrml hl (by omega) hn hmkt, fun π_rel => ?_⟩
  obtain ⟨π', hcnt, hnoW⟩ := inputStructRefutation_to_exactGeneralRMADAG_noWReuse isWExtVar
    (fun _ _ hv hadm => empowering_deriv_hasMerge hv hadm.choose_spec.2)
    (fun _ _ hsub hv hadm _ hall =>
      False.elim (lemma_6_11_f3_rel_noWBlock hl (by omega) hn hmkt hsub hv hadm hall))
    π_rel
  have hlow := theorem_6_ext_exactGeneralRMADAG_lower_bound specF3 (by omega) (by omega)
    (by omega : 1 ≤ 3) (by omega : 3 ≤ n) (le_pow_ceilLog2Exact n) π' hnoW
  have hsub : (n - 1 - 3) = n - 4 := by omega
  rw [hsub] at hlow
  exact Nat.le_trans hlow (Nat.mul_le_mul_left 16 hcnt)

/-! ## Section 3: `[VLFK23-E7]` `Figure 1` Hierarchy Lattice & Inclusion Maps -/

/-- Zero-overhead `PSimulates` inclusion `RML → TreeMerge`. -/
theorem rml_p_simulates_treeMerge : PSimulates rmlSystem treeMergeSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨treeMergeToRML π, ?_⟩⟩
  dsimp only [rmlSystem, treeMergeSystem, treeMergeToRML]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `LRML → LREML`. -/
theorem lrml_p_simulates_lreml : PSimulates lrmlSystem lremlSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨lremlToLRML π, ?_⟩⟩
  dsimp only [lrmlSystem, lremlSystem, lremlToLRML]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `REL → LREML`. -/
theorem rel_p_simulates_lreml : PSimulates relSystem lremlSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨lremlToREL π, ?_⟩⟩
  dsimp only [relSystem, lremlSystem, lremlToREL, InputStructRefutation.deriv]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `RML → LRML`. -/
theorem rml_p_simulates_lrml : PSimulates rmlSystem lrmlSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨lrmlToRML π, ?_⟩⟩
  dsimp only [rmlSystem, lrmlSystem, lrmlToRML, inputStructRefutation_mono]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `LRMA → LRML`. -/
theorem lrma_p_simulates_lrml : PSimulates lrmaSystem lrmlSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨lrmlToLRMA π, ?_⟩⟩
  dsimp only [lrmaSystem, lrmlSystem, lrmlToLRMA]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `RMA → RML`. -/
theorem rma_p_simulates_rml : PSimulates rmaSystem rmlSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨rmlToRMA π, ?_⟩⟩
  dsimp only [rmaSystem, rmlSystem, rmlToRMA, inputStructRefutation_mono]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `RMA → LRMA`. -/
theorem rma_p_simulates_lrma : PSimulates rmaSystem lrmaSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨lrmaToRMA π, ?_⟩⟩
  dsimp only [rmaSystem, lrmaSystem, lrmaToRMA, inputStructRefutation_mono]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Zero-overhead `PSimulates` inclusion `RMA → REL`. -/
theorem rma_p_simulates_rel : PSimulates rmaSystem relSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨relToRMA π, ?_⟩⟩
  dsimp only [rmaSystem, relSystem, relToRMA, inputStructRefutation_mono]
  rw [Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

private theorem inputStructBlocksValid_to_rmlWeak {n : Nat} :
    ∀ (db : List (Clause n)) (bs : List (InputDeriv n)),
      inputStructBlocksValid RMLAdmissible db bs →
      rmlWeakBlocksValid db (bs.map (fun b => (⟨none, b⟩ : RMLWeakBlock n)))
  | _, [], _ => trivial
  | _, [_], hv => hv
  | db, b :: b2 :: bs2, hv =>
      ⟨hv.1, hv.2.1, inputStructBlocksValid_to_rmlWeak (db ++ [b.final]) (b2 :: bs2) hv.2.2⟩

/-- Zero-overhead embedding `RML → RMLWeak`. -/
def rmlToRMLWeak {n : Nat} {cnf : CNF n} (π : RMLRefutation cnf) : RMLWeakRefutation cnf where
  blocks := π.deriv.blocks.map (fun b => ⟨none, b⟩)
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  valid := inputStructBlocksValid_to_rmlWeak cnf π.deriv.blocks π.valid
  refuted := by
    have hmap_ne : π.deriv.blocks.map (fun b => (⟨none, b⟩ : RMLWeakBlock n)) ≠ [] :=
      fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    rw [List.getLast_map]
    exact π.refuted

/-- Zero-overhead `PSimulates` inclusion `RMLWeak → RML`. -/
theorem rmlWeak_p_simulates_rml : PSimulates rmlWeakSystem rmlSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨rmlToRMLWeak π, ?_⟩⟩
  dsimp only [rmlWeakSystem, RMLWeakRefutation.size, rmlToRMLWeak, rmlSystem, InputStructDeriv.size]
  have hsum : (π.deriv.blocks.map (fun b => (⟨none, b⟩ : RMLWeakBlock n))).map
      (fun b => b.deriv.len + if b.weakFrom?.isSome then 1 else 0) =
      π.deriv.blocks.map InputDeriv.len := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ => rfl
  rw [hsum, Nat.pow_one, Nat.one_mul]; simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- **`[VLFK23-E7]` Complete Merge Resolution Hierarchy Synthesis (`Figure 1`, SAT 2023):**
Unifies every verified edge of the Merge Resolution sub-system lattice:
1. Tree-like containment (`TreeRes ≤ TreeMerge ≤ RML ≤ RMA ≤ RMLWeak`);
2. Input-structured Merge Resolution inclusions (`LREML ≤ LRML, REL`, `LRML ≤ RML, LRMA`,
   `{RML, LRMA, REL} ≤ RMA`);
3. Linear-overhead Eager-UP `1UIP` CDCL embeddings into `LREML` (both trail-invariant and
   restart-based traces);
4. Full polynomial equivalence between `DAGRes` (`dagResSystem`) and all six merge subsystems
   (`LREML`, `LRML`, `LRMA`, `RML`, `REL`, `RMA`), explaining why all superpolynomial lower bounds
   for any merge resolution system apply cleanly only relative to **restricted input-structured
   size vs DAG resolution** and within the **`O(n log n)` vs `Ω(n^2 log n)`** sub-quadratic lattice;
5. Unconditional concrete `O(n log n)` vs `Ω(n^2 log n)` separations at every layer (`Theorem 5.1`,
   `Proposition 6.1`, `Proposition 6.5`, `Proposition 6.9`) plus weakening speedup (`Corollary 5.11`)
   and non-closure under restriction (`Corollary 5.12`). -/
theorem vlfk23_figure1_hierarchy_lattice :
    (PSimulates treeMergeSystem treeResSystem ∧
      PSimulates rmlSystem treeMergeSystem ∧
      PSimulates rmlWeakSystem rmlSystem ∧
      PSimulates lrmlSystem lremlSystem ∧
      PSimulates relSystem lremlSystem ∧
      PSimulates rmlSystem lrmlSystem ∧
      PSimulates lrmaSystem lrmlSystem ∧
      PSimulates rmaSystem rmlSystem ∧
      PSimulates rmaSystem lrmaSystem ∧
      PSimulates rmaSystem relSystem) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf),
        AlwaysEagerUPTrail { db := cnf, tr := [] } π.steps →
        UsesFirstUIPLearning { db := cnf, tr := [] } π.steps →
        ∃ π' : LREMLRefutation cnf, π'.deriv.size ≤ π.steps.length * n) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : CDCLRefutation cnf),
        EagerUPRestartTrace { db := cnf, tr := [] } π.steps →
        UsesFirstUIPLearning { db := cnf, tr := [] } π.steps →
        ∃ π' : LREMLRefutation cnf, π'.deriv.size ≤ π.steps.length * n)) ∧
    ((PSimulates lremlSystem dagResSystem ∧ PSimulates dagResSystem lremlSystem) ∧
      (PSimulates lrmlSystem dagResSystem ∧ PSimulates dagResSystem lrmlSystem) ∧
      (PSimulates lrmaSystem dagResSystem ∧ PSimulates dagResSystem lrmaSystem) ∧
      (PSimulates rmlSystem dagResSystem ∧ PSimulates dagResSystem rmlSystem) ∧
      (PSimulates relSystem dagResSystem ∧ PSimulates dagResSystem relSystem) ∧
      (PSimulates rmaSystem dagResSystem ∧ PSimulates dagResSystem rmaSystem)) ∧
    ((∀ n (hn : 2 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact hn; omega
        let F := FormulaF l n n hl (by omega) (by omega)
        (∃ π_dag : DAGResProof F, π_dag.size ≤ 4 * l * n + 6 * n * l + 2) ∧
        (∀ π_rma : RMARefutation F,
          15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π_rma.deriv.size)) ∧
      (∀ n (hn : 4 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let F := FormulaF1 l n n hl (by omega) hn
        (∃ π_rma : RMARefutation F, π_rma.deriv.size = 2 * l * n + 4 * n * l - 1) ∧
        (∀ π_lrma : LRMAStrongRefutation F,
          15 * n * (n - 3) * ceilLog2Exact n ≤ 16 * π_lrma.deriv.size)) ∧
      (∀ n (hn : 4 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let F := FormulaF2 l n n hl (by omega) hn
        (∃ π_rml : RMLRefutation F, π_rml.deriv.size = 2 * l * (2 * n - 3) + 4 * n * l - 1) ∧
        (∃ π_lrma : LRMAStrongRefutation F,
          π_lrma.deriv.size = 2 * l * (n - 1) + 4 * n * l - 1) ∧
        (∀ π_lrml : LRMLStrongRefutation F,
          15 * n * (n - 3) * ceilLog2Exact n ≤ 16 * π_lrml.deriv.size)) ∧
      (∀ n (hn : 5 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let F := FormulaF3 l n n hl (by omega) hn
        (∃ π_lrml : LRMLStrongRefutation F, π_lrml.deriv.size = 2 * l * (n - 2) + 4 * n * l - 1) ∧
        (∀ π_rel : RELRefutation F,
          15 * n * (n - 4) * ceilLog2Exact n ≤ 16 * π_rel.deriv.size)) ∧
      (∀ n (hn : 3 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let H := FormulaFAndNegZ l n n hl (by omega) (by omega)
        (∃ π_w : RMLWeakRefutation H, π_w.size ≤ 6 * l * n + 8 * n * l) ∧
        (∀ π_rma : RMARefutation H,
          15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π_rma.deriv.size)) ∧
      (∀ n (hn : 3 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let G := FormulaFOrZAndNegZ l n n hl (by omega) (by omega)
        (∃ π_rml : RMLRefutation G, π_rml.deriv.size = 2 * l * (n - 2) + 4 * n * l) ∧
        (G.filterMap (clauseRestrictBool (zFalseRestrict (chainNumVars l n n false))) =
          FormulaF l n n hl (by omega) (by omega)) ∧
        (∀ π_rma : RMARefutation (FormulaF l n n hl (by omega) (by omega)),
          15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π_rma.deriv.size))) := by
  refine ⟨⟨treeMerge_p_simulates_treeRes, rml_p_simulates_treeMerge, rmlWeak_p_simulates_rml,
      lrml_p_simulates_lreml, rel_p_simulates_lreml, rml_p_simulates_lrml, lrma_p_simulates_lrml,
      rma_p_simulates_rml, rma_p_simulates_lrma, rma_p_simulates_rel⟩,
    ⟨fun π heag h1uip => eagerUP_1UIP_cdcl_to_lreml π heag h1uip,
      fun π heag h1uip => eagerUP_restarts_1UIP_cdcl_to_lreml π heag h1uip⟩,
    ⟨⟨lreml_p_simulates_dagRes, dagRes_p_simulates_lreml⟩,
      ⟨lrml_p_simulates_dagRes, dagRes_p_simulates_lrml⟩,
      ⟨lrma_p_simulates_dagRes, dagRes_p_simulates_lrma⟩,
      ⟨rml_p_simulates_dagRes, dagRes_p_simulates_rml⟩,
      ⟨rel_p_simulates_dagRes, dagRes_p_simulates_rel⟩,
      ⟨rma_p_simulates_dagRes, dagRes_p_simulates_rma⟩⟩,
    ⟨fun n hn => ⟨(theorem_5_1_dagRes_vs_rma_separation n hn).2.2.1,
        (theorem_5_1_dagRes_vs_rma_separation n hn).2.2.2⟩,
      fun n hn => proposition_6_1_rma_vs_lrma n hn,
      fun n hn => proposition_6_5_rml_lrma_vs_lrml n hn,
      fun n hn => proposition_6_9_lrml_vs_rel n hn,
      fun n hn => ⟨(corollary_5_11_weakening_speedup n hn).2.2.1,
        (corollary_5_11_weakening_speedup n hn).2.2.2⟩,
      fun n hn => ⟨(corollary_5_12_not_closed_under_restriction n hn).2.2.1,
        (corollary_5_12_not_closed_under_restriction n hn).2.2.2.1,
        (corollary_5_12_not_closed_under_restriction n hn).2.2.2.2⟩⟩⟩

end PNP.MergeResolutionHierarchy
