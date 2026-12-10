/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GT24FormulaAssignmentsCore

/-!
# GT '24 Forced/Live Formulas, `Proposition 16`, & `Lemma 9` Shoenfield-to-Semantic Compilation

Formalizes the forced/live formula theory and Shoenfield-to-semantic proof compilation of
Svyatoslav Gryaznov and Navid Talebanfard, *"Bounded-Depth Frege Lower Bounds for Random 3-CNFs
via Deterministic Restrictions"* (`arXiv:2403.02275v3`,
`https://doi.org/10.48550/arXiv.2403.02275`), Sections 3.1, 3.3, 5, and 6:

1. **Forced/Live Formulas, `Corollary 32`, `Lemmas 18–19`, & `restrict_mono_absorb` (`Section 1`):**
   - Defines `IsForced`, `IsLive`, and `IsMinForced` with respect to an `(r, Δ, cNum / cDen)`-weakly
     expanding linear system `L`.
   - Proves `Corollary 32`, `Lemma 18(1)` (variable-restriction preservation), `Lemma 18(2)`
     (forced formula-restriction preservation), `Lemma 19(1, 2)` (minimally forced formulas satisfy
     Definition 7), and `restrict_mono_absorb` (`(X|μ₁)|μ₂ = X|μ₂` for `μ₁ ⊆ μ₂` with minimally
     forced `μ₁` and forced `μ₂`).

2. **Semantic Prefix Conjunctions & `Proposition 16` (`[GT24-E4]`) (`Section 1.2`):**
   - Derives `C^α` from `f2LinSysToCNF L` in `SemDeriv n 2 (|Ext_L(C.vars)|)` using binary prefix
     conjunctions so every step uses at most `2` premises (`c = 3` subsets per step).

3. **`Lemma 9` Shoenfield-to-Semantic Refutation Compiler (`Section 2`):**
   - Compiles any Shoenfield DAG refutation of `kcnfToBasisList F` restricted by a compatible
     variable assignment `ρ` and forced formula assignment `σ` into a `2`-premise, width-`≤ W`
     semantic refutation of `f2LinSysToCNF (L.restrict ρ)` ready for `Lemma 2` and `Lemma 14`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GT24ForcedSemanticCompilation

open PNP.FiniteSearch
open PNP.GeneralFregeRobustness
open PNP.GT24FregeUnificationAndShoenfield
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.GT24WeakExpanderClosureCore
open PNP.GT24FormulaAssignmentsCore
open PNP.GT24FormulaAssignmentsCore.MergedForm

/-! ## Section 3: Forced & Live Formulas, `Cor 32`, `Lemmas 18–19`, `Prop 16`, & `restrict_mono_absorb` -/

/-- A formula `C` is **forced** to Boolean constant `α` w.r.t. linear system `L` (at parameters
`r, cNum, cDen`) if `2 * cDen * |vars(C)| ≤ cNum * r`, `vars(C) ⊆ L.activeCols`, and every
assignment satisfying `L_{Cl(vars(C))}` evaluates `C` to `α`. -/
def IsForced {m n : Nat} (L : F2LinSys m n) (r cNum cDen : Nat)
    (C : MergedForm n) (α : Bool) : Prop :=
  2 * cDen * C.vars.card ≤ cNum * r ∧
  C.vars ⊆ L.activeCols ∧
  ∀ a : Assignment n, L.satisfiesSub (L.graph.cl r C.vars) a → C.eval a = α

/-- A formula `C` is **live** w.r.t. `L` if `2 * cDen * |vars(C)| ≤ cNum * r`,
`vars(C) ⊆ L.activeCols`, and for BOTH values `α ∈ {false, true}` there exists an assignment
satisfying `L_{Cl(vars(C))}` with `C.eval a = α`. -/
def IsLive {m n : Nat} (L : F2LinSys m n) (r cNum cDen : Nat) (C : MergedForm n) : Prop :=
  2 * cDen * C.vars.card ≤ cNum * r ∧
  C.vars ⊆ L.activeCols ∧
  ∀ α : Bool, ∃ a : Assignment n, L.satisfiesSub (L.graph.cl r C.vars) a ∧ C.eval a = α

/-- A formula `C` is **minimally forced** to `α` w.r.t. `L` if `C` is non-constant, forced to `α`,
and every proper subformula of `C` is live w.r.t. `L`. -/
def IsMinForced {m n : Nat} (L : F2LinSys m n) (r cNum cDen : Nat)
    (C : MergedForm n) (α : Bool) : Prop :=
  IsForced L r cNum cDen C α ∧
  (∀ b, C ≠ .const b) ∧
  ∀ u ∈ C.subforms, u ≠ C → IsLive L r cNum cDen u

/-- Every formula with `2 * cDen * |vars(C)| ≤ cNum * r` and `vars(C) ⊆ L.activeCols` is either
live or forced to some constant `α`. -/
theorem isLive_or_isForced {m n r cNum cDen : Nat} {L : F2LinSys m n} {C : MergedForm n}
    (hcard : 2 * cDen * C.vars.card ≤ cNum * r) (hsub : C.vars ⊆ L.activeCols) :
    IsLive L r cNum cDen C ∨ ∃ α : Bool, IsForced L r cNum cDen C α := by
  by_cases h0 : ∃ a : Assignment n, L.satisfiesSub (L.graph.cl r C.vars) a ∧ C.eval a = false
  · by_cases h1 : ∃ a : Assignment n, L.satisfiesSub (L.graph.cl r C.vars) a ∧ C.eval a = true
    · exact Or.inl ⟨hcard, hsub, fun α => by cases α; exact h0; exact h1⟩
    · refine Or.inr ⟨false, hcard, hsub, fun a ha => ?_⟩
      cases hc : C.eval a with
      | false => rfl
      | true => exact False.elim (h1 ⟨a, ha, hc⟩)
  · refine Or.inr ⟨true, hcard, hsub, fun a ha => ?_⟩
    cases hc : C.eval a with
    | true => rfl
    | false => exact False.elim (h0 ⟨a, ha, hc⟩)

/-- A live formula cannot be forced to any constant `α`. -/
theorem not_isForced_of_isLive {m n r cNum cDen : Nat} {L : F2LinSys m n} {C : MergedForm n}
    (hL : IsLive L r cNum cDen C) (α : Bool) : ¬ IsForced L r cNum cDen C α := by
  intro hF
  obtain ⟨a, ha, hev⟩ := hL.2.2 (!α)
  have h1 := hF.2.2 a ha
  rw [hev] at h1; cases α <;> cases h1

/-- **`Corollary 32` (`gt24_corollary32_forced_of_small_sub`, GT '24 Sec. 6):**
Contrapositive of `Lemma 17`: for an `(r, Δ, cNum / cDen)`-weakly expanding `L` (`1 ≤ cNum`), if
`2 * cDen * |vars(C)| ≤ cNum * r`, `vars(C) ⊆ L.activeCols`, and some small subsystem `I ⊆ L.activeRows`
with `2 * |I| ≤ r` semantically entails `C = α`, then `C` is forced to `α` w.r.t. `L`. -/
theorem gt24_corollary32_forced_of_small_sub {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {C : MergedForm n} (hcard : 2 * cDen * C.vars.card ≤ cNum * r) (hsub : C.vars ⊆ L.activeCols)
    {I : Finset (Fin m)} (hI : I ⊆ L.activeRows) (hIcard : 2 * I.card ≤ r) (α : Bool)
    (hent : ∀ a : Assignment n, L.satisfiesSub I a → C.eval a = α) :
    IsForced L r cNum cDen C α := by
  refine ⟨hcard, hsub, fun a haCl => ?_⟩
  obtain ⟨a', ha'S, ha'I⟩ := gt24_lemma17_local_sat hc hW hsub hcard a
    ⟨a, fun _ _ => rfl, haCl⟩ hI hIcard
  rw [eval_congr_vars C a a' (fun v hv => (ha'S v hv).symm)]
  exact hent a' ha'I

/-- **`Lemma 18(1)` (`gt24_lemma18_1_varRestrict`, GT '24 Sec. 6):**
If `C` is forced to `α` w.r.t. weak expander `L`, `ρ` is compatible with `L`, and `L' := L.restrict ρ`
is `(r, Δ, cNum' / cDen')`-weakly expanding with `2 * cDen' * |(C|ρ).vars| ≤ cNum' * r`, then
`C | (varAssignOfPartial ρ)` is forced to `α` w.r.t. `L'`. -/
theorem gt24_lemma18_1_varRestrict {m n r Δ cNum cDen cNum' cDen' : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {ρ : PartialAssign n} (hcomp : L.CompatibleAssign ρ)
    (hc' : 1 ≤ cNum') (hW' : (L.restrict ρ).graph.IsWeakExpander r Δ cNum' cDen')
    {C : MergedForm n} {α : Bool} (hF : IsForced L r cNum cDen C α)
    (hcard' : 2 * cDen' * (restrictFormula (varAssignOfPartial ρ) C).vars.card ≤ cNum' * r) :
    IsForced (L.restrict ρ) r cNum' cDen' (restrictFormula (varAssignOfPartial ρ) C) α := by
  have hsub' : (restrictFormula (varAssignOfPartial ρ) C).vars ⊆ (L.restrict ρ).activeCols := by
    intro v hv
    have hvC : v ∈ L.activeCols := hF.2.1 (restrictFormula_vars_subset _ C hv)
    have hnone : ρ v = none := restrictFormula_vars_disjoint_dom ρ C v hv
    exact Finset.mem_sdiff.mpr ⟨hvC, by simp [hnone]⟩
  let I := L.graph.cl r C.vars ∩ (L.restrict ρ).activeRows
  have hClC := L.graph.cl_isContained r C.vars
  have hCl2 : 2 * (L.graph.cl r C.vars).card ≤ r :=
    BipGraph.contained_two_mul_card_le hc hW hF.1 hClC
  have hIcard : 2 * I.card ≤ r :=
    le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_left)) hCl2
  refine gt24_corollary32_forced_of_small_sub hc' hW' hcard' hsub' Finset.inter_subset_right hIcard α ?_
  intro a haI
  rw [restrictFormula_eval_of_varAssign]
  exact hF.2.2 (F2LinSys.overrideAssign ρ a)
    (L.satisfiesSub_override_of_restrict hcomp hClC.1 haI)

/-- Helper: if every `(D, β) ∈ σ` is forced to `β` w.r.t. `L` and `a` satisfies `L_{Cl(C.vars)}`,
then `(C | σ).eval a = C.eval a` (for `C` with `2 * cDen * |C.vars| ≤ cNum * r`, `C.vars ⊆ L.activeCols`). -/
theorem restrictFormula_eval_eq_of_forced {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {σ : FormulaAssign n} (hσF : ∀ D β, (D, β) ∈ σ → IsForced L r cNum cDen D β)
    (hσFA : IsFormulaAssign σ) :
    ∀ {C : MergedForm n},
      2 * cDen * C.vars.card ≤ cNum * r → C.vars ⊆ L.activeCols →
      ∀ a : Assignment n, L.satisfiesSub (L.graph.cl r C.vars) a →
        (restrictFormula σ C).eval a = C.eval a
  | .const _, _, _, _, _ => rfl
  | .var v, hcard, hsub, a, haCl => by
      dsimp only [restrictFormula]
      cases hl : lookupVar σ v with
      | none => rfl
      | some b =>
          have hmem : (.var v, b) ∈ σ := (lookupVar_eq_some_iff hσFA.1 v b).mp hl
          have hFb := hσF (.var v) b hmem
          exact (hFb.2.2 a haCl).symm
  | .neg φ, hcard, hsub, a, haCl => by
      dsimp only [restrictFormula]
      rw [eval_mkNeg, restrictFormula_eval_eq_of_forced hc hW hσF hσFA
        (C := φ) hcard hsub a haCl]; rfl
  | .disj cs, hcard, hsub, a, haCl => by
      rw [restrictFormula_disj]
      have hch : ∀ c ∈ cs, (restrictFormula σ c).eval a = c.eval a := by
        intro c hc_mem
        have hcsub : c.vars ⊆ (MergedForm.disj cs).vars :=
          fun v hv => (mem_vars_disj_iff cs v).mpr ⟨c, hc_mem, hv⟩
        have hccard : 2 * cDen * c.vars.card ≤ cNum * r :=
          le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hcsub)) hcard
        have hcl_sub : L.graph.cl r c.vars ⊆ L.graph.cl r (MergedForm.disj cs).vars :=
          BipGraph.gt24_lemma11_3 hc hW hcard hcsub
        exact restrictFormula_eval_eq_of_forced hc hW hσF hσFA hccard
          (Finset.Subset.trans hcsub hsub) a (fun i hi => haCl i (hcl_sub hi))
      have hmk_eval : (mkDisjFromList (cs.map (restrictFormula σ))).eval a =
          (MergedForm.disj cs).eval a := by
        cases h : (mkDisjFromList (cs.map (restrictFormula σ))).eval a with
        | true =>
            obtain ⟨y, hy, hya⟩ := (eval_mkDisjFromList_iff _ a).mp h
            obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hy
            rw [hch c hc_mem] at hya
            exact ((eval_disj_iff cs a).mpr ⟨c, hc_mem, hya⟩).symm
        | false =>
            symm
            exact Bool.eq_false_iff.mpr fun ht => by
              obtain ⟨c, hc_mem, hca⟩ := (eval_disj_iff cs a).mp ht
              rw [← hch c hc_mem] at hca
              have h1 := (eval_mkDisjFromList_iff _ a).mpr
                ⟨_, List.mem_map.mpr ⟨c, hc_mem, rfl⟩, hca⟩
              rw [h] at h1; cases h1
      cases hmk : mkDisjFromList (cs.map (restrictFormula σ)) with
      | disj es =>
          dsimp only [applyDisjWeak]
          split_ifs with hwk
          · obtain ⟨ds, hds_mem, hds_sub⟩ := (disjIsWeakened_eq_true_iff σ es).mp hwk
            have hFds := hσF (.disj ds) true hds_mem
            have hds_vars : (MergedForm.disj ds).vars ⊆ (MergedForm.disj cs).vars := by
              intro v hv
              obtain ⟨d, hd, hvd⟩ := (mem_vars_disj_iff ds v).mp hv
              have hv_es : v ∈ (MergedForm.disj es).vars :=
                (mem_vars_disj_iff es v).mpr ⟨d, hds_sub d hd, hvd⟩
              rw [← hmk] at hv_es
              obtain ⟨y, hy, hvy⟩ := vars_mkDisjFromList_subset _ v hv_es
              obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hy
              exact (mem_vars_disj_iff cs v).mpr ⟨c, hc_mem, restrictFormula_vars_subset σ c hvy⟩
            have hcl_sub : L.graph.cl r (MergedForm.disj ds).vars ⊆
                L.graph.cl r (MergedForm.disj cs).vars :=
              BipGraph.gt24_lemma11_3 hc hW hcard hds_vars
            have hds_true : (MergedForm.disj ds).eval a = true :=
              hFds.2.2 a (fun i hi => haCl i (hcl_sub hi))
            obtain ⟨d, hd, hda⟩ := (eval_disj_iff ds a).mp hds_true
            have hes_true : (MergedForm.disj es).eval a = true :=
              (eval_disj_iff es a).mpr ⟨d, hds_sub d hd, hda⟩
            rw [← hmk, hmk_eval] at hes_true
            exact hes_true.symm
          · rw [← hmk]; exact hmk_eval
      | const _ => dsimp only [applyDisjWeak]; rw [← hmk]; exact hmk_eval
      | var _ => dsimp only [applyDisjWeak]; rw [← hmk]; exact hmk_eval
      | neg _ => dsimp only [applyDisjWeak]; rw [← hmk]; exact hmk_eval
termination_by C => sizeOf C

/-- **`Lemma 18(2)` (Generalized to any Forced `FormulaAssign σ`, GT '24 Sec. 6):**
If `C` is forced to `α` w.r.t. weak expander `L`, and every `(D, β) ∈ σ` is forced to `β` w.r.t.
`L`, then `C | σ` is forced to `α` w.r.t. `L`. -/
theorem gt24_lemma18_2_formulaRestrict {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {σ : FormulaAssign n} (hσFA : IsFormulaAssign σ)
    (hσF : ∀ D β, (D, β) ∈ σ → IsForced L r cNum cDen D β)
    {C : MergedForm n} {α : Bool} (hF : IsForced L r cNum cDen C α) :
    IsForced L r cNum cDen (restrictFormula σ C) α := by
  have hvars_sub : (restrictFormula σ C).vars ⊆ C.vars := restrictFormula_vars_subset σ C
  have hcard' : 2 * cDen * (restrictFormula σ C).vars.card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hvars_sub)) hF.1
  have hsub' : (restrictFormula σ C).vars ⊆ L.activeCols := Finset.Subset.trans hvars_sub hF.2.1
  have hClC := L.graph.cl_isContained r C.vars
  have hCl2 : 2 * (L.graph.cl r C.vars).card ≤ r :=
    BipGraph.contained_two_mul_card_le hc hW hF.1 hClC
  refine gt24_corollary32_forced_of_small_sub hc hW hcard' hsub' hClC.1 hCl2 α ?_
  intro a haCl
  rw [restrictFormula_eval_eq_of_forced hc hW hσF hσFA hF.1 hF.2.1 a haCl]
  exact hF.2.2 a haCl

/-- **`Lemma 19(1)` (`gt24_lemma19_1_neg`, GT '24 Sec. 6):**
If `¬D` is forced to `α` w.r.t. `L`, then `D` is forced to `!α` w.r.t. `L`. -/
theorem gt24_lemma19_1_neg {m n r cNum cDen : Nat} {L : F2LinSys m n}
    {D : MergedForm n} {α : Bool} (hF : IsForced L r cNum cDen (.neg D) α) :
    IsForced L r cNum cDen D (!α) := by
  refine ⟨hF.1, hF.2.1, fun a ha => ?_⟩
  have h1 := hF.2.2 a ha
  dsimp only [eval] at h1
  cases hD : D.eval a <;> cases α <;> simp_all

/-- **`Lemma 19(2)` (`gt24_lemma19_2_disj`, GT '24 Sec. 6):**
If `⋁_{c ∈ cs} c` is forced to `false` w.r.t. weak expander `L`, then every child `c ∈ cs` is
forced to `false` w.r.t. `L`. -/
theorem gt24_lemma19_2_disj {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {cs : List (MergedForm n)} (hF : IsForced L r cNum cDen (.disj cs) false) :
    ∀ c ∈ cs, IsForced L r cNum cDen c false := by
  intro c hcmem
  have hcsub : c.vars ⊆ (MergedForm.disj cs).vars :=
    fun v hv => (mem_vars_disj_iff cs v).mpr ⟨c, hcmem, hv⟩
  have hccard : 2 * cDen * c.vars.card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hcsub)) hF.1
  have hCl := L.graph.cl_isContained r (MergedForm.disj cs).vars
  have hCl2 := BipGraph.contained_two_mul_card_le hc hW hF.1 hCl
  refine gt24_corollary32_forced_of_small_sub hc hW hccard
    (Finset.Subset.trans hcsub hF.2.1) hCl.1 hCl2 false ?_
  intro a haCl
  have h0 := hF.2.2 a haCl
  exact Bool.eq_false_iff.mpr fun ht => by
    have h1 := (eval_disj_iff cs a).mpr ⟨c, hcmem, ht⟩
    rw [h0] at h1; cases h1

/-- Every minimally forced canonical formula `(C, α)` automatically satisfies Definition 7:
either `C = .var v` or (`C = .disj ds` and `α = true`). -/
theorem isMinForced_isFormulaPair {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {C : MergedForm n} {α : Bool} (hcan : IsCanonical C)
    (hmin : IsMinForced L r cNum cDen C α) :
    (∃ v : Fin n, C = .var v) ∨ (∃ ds : List (MergedForm n), C = .disj ds ∧ α = true) := by
  cases C with
  | const b => exact False.elim (hmin.2.1 b rfl)
  | var v => exact Or.inl ⟨v, rfl⟩
  | neg D =>
      exfalso
      have hD_sub : D ∈ (MergedForm.neg D).subforms := Finset.mem_insert_of_mem (mem_subforms_self D)
      have hD_ne : D ≠ .neg D := fun h => by
        have := congrArg sizeOf h; simp at this
      have hlive := hmin.2.2 D hD_sub hD_ne
      exact not_isForced_of_isLive hlive (!α) (gt24_lemma19_1_neg hmin.1)
  | disj ds =>
      cases α with
      | true => exact Or.inr ⟨ds, rfl, rfl⟩
      | false =>
          exfalso
          rcases ds with _ | ⟨c, rest⟩
          · have := hcan.1; simp at this
          · have hc_sub : c ∈ (MergedForm.disj (c :: rest)).subforms :=
              child_mem_subforms_disj List.mem_cons_self
            have hc_ne : c ≠ .disj (c :: rest) := fun h => by
              have ha := (hcan.child List.mem_cons_self).1
              rw [h] at ha; exact ha
            have hlive := hmin.2.2 c hc_sub hc_ne
            exact not_isForced_of_isLive hlive false
              (gt24_lemma19_2_disj hc hW hmin.1 c List.mem_cons_self)

/-- Any canonical formula whose subformulas are all live w.r.t. `L` is completely fixed by every
forced formula assignment `σ`. -/
theorem restrictFormula_eq_self_of_allSubformsLive {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {σ : FormulaAssign n} (hσFA : IsFormulaAssign σ)
    (hσF : ∀ D β, (D, β) ∈ σ → IsForced L r cNum cDen D β) :
    ∀ {X : MergedForm n}, IsCanonical X →
      (∀ u ∈ X.subforms, IsLive L r cNum cDen u) →
      restrictFormula σ X = X
  | .const b, _, hlive => by
      exfalso
      have hL := hlive (.const b) (mem_subforms_self _)
      exact not_isForced_of_isLive hL b ⟨by simp [vars], by simp [vars], fun _ _ => rfl⟩
  | .var v, _, hlive => by
      dsimp only [restrictFormula]
      cases hl : lookupVar σ v with
      | none => rfl
      | some b =>
          exfalso
          have hmem := (lookupVar_eq_some_iff hσFA.1 v b).mp hl
          exact not_isForced_of_isLive (hlive (.var v) (mem_subforms_self _)) b (hσF _ _ hmem)
  | .neg φ, hcan, hlive => by
      have hφ_live : ∀ u ∈ φ.subforms, IsLive L r cNum cDen u :=
        fun u hu => hlive u (Finset.mem_insert_of_mem hu)
      have ih := restrictFormula_eq_self_of_allSubformsLive hc hW hσFA hσF hcan.2 hφ_live
      dsimp only [restrictFormula]
      rw [ih]
      cases hφ : φ with
      | const b => exact False.elim (hcan.1 b hφ)
      | var _ => rfl
      | neg _ => rfl
      | disj _ => rfl
  | .disj cs, hcan, hlive => by
      rw [restrictFormula_disj]
      have hmap_id : cs.map (restrictFormula σ) = cs :=
        (List.map_congr_left (g := id) fun c hc_mem =>
          restrictFormula_eq_self_of_allSubformsLive hc hW hσFA hσF (hcan.child hc_mem).2
            fun u hu => hlive u (subforms_trans (.disj cs) c (child_mem_subforms_disj hc_mem) hu)).trans
          (List.map_id _)
      rw [hmap_id, mkDisjFromList_of_canonical_disj hcan]
      dsimp only [applyDisjWeak]
      cases hwk : disjIsWeakened σ cs with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨ds, hds_mem, hds_sub⟩ := (disjIsWeakened_eq_true_iff σ cs).mp hwk
          have hFds := hσF (.disj ds) true hds_mem
          have hLcs := hlive (.disj cs) (mem_subforms_self _)
          have hvars_sub : (MergedForm.disj ds).vars ⊆ (MergedForm.disj cs).vars := by
            intro v hv
            obtain ⟨d, hd, hvd⟩ := (mem_vars_disj_iff ds v).mp hv
            exact (mem_vars_disj_iff cs v).mpr ⟨d, hds_sub d hd, hvd⟩
          have hcl_sub := BipGraph.gt24_lemma11_3 hc hW hLcs.1 hvars_sub
          have hFcs : IsForced L r cNum cDen (.disj cs) true := by
            refine ⟨hLcs.1, hLcs.2.1, fun a haCl => ?_⟩
            have hdt := hFds.2.2 a (fun i hi => haCl i (hcl_sub hi))
            obtain ⟨d, hd, hda⟩ := (eval_disj_iff ds a).mp hdt
            exact (eval_disj_iff cs a).mpr ⟨d, hds_sub d hd, hda⟩
          exact not_isForced_of_isLive hLcs true hFcs
termination_by X => sizeOf X

/-- **Monotone Absorption (`restrict_mono_absorb`):**
If `μ₁ ⊆ μ₂` are formula assignments such that every `(F, β) ∈ μ₂` is forced to `β` w.r.t. `L`
and every disjunction `(.disj ds, true) ∈ μ₁` is **minimally forced** w.r.t. `L`, then
`(X | μ₁) | μ₂ = X | μ₂` for EVERY canonical `X : MergedForm n`! -/
theorem restrict_mono_absorb {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {μ₁ μ₂ : FormulaAssign n} (hsub : μ₁ ⊆ μ₂)
    (hFA₁ : IsFormulaAssign μ₁) (hFA₂ : IsFormulaAssign μ₂)
    (hF₂ : ∀ F β, (F, β) ∈ μ₂ → IsForced L r cNum cDen F β)
    (hMin₁ : ∀ ds, (.disj ds, true) ∈ μ₁ → IsMinForced L r cNum cDen (.disj ds) true) :
    ∀ {X : MergedForm n}, IsCanonical X →
      restrictFormula μ₂ (restrictFormula μ₁ X) = restrictFormula μ₂ X
  | .const _, _ => rfl
  | .var v, _ => by
      dsimp only [restrictFormula]
      cases h1 : lookupVar μ₁ v with
      | none => rfl
      | some b =>
          have hmem₁ : (.var v, b) ∈ μ₁ := (lookupVar_eq_some_iff hFA₁.1 v b).mp h1
          have h2 : lookupVar μ₂ v = some b :=
            (lookupVar_eq_some_iff hFA₂.1 v b).mpr (hsub hmem₁)
          simp [restrictFormula, h2]
  | .neg φ, hcan => by
      have ih := restrict_mono_absorb hc hW hsub hFA₁ hFA₂ hF₂ hMin₁ hcan.2
      dsimp only [restrictFormula]
      cases h1 : restrictFormula μ₁ φ with
      | const b =>
          rw [h1] at ih; dsimp only [restrictFormula] at ih
          rw [← ih]; rfl
      | var _ => rw [h1] at ih; exact congrArg mkNeg ih
      | neg _ => rw [h1] at ih; exact congrArg mkNeg ih
      | disj _ => rw [h1] at ih; exact congrArg mkNeg ih
  | .disj cs, hcan => by
      rw [restrictFormula_disj, restrictFormula_disj]
      have hnd₁ : ∀ c ∈ cs, IsNonDisj (restrictFormula μ₁ c) := fun c hc_mem => by
        refine restrictFormula_isNonDisj _ ?_
        have ha := (hcan.child hc_mem).1
        cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      have hih : ∀ c ∈ cs, restrictFormula μ₂ (restrictFormula μ₁ c) = restrictFormula μ₂ c :=
        fun c hc_mem => restrict_mono_absorb hc hW hsub hFA₁ hFA₂ hF₂ hMin₁ (hcan.child hc_mem).2
      dsimp only [mkDisjFromList]
      cases hf : flatDisjElems (cs.map (restrictFormula μ₁)) with
      | none =>
          have hct : .const true ∈ cs.map (restrictFormula μ₁) := (flatDisjElems_eq_none_iff _).mp hf
          obtain ⟨c, hc_mem, hceq⟩ := List.mem_map.mp hct
          have hct₂ : .const true ∈ cs.map (restrictFormula μ₂) :=
            List.mem_map.mpr ⟨c, hc_mem, by rw [← hih c hc_mem, hceq]; rfl⟩
          rw [(flatDisjElems_eq_none_iff _).mpr hct₂]; rfl
      | some flat =>
          dsimp only
          have hnt₁ : .const true ∉ cs.map (restrictFormula μ₁) := fun hm => by
            have := (flatDisjElems_eq_none_iff _).mpr hm; rw [hf] at this; cases this
          have hflat_iff : ∀ z, z ∈ flat ↔ ∃ c ∈ cs, z = restrictFormula μ₁ c ∧ z ≠ .const false := by
            intro z
            rw [flatDisjElems_mem_iff hf]
            constructor
            · rintro ⟨y, hy, hzy⟩
              obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hy
              have hynd := hnd₁ c hc_mem
              cases hr : restrictFormula μ₁ c with
              | const b =>
                  rw [hr] at hzy
                  cases b
                  · simp [disjElems] at hzy
                  · exact False.elim (hnt₁ (List.mem_map.mpr ⟨c, hc_mem, hr⟩))
              | var _ =>
                  rw [hr] at hzy; simp [disjElems] at hzy; subst hzy
                  exact ⟨c, hc_mem, hr.symm, by intro h; cases h⟩
              | neg _ =>
                  rw [hr] at hzy; simp [disjElems] at hzy; subst hzy
                  exact ⟨c, hc_mem, hr.symm, by intro h; cases h⟩
              | disj _ => rw [hr] at hynd; exact False.elim hynd
            · rintro ⟨c, hc_mem, rfl, hne⟩
              refine ⟨restrictFormula μ₁ c, List.mem_map.mpr ⟨c, hc_mem, rfl⟩, ?_⟩
              have hynd := hnd₁ c hc_mem
              cases hr : restrictFormula μ₁ c with
              | const b =>
                  rw [hr] at hne
                  cases b
                  · exact False.elim (hne rfl)
                  · exact False.elim (hnt₁ (List.mem_map.mpr ⟨c, hc_mem, hr⟩))
              | var _ => simp [disjElems]
              | neg _ => simp [disjElems]
              | disj _ => rw [hr] at hynd; exact False.elim hynd
          have hmk_eq_flat : ∀ (ws : List (MergedForm n)),
              (∀ z, z ∈ ws ↔ z ∈ flat) →
              mkDisjFromList (ws.map (restrictFormula μ₂)) =
                mkDisjFromList (cs.map (restrictFormula μ₂)) := by
            intro ws hws
            refine mkDisjFromList_eq_of_iff ?_ ?_
            · simp only [List.mem_map]
              constructor
              · rintro ⟨z, hz, heq⟩
                obtain ⟨c, hc_mem, rfl, _⟩ := (hflat_iff z).mp ((hws z).mp hz)
                exact ⟨c, hc_mem, (hih c hc_mem).symm.trans heq⟩
              · rintro ⟨c, hc_mem, heq⟩
                have hne : restrictFormula μ₁ c ≠ .const false := fun hf0 => by
                  rw [← hih c hc_mem, hf0] at heq; cases heq
                exact ⟨restrictFormula μ₁ c,
                  (hws _).mpr ((hflat_iff _).mpr ⟨c, hc_mem, rfl, hne⟩), (hih c hc_mem).trans heq⟩
            · intro _ z
              simp only [List.mem_map]
              constructor
              · rintro ⟨_, ⟨w, hw, rfl⟩, hz⟩
                obtain ⟨c, hc_mem, rfl, _⟩ := (hflat_iff w).mp ((hws w).mp hw)
                exact ⟨_, ⟨c, hc_mem, rfl⟩, by rwa [← hih c hc_mem]⟩
              · rintro ⟨_, ⟨c, hc_mem, rfl⟩, hz⟩
                by_cases hcf : restrictFormula μ₁ c = .const false
                · rw [← hih c hc_mem, hcf] at hz; simp [restrictFormula, disjElems] at hz
                · exact ⟨_, ⟨restrictFormula μ₁ c,
                    (hws _).mpr ((hflat_iff _).mpr ⟨c, hc_mem, rfl, hcf⟩), rfl⟩, by rwa [hih c hc_mem]⟩
          cases hs : sortDedup flat with
          | nil =>
              have hws : ∀ z, z ∈ ([] : List (MergedForm n)) ↔ z ∈ flat := fun z => by
                rw [← mem_sortDedup_iff flat z, hs]
              have h1 := hmk_eq_flat [] hws
              change restrictFormula μ₂ (.const false) =
                applyDisjWeak μ₂ (mkDisjFromList (cs.map (restrictFormula μ₂)))
              rw [← h1]; rfl
          | cons a rest =>
              cases rest with
              | nil =>
                  have hws : ∀ z, z ∈ [a] ↔ z ∈ flat := fun z => by
                    rw [← mem_sortDedup_iff flat z, hs]
                  have ha_can : IsCanonical a := by
                    obtain ⟨c, hc_mem, rfl, _⟩ := (hflat_iff a).mp ((hws a).mp List.mem_cons_self)
                    exact restrictFormula_isCanonical _ (hcan.child hc_mem).2
                  have ha_nd : IsNonDisj a := by
                    obtain ⟨c, hc_mem, rfl, _⟩ := (hflat_iff a).mp ((hws a).mp List.mem_cons_self)
                    exact hnd₁ c hc_mem
                  have hap_a : applyDisjWeak μ₁ a = a := by cases a <;> simp_all [applyDisjWeak, IsNonDisj]
                  have hap_a₂ : applyDisjWeak μ₂ (restrictFormula μ₂ a) = restrictFormula μ₂ a := by
                    have hnd2 := restrictFormula_isNonDisj μ₂ ha_nd
                    cases h2 : restrictFormula μ₂ a <;> simp_all [applyDisjWeak, IsNonDisj]
                  have h1 := hmk_eq_flat [a] hws
                  rw [List.map_singleton, mkDisjFromList_singleton (restrictFormula_isCanonical _ ha_can)] at h1
                  change restrictFormula μ₂ (applyDisjWeak μ₁ a) =
                    applyDisjWeak μ₂ (mkDisjFromList (cs.map (restrictFormula μ₂)))
                  rw [hap_a, ← h1, hap_a₂]
              | cons a₂ rest₂ =>
                  have hws : ∀ z, z ∈ a :: a₂ :: rest₂ ↔ z ∈ flat := fun z => by
                    rw [← mem_sortDedup_iff flat z, hs]
                  change restrictFormula μ₂ (applyDisjWeak μ₁ (.disj (a :: a₂ :: rest₂))) =
                    applyDisjWeak μ₂ (mkDisjFromList (cs.map (restrictFormula μ₂)))
                  dsimp only [applyDisjWeak]
                  split_ifs with hwk₁
                  · -- `a :: a₂ :: rest₂` weakened a minimally forced `(.disj ds, true) ∈ μ₁`!
                    obtain ⟨ds, hds_mem, hds_sub⟩ := (disjIsWeakened_eq_true_iff μ₁ _).mp hwk₁
                    have hmin_ds := hMin₁ ds hds_mem
                    have hcan_ds : IsCanonical (.disj ds) := (hFA₁.2 _ _ hds_mem).1
                    -- Every `d ∈ ds` is a proper subformula of `.disj ds`, hence live, hence `d | μ₂ = d`!
                    have hds_fix : ∀ d ∈ ds, restrictFormula μ₂ d = d := by
                      intro d hd
                      have hd_sub := child_mem_subforms_disj hd
                      have hd_ne : d ≠ .disj ds := fun heq => by
                        have ha := (hcan_ds.child hd).1; rw [heq] at ha; exact ha
                      refine restrictFormula_eq_self_of_allSubformsLive hc hW hFA₂ hF₂
                        (hcan_ds.child hd).2 fun u hu => ?_
                      have hu_sub := subforms_trans (.disj ds) d hd_sub hu
                      have hu_ne : u ≠ .disj ds := fun heq => by
                        have hlt := sizeOf_lt_of_mem_subforms_ne (.disj ds) d hd_sub hd_ne
                        have hle : sizeOf u ≤ sizeOf d := by
                          by_cases hud : u = d
                          · rw [hud]
                          · exact Nat.le_of_lt (sizeOf_lt_of_mem_subforms_ne d u hu hud)
                        rw [heq] at hle; omega
                      exact hmin_ds.2.2 u hu_sub hu_ne
                    have h1 := hmk_eq_flat (a :: a₂ :: rest₂) hws
                    rw [← h1]
                    by_cases hct2 : .const true ∈ (a :: a₂ :: rest₂).map (restrictFormula μ₂)
                    · dsimp only [mkDisjFromList]
                      rw [(flatDisjElems_eq_none_iff _).mpr hct2]; rfl
                    · have hall_can : ∀ y ∈ (a :: a₂ :: rest₂).map (restrictFormula μ₂), IsCanonical y := by
                        intro y hy
                        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
                        obtain ⟨c, hc_mem, rfl, _⟩ := (hflat_iff w).mp ((hws w).mp hw)
                        exact restrictFormula_isCanonical _ (restrictFormula_isCanonical _ (hcan.child hc_mem).2)
                      have hds_in : ∀ d ∈ ds,
                          d ∈ disjElems (mkDisjFromList ((a :: a₂ :: rest₂).map (restrictFormula μ₂))) := by
                        intro d hd
                        rw [disjElems_mkDisjFromList_iff hall_can hct2]
                        refine ⟨d, List.mem_map.mpr ⟨d, hds_sub d hd, hds_fix d hd⟩, ?_⟩
                        have ha := (hcan_ds.child hd).1
                        cases d with
                        | const _ => exact False.elim ha
                        | disj _ => exact False.elim ha
                        | var _ => exact List.mem_singleton_self _
                        | neg _ => exact List.mem_singleton_self _
                      rcases ds with _ | ⟨d₁, _ | ⟨d₂, drest⟩⟩
                      · have := hcan_ds.1; simp at this
                      · have := hcan_ds.1; simp at this
                      · have hne12 : d₁ ≠ d₂ := fun heq => by
                          subst heq
                          exact Nat.lt_irrefl _ ((List.pairwise_cons.mp hcan_ds.2.1).1 d₁ List.mem_cons_self)
                        have hd₁ := hds_in d₁ List.mem_cons_self
                        have hd₂ := hds_in d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
                        cases hmk2 : mkDisjFromList ((a :: a₂ :: rest₂).map (restrictFormula μ₂)) with
                        | const b =>
                            rw [hmk2] at hd₁ hd₂
                            cases b
                            · simp [disjElems] at hd₁
                            · rfl
                        | var _ =>
                            rw [hmk2] at hd₁ hd₂; simp [disjElems] at hd₁ hd₂
                            exact False.elim (hne12 (hd₁.trans hd₂.symm))
                        | neg _ =>
                            rw [hmk2] at hd₁ hd₂; simp [disjElems] at hd₁ hd₂
                            exact False.elim (hne12 (hd₁.trans hd₂.symm))
                        | disj es₂ =>
                            have hwk2 : disjIsWeakened μ₂ es₂ = true := by
                              rw [disjIsWeakened_eq_true_iff]
                              refine ⟨d₁ :: d₂ :: drest, hsub hds_mem, fun d hd => ?_⟩
                              have hm := hds_in d hd; rwa [hmk2, disjElems] at hm
                            simp [restrictFormula, hwk2]
                  · -- Not weakened by `μ₁`.
                    rw [restrictFormula_disj, hmk_eq_flat (a :: a₂ :: rest₂) hws]
                    rfl
termination_by X => sizeOf X

/-! ### Semantic Lines, Prefix Conjunctions, & `Proposition 16` (`[GT24-E4]`) -/

/-- Convert any `MergedForm n` into a `SemLine n` with identical variable set and semantics. -/
def mergedToSemLine {n : Nat} (φ : MergedForm n) : SemLine n where
  vars := φ.vars
  eval := φ.eval
  dep := fun a₁ a₂ h => eval_congr_vars φ a₁ a₂ h

/-- Binary semantic conjunction `L₁ ∧ L₂` of two `SemLine n`s (`vars = L₁.vars ∪ L₂.vars`). -/
def semLineAnd {n : Nat} (L₁ L₂ : SemLine n) : SemLine n where
  vars := L₁.vars ∪ L₂.vars
  eval := fun a => L₁.eval a && L₂.eval a
  dep := fun a₁ a₂ h => by
    have h1 := L₁.dep a₁ a₂ (fun v hv => h v (Finset.mem_union_left _ hv))
    have h2 := L₂.dep a₁ a₂ (fun v hv => h v (Finset.mem_union_right _ hv))
    rw [h1, h2]

/-- Local helper: every literal in any clause of `parityClauses vs rhs` has its variable in `vs`. -/
private theorem parityClauses_vars_subset_m {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool) (cl : Clause n),
      cl ∈ parityClauses vs rhs → ∀ lt ∈ cl, lt.var ∈ vs
  | [], rhs, cl, hcl, lt, hlt => by
      dsimp only [parityClauses] at hcl
      cases rhs <;> simp at hcl
      subst hcl; cases hlt
  | v :: vs, rhs, cl, hcl, lt, hlt => by
      dsimp only [parityClauses] at hcl
      rcases List.mem_append.mp hcl with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
        rcases List.mem_cons.mp hlt with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClauses_vars_subset_m vs rhs c' hc' lt hr)
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
        rcases List.mem_cons.mp hlt with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClauses_vars_subset_m vs (!rhs) c' hc' lt hr)

/-- **`Proposition 16` (`gt24_prop16_forced_semDeriv`, GT '24 Sec. 3.3 + `[GT24-E4]`):**
For any forced formula `(C, α)` w.r.t. `L` (`C.vars ⊆ L.activeCols`), let `C^α` denote `C` if
`α = true` and `mkNeg C` if `α = false`. There exists a **`2`-premise** (`pMax = 2`, `c = 3`
subsets per step) semantic derivation of `mergedToSemLine C^α` from `f2LinSysToCNF L` of width
at most `(L.graph.ext r C.vars).card` (using prefix conjunctions over all parity clauses in
`Cl_L(vars(C))`). -/
noncomputable def gt24_prop16_forced_semDeriv {m n r cNum cDen : Nat} {L : F2LinSys m n}
    {C : MergedForm n} {α : Bool} (hF : IsForced L r cNum cDen C α) :
    SemDeriv n 2 (L.graph.ext r C.vars).card
      (fun s => ∃ cl ∈ f2LinSysToCNF L, s = clauseSemLine cl)
      (mergedToSemLine (if α then C else mkNeg C)) := by
  let Cl := L.graph.cl r C.vars
  let Ext := L.graph.ext r C.vars
  have hCl_sub_L : Cl ⊆ L.activeRows := (L.graph.cl_isContained r C.vars).1
  let cls : List (Clause n) :=
    ((List.finRange m).filter fun i => decide (i ∈ Cl)).flatMap fun i =>
      parityClauses ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)) (L.b i)
  have hcls_mem : ∀ cl ∈ cls, cl ∈ f2LinSysToCNF L := by
    intro cl hcl
    obtain ⟨i, hi, hcl_p⟩ := List.mem_flatMap.mp hcl
    have hiCl : i ∈ Cl := of_decide_eq_true (List.mem_filter.mp hi).2
    exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr
      ⟨List.mem_finRange i, decide_eq_true (hCl_sub_L hiCl)⟩, hcl_p⟩
  have hcls_vars : ∀ cl ∈ cls, (clauseSemLine cl).vars ⊆ Ext := by
    intro cl hcl v hv
    obtain ⟨i, hi, hcl_p⟩ := List.mem_flatMap.mp hcl
    have hiCl : i ∈ Cl := of_decide_eq_true (List.mem_filter.mp hi).2
    have hlt_mem : ∃ lt ∈ cl, lt.var = v := by
      have hv_list := List.mem_toFinset.mp hv
      exact (mem_clauseVars_iff cl v).mp hv_list
    obtain ⟨lt, hlt, rfl⟩ := hlt_mem
    have hvar_f := parityClauses_vars_subset_m _ (L.b i) cl hcl_p lt hlt
    have hvSupp : lt.var ∈ L.rowSupp i := of_decide_eq_true (List.mem_filter.mp hvar_f).2
    obtain ⟨hvC, hA⟩ := Finset.mem_filter.mp hvSupp
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvC, i, hiCl, hA⟩)
  have hcls_entails : ∀ a : Assignment n, (∀ cl ∈ cls, cl.eval a = true) →
      L.satisfiesSub Cl a := by
    intro a hall
    let LCl : F2LinSys m n := { L with activeRows := Cl }
    have hcnf : (f2LinSysToCNF LCl).eval a = true := List.all_eq_true.mpr hall
    exact (f2LinSysToCNF_eval_iff LCl a).mp hcnf
  -- Build prefix-conjunction lines: `[semTrue, cl_0, P_1, cl_1, P_2, ..., P_k, goal]`.
  let rec buildPrefix : (cs : List (Clause n)) →
      (∀ cl ∈ cs, cl ∈ f2LinSysToCNF L ∧ (clauseSemLine cl).vars ⊆ Ext) →
      { lines : List (SemLine n) //
        ∃ (hne : lines ≠ []),
          (∀ l ∈ lines, l.vars ⊆ Ext) ∧
          (∀ (k : Nat) (hk : k < lines.length),
            (∃ cl ∈ f2LinSysToCNF L, lines[k]'hk = clauseSemLine cl) ∨
            ∃ idxs : List Nat, idxs.length ≤ 2 ∧ (∀ idx ∈ idxs, idx < k) ∧
              ∀ a : Assignment n,
                (∀ idx ∈ idxs, (lines[idx]?.getD (semTrue n)).eval a = true) →
                (lines[k]'hk).eval a = true) ∧
          ∀ a : Assignment n, (lines.getLast hne).eval a = true → ∀ cl ∈ cs, cl.eval a = true }
    | [], _ =>
        ⟨[semTrue n], by simp,
          fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Finset.empty_subset _,
          fun k hk => Or.inr ⟨[], by simp, (fun _ h => nomatch h), fun _ _ => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; rfl⟩,
          fun _ _ _ h => by cases h⟩
    | cl :: rest, hcs =>
        have prev := buildPrefix rest (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        have hprev_ne := prev.property.1
        have hprev_vars := prev.property.2.1
        have hprev_val := prev.property.2.2.1
        have hprev_ent := prev.property.2.2.2
        let pLines := prev.val
        let pLast := pLines.getLast hprev_ne
        let clLine := clauseSemLine cl
        let comb := semLineAnd pLast clLine
        let newLines := pLines ++ [clLine, comb]
        have hlen_pos : 0 < pLines.length := List.length_pos_of_ne_nil hprev_ne
        have hlast_idx : pLines.length - 1 < pLines.length := by omega
        have hlast_eq : pLines[pLines.length - 1]'hlast_idx = pLast :=
          (List.getLast_eq_getElem hprev_ne).symm
        ⟨newLines, by simp [newLines],
          fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact hprev_vars l h1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact (hcs cl List.mem_cons_self).2
              · exact Finset.union_subset (hprev_vars pLast (List.getLast_mem hprev_ne))
                  (hcs cl List.mem_cons_self).2,
          fun k hk => by
            have hlen : newLines.length = pLines.length + 2 := by simp [newLines]
            by_cases hkp : k < pLines.length
            · have hget : newLines[k]'hk = pLines[k]'hkp := List.getElem_append_left hkp
              rw [hget]
              rcases hprev_val k hkp with hax | ⟨idxs, hilen, hilt, himp⟩
              · exact Or.inl hax
              · refine Or.inr ⟨idxs, hilen, hilt, fun a ha => himp a fun idx hidx => ?_⟩
                have hidxlt : idx < pLines.length := Nat.lt_trans (hilt idx hidx) hkp
                have heq_idx : newLines[idx]? = pLines[idx]? := List.getElem?_append_left hidxlt
                simpa only [heq_idx] using ha idx hidx
            · by_cases hkeq : k = pLines.length
              · subst hkeq
                have hget : newLines[pLines.length]'hk = clLine := by
                  simp [newLines]
                rw [hget]
                exact Or.inl ⟨cl, (hcs cl List.mem_cons_self).1, rfl⟩
              · have hk1 : k = pLines.length + 1 := by omega
                subst hk1
                have hget : newLines[pLines.length + 1]'hk = comb := by
                  simp [newLines]
                rw [hget]
                refine Or.inr ⟨[pLines.length - 1, pLines.length], by simp,
                  fun idx hidx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx; omega,
                  fun a ha => ?_⟩
                have h1 := ha (pLines.length - 1) List.mem_cons_self
                have h2 := ha pLines.length (List.mem_cons_of_mem _ List.mem_cons_self)
                have hg1 : newLines[pLines.length - 1]? = some pLast := by
                  rw [List.getElem?_append_left hlast_idx, List.getElem?_eq_getElem hlast_idx, hlast_eq]
                have hg2 : newLines[pLines.length]? = some clLine := by
                  simp [newLines]
                rw [hg1] at h1; rw [hg2] at h2
                simp only [Option.getD_some] at h1 h2
                simp [comb, semLineAnd, h1, h2],
          fun a ha x hx => by
            have hgl : newLines.getLast (by simp [newLines]) = comb := by
              simp [newLines]
            rw [hgl] at ha
            simp only [comb, semLineAnd, Bool.and_eq_true] at ha
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact ha.2
            · exact hprev_ent a ha.1 x hrest⟩
  have pref := buildPrefix cls (fun cl hcl => ⟨hcls_mem cl hcl, hcls_vars cl hcl⟩)
  have hpref_ne := pref.property.1
  have hpref_vars := pref.property.2.1
  have hpref_val := pref.property.2.2.1
  have hpref_ent := pref.property.2.2.2
  let goalLine := mergedToSemLine (if α then C else mkNeg C)
  have hgoal_vars : goalLine.vars ⊆ Ext := by
    have hvars_eq : goalLine.vars = C.vars := by cases α <;> simp [goalLine, mergedToSemLine]
    rw [hvars_eq]
    exact L.graph.subset_ext r C.vars
  let allLines := pref.val ++ [goalLine]
  have hpref_pos : 0 < pref.val.length := List.length_pos_of_ne_nil hpref_ne
  have hlast_lt : pref.val.length - 1 < pref.val.length := by omega
  have hlast_eq : pref.val[pref.val.length - 1]'hlast_lt = pref.val.getLast hpref_ne :=
    (List.getLast_eq_getElem hpref_ne).symm
  exact ⟨allLines,
    fun l hl => by
      have hsub : l.vars ⊆ Ext := by
        rcases List.mem_append.mp hl with h1 | h2
        · exact hpref_vars l h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hgoal_vars
      exact Finset.card_le_card hsub,
    fun k hk => by
      have hlen : allLines.length = pref.val.length + 1 := by simp [allLines]
      by_cases hkp : k < pref.val.length
      · have hget : allLines[k]'hk = pref.val[k]'hkp := List.getElem_append_left hkp
        rw [hget]
        rcases hpref_val k hkp with hax | ⟨idxs, hilen, hilt, himp⟩
        · exact Or.inl hax
        · refine Or.inr ⟨idxs, hilen, hilt, fun a ha => himp a fun idx hidx => ?_⟩
          have hidxlt : idx < pref.val.length := Nat.lt_trans (hilt idx hidx) hkp
          have heq_idx : allLines[idx]? = pref.val[idx]? := List.getElem?_append_left hidxlt
          simpa only [heq_idx] using ha idx hidx
      · have hkeq : k = pref.val.length := by omega
        subst hkeq
        have hget : allLines[pref.val.length]'hk = goalLine := by simp [allLines]
        rw [hget]
        refine Or.inr ⟨[pref.val.length - 1], by simp, fun idx hidx => by
          simp only [List.mem_singleton] at hidx; omega, fun a ha => ?_⟩
        have h1 := ha (pref.val.length - 1) List.mem_cons_self
        have hg1 : allLines[pref.val.length - 1]? = some (pref.val.getLast hpref_ne) := by
          rw [List.getElem?_append_left hlast_lt, List.getElem?_eq_getElem hlast_lt, hlast_eq]
        rw [hg1] at h1
        have hsatCl := hcls_entails a (hpref_ent a h1)
        have hCa := hF.2.2 a hsatCl
        cases α <;> simp [goalLine, mergedToSemLine, hCa],
    by simp [allLines],
    by simp [allLines, goalLine]⟩

/-! ## Section 4: `Lemma 9` Shoenfield-to-Semantic Refutation Compiler (`F.toCNF` → `f2LinSysToCNF`) -/

/-- Translate a `Lit n` into a `BasisForm gt24Basis` (`var lt.var.val` or `¬ var lt.var.val`). -/
def litToBasisForm {n : Nat} (lt : Lit n) : BasisForm gt24Basis :=
  if lt.sign then .var lt.var.val else gtNeg (.var lt.var.val)

/-- Translate a `3`-clause `c : KClause n 3` into a `BasisForm gt24Basis` disjunction. -/
def kClauseToBasisForm {n : Nat} (c : KClause n 3) : BasisForm gt24Basis :=
  gtOr (litToBasisForm (c 0)) (gtOr (litToBasisForm (c 1)) (litToBasisForm (c 2)))

/-- Translate a `3`-CNF `F : KCNF n 3 m` into a hypothesis list `List (BasisForm gt24Basis)`. -/
def kcnfToBasisList {n m : Nat} (F : KCNF n 3 m) : List (BasisForm gt24Basis) :=
  (List.finRange m).map fun i => kClauseToBasisForm (F i)

/-- Every clause `kClauseToBasisForm (F i)` has merged form semantically equal to `(F i).toClause`. -/
theorem toMerged_kClauseToBasisForm_eval {n : Nat} (hn : 0 < n) (c : KClause n 3)
    (a : Assignment n) :
    (toMerged n hn (kClauseToBasisForm c)).eval a = c.toClause.eval a := by
  have hlit : ∀ r : Fin 3, (toMerged n hn (litToBasisForm (c r))).eval a = (c r).eval a := by
    intro r
    have hlt : (c r).var.val < n := (c r).var.isLt
    cases hsign : (c r).sign
    · simp only [litToBasisForm, hsign, Bool.false_eq_true, ↓reduceIte, toMerged_gtNeg, eval_cancelNeg]
      simp [toMerged, toMergedRaw, BasisForm.var, eval, varOfNat, Lit.eval, hsign, hlt]
    · simp only [litToBasisForm, hsign, ↓reduceIte]
      simp [toMerged, toMergedRaw, BasisForm.var, eval, varOfNat, Lit.eval, hsign, hlt]
  simp only [kClauseToBasisForm, toMerged_gtOr, eval_mkOr, hlit, KClause.toClause, Clause.eval,
    List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.any_cons,
    List.any_nil, Bool.or_false]
  rfl

/-- Every variable in `toMerged n hn (kClauseToBasisForm (F i))` belongs to `kcnfRowVars F i`. -/
theorem toMerged_kClauseToBasisForm_vars {n m : Nat} (hn : 0 < n) (F : KCNF n 3 m) (i : Fin m) :
    (toMerged n hn (kClauseToBasisForm (F i))).vars ⊆ kcnfRowVars F i := by
  have hlit_v : ∀ r : Fin 3, (toMerged n hn (litToBasisForm (F i r))).vars ⊆ kcnfRowVars F i := by
    intro r v hv
    dsimp only [litToBasisForm] at hv
    have hlt : (F i r).var.val < n := (F i r).var.isLt
    cases hsign : (F i r).sign
    · simp only [hsign, Bool.false_eq_true, ↓reduceIte, toMerged_gtNeg, vars_cancelNeg] at hv
      have hv_eq : v = (F i r).var := by
        simpa [toMerged, toMergedRaw, BasisForm.var, vars, varOfNat, hlt] using hv
      subst hv_eq
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    · simp only [hsign, ↓reduceIte] at hv
      have hv_eq : v = (F i r).var := by
        simpa [toMerged, toMergedRaw, BasisForm.var, vars, varOfNat, hlt] using hv
      subst hv_eq
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  intro v hv
  simp only [kClauseToBasisForm, toMerged_gtOr, mkOr] at hv
  obtain ⟨x, hx, hvx⟩ := vars_mkDisjFromList_subset _ v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hlit_v 0 hvx
  · obtain ⟨y, hy, hvy⟩ := vars_mkDisjFromList_subset _ v hvx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hlit_v 1 hvy
    · exact hlit_v 2 hvy

/-- Row-wise soundness of `[P2-GT24-DEDUP-3XOR]`: satisfying row `i` of `kcnfToF2LinSys F` implies
satisfying the single `3`-clause `(F i).toClause`. -/
theorem kcnfToF2LinSys_row_entails_kClause {n m : Nat} (F : KCNF n 3 m) (i : Fin m)
    (a : Assignment n) (hrow : (kcnfToF2LinSys F).evalRow i a = true) :
    (F i).toClause.eval a = true := by
  let F1 : KCNF n 3 1 := fun _ => F i
  have h1 : (kcnfToF2LinSys F1).satisfiesSub Finset.univ a := by
    intro j _
    fin_cases j
    exact hrow
  have hcnf := kcnfToF2LinSys_entails_kcnf F1 a h1
  dsimp only [KCNF.toCNF, CNF.eval] at hcnf
  have := List.all_eq_true.mp hcnf (F i).toClause
    (List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
  exact this

/-- Predicate asserting a `MergedForm n` is a literal-clause (disjunction of variables and negated
variables, or constant/literal), so `disjIsWeakened` can only fire positively at top level. -/
private def IsLitClause {n : Nat} : MergedForm n → Prop
  | .const _ => True
  | .var _ => True
  | .neg (.var _) => True
  | .disj cs => ∀ c ∈ cs, (∃ v, c = .var v) ∨ (∃ v, c = .neg (.var v))
  | _ => False

private theorem isLitClause_toMerged_kClause {n : Nat} (hn : 0 < n) (c : KClause n 3) :
    IsLitClause (toMerged n hn (kClauseToBasisForm c)) := by
  have hlit : ∀ r : Fin 3, (∃ v, toMerged n hn (litToBasisForm (c r)) = .var v) ∨
      (∃ v, toMerged n hn (litToBasisForm (c r)) = .neg (.var v)) := by
    intro r
    dsimp only [litToBasisForm]
    cases (c r).sign
    · exact Or.inr ⟨varOfNat n hn (c r).var.val, rfl⟩
    · exact Or.inl ⟨varOfNat n hn (c r).var.val, rfl⟩
  have hmkOr_lit : ∀ {x y : MergedForm n}, IsLitClause x → IsLitClause y → IsLitClause (mkOr x y) := by
    intro x y hx hy
    have hde : ∀ (u z : MergedForm n), IsLitClause u → u ≠ .const true → z ∈ disjElems u →
        (∃ v, z = .var v) ∨ (∃ v, z = .neg (.var v)) := by
      intro u z hu hne hz
      cases u with
      | const b => cases b; simp [disjElems] at hz; exact False.elim (hne rfl)
      | var v => simp [disjElems] at hz; subst hz; exact Or.inl ⟨v, rfl⟩
      | neg φ =>
          cases φ with
          | var v => simp [disjElems] at hz; subst hz; exact Or.inr ⟨v, rfl⟩
          | const _ => exact False.elim hu
          | neg _ => exact False.elim hu
          | disj _ => exact False.elim hu
      | disj ds => exact hu z hz
    dsimp only [mkOr, mkDisjFromList]
    cases hf : flatDisjElems [x, y] with
    | none => trivial
    | some flat =>
        dsimp only
        have hnt : .const true ∉ [x, y] := fun h => by
          have := (flatDisjElems_eq_none_iff [x, y]).mpr h; rw [hf] at this; cases this
        have hflat : ∀ z ∈ flat, (∃ v, z = .var v) ∨ (∃ v, z = .neg (.var v)) := by
          intro z hz
          obtain ⟨u, hu, hzu⟩ := (flatDisjElems_mem_iff hf z).mp hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hde u z hx (fun h => hnt (by simp [h])) hzu
          · exact hde u z hy (fun h => hnt (by simp [h])) hzu
        cases hs : sortDedup flat with
        | nil => trivial
        | cons a rest =>
            cases rest with
            | nil =>
                dsimp only [mkDisjFromSorted]
                rcases hflat a ((mem_sortDedup_iff flat a).mp (by rw [hs]; exact List.mem_cons_self)) with
                  ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> trivial
            | cons a₂ rest₂ =>
                dsimp only [mkDisjFromSorted]
                intro z hz
                exact hflat z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))
  have hl0 : IsLitClause (toMerged n hn (litToBasisForm (c 0))) := by
    rcases hlit 0 with ⟨v, h⟩ | ⟨v, h⟩ <;> rw [h] <;> trivial
  have hl1 : IsLitClause (toMerged n hn (litToBasisForm (c 1))) := by
    rcases hlit 1 with ⟨v, h⟩ | ⟨v, h⟩ <;> rw [h] <;> trivial
  have hl2 : IsLitClause (toMerged n hn (litToBasisForm (c 2))) := by
    rcases hlit 2 with ⟨v, h⟩ | ⟨v, h⟩ <;> rw [h] <;> trivial
  exact hmkOr_lit hl0 (hmkOr_lit hl1 hl2)

private theorem isLitClause_restrict_varAssign {n : Nat} (ρ : PartialAssign n)
    {φ : MergedForm n} (h : IsLitClause φ) :
    IsLitClause (restrictFormula (varAssignOfPartial ρ) φ) := by
  cases φ with
  | const _ => trivial
  | var v => dsimp only [restrictFormula]; cases lookupVar _ v <;> trivial
  | neg ψ =>
      cases ψ with
      | var v => dsimp only [restrictFormula]; cases lookupVar _ v <;> simp [mkNeg, IsLitClause]
      | const _ => exact False.elim h
      | neg _ => exact False.elim h
      | disj _ => exact False.elim h
  | disj cs =>
      rw [restrictFormula_disj]
      have hap : applyDisjWeak (varAssignOfPartial ρ)
          (mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ)))) =
          mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ))) := by
        dsimp only [applyDisjWeak]
        cases mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ))) with
        | disj ds => simp [disjIsWeakened_varAssignOfPartial]
        | const _ => rfl
        | var _ => rfl
        | neg _ => rfl
      rw [hap]
      dsimp only [mkDisjFromList]
      cases hf : flatDisjElems (cs.map (restrictFormula (varAssignOfPartial ρ))) with
      | none => trivial
      | some flat =>
          dsimp only
          have hnt : .const true ∉ cs.map (restrictFormula (varAssignOfPartial ρ)) := fun hm => by
            have := (flatDisjElems_eq_none_iff _).mpr hm; rw [hf] at this; cases this
          have hflat : ∀ z ∈ flat, (∃ v, z = .var v) ∨ (∃ v, z = .neg (.var v)) := by
            intro z hz
            obtain ⟨y, hy, hzy⟩ := (flatDisjElems_mem_iff hf z).mp hz
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
            rcases h c hc with ⟨v, rfl⟩ | ⟨v, rfl⟩
            · dsimp only [restrictFormula] at hzy
              cases hl : lookupVar (varAssignOfPartial ρ) v with
              | none => rw [hl] at hzy; simp [disjElems] at hzy; subst hzy; exact Or.inl ⟨v, rfl⟩
              | some b =>
                  rw [hl] at hzy
                  cases b
                  · simp [disjElems] at hzy
                  · exact False.elim (hnt (List.mem_map.mpr ⟨.var v, hc, by simp [restrictFormula, hl]⟩))
            · dsimp only [restrictFormula] at hzy
              cases hl : lookupVar (varAssignOfPartial ρ) v with
              | none => rw [hl] at hzy; simp [mkNeg, disjElems] at hzy; subst hzy; exact Or.inr ⟨v, rfl⟩
              | some b =>
                  rw [hl] at hzy
                  cases b
                  · exact False.elim (hnt (List.mem_map.mpr
                      ⟨.neg (.var v), hc, by simp [restrictFormula, hl, mkNeg]⟩))
                  · simp [mkNeg, disjElems] at hzy
          cases hs : sortDedup flat with
          | nil => trivial
          | cons a rest =>
              cases rest with
              | nil =>
                  dsimp only [mkDisjFromSorted]
                  rcases hflat a ((mem_sortDedup_iff flat a).mp (by rw [hs]; exact List.mem_cons_self)) with
                    ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> trivial
              | cons a₂ rest₂ =>
                  dsimp only [mkDisjFromSorted]
                  intro z hz; exact hflat z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))

private theorem eval_restrict_litClause_of_agree {n : Nat} {σ : FormulaAssign n}
    (hFA : IsFormulaAssign σ) {φ : MergedForm n} (hlc : IsLitClause φ) (a : Assignment n)
    (hagree : ∀ v b, v ∈ φ.vars → (.var v, b) ∈ σ → a v = b)
    (heval : φ.eval a = true) : (restrictFormula σ φ).eval a = true := by
  have hlit : ∀ {c : MergedForm n}, ((∃ v, c = .var v) ∨ (∃ v, c = .neg (.var v))) →
      (∀ v b, v ∈ c.vars → (.var v, b) ∈ σ → a v = b) →
      (restrictFormula σ c).eval a = c.eval a := by
    intro c hc hag
    rcases hc with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · dsimp only [restrictFormula]
      cases hl : lookupVar σ v with
      | none => rfl
      | some b =>
          have hb := hag v b (Finset.mem_singleton_self v) ((lookupVar_eq_some_iff hFA.1 v b).mp hl)
          simp [eval, hb]
    · dsimp only [restrictFormula]
      cases hl : lookupVar σ v with
      | none => rfl
      | some b =>
          have hb := hag v b (Finset.mem_singleton_self v) ((lookupVar_eq_some_iff hFA.1 v b).mp hl)
          simp [mkNeg, eval, hb]
  cases φ with
  | const b => exact heval
  | var v => rw [hlit (Or.inl ⟨v, rfl⟩) hagree]; exact heval
  | neg ψ =>
      cases ψ with
      | var v => rw [hlit (Or.inr ⟨v, rfl⟩) hagree]; exact heval
      | const _ => exact False.elim hlc
      | neg _ => exact False.elim hlc
      | disj _ => exact False.elim hlc
  | disj cs =>
      rw [restrictFormula_disj]
      obtain ⟨c, hc, hca⟩ := (eval_disj_iff cs a).mp heval
      have hrc : (restrictFormula σ c).eval a = true := by
        rw [hlit (hlc c hc) (fun v b hv hm =>
          hagree v b ((mem_vars_disj_iff cs v).mpr ⟨c, hc, hv⟩) hm)]
        exact hca
      have hmk : (mkDisjFromList (cs.map (restrictFormula σ))).eval a = true :=
        (eval_mkDisjFromList_iff _ a).mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hrc⟩
      cases h : mkDisjFromList (cs.map (restrictFormula σ)) with
      | disj es =>
          dsimp only [applyDisjWeak]
          split_ifs
          · rfl
          · rwa [h] at hmk
      | const _ => dsimp only [applyDisjWeak]; rwa [h] at hmk
      | var _ => dsimp only [applyDisjWeak]; rwa [h] at hmk
      | neg _ => dsimp only [applyDisjWeak]; rwa [h] at hmk

/-- Helper: append a valid `2`-premise width-`≤ W` semantic derivation block onto an existing valid
line buffer, returning the index of the appended block's last line. -/
private structure SemBuf (n W : Nat) (Ax : SemLine n → Prop) where
  lines : List (SemLine n)
  width_le : ∀ l ∈ lines, l.vars.card ≤ W
  valid : ∀ (k : Nat) (hk : k < lines.length),
    Ax (lines[k]'hk) ∨
    ∃ idxs : List Nat, idxs.length ≤ 2 ∧ (∀ idx ∈ idxs, idx < k) ∧
      ∀ a : Assignment n,
        (∀ idx ∈ idxs, (lines[idx]?.getD (semTrue n)).eval a = true) →
        (lines[k]'hk).eval a = true

private def SemBuf.pushLine {n W : Nat} {Ax : SemLine n → Prop} (buf : SemBuf n W Ax)
    (l : SemLine n) (hw : l.vars.card ≤ W)
    (hjust : Ax l ∨
      ∃ idxs : List Nat, idxs.length ≤ 2 ∧ (∀ idx ∈ idxs, idx < buf.lines.length) ∧
        ∀ a : Assignment n,
          (∀ idx ∈ idxs, (buf.lines[idx]?.getD (semTrue n)).eval a = true) →
          l.eval a = true) : SemBuf n W Ax where
  lines := buf.lines ++ [l]
  width_le := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact buf.width_le x h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hw
  valid := fun k hk => by
    have hlen : (buf.lines ++ [l]).length = buf.lines.length + 1 := by simp
    by_cases hkb : k < buf.lines.length
    · rw [List.getElem_append_left hkb]
      rcases buf.valid k hkb with hax | ⟨idxs, hilen, hilt, himp⟩
      · exact Or.inl hax
      · refine Or.inr ⟨idxs, hilen, hilt, fun a ha => himp a fun idx hidx => ?_⟩
        have hlt : idx < buf.lines.length := Nat.lt_trans (hilt idx hidx) hkb
        simpa only [List.getElem?_append_left hlt] using ha idx hidx
    · have hkeq : k = buf.lines.length := by omega
      subst hkeq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      rcases hjust with hax | ⟨idxs, hilen, hilt, himp⟩
      · exact Or.inl hax
      · refine Or.inr ⟨idxs, hilen, hilt, fun a ha => himp a fun idx hidx => ?_⟩
        have hlt : idx < buf.lines.length := hilt idx hidx
        simpa only [List.getElem?_append_left hlt] using ha idx hidx

private def SemBuf.graftDeriv {n W W' : Nat} {Ax : SemLine n → Prop}
    (buf : SemBuf n W Ax) {goal : SemLine n} (hW : W' ≤ W)
    (d : SemDeriv n 2 W' Ax goal) :
    { p : SemBuf n W Ax × Nat //
      p.2 < p.1.lines.length ∧
      (p.1.lines[p.2]?) = some goal ∧
      ∀ i < buf.lines.length, p.1.lines[i]? = buf.lines[i]? } := by
  let off := buf.lines.length
  let newLines := buf.lines ++ d.lines
  have hvalid : ∀ (k : Nat) (hk : k < newLines.length),
      Ax (newLines[k]'hk) ∨
      ∃ idxs : List Nat, idxs.length ≤ 2 ∧ (∀ idx ∈ idxs, idx < k) ∧
        ∀ a : Assignment n,
          (∀ idx ∈ idxs, (newLines[idx]?.getD (semTrue n)).eval a = true) →
          (newLines[k]'hk).eval a = true := by
    intro k hk
    by_cases hkb : k < off
    · rw [List.getElem_append_left hkb]
      rcases buf.valid k hkb with hax | ⟨idxs, hilen, hilt, himp⟩
      · exact Or.inl hax
      · refine Or.inr ⟨idxs, hilen, hilt, fun a ha => himp a fun idx hidx => ?_⟩
        have hlt : idx < off := Nat.lt_trans (hilt idx hidx) hkb
        simpa only [newLines, List.getElem?_append_left hlt] using ha idx hidx
    · have hge : off ≤ k := by omega
      have hkd : k - off < d.lines.length := by simp only [newLines, List.length_append] at hk; omega
      rw [List.getElem_append_right hge]
      rcases d.valid (k - off) hkd with hax | ⟨idxs, hilen, hilt, himp⟩
      · exact Or.inl hax
      · refine Or.inr ⟨idxs.map (· + off), by simp [hilen], fun idx hidx => ?_, fun a ha => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hidx
          have := hilt j hj; omega
        · refine himp a fun j hj => ?_
          have hja := ha (j + off) (List.mem_map.mpr ⟨j, hj, rfl⟩)
          have heq : newLines[j + off]? = d.lines[j]? := by
            dsimp only [newLines]
            rw [List.getElem?_append_right (by omega)]
            congr 1; omega
          simpa only [heq] using hja
  let buf' : SemBuf n W Ax :=
    { lines := newLines
      width_le := fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · exact buf.width_le l h1
        · exact le_trans (d.width_le l h2) hW
      valid := hvalid }
  have hd_pos : 0 < d.lines.length := List.length_pos_of_ne_nil d.nonempty
  let outIdx := off + (d.lines.length - 1)
  have hout_lt : outIdx < buf'.lines.length := by simp [buf', newLines, outIdx, off]; omega
  refine ⟨⟨buf', outIdx⟩, hout_lt, ?_, fun i hi => List.getElem?_append_left hi⟩
  dsimp only [buf', newLines, outIdx]
  rw [List.getElem?_append_right (by omega)]
  have hsub : off + (d.lines.length - 1) - off = d.lines.length - 1 := by omega
  rw [hsub, List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem d.nonempty, d.last_eq]

private theorem restrictFormula_mkNeg {n : Nat} (σ : FormulaAssign n) (Z : MergedForm n) :
    restrictFormula σ (mkNeg Z) = mkNeg (restrictFormula σ Z) := by
  cases Z <;> rfl

private theorem disjElems_mem_subforms {n : Nat} (w z : MergedForm n)
    (hz : z ∈ disjElems w) : z ∈ w.subforms := by
  cases w with
  | const b =>
      cases b
      · simp [disjElems] at hz
      · simp [disjElems] at hz; subst hz; exact mem_subforms_self _
  | var _ => simp [disjElems] at hz; subst hz; exact mem_subforms_self _
  | neg _ => simp [disjElems] at hz; subst hz; exact mem_subforms_self _
  | disj ds => exact child_mem_subforms_disj hz

/-- Pure variable restriction `varAssignOfPartial ρ` commutes unconditionally with `mkOr`. -/
private theorem restrictFormula_varAssign_mkOr {n : Nat} (ρ : PartialAssign n)
    {X Y : MergedForm n} (hX : IsCanonical X) (hY : IsCanonical Y) :
    restrictFormula (varAssignOfPartial ρ) (mkOr X Y) =
      mkOr (restrictFormula (varAssignOfPartial ρ) X) (restrictFormula (varAssignOfPartial ρ) Y) := by
  let σ := varAssignOfPartial ρ
  have h31 := (gt24_lemma31_mkOr σ hX hY).1
  rw [h31]
  set M := mkOr (restrictFormula σ X) (restrictFormula σ Y)
  change restrictFormula σ M = M
  have hMcan : IsCanonical M :=
    isCanonical_mkOr (restrictFormula_isCanonical σ hX) (restrictFormula_isCanonical σ hY)
  by_cases hct : M = .const true
  · rw [hct]; rfl
  have hnt : .const true ∉ [restrictFormula σ X, restrictFormula σ Y] := fun hm => hct (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h2
    · change mkOr _ _ = _; rw [← h1, mkOr_const_true_left]
    · change mkOr _ _ = _; rw [← h2, mkOr_comm, mkOr_const_true_left])
  have hall_fix : ∀ z ∈ disjElems M, restrictFormula σ z = z := by
    intro z hz
    have hde := (disjElems_mkDisjFromList_iff (xs := [restrictFormula σ X, restrictFormula σ Y])
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact restrictFormula_isCanonical σ hX
        · exact restrictFormula_isCanonical σ hY) hnt z).mp hz
    obtain ⟨x, hx, hzx⟩ := hde
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact restrictFormula_idemp_of_mem_subforms σ hX (disjElems_mem_subforms _ z hzx)
    · exact restrictFormula_idemp_of_mem_subforms σ hY (disjElems_mem_subforms _ z hzx)
  cases hM : M with
  | const b => rfl
  | var v => exact hall_fix (.var v) (by rw [hM]; exact List.mem_singleton_self _)
  | neg φ => exact hall_fix (.neg φ) (by rw [hM]; exact List.mem_singleton_self _)
  | disj es =>
      rw [restrictFormula_disj]
      have hmap : es.map (restrictFormula σ) = es :=
        (List.map_congr_left (g := id) fun e he => hall_fix e (by rw [hM]; exact he)).trans
          (List.map_id _)
      rw [hM] at hMcan
      rw [hmap, mkDisjFromList_of_canonical_disj hMcan]
      simp [applyDisjWeak, σ, disjIsWeakened_varAssignOfPartial]

/-- If `(U | σ).eval a ∨ (V | σ).eval a` holds, then `((mkOr U V) | σ).eval a = true`. -/
private theorem eval_restrictFormula_mkOr_of_or {n : Nat} (σ : FormulaAssign n)
    {U V : MergedForm n} (hU : IsCanonical U) (hV : IsCanonical V) (a : Assignment n)
    (hor : (restrictFormula σ U).eval a = true ∨ (restrictFormula σ V).eval a = true) :
    (restrictFormula σ (mkOr U V)).eval a = true := by
  have h31 := gt24_lemma31_mkOr σ hU hV
  by_cases hct : restrictFormula σ (mkOr U V) = .const true
  · rw [hct]; rfl
  by_cases hcf : restrictFormula σ (mkOr U V) = .const false
  · exfalso
    set M := mkOr (restrictFormula σ U) (restrictFormula σ V)
    have h1 : restrictFormula σ M = .const false := h31.1.symm.trans hcf
    have hMeval : M.eval a = true := by simp [M, eval_mkOr, hor]
    have hMcan : IsCanonical M :=
      isCanonical_mkOr (restrictFormula_isCanonical σ hU) (restrictFormula_isCanonical σ hV)
    by_cases hMt : M = .const true
    · rw [hMt] at h1; cases h1
    have hnt : .const true ∉ [restrictFormula σ U, restrictFormula σ V] := fun hm => hMt (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1' | h2'
      · change mkOr _ _ = _; rw [← h1', mkOr_const_true_left]
      · change mkOr _ _ = _; rw [← h2', mkOr_comm, mkOr_const_true_left])
    have hall_fix : ∀ z ∈ disjElems M, restrictFormula σ z = z := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := (disjElems_mkDisjFromList_iff
        (xs := [restrictFormula σ U, restrictFormula σ V]) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact restrictFormula_isCanonical σ hU
          · exact restrictFormula_isCanonical σ hV) hnt z).mp hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact restrictFormula_idemp_of_mem_subforms σ hU (disjElems_mem_subforms _ z hzx)
      · exact restrictFormula_idemp_of_mem_subforms σ hV (disjElems_mem_subforms _ z hzx)
    cases hM : M with
    | const b => rw [hM] at hMeval h1; cases b; cases hMeval; cases h1
    | var v =>
        have hf := hall_fix (.var v) (by rw [hM]; exact List.mem_singleton_self _)
        rw [hM, hf] at h1; cases h1
    | neg φ =>
        have hf := hall_fix (.neg φ) (by rw [hM]; exact List.mem_singleton_self _)
        rw [hM, hf] at h1; cases h1
    | disj es =>
        have hmap : es.map (restrictFormula σ) = es :=
          (List.map_congr_left (g := id) fun e he => hall_fix e (by rw [hM]; exact he)).trans
            (List.map_id _)
        rw [hM] at hMcan
        rw [hM, restrictFormula_disj, hmap, mkDisjFromList_of_canonical_disj hMcan] at h1
        dsimp only [applyDisjWeak] at h1; split_ifs at h1; cases h1
  · have hnc : ∀ b, restrictFormula σ (mkOr U V) ≠ .const b := fun b => by cases b <;> assumption
    rw [h31.2 hnc, eval_mkOr, Bool.or_eq_true]; exact hor

/-- Unconditional negation-evaluation duality under `toMerged` followed by `| ρ | σ`. -/
private theorem trans_gtNeg_eval {n : Nat} (hn : 0 < n) (ρ : PartialAssign n)
    (σ : FormulaAssign n) (P : BasisForm gt24Basis) (a : Assignment n) :
    (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (toMerged n hn (gtNeg P)))).eval a =
      !(restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (toMerged n hn P))).eval a := by
  rw [toMerged_gtNeg]
  cases toMerged n hn P with
  | const b => simp [cancelNeg, restrictFormula, eval]
  | var v => simp [cancelNeg, restrictFormula, restrictFormula_mkNeg, eval_mkNeg]
  | neg ψ => simp [cancelNeg, restrictFormula, restrictFormula_mkNeg, eval_mkNeg]
  | disj ds => simp [cancelNeg, restrictFormula, restrictFormula_mkNeg, eval_mkNeg]

/-- Helper: given canonical `A, B` and formula assignment `σ`, find a `≤ 1`-premise witness
(tautology, `mkOr A B | σ` itself, or some `(.disj ds, true) ∈ σ`) semantically implying
`(A | σ).eval a ∨ (B | σ).eval a`. -/
private theorem cut_premise_witness {n : Nat} {σ : FormulaAssign n}
    {A B : MergedForm n} (hA : IsCanonical A) (hB : IsCanonical B) :
    (∀ a : Assignment n, (restrictFormula σ A).eval a = true ∨ (restrictFormula σ B).eval a = true) ∨
    (∀ a : Assignment n, (restrictFormula σ (mkOr A B)).eval a = true →
      (restrictFormula σ A).eval a = true ∨ (restrictFormula σ B).eval a = true) ∨
    (∃ ds : List (MergedForm n), (.disj ds, true) ∈ σ ∧
      ∀ a : Assignment n, (MergedForm.disj ds).eval a = true →
        (restrictFormula σ A).eval a = true ∨ (restrictFormula σ B).eval a = true) := by
  have h31 := gt24_lemma31_mkOr σ hA hB
  by_cases hct : restrictFormula σ (mkOr A B) = .const true
  · set M := mkOr (restrictFormula σ A) (restrictFormula σ B)
    have h1 : restrictFormula σ M = .const true := h31.1.symm.trans hct
    by_cases hMt : M = .const true
    · left; intro a
      have hev : M.eval a = true := by rw [hMt]; rfl
      simpa [M, eval_mkOr, Bool.or_eq_true] using hev
    have hnt : .const true ∉ [restrictFormula σ A, restrictFormula σ B] := fun hm => hMt (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1' | h2'
      · change mkOr _ _ = _; rw [← h1', mkOr_const_true_left]
      · change mkOr _ _ = _; rw [← h2', mkOr_comm, mkOr_const_true_left])
    have hall_fix : ∀ z ∈ disjElems M, restrictFormula σ z = z := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := (disjElems_mkDisjFromList_iff
        (xs := [restrictFormula σ A, restrictFormula σ B]) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact restrictFormula_isCanonical σ hA
          · exact restrictFormula_isCanonical σ hB) hnt z).mp hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact restrictFormula_idemp_of_mem_subforms σ hA (disjElems_mem_subforms _ z hzx)
      · exact restrictFormula_idemp_of_mem_subforms σ hB (disjElems_mem_subforms _ z hzx)
    have hMcan : IsCanonical M :=
      isCanonical_mkOr (restrictFormula_isCanonical σ hA) (restrictFormula_isCanonical σ hB)
    cases hM : M with
    | const b => cases b; rw [hM] at h1; cases h1; exact False.elim (hMt hM)
    | var v =>
        exfalso
        have hf := hall_fix (.var v) (by rw [hM]; exact List.mem_singleton_self _)
        rw [hM, hf] at h1; cases h1
    | neg φ =>
        exfalso
        have hf := hall_fix (.neg φ) (by rw [hM]; exact List.mem_singleton_self _)
        rw [hM, hf] at h1; cases h1
    | disj es =>
        have hmap : es.map (restrictFormula σ) = es :=
          (List.map_congr_left (g := id) fun e he => hall_fix e (by rw [hM]; exact he)).trans
            (List.map_id _)
        rw [hM] at hMcan
        rw [hM, restrictFormula_disj, hmap, mkDisjFromList_of_canonical_disj hMcan] at h1
        dsimp only [applyDisjWeak] at h1
        split_ifs at h1 with hwk
        · obtain ⟨ds, hds_mem, hds_sub⟩ := (disjIsWeakened_eq_true_iff σ es).mp hwk
          refine Or.inr (Or.inr ⟨ds, hds_mem, fun a ha => ?_⟩)
          obtain ⟨d, hd, hda⟩ := (eval_disj_iff ds a).mp ha
          have hes_t : (MergedForm.disj es).eval a = true := (eval_disj_iff es a).mpr ⟨d, hds_sub d hd, hda⟩
          rw [← hM] at hes_t
          simpa [M, eval_mkOr, Bool.or_eq_true] using hes_t
  · right; left; intro a ha
    by_cases hcf : restrictFormula σ (mkOr A B) = .const false
    · rw [hcf] at ha; cases ha
    · have hnc : ∀ b, restrictFormula σ (mkOr A B) ≠ .const b := fun b => by cases b <;> assumption
      rw [h31.2 hnc, eval_mkOr, Bool.or_eq_true] at ha
      exact ha

/-- Push a prefix-conjunction block over a clause list `cs` (all axioms of `Ax` with variables in `S`,
`S.card ≤ W`) onto `buf`, returning the index of the conjunction line. -/
private def pushClauseConj {n W : Nat} {Ax : SemLine n → Prop} (S : Finset (Fin n)) (hSW : S.card ≤ W) :
    ∀ (buf : SemBuf n W Ax) (cs : List (Clause n)),
      (∀ cl ∈ cs, Ax (clauseSemLine cl) ∧ (clauseSemLine cl).vars ⊆ S) →
      { p : SemBuf n W Ax × Nat //
        p.2 < p.1.lines.length ∧
        (∃ P, p.1.lines[p.2]? = some P ∧ P.vars ⊆ S ∧
          ∀ a : Assignment n, P.eval a = true → ∀ cl ∈ cs, cl.eval a = true) ∧
        ∀ i < buf.lines.length, p.1.lines[i]? = buf.lines[i]? }
  | buf, [], _ =>
      let buf' := buf.pushLine (semTrue n) (by simp [semTrue]) (Or.inr ⟨[], by simp,
        (fun _ h => by cases h), fun _ _ => rfl⟩)
      ⟨⟨buf', buf.lines.length⟩, by simp [buf', SemBuf.pushLine],
        ⟨semTrue n, by simp [buf', SemBuf.pushLine], Finset.empty_subset _, fun _ _ _ h => by cases h⟩,
        fun i hi => by simp [buf', SemBuf.pushLine, List.getElem?_append_left hi]⟩
  | buf, cl :: rest, hcs => by
      have prev := pushClauseConj S hSW buf rest (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      let buf1 := prev.val.1
      let idx1 := prev.val.2
      have hidx1_lt := prev.property.1
      have hPex := prev.property.2.1
      have hpres1 := prev.property.2.2
      let P := buf1.lines[idx1]'hidx1_lt
      have hP_prop : P.vars ⊆ S ∧ ∀ a, P.eval a = true → ∀ x ∈ rest, x.eval a = true := by
        obtain ⟨P0, hP0eq, hP0v, hP0e⟩ := hPex
        have heq : P0 = P := by
          have : some P0 = some P := hP0eq.symm.trans (List.getElem?_eq_getElem hidx1_lt)
          exact Option.some.inj this
        subst heq; exact ⟨hP0v, hP0e⟩
      let clL := clauseSemLine cl
      have hcl_ax := (hcs cl List.mem_cons_self).1
      have hcl_sub := (hcs cl List.mem_cons_self).2
      let buf2 := buf1.pushLine clL (le_trans (Finset.card_le_card hcl_sub) hSW) (Or.inl hcl_ax)
      let idx2 := buf1.lines.length
      let comb := semLineAnd P clL
      have hcomb_sub : comb.vars ⊆ S := Finset.union_subset hP_prop.1 hcl_sub
      have hidx1_lt2 : idx1 < buf2.lines.length := by
        dsimp only [buf2, SemBuf.pushLine, buf1, idx1]; simp; omega
      have hidx2_lt2 : idx2 < buf2.lines.length := by
        dsimp only [buf2, SemBuf.pushLine, idx2]; simp
      let buf3 := buf2.pushLine comb (le_trans (Finset.card_le_card hcomb_sub) hSW)
        (Or.inr ⟨[idx1, idx2], by simp, (fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl <;> assumption), fun a ha => by
          have h1 := ha idx1 List.mem_cons_self
          have h2 := ha idx2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hidx1_b : idx1 < buf1.lines.length := hidx1_lt
          have hg1 : buf2.lines[idx1]? = some P := by
            dsimp only [buf2, SemBuf.pushLine, P]
            rw [List.getElem?_append_left hidx1_b, List.getElem?_eq_getElem hidx1_b]
          have hg2 : buf2.lines[idx2]? = some clL := by simp [buf2, SemBuf.pushLine, idx2]
          rw [hg1] at h1; rw [hg2] at h2
          simp only [Option.getD_some] at h1 h2
          simp [comb, semLineAnd, h1, h2]⟩)
      refine ⟨⟨buf3, buf2.lines.length⟩, by simp [buf3, SemBuf.pushLine],
        ⟨comb, by simp [buf3, SemBuf.pushLine], hcomb_sub, fun a ha x hx => ?_⟩,
        fun i hi => ?_⟩
      · simp only [comb, semLineAnd, Bool.and_eq_true] at ha
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ha.2
        · exact hP_prop.2 a ha.1 x hr
      · have hi1 : i < buf1.lines.length := by
          have := hpres1 i hi
          by_contra hge; push Not at hge
          have hnone : buf1.lines[i]? = none := List.getElem?_eq_none hge
          rw [hnone] at this
          have hsome : buf.lines[i]? = some (buf.lines[i]'hi) := List.getElem?_eq_getElem hi
          rw [hsome] at this; cases this
        have hi2 : i < buf2.lines.length := by simp [buf2, SemBuf.pushLine]; omega
        rw [show buf3.lines[i]? = buf2.lines[i]? from List.getElem?_append_left hi2,
          show buf2.lines[i]? = buf1.lines[i]? from List.getElem?_append_left hi1, hpres1 i hi]

-- Fold forced variable assignments from `σ` for `vs ⊆ S` onto an existing line `P` (`P.vars ⊆ S`,
-- `S.card ≤ W`) in `buf`, preserving `vars ⊆ S` at every binary `semLineAnd` step.
private noncomputable def foldForcedVars {m n r cNum cDen W : Nat} {L' : F2LinSys m n}
    {σ : FormulaAssign n} (hσFA : IsFormulaAssign σ)
    (hσF : ∀ D β, (D, β) ∈ σ → IsForced L' r cNum cDen D β)
    (hWσ : ∀ D β, (D, β) ∈ σ → (L'.graph.ext r D.vars).card ≤ W)
    (S : Finset (Fin n)) (hSW : S.card ≤ W) :
    ∀ (buf : SemBuf n W (fun s => ∃ cl ∈ f2LinSysToCNF L', s = clauseSemLine cl))
      (idx0 : Nat) (hidx0 : idx0 < buf.lines.length) (_ : (buf.lines[idx0]'hidx0).vars ⊆ S)
      (vs : List (Fin n)), (∀ v ∈ vs, v ∈ S) →
      { p : SemBuf n W (fun s => ∃ cl ∈ f2LinSysToCNF L', s = clauseSemLine cl) × Nat //
        p.2 < p.1.lines.length ∧
        (∃ Q, p.1.lines[p.2]? = some Q ∧ Q.vars ⊆ S ∧
          ∀ a : Assignment n, Q.eval a = true →
            (buf.lines[idx0]'hidx0).eval a = true ∧
            ∀ v ∈ vs, ∀ b, (.var v, b) ∈ σ → a v = b) ∧
        ∀ i < buf.lines.length, p.1.lines[i]? = buf.lines[i]? }
  | buf, idx0, hidx0, hP0, [], _ =>
      ⟨⟨buf, idx0⟩, hidx0, ⟨buf.lines[idx0]'hidx0, List.getElem?_eq_getElem hidx0, hP0,
        fun _ ha => ⟨ha, fun _ h => by cases h⟩⟩, fun _ _ => rfl⟩
  | buf, idx0, hidx0, hP0, v :: rest, hvs => by
      have prev := foldForcedVars hσFA hσF hWσ S hSW buf idx0 hidx0 hP0 rest
        (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
      let buf1 := prev.val.1
      let idx1 := prev.val.2
      have hidx1_lt := prev.property.1
      have hQex := prev.property.2.1
      have hpres1 := prev.property.2.2
      let Q := buf1.lines[idx1]'hidx1_lt
      have hQ_prop : Q.vars ⊆ S ∧
          ∀ a, Q.eval a = true → (buf.lines[idx0]'hidx0).eval a = true ∧
            ∀ u ∈ rest, ∀ b, (.var u, b) ∈ σ → a u = b := by
        obtain ⟨Q0, hQ0eq, hQ0v, hQ0e⟩ := hQex
        have heq : Q0 = Q := Option.some.inj (hQ0eq.symm.trans (List.getElem?_eq_getElem hidx1_lt))
        subst heq; exact ⟨hQ0v, hQ0e⟩
      cases hlv : lookupVar σ v with
      | none =>
          refine ⟨⟨buf1, idx1⟩, hidx1_lt, ⟨Q, List.getElem?_eq_getElem hidx1_lt, hQ_prop.1,
            fun a ha => ⟨(hQ_prop.2 a ha).1, fun u hu b hmem => ?_⟩⟩, hpres1⟩
          rcases List.mem_cons.mp hu with rfl | hr
          · exact False.elim ((lookupVar_eq_none_iff σ u).mp hlv b hmem)
          · exact (hQ_prop.2 a ha).2 u hr b hmem
      | some b =>
          have hmem : (.var v, b) ∈ σ := (lookupVar_eq_some_iff hσFA.1 v b).mp hlv
          have hgr := buf1.graftDeriv (hWσ (.var v) b hmem)
            (gt24_prop16_forced_semDeriv (hσF (.var v) b hmem))
          let buf2 := hgr.val.1
          let idxv := hgr.val.2
          have hidxv_lt := hgr.property.1
          have hidxv_eq := hgr.property.2.1
          have hpres2 := hgr.property.2.2
          let vLine := mergedToSemLine (if b then .var v else mkNeg (.var v))
          have hvLine_sub : vLine.vars ⊆ S := by
            have hveq : vLine.vars = {v} := by cases b <;> simp [vLine, mergedToSemLine, vars]
            rw [hveq]; exact Finset.singleton_subset_iff.mpr (hvs v List.mem_cons_self)
          let comb := semLineAnd Q vLine
          have hcomb_sub : comb.vars ⊆ S := Finset.union_subset hQ_prop.1 hvLine_sub
          have hidx1_lt2 : idx1 < buf2.lines.length := by
            by_contra hge; push Not at hge
            have h1 := hpres2 idx1 hidx1_lt
            rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hidx1_lt] at h1; cases h1
          let buf3 := buf2.pushLine comb (le_trans (Finset.card_le_card hcomb_sub) hSW)
            (Or.inr ⟨[idx1, idxv], by simp, (fun j hj => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl <;> assumption), fun a ha => by
              have h1 := ha idx1 List.mem_cons_self
              have h2 := ha idxv (List.mem_cons_of_mem _ List.mem_cons_self)
              have hg1 : buf2.lines[idx1]? = some Q := by
                rw [hpres2 idx1 hidx1_lt, List.getElem?_eq_getElem hidx1_lt]
              rw [hg1] at h1; rw [hidxv_eq] at h2
              simp only [Option.getD_some] at h1 h2
              simp [comb, semLineAnd, vLine, h1, h2]⟩)
          refine ⟨⟨buf3, buf2.lines.length⟩, by simp [buf3, SemBuf.pushLine],
            ⟨comb, by simp [buf3, SemBuf.pushLine], hcomb_sub, fun a ha => ?_⟩, fun i hi => ?_⟩
          · simp only [comb, semLineAnd, Bool.and_eq_true] at ha
            refine ⟨(hQ_prop.2 a ha.1).1, fun u hu b' hmem' => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hr
            · have hbeq : b' = b := hσFA.1 (.var u) b' b hmem' hmem
              subst hbeq
              have hv := ha.2
              cases b' <;> simpa [vLine, mergedToSemLine, mkNeg, eval] using hv
            · exact (hQ_prop.2 a ha.1).2 u hr b' hmem'
          · have hi1 : i < buf1.lines.length := by
              by_contra hge; push Not at hge
              have h1 := hpres1 i hi
              rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hi] at h1; cases h1
            have hi2 : i < buf2.lines.length := by
              by_contra hge; push Not at hge
              have h1 := hpres2 i hi1
              rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hi1] at h1; cases h1
            rw [show buf3.lines[i]? = buf2.lines[i]? from List.getElem?_append_left hi2,
              hpres2 i hi1, hpres1 i hi]

-- Materialize a `≤ 1`-premise witness in `buf` for a `shRuleCut` side `(A', B')` whose restricted
-- disjunction `mkOr A' B' | σ` already appears at `pIdx` in `buf`.
private noncomputable def materializeCutPrem {m n r cNum cDen W : Nat} {L' : F2LinSys m n}
    {σ : FormulaAssign n}
    (hσF : ∀ D β, (D, β) ∈ σ → IsForced L' r cNum cDen D β)
    (hWσ : ∀ D β, (D, β) ∈ σ → (L'.graph.ext r D.vars).card ≤ W)
    (buf : SemBuf n W (fun s => ∃ cl ∈ f2LinSysToCNF L', s = clauseSemLine cl))
    (pIdx : Nat) (hpLt : pIdx < buf.lines.length)
    {A' B' : MergedForm n} (hA' : IsCanonical A') (hB' : IsCanonical B')
    (hpEq : buf.lines[pIdx]? = some (mergedToSemLine (restrictFormula σ (mkOr A' B')))) :
    { p : SemBuf n W (fun s => ∃ cl ∈ f2LinSysToCNF L', s = clauseSemLine cl) × Option Nat //
      (∀ j ∈ p.2.toList, j < p.1.lines.length) ∧
      (∀ a : Assignment n,
        (∀ j ∈ p.2.toList, (p.1.lines[j]?.getD (semTrue n)).eval a = true) →
        (restrictFormula σ A').eval a = true ∨ (restrictFormula σ B').eval a = true) ∧
      ∀ i < buf.lines.length, p.1.lines[i]? = buf.lines[i]? } := by
  classical
  have hw := cut_premise_witness (σ := σ) hA' hB'
  by_cases h1 : ∀ a : Assignment n,
      (restrictFormula σ A').eval a = true ∨ (restrictFormula σ B').eval a = true
  · exact ⟨⟨buf, none⟩, fun _ h => by simp at h, fun a _ => h1 a, fun _ _ => rfl⟩
  by_cases h2 : ∀ a : Assignment n, (restrictFormula σ (mkOr A' B')).eval a = true →
      (restrictFormula σ A').eval a = true ∨ (restrictFormula σ B').eval a = true
  · refine ⟨⟨buf, some pIdx⟩, (fun j hj => by simp at hj; subst hj; exact hpLt), fun a ha => ?_, fun _ _ => rfl⟩
    have hpa := ha pIdx (by simp)
    rw [hpEq] at hpa
    exact h2 a hpa
  · have h3 : ∃ ds : List (MergedForm n), (.disj ds, true) ∈ σ ∧
        ∀ a : Assignment n, (MergedForm.disj ds).eval a = true →
          (restrictFormula σ A').eval a = true ∨ (restrictFormula σ B').eval a = true := by
      rcases hw with ha | hb | hc
      · exact False.elim (h1 ha)
      · exact False.elim (h2 hb)
      · exact hc
    let ds := Classical.choose h3
    have hds := Classical.choose_spec h3
    have hgr := buf.graftDeriv (hWσ (.disj ds) true hds.1)
      (gt24_prop16_forced_semDeriv (hσF (.disj ds) true hds.1))
    refine ⟨⟨hgr.val.1, some hgr.val.2⟩,
      (fun j hj => by simp at hj; subst hj; exact hgr.property.1),
      fun a ha => ?_, hgr.property.2.2⟩
    have hga := ha hgr.val.2 (by simp)
    rw [hgr.property.2.1] at hga
    exact hds.2 a hga

/-- **`Lemma 9` (`gt24_lemma9_shoenfield_refutation_to_semRef`, GT '24 Sec. 3.1 & 5):**
Given a `3`-CNF `F : KCNF n 3 m` (`0 < n`), its linear system `L := kcnfToF2LinSys F`, a
Shoenfield DAG refutation `d` of `kcnfToBasisList F`, a compatible partial assignment `ρ` of `L`,
and a forced formula assignment `σ` w.r.t. `L' := L.restrict ρ` such that:
- `3 ≤ W`,
- every `(D, β) ∈ σ` has `(L'.graph.ext r D.vars).card ≤ W`, and
- every line `l ∈ d.lines` has `((toMerged n hn l.formula | ρ) | σ).vars.card ≤ W`,
compiles `d` into a **`2`-premise** (`c = 3` subsets per step), width-`≤ W` semantic refutation
of `f2LinSysToCNF L'`! -/
noncomputable def gt24_lemma9_shoenfield_refutation_to_semRef
    {n m r cNum cDen W : Nat} (hn : 0 < n) (F : KCNF n 3 m)
    (d : DAGFregeDeriv gt24Basis shoenfieldRules (kcnfToBasisList F) gtZero)
    (ρ : PartialAssign n) (hcomp : (kcnfToF2LinSys F).CompatibleAssign ρ)
    (σ : FormulaAssign n) (hσFA : IsFormulaAssign σ)
    (hσF : ∀ D β, (D, β) ∈ σ → IsForced ((kcnfToF2LinSys F).restrict ρ) r cNum cDen D β)
    (hW3 : 3 ≤ W)
    (hWσ : ∀ D β, (D, β) ∈ σ → (((kcnfToF2LinSys F).restrict ρ).graph.ext r D.vars).card ≤ W)
    (hWlines : ∀ l ∈ d.lines,
      (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (toMerged n hn l.formula))).vars.card ≤ W) :
    SemDeriv n 2 W
      (fun s => ∃ cl ∈ f2LinSysToCNF ((kcnfToF2LinSys F).restrict ρ), s = clauseSemLine cl)
      (semFalse n) := by
  let L := kcnfToF2LinSys F
  let L' := L.restrict ρ
  let Ax : SemLine n → Prop := fun s => ∃ cl ∈ f2LinSysToCNF L', s = clauseSemLine cl
  let transρ : BasisForm gt24Basis → MergedForm n := fun φ =>
    restrictFormula (varAssignOfPartial ρ) (toMerged n hn φ)
  let trans : BasisForm gt24Basis → MergedForm n := fun φ => restrictFormula σ (transρ φ)
  have hcanρ : ∀ φ, IsCanonical (transρ φ) := fun φ =>
    restrictFormula_isCanonical _ (toMerged_isCanonical n hn φ)
  have htrans_or : ∀ A B, trans (gtOr A B) = restrictFormula σ (mkOr (transρ A) (transρ B)) :=
    fun A B => by
      dsimp only [trans, transρ]
      rw [toMerged_gtOr, restrictFormula_varAssign_mkOr ρ (toMerged_isCanonical n hn A)
        (toMerged_isCanonical n hn B)]
  -- Prefix compiler over `0..k` of `d.lines`.
  let rec go : (k : Nat) → (hk : k ≤ d.lines.length) →
      { p : SemBuf n W Ax × List Nat //
        ∃ hplen : p.2.length = k,
        ∀ q (hq : q < k),
          let idx := p.2[q]'(by omega)
          idx < p.1.lines.length ∧
          p.1.lines[idx]? = some (mergedToSemLine (trans (d.lines[q]'(Nat.lt_of_lt_of_le hq hk)).formula)) }
    | 0, _ =>
        ⟨⟨⟨[], (fun _ h => by cases h), (fun _ hk => by cases hk)⟩, []⟩,
          ⟨rfl, fun _ hq => by cases hq⟩⟩
    | k + 1, hk => by
        have prev := go k (by omega)
        let buf0 := prev.val.1
        let idxs0 := prev.val.2
        have hlen0 : idxs0.length = k := prev.property.1
        have hmap0 := prev.property.2
        have hklt : k < d.lines.length := by omega
        let line := d.lines[k]'hklt
        have hw_line : (mergedToSemLine (trans line.formula)).vars.card ≤ W :=
          hWlines line (List.getElem_mem hklt)
        have hval := d.valid k hklt
        dsimp only [DAGFregeLine.validAt] at hval
        rw [List.getElem?_eq_getElem hklt] at hval; dsimp only at hval
        -- Helper to conclude once we have an extended buffer + new index for `trans line.formula`.
        have finish : (buf1 : SemBuf n W Ax) → (newIdx : Nat) →
            newIdx < buf1.lines.length →
            buf1.lines[newIdx]? = some (mergedToSemLine (trans line.formula)) →
            (∀ i < buf0.lines.length, buf1.lines[i]? = buf0.lines[i]?) →
            { p : SemBuf n W Ax × List Nat //
              ∃ hplen : p.2.length = k + 1,
              ∀ q (hq : q < k + 1),
                let idx := p.2[q]'(by omega)
                idx < p.1.lines.length ∧
                p.1.lines[idx]? = some (mergedToSemLine (trans (d.lines[q]'(Nat.lt_of_lt_of_le hq hk)).formula)) } :=
          fun buf1 newIdx hnewLt hnewEq hpres =>
            let idxs1 := idxs0 ++ [newIdx]
            have hlen1 : idxs1.length = k + 1 := by
              dsimp only [idxs1]; rw [List.length_append, List.length_singleton, hlen0]
            ⟨⟨buf1, idxs1⟩, ⟨hlen1, fun q hq => by
              by_cases hqk : q < k
              · have hq0 : q < idxs0.length := by omega
                have hget : idxs1[q]'(by omega) = idxs0[q]'hq0 :=
                  List.getElem_append_left hq0
                have hm := hmap0 q hqk
                have hidxLt1 : idxs0[q]'hq0 < buf1.lines.length := by
                  by_contra hge; push Not at hge
                  have h1 := hpres _ hm.1
                  rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hm.1] at h1; cases h1
                refine ⟨by simpa [hget] using hidxLt1, ?_⟩
                rw [hget, hpres _ hm.1]; exact hm.2
              · have hqe : q = k := by omega
                have hget : idxs1[q]'(by omega) = newIdx := by
                  dsimp only [idxs1]
                  rw [List.getElem_append_right (by omega)]
                  simp [hqe, hlen0]
                refine ⟨by simpa [hget] using hnewLt, ?_⟩
                have hfeq_q : (d.lines[q]'(Nat.lt_of_lt_of_le hq hk)).formula = line.formula := by
                  simp [line, hqe]
                simpa [hget, hfeq_q] using hnewEq⟩⟩
        let Γ := kcnfToBasisList F
        cases hj : (d.lines[k]'hklt).just with
        | hyp j =>
            rw [hj] at hval; dsimp only at hval
            cases hΓ : Γ[j]? with
            | none =>
                have hΓ' := hΓ; dsimp only [Γ] at hΓ'
                rw [hΓ'] at hval; cases hval
            | some g =>
                have hΓ' := hΓ; dsimp only [Γ] at hΓ'
                rw [hΓ'] at hval; dsimp only at hval
                have hfeq : line.formula = g := of_decide_eq_true hval
                have hjlt : j < m := by
                  by_contra hge; push Not at hge
                  have : Γ[j]? = none := List.getElem?_eq_none (by simp [Γ, kcnfToBasisList]; omega)
                  rw [this] at hΓ; cases hΓ
                let i : Fin m := ⟨j, hjlt⟩
                have hg_eq : g = kClauseToBasisForm (F i) := by
                  have : Γ[j]? = some (kClauseToBasisForm (F i)) := by
                    simp [Γ, kcnfToBasisList, i, hjlt]
                  rw [this] at hΓ; exact (Option.some.inj hΓ).symm
                have hlf : line.formula = kClauseToBasisForm (F i) := hfeq.trans hg_eq
                let ψ := transρ (kClauseToBasisForm (F i))
                have hψlc : IsLitClause ψ :=
                  isLitClause_restrict_varAssign ρ (isLitClause_toMerged_kClause hn (F i))
                have hψ_sub_L : ψ.vars ⊆ L.rowSupp i := by
                  intro v hv
                  have h1 := restrictFormula_vars_subset (varAssignOfPartial ρ) _ hv
                  have h2 := toMerged_kClauseToBasisForm_vars hn F i h1
                  simpa [L, kcnfToF2LinSys_rowSupp] using h2
                by_cases hi : i ∈ L'.activeRows
                · -- Row `i` survives `ρ`: derive `ψ` from `parityClauses` of row `i`, fold `≤ 3` forced vars.
                  let S := L'.rowSupp i
                  have hSW : S.card ≤ W := by
                    have hsub : S ⊆ kcnfRowVars F i := by
                      intro v hv
                      have hv1 : v ∈ L.rowSupp i := by
                        simp only [S, L', F2LinSys.rowSupp, F2LinSys.restrict, Finset.mem_filter,
                          Finset.mem_sdiff] at hv
                        exact Finset.mem_filter.mpr ⟨hv.1.1, hv.2⟩
                      simpa [L, kcnfToF2LinSys_rowSupp] using hv1
                    have hc3 : (kcnfRowVars F i).card ≤ 3 := by
                      dsimp only [kcnfRowVars]
                      exact le_trans Finset.card_image_le (by simp)
                    exact le_trans (Finset.card_le_card hsub) (le_trans hc3 hW3)
                  have hψS : ψ.vars ⊆ S := by
                    intro v hv
                    have hvL := hψ_sub_L hv
                    have hnone := restrictFormula_vars_disjoint_dom ρ _ v hv
                    simp only [L, F2LinSys.rowSupp, Finset.mem_filter] at hvL
                    simp only [S, L', F2LinSys.rowSupp, F2LinSys.restrict, Finset.mem_filter,
                      Finset.mem_sdiff, Finset.mem_univ, true_and]
                    exact ⟨⟨hvL.1, by simp [hnone]⟩, hvL.2⟩
                  let vsRow := (List.finRange n).filter fun v => decide (v ∈ S)
                  let cls := parityClauses vsRow (L'.b i)
                  have hcls_ok : ∀ cl ∈ cls, Ax (clauseSemLine cl) ∧ (clauseSemLine cl).vars ⊆ S := by
                    intro cl hcl
                    refine ⟨⟨cl, List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr
                      ⟨List.mem_finRange i, decide_eq_true hi⟩, hcl⟩, rfl⟩, fun v hv => ?_⟩
                    obtain ⟨lt, hlt, rfl⟩ := (mem_clauseVars_iff cl v).mp (List.mem_toFinset.mp hv)
                    exact of_decide_eq_true (List.mem_filter.mp
                      (parityClauses_vars_subset_m vsRow (L'.b i) cl hcl lt hlt)).2
                  have hp1 := pushClauseConj S hSW buf0 cls hcls_ok
                  let buf1 := hp1.val.1
                  let idx1 := hp1.val.2
                  have hidx1_lt := hp1.property.1
                  have hP1ex := hp1.property.2.1
                  have hpres1 := hp1.property.2.2
                  have hP1v : (buf1.lines[idx1]'hidx1_lt).vars ⊆ S := by
                    obtain ⟨P1, hP1eq, hP1v, _⟩ := hP1ex
                    have heq := Option.some.inj (hP1eq.symm.trans (List.getElem?_eq_getElem hidx1_lt))
                    rwa [← heq]
                  have hp2 := foldForcedVars hσFA hσF hWσ S hSW buf1 idx1 hidx1_lt hP1v
                    ψ.vars.toList (fun v hv => hψS (Finset.mem_toList.mp hv))
                  let buf2 := hp2.val.1
                  let idx2 := hp2.val.2
                  have hidx2_lt := hp2.property.1
                  have hQ2ex := hp2.property.2.1
                  have hpres2 := hp2.property.2.2
                  let buf3 := buf2.pushLine (mergedToSemLine (trans line.formula)) hw_line
                    (Or.inr ⟨[idx2], by simp, (fun j hj => by simp at hj; subst hj; exact hidx2_lt), fun a ha => by
                      have hqa := ha idx2 List.mem_cons_self
                      obtain ⟨Q2, hQ2eq, _, hQ2e⟩ := hQ2ex
                      rw [hQ2eq] at hqa; simp only [Option.getD_some] at hqa
                      have hpair := hQ2e a hqa
                      have hP1a := hpair.1
                      have hagree := hpair.2
                      obtain ⟨P1, hP1eq, _, hP1e⟩ := hP1ex
                      have hP1eq' : P1 = buf1.lines[idx1]'hidx1_lt :=
                        Option.some.inj (hP1eq.symm.trans (List.getElem?_eq_getElem hidx1_lt))
                      rw [← hP1eq'] at hP1a
                      have hall_cl := hP1e a hP1a
                      have hrow' : L'.evalRow i a = true := by
                        let Li : F2LinSys m n := { L' with activeRows := {i} }
                        have hcnf : (f2LinSysToCNF Li).eval a = true := by
                          rw [CNF.eval, List.all_eq_true]
                          intro cl hcl
                          obtain ⟨j, hj, hclp⟩ := List.mem_flatMap.mp hcl
                          have hjeq : j = i :=
                            Finset.mem_singleton.mp (of_decide_eq_true (List.mem_filter.mp hj).2)
                          subst hjeq
                          exact hall_cl cl hclp
                        exact (f2LinSysToCNF_eval_iff Li a).mp hcnf i (Finset.mem_singleton_self i)
                      have hrowL : L.evalRow i (F2LinSys.overrideAssign ρ a) = true := by
                        rwa [← F2LinSys.evalRow_restrict_eq L ρ i a]
                      have hψ_true : ψ.eval a = true := by
                        dsimp only [ψ, transρ]
                        rw [restrictFormula_eval_of_varAssign, toMerged_kClauseToBasisForm_eval]
                        exact kcnfToF2LinSys_row_entails_kClause F i _ hrowL
                      have hfinal := eval_restrict_litClause_of_agree hσFA hψlc a
                        (fun v b hv hmem => hagree v (Finset.mem_toList.mpr hv) b hmem) hψ_true
                      simpa [trans, hlf, mergedToSemLine, ψ] using hfinal⟩)
                  exact finish buf3 buf2.lines.length (by simp [buf3, SemBuf.pushLine])
                    (by simp [buf3, SemBuf.pushLine]) (fun r hr => by
                      have hr1 : r < buf1.lines.length := by
                        by_contra hge; push Not at hge
                        have h1 := hpres1 r hr
                        rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hr] at h1; cases h1
                      have hr2 : r < buf2.lines.length := by
                        by_contra hge; push Not at hge
                        have h1 := hpres2 r hr1
                        rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hr1] at h1; cases h1
                      rw [show buf3.lines[r]? = buf2.lines[r]? from List.getElem?_append_left hr2,
                        hpres2 r hr1, hpres1 r hr])
                · -- Row `i` was fully assigned by compatible `ρ`: `ψ.vars = ∅` and `ψ.eval a = true`!
                  have hψ_empty : ψ.vars = ∅ := by
                    ext v; simp only [Finset.notMem_empty, iff_false]
                    intro hv
                    have hvL := hψ_sub_L hv
                    have hnone := restrictFormula_vars_disjoint_dom ρ _ v hv
                    apply hi
                    simp only [L, F2LinSys.rowSupp, Finset.mem_filter] at hvL
                    simp only [L', F2LinSys.restrict, Finset.mem_filter, Finset.mem_sdiff,
                      Finset.mem_univ, true_and]
                    exact ⟨by simp [L, kcnfToF2LinSys], v, ⟨hvL.1, by simp [hnone]⟩, hvL.2⟩
                  have htaut : ∀ a : Assignment n, (trans line.formula).eval a = true := by
                    intro a
                    have hsat := F2LinSys.satisfiesSub_override_of_restrict hcomp (I := {i})
                      (by simp [L, kcnfToF2LinSys]) (a := a) (by
                        intro j hj
                        simp only [Finset.mem_inter, Finset.mem_singleton] at hj
                        rcases hj with ⟨rfl, hjA⟩
                        exact False.elim (hi hjA))
                    have hrowL : L.evalRow i (F2LinSys.overrideAssign ρ a) = true :=
                      hsat i (Finset.mem_singleton_self i)
                    have hψ_true : ψ.eval a = true := by
                      dsimp only [ψ, transρ]
                      rw [restrictFormula_eval_of_varAssign, toMerged_kClauseToBasisForm_eval]
                      exact kcnfToF2LinSys_row_entails_kClause F i _ hrowL
                    have hfinal := eval_restrict_litClause_of_agree hσFA hψlc a
                      (fun v _ hv => by rw [hψ_empty] at hv; exact False.elim (Finset.notMem_empty v hv))
                      hψ_true
                    simpa [trans, hlf, ψ] using hfinal
                  let buf1 := buf0.pushLine (mergedToSemLine (trans line.formula)) hw_line
                    (Or.inr ⟨[], by simp, (fun _ h => by cases h), fun a _ => htaut a⟩)
                  exact finish buf1 buf0.lines.length (by simp [buf1, SemBuf.pushLine])
                    (by simp [buf1, SemBuf.pushLine])
                    (fun r hr => List.getElem?_append_left hr)
        | rule rIdx τ ps =>
            rw [hj] at hval; dsimp only at hval
            -- Split on the 7 rules in `shoenfieldRules`.
            match rIdx with
            | 0 =>
                -- `shRuleEM`: `⊢ ¬(τ 0) ∨ (τ 0)`
                simp only [shoenfieldRules, shRuleEM, List.getElem?_cons_zero, Bool.and_eq_true] at hval
                have hfeq : line.formula = gtOr (gtNeg (τ 0)) (τ 0) :=
                  of_decide_eq_true hval.1.1.1
                let buf1 := buf0.pushLine (mergedToSemLine (trans line.formula)) hw_line
                  (Or.inr ⟨[], by simp, (fun _ h => by cases h), fun a _ => by
                    rw [hfeq]
                    change (trans (gtOr (gtNeg (τ 0)) (τ 0))).eval a = true
                    rw [htrans_or]
                    refine eval_restrictFormula_mkOr_of_or σ (hcanρ _) (hcanρ _) a ?_
                    have hneg := trans_gtNeg_eval hn ρ σ (τ 0) a
                    dsimp only [transρ]
                    rw [hneg]
                    cases (restrictFormula σ (restrictFormula (varAssignOfPartial ρ)
                      (toMerged n hn (τ 0)))).eval a <;> simp⟩)
                exact finish buf1 buf0.lines.length (by simp [buf1, SemBuf.pushLine])
                  (by simp [buf1, SemBuf.pushLine]) (fun r hr => List.getElem?_append_left hr)
            | 1 =>
                -- `shRuleWeak`: `τ 0 ⊢ τ 1 ∨ τ 0`
                simp only [shoenfieldRules, shRuleWeak, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Bool.and_eq_true] at hval
                have hfeq : line.formula = gtOr (τ 1) (τ 0) := of_decide_eq_true hval.1.1.1
                have hplen : ps.length = 1 := of_decide_eq_true hval.1.1.2
                rcases ps with _ | ⟨p0, _ | ⟨_, _⟩⟩
                · cases hplen
                · have hp0lt : p0 < k := of_decide_eq_true (List.all_eq_true.mp hval.1.2 p0 List.mem_cons_self)
                  have hp0eq : (d.lines[p0]'(by omega)).formula = τ 0 := by
                    have hz := List.all_eq_true.mp hval.2 (p0, .var 0) (by simp)
                    rw [List.getElem?_eq_getElem (by omega)] at hz
                    exact of_decide_eq_true hz
                  have hm0 := hmap0 p0 hp0lt
                  let idx0 := idxs0[p0]'(by omega)
                  let buf1 := buf0.pushLine (mergedToSemLine (trans line.formula)) hw_line
                    (Or.inr ⟨[idx0], by simp, (fun j hj => by simp at hj; subst hj; exact hm0.1), fun a ha => by
                      have ha0 := ha idx0 List.mem_cons_self
                      dsimp only [idx0] at ha0
                      rw [hm0.2] at ha0; simp only [Option.getD_some, mergedToSemLine, hp0eq] at ha0
                      rw [hfeq]
                      change (trans (gtOr (τ 1) (τ 0))).eval a = true
                      rw [htrans_or]
                      exact eval_restrictFormula_mkOr_of_or σ (hcanρ _) (hcanρ _) a (Or.inr ha0)⟩)
                  exact finish buf1 buf0.lines.length (by simp [buf1, SemBuf.pushLine])
                    (by simp [buf1, SemBuf.pushLine]) (fun r hr => List.getElem?_append_left hr)
                · cases hplen
            | 2 =>
                -- `shRuleCut`: `τ 0 ∨ τ 1, ¬(τ 0) ∨ τ 2 ⊢ τ 1 ∨ τ 2`
                simp only [shoenfieldRules, shRuleCut, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Bool.and_eq_true] at hval
                have hfeq : line.formula = gtOr (τ 1) (τ 2) := of_decide_eq_true hval.1.1.1
                have hplen : ps.length = 2 := of_decide_eq_true hval.1.1.2
                rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨_, _⟩⟩⟩
                · cases hplen
                · cases hplen
                · have hp0lt : p0 < k := of_decide_eq_true (List.all_eq_true.mp hval.1.2 p0 List.mem_cons_self)
                  have hp1lt : p1 < k := of_decide_eq_true
                    (List.all_eq_true.mp hval.1.2 p1 (List.mem_cons_of_mem _ List.mem_cons_self))
                  have hp0eq : (d.lines[p0]'(by omega)).formula = gtOr (τ 0) (τ 1) := by
                    have hz := List.all_eq_true.mp hval.2 (p0, gtOr (.var 0) (.var 1)) (by simp)
                    rw [List.getElem?_eq_getElem (by omega)] at hz; exact of_decide_eq_true hz
                  have hp1eq : (d.lines[p1]'(by omega)).formula = gtOr (gtNeg (τ 0)) (τ 2) := by
                    have hz := List.all_eq_true.mp hval.2 (p1, gtOr (gtNeg (.var 0)) (.var 2)) (by simp)
                    rw [List.getElem?_eq_getElem (by omega)] at hz; exact of_decide_eq_true hz
                  have hm0 := hmap0 p0 hp0lt
                  have hm1 := hmap0 p1 hp1lt
                  let idx0 := idxs0[p0]'(by omega)
                  let idx1 := idxs0[p1]'(by omega)
                  have hpe0 : buf0.lines[idx0]? =
                      some (mergedToSemLine (restrictFormula σ (mkOr (transρ (τ 0)) (transρ (τ 1))))) := by
                    simpa [hp0eq, htrans_or] using hm0.2
                  have hw1 := materializeCutPrem hσF hWσ buf0 idx0 hm0.1 (hcanρ (τ 0)) (hcanρ (τ 1)) hpe0
                  let buf1 := hw1.val.1
                  let opt1 := hw1.val.2
                  have hidx1_lt1 : idx1 < buf1.lines.length := by
                    by_contra hge; push Not at hge
                    have h1 := hw1.property.2.2 idx1 hm1.1
                    rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hm1.1] at h1; cases h1
                  have hpe1 : buf1.lines[idx1]? =
                      some (mergedToSemLine (restrictFormula σ (mkOr (transρ (gtNeg (τ 0))) (transρ (τ 2))))) := by
                    rw [hw1.property.2.2 idx1 hm1.1]
                    simpa [hp1eq, htrans_or] using hm1.2
                  have hw2 := materializeCutPrem hσF hWσ buf1 idx1 hidx1_lt1
                    (hcanρ (gtNeg (τ 0))) (hcanρ (τ 2)) hpe1
                  let buf2 := hw2.val.1
                  let opt2 := hw2.val.2
                  let cutPrems := opt1.toList ++ opt2.toList
                  have hcutLen : cutPrems.length ≤ 2 := by
                    cases h1 : opt1 <;> cases h2 : opt2 <;> simp [cutPrems, h1, h2]
                  have hcutLt : ∀ j ∈ cutPrems, j < buf2.lines.length := by
                    intro j hj
                    rcases List.mem_append.mp hj with h1 | h2
                    · have hj1 := hw1.property.1 j h1
                      by_contra hge; push Not at hge
                      have hpr := hw2.property.2.2 j hj1
                      rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hj1] at hpr; cases hpr
                    · exact hw2.property.1 j h2
                  let buf3 := buf2.pushLine (mergedToSemLine (trans line.formula)) hw_line
                    (Or.inr ⟨cutPrems, hcutLen, hcutLt, fun a ha => by
                      have hor1 := hw1.property.2.1 a fun j hj => by
                        have hja := ha j (List.mem_append_left _ hj)
                        rwa [hw2.property.2.2 j (hw1.property.1 j hj)] at hja
                      have hor2 := hw2.property.2.1 a fun j hj =>
                        ha j (List.mem_append_right _ hj)
                      have hneg := trans_gtNeg_eval hn ρ σ (τ 0) a
                      have hor12 : (restrictFormula σ (transρ (τ 1))).eval a = true ∨
                          (restrictFormula σ (transρ (τ 2))).eval a = true := by
                        rcases hor1 with hP | hQ
                        · rcases hor2 with hnP | hR
                          · dsimp only [transρ] at hP hnP; rw [hneg, hP] at hnP; cases hnP
                          · exact Or.inr hR
                        · exact Or.inl hQ
                      rw [hfeq]
                      change (trans (gtOr (τ 1) (τ 2))).eval a = true
                      rw [htrans_or]
                      exact eval_restrictFormula_mkOr_of_or σ (hcanρ _) (hcanρ _) a hor12⟩)
                  exact finish buf3 buf2.lines.length (by simp [buf3, SemBuf.pushLine])
                    (by simp [buf3, SemBuf.pushLine]) (fun r hr => by
                      have hr1 : r < buf1.lines.length := by
                        by_contra hge; push Not at hge
                        have h1 := hw1.property.2.2 r hr
                        rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hr] at h1; cases h1
                      have hr2 : r < buf2.lines.length := by
                        by_contra hge; push Not at hge
                        have h1 := hw2.property.2.2 r hr1
                        rw [List.getElem?_eq_none hge, List.getElem?_eq_getElem hr1] at h1; cases h1
                      rw [show buf3.lines[r]? = buf2.lines[r]? from List.getElem?_append_left hr2,
                        hw2.property.2.2 r hr1, hw1.property.2.2 r hr])
                · cases hplen
            | 3 =>
                -- `shRuleContr`: `τ 0 ∨ τ 0 ⊢ τ 0` (`toMerged` already collapses `mkOr p p = p`!)
                simp only [shoenfieldRules, shRuleContr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Bool.and_eq_true] at hval
                have hfeq : line.formula = τ 0 := of_decide_eq_true hval.1.1.1
                have hplen : ps.length = 1 := of_decide_eq_true hval.1.1.2
                rcases ps with _ | ⟨p0, _ | ⟨_, _⟩⟩
                · cases hplen
                · have hp0lt : p0 < k := of_decide_eq_true (List.all_eq_true.mp hval.1.2 p0 List.mem_cons_self)
                  have hp0eq : (d.lines[p0]'(by omega)).formula = gtOr (τ 0) (τ 0) := by
                    have hz := List.all_eq_true.mp hval.2 (p0, gtOr (.var 0) (.var 0)) (by simp)
                    rw [List.getElem?_eq_getElem (by omega)] at hz; exact of_decide_eq_true hz
                  have hm0 := hmap0 p0 hp0lt
                  have heq_t : trans (gtOr (τ 0) (τ 0)) = trans (τ 0) := by
                    dsimp only [trans, transρ]; rw [toMerged_gtOr, mkOr_idem (toMerged_isCanonical n hn _)]
                  exact finish buf0 (idxs0[p0]'(by omega)) hm0.1
                    (by simpa [hp0eq, hfeq, heq_t] using hm0.2) (fun _ _ => rfl)
                · cases hplen
            | 4 =>
                -- `shRuleAssoc`: `(τ 0 ∨ τ 1) ∨ τ 2 ⊢ τ 0 ∨ (τ 1 ∨ τ 2)` (`mkOr_assoc`!)
                simp only [shoenfieldRules, shRuleAssoc, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Bool.and_eq_true] at hval
                have hfeq : line.formula = gtOr (τ 0) (gtOr (τ 1) (τ 2)) := of_decide_eq_true hval.1.1.1
                have hplen : ps.length = 1 := of_decide_eq_true hval.1.1.2
                rcases ps with _ | ⟨p0, _ | ⟨_, _⟩⟩
                · cases hplen
                · have hp0lt : p0 < k := of_decide_eq_true (List.all_eq_true.mp hval.1.2 p0 List.mem_cons_self)
                  have hp0eq : (d.lines[p0]'(by omega)).formula = gtOr (gtOr (τ 0) (τ 1)) (τ 2) := by
                    have hz := List.all_eq_true.mp hval.2
                      (p0, gtOr (gtOr (.var 0) (.var 1)) (.var 2)) (by simp)
                    rw [List.getElem?_eq_getElem (by omega)] at hz; exact of_decide_eq_true hz
                  have hm0 := hmap0 p0 hp0lt
                  have heq_t : trans (gtOr (gtOr (τ 0) (τ 1)) (τ 2)) =
                      trans (gtOr (τ 0) (gtOr (τ 1) (τ 2))) := by
                    dsimp only [trans, transρ]
                    rw [toMerged_gtOr, toMerged_gtOr, toMerged_gtOr, toMerged_gtOr,
                      mkOr_assoc (toMerged_isCanonical n hn _) (toMerged_isCanonical n hn _)
                        (toMerged_isCanonical n hn _)]
                  exact finish buf0 (idxs0[p0]'(by omega)) hm0.1
                    (by simpa [hp0eq, hfeq, heq_t] using hm0.2) (fun _ _ => rfl)
                · cases hplen
            | 5 =>
                -- `shRuleOne`: `⊢ 1`
                simp only [shoenfieldRules, shRuleOne, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Bool.and_eq_true] at hval
                have hfeq : line.formula = gtOne := of_decide_eq_true hval.1.1.1
                let buf1 := buf0.pushLine (mergedToSemLine (trans line.formula)) hw_line
                  (Or.inr ⟨[], by simp, (fun _ h => by cases h), fun _ _ => by
                    rw [hfeq]; rfl⟩)
                exact finish buf1 buf0.lines.length (by simp [buf1, SemBuf.pushLine])
                  (by simp [buf1, SemBuf.pushLine]) (fun r hr => List.getElem?_append_left hr)
            | 6 =>
                -- `shRuleNotZero`: `⊢ ¬0`
                simp only [shoenfieldRules, shRuleNotZero, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Bool.and_eq_true] at hval
                have hfeq : line.formula = gtNeg gtZero := of_decide_eq_true hval.1.1.1
                let buf1 := buf0.pushLine (mergedToSemLine (trans line.formula)) hw_line
                  (Or.inr ⟨[], by simp, (fun _ h => by cases h), fun _ _ => by
                    rw [hfeq]; rfl⟩)
                exact finish buf1 buf0.lines.length (by simp [buf1, SemBuf.pushLine])
                  (by simp [buf1, SemBuf.pushLine]) (fun r hr => List.getElem?_append_left hr)
            | rIdx + 7 =>
                simp [shoenfieldRules] at hval
  have hfin := go d.lines.length (Nat.le_refl _)
  let buf := hfin.val.1
  let idxs := hfin.val.2
  have hlen : idxs.length = d.lines.length := hfin.property.1
  have hmap := hfin.property.2
  have hout_lt := d.out_lt
  have hout := hmap d.outIdx hout_lt
  let outSemIdx := idxs[d.outIdx]'(by omega)
  have houtEq : buf.lines[outSemIdx]? = some (mergedToSemLine (.const false)) := by
    simpa [d.out_eq, trans, transρ, toMerged_gtZero, restrictFormula] using hout.2
  let bufFinal := buf.pushLine (semFalse n) (by simp [semFalse])
    (Or.inr ⟨[outSemIdx], by simp, (fun j hj => by simp at hj; subst hj; exact hout.1), fun a ha => by
      have h1 := ha outSemIdx List.mem_cons_self
      rw [houtEq] at h1; simp [mergedToSemLine, eval] at h1⟩)
  exact { lines := bufFinal.lines
          width_le := bufFinal.width_le
          valid := bufFinal.valid
          nonempty := by simp [bufFinal, SemBuf.pushLine]
          last_eq := by simp [bufFinal, SemBuf.pushLine] }

end PNP.GT24ForcedSemanticCompilation

