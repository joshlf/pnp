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

/-!
# Merge Resolution Hierarchy Foundations & `Proposition 6.1` (`[VLFK23, Section 6.1]`)

This module establishes the shared extended-chain `X`-elimination engine, single-block
`W`-axiom regularity/polarity lemmas, `ClauseSetEq` self-resolvent preprocessing, and
**`Proposition 6.1`** (`RMA` `O(n log n)` vs `LRMA` `Ω(n^2 log n)` on `FormulaF1`) from
Vinyals, Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`):

1. **Shared `ExtChainCNF` `X`-Chain, Polarity, & Preprocessing Tools (`Section 1`):**
   - `finishExtChainFromWBridges`: completes any strong or non-SR `W`-bridge prefix into a
     full `O(n log n)` refutation of `ExtChainCNF spec`.
   - `ext_wDeriv_singleBlock`, `lemma_6_3_no_opposite_clauses`, `no_merge_on_unique_lit`,
     `AtMostOneWPol`, and `elimSetEqWBlocks_lrml`.
2. **`Proposition 6.1` (`RMA` `O(n log n)` vs `LRMA` `Ω(n^2 log n)` on `FormulaF1`):**
   Proves `lemma_6_2_f1_rma`, `lemma_6_4_f1_lrma_noWBlock`, and `proposition_6_1_rma_vs_lrma`.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionHierarchyF1

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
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

/-! ## Section 1: Shared `X`-Elimination Engine & Block-Level Structural Lemmas -/

/-- Injectivity of `wVarExtIdx j` with respect to within-block index `q : Fin n`. -/
theorem h_wVarExt_inj_q {k m n extra : Nat} {hasTail : Bool} {j : Fin k}
    {q₁ q₂ : Fin n}
    (h : @wVarExtIdx k m n hasTail extra j q₁ = wVarExtIdx j q₂) : q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx] at hv
  exact Fin.ext (by omega)

private theorem h_wVarExtIdx_ne_xVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (q : Fin n) :
    @wVarExtIdx k m n hasTail extra j q ≠ xVarExtIdx i hi := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx, xVarExtIdx] at hv
  omega

private theorem h_extraVarExtIdx_ne_xVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (e : Fin extra) :
    @extraVarExtIdx k m n hasTail extra j e ≠ xVarExtIdx i hi := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [extraVarExtIdx, xVarExtIdx] at hv
  omega

private theorem h_xVarExtIdx_inj {k m n extra : Nat} {hasTail : Bool} {i₁ i₂ : Nat}
    {h₁ : i₁ < xVarCount k m hasTail} {h₂ : i₂ < xVarCount k m hasTail}
    (h : @xVarExtIdx k m n hasTail extra i₁ h₁ = xVarExtIdx i₂ h₂) : i₁ = i₂ :=
  congrArg Fin.val h

/-- Disjointness between within-block `W`-variables and per-block `extra` variables. -/
theorem h_wVarExtIdx_ne_extra {k m n extra : Nat} {hasTail : Bool}
    (j₁ j₂ : Fin k) (q : Fin n) (e : Fin extra) :
    @wVarExtIdx k m n hasTail extra j₁ q ≠ extraVarExtIdx j₂ e := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx, extraVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + q.1 = j₂.1 * (n + extra) + (n + e.1) := by omega
  have hpos : 0 < n + extra := by omega
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  omega

private theorem h_wVarExtIdx_inj_pair {k m n extra : Nat} {hasTail : Bool}
    {j₁ j₂ : Fin k} {q₁ q₂ : Fin n}
    (h : @wVarExtIdx k m n hasTail extra j₁ q₁ = wVarExtIdx j₂ q₂) : j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + q₁.1 = j₂.1 * (n + extra) + q₂.1 := by omega
  have hpos : 0 < n + extra := by omega
  have h1 := congrArg (· / (n + extra)) hmod
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- Pairwise injectivity of `extraVarExtIdx` on `(j, e)`. -/
theorem h_extraVarExtIdx_inj_pair {k m n extra : Nat} {hasTail : Bool}
    {j₁ j₂ : Fin k} {e₁ e₂ : Fin extra}
    (h : @extraVarExtIdx k m n hasTail extra j₁ e₁ = extraVarExtIdx j₂ e₂) :
    j₁ = j₂ ∧ e₁ = e₂ := by
  have hv := congrArg Fin.val h
  dsimp only [extraVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + (n + e₁.1) = j₂.1 * (n + extra) + (n + e₂.1) := by omega
  have hpos : 0 < n + extra := by omega
  have h1 := congrArg (· / (n + extra)) hmod
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨Fin.ext h1, Fin.ext (by omega)⟩

/-- Any distinct pair of `W`-literals in block `j` is non-tautological. -/
theorem h_isNonTaut_wBridge {k m n extra : Nat} (j : Fin k) (a b : Nat)
    (ha : a < n) (hb : b < n) (hne : a ≠ b) (sa sb : Bool) :
    IsNonTaut ([⟨@wVarExtIdx k m n false extra j ⟨a, ha⟩, sa⟩,
      ⟨wVarExtIdx j ⟨b, hb⟩, sb⟩] : Clause (extNumVars k m n false extra)) := by
  intro ⟨lt, h1, h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · cases sa <;> cases congrArg Lit.sign h2
  · have hv := congrArg Fin.val (h_wVarExt_inj_q (congrArg Lit.var h2)); dsimp at hv; omega
  · have hv := congrArg Fin.val (h_wVarExt_inj_q (congrArg Lit.var h2)); dsimp at hv; omega
  · cases sb <;> cases congrArg Lit.sign h2

/-- Membership of chain equality clauses `wEqClauseExt` in `ExtChainCNF`. -/
theorem ext_wEqClause_mem {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (j : Fin k) (q : Nat) (hq : q + 1 < n) (b : Bool) :
    @wEqClauseExt k m n extra false j q hq b ∈
      ExtChainCNF spec k m n hk hm (by omega) hnq false := by
  apply List.mem_append_left; apply List.mem_append_left
  unfold chainWClausesExt
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
    List.mem_flatMap.mpr ⟨⟨q, by omega⟩, List.mem_finRange _, ?_⟩⟩
  cases b <;> simp

/-- Membership of instantiated extra `W`-clauses from `spec.clauses` in `ExtChainCNF`. -/
theorem ext_extraClause_mem {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (j : Fin k)
    {c_s : List (Sum (Fin extraMinQ) (Fin extra) × Bool)} (hc : c_s ∈ spec.clauses) :
    c_s.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) hnq j) ∈
      ExtChainCNF spec k m n hk hm (by omega) hnq false := by
  apply List.mem_append_left; apply List.mem_append_right
  unfold allExtraWClauses extraBlockClauses
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨c_s, hc, rfl⟩⟩

private theorem ext_wChainFwdStep {k m n extra : Nat} (j : Fin k) (b : Bool)
    {p q : Nat} (hp : p < n) (hq : q + 1 < n) (hpq : p < q) :
    let cL : Clause (extNumVars k m n false extra) :=
      [⟨wVarExtIdx j ⟨p, hp⟩, b⟩, ⟨wVarExtIdx j ⟨q, by omega⟩, !b⟩]
    let cR : Clause (extNumVars k m n false extra) := wEqClauseExt j q hq b
    let cO : Clause (extNumVars k m n false extra) :=
      [⟨wVarExtIdx j ⟨p, hp⟩, b⟩, ⟨wVarExtIdx j ⟨q + 1, hq⟩, !b⟩]
    IsExactResolveEither cL cR (wVarExtIdx j ⟨q, by omega⟩) cO := by
  intro cL cR cO
  have hp_ne_q : (⟨p, hp⟩ : Fin n) ≠ ⟨q, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hq_ne_q1 : (⟨q, by omega⟩ : Fin n) ≠ ⟨q + 1, hq⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  cases b with
  | false =>
      refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
      simp only [cO, cL, cR, wEqClauseExt, Bool.not_false, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, fun h => hp_ne_q (h_wVarExt_inj_q (congrArg Lit.var h))⟩
        · exact Or.inr ⟨Or.inr rfl, fun h => hq_ne_q1 (h_wVarExt_inj_q (congrArg Lit.var h)).symm⟩
      · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne
  | true =>
      refine Or.inr ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun lt => ?_⟩
      simp only [cO, cL, cR, wEqClauseExt, Bool.not_true, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ⟨Or.inl rfl, fun h => hp_ne_q (h_wVarExt_inj_q (congrArg Lit.var h))⟩
        · exact Or.inl ⟨Or.inr rfl, fun h => hq_ne_q1 (h_wVarExt_inj_q (congrArg Lit.var h)).symm⟩
      · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne

/-- Single-step `inputStepsValid` witness constructor. -/
theorem ext_inputStepsValid_push {N : Nat} {db : List (Clause N)}
    {cur side concl : Clause N} {piv : Fin N}
    (hs : side ∈ db) (hnt_s : IsNonTaut side) (hres : IsExactResolveEither cur side piv concl)
    (hnt_c : IsNonTaut concl) :
    inputStepsValid db cur [⟨side, piv, concl⟩] :=
  ⟨hs, hnt_s, hres, hnt_c, trivial⟩

private theorem ext_wChainSteps_build {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (db : List (Clause (extNumVars k m n false extra)))
    (hF : ∀ c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false, c ∈ db)
    (j : Fin k) (b : Bool) (p qStart : Nat) (hp : p < qStart)
    (hqn : qStart < n) :
    ∀ t (ht : qStart + t < n),
      let wP : Clause (extNumVars k m n false extra) :=
        [⟨wVarExtIdx j ⟨p, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩]
      let wOut : Clause (extNumVars k m n false extra) :=
        [⟨wVarExtIdx j ⟨p, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨qStart + t, ht⟩, !b⟩]
      ∃ ss : List (InputStep (extNumVars k m n false extra)),
        inputStepsValid db wP ss ∧
        ss.length = t ∧
        (ss.getLast?.map InputStep.conclusion).getD wP = wOut ∧
        inputStepsStronglyRegular ss ∧
        (∀ s ∈ ss, ∃ q, ∃ _ : qStart ≤ q, ∃ _ : q < qStart + t,
          s.pivot = wVarExtIdx j ⟨q, by omega⟩) ∧
        (∀ s ∈ ss, ∀ l ∈ s.conclusion,
          l.var = wVarExtIdx j ⟨p, by omega⟩ ∨
          ∃ q, ∃ _ : qStart < q, ∃ _ : q ≤ qStart + t,
            l.var = wVarExtIdx j ⟨q, by omega⟩) := by
  intro t
  induction t with
  | zero =>
      intro ht
      exact ⟨[], trivial, rfl, rfl, trivial,
        fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ t' ih =>
      intro ht
      obtain ⟨ss', hv', hlen', hfin', hsr', hpivs', hconcls'⟩ := ih (by omega)
      let q := qStart + t'
      have hq1 : q + 1 < n := by dsimp [q]; omega
      let sideQ := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false)
        (extra := extra) j q hq1 b
      have hside_F := ext_wEqClause_mem spec hk hm hn hnq j q hq1 b
      have hside_nt : IsNonTaut sideQ :=
        extChainCNF_isNonTaut spec k m n hk hm hn hnq false hside_F
      let pvQ : Fin (extNumVars k m n false extra) := wVarExtIdx j ⟨q, by omega⟩
      let conclQ : Clause (extNumVars k m n false extra) :=
        [⟨wVarExtIdx j ⟨p, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨qStart + (t' + 1), ht⟩, !b⟩]
      have hresQ0 := ext_wChainFwdStep (k := k) (m := m) (n := n) (extra := extra) j b
        (by omega : p < n) hq1 (by dsimp [q]; omega)
      have hresQ : IsExactResolveEither
          ([⟨wVarExtIdx j ⟨p, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨q, by omega⟩, !b⟩] :
            Clause (extNumVars k m n false extra))
          sideQ pvQ conclQ := by
        have hq_fin : (⟨q + 1, hq1⟩ : Fin n) = ⟨qStart + (t' + 1), ht⟩ :=
          Fin.ext (by dsimp [q]; omega)
        rwa [hq_fin] at hresQ0
      have hnt_c : IsNonTaut conclQ :=
        h_isNonTaut_wBridge j p (qStart + (t' + 1)) (by omega) ht (by omega) b (!b)
      let st : InputStep (extNumVars k m n false extra) := ⟨sideQ, pvQ, conclQ⟩
      have hfin_app : ((ss' ++ [st]).getLast?.map InputStep.conclusion).getD
          [⟨wVarExtIdx j ⟨p, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩] = conclQ := by
        cases ss' with
        | nil => rfl
        | cons x xs =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hv_app : inputStepsValid db
          [⟨wVarExtIdx j ⟨p, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩] (ss' ++ [st]) := by
        refine inputStepsValid_append hv' ?_
        rw [hfin']
        exact ext_inputStepsValid_push (hF _ hside_F) hside_nt hresQ hnt_c
      have hsr_step : ∀ {us : List (InputStep (extNumVars k m n false extra))},
          inputStepsStronglyRegular us →
          (∀ s ∈ us, ∃ q0, ∃ _ : qStart ≤ q0, ∃ _ : q0 < qStart + t',
            s.pivot = wVarExtIdx j ⟨q0, by omega⟩) →
          (∀ s ∈ us, ∀ l ∈ s.conclusion,
            l.var = wVarExtIdx j ⟨p, by omega⟩ ∨
            ∃ q0, ∃ _ : qStart < q0, ∃ _ : q0 ≤ qStart + t',
              l.var = wVarExtIdx j ⟨q0, by omega⟩) →
          VarNotInClause st.pivot st.conclusion →
          inputStepsStronglyRegular (us ++ [st]) := by
        intro us hsr_u hp_u hc_u hst_nc
        induction us with
        | nil => exact ⟨hst_nc, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
        | cons u us' ihu =>
            simp only [List.cons_append, inputStepsStronglyRegular] at hsr_u ⊢
            refine ⟨hsr_u.1, fun s' hs' => ?_, ihu hsr_u.2.2
              (fun s1 hs1 => hp_u s1 (List.mem_cons_of_mem _ hs1))
              (fun s1 hs1 => hc_u s1 (List.mem_cons_of_mem _ hs1))⟩
            rcases List.mem_append.mp hs' with h1 | h2
            · exact hsr_u.2.1 s' h1
            · obtain rfl := List.mem_singleton.mp h2
              obtain ⟨q0, _, hq0_lt, hp0⟩ := hp_u u List.mem_cons_self
              intro l hl heq
              simp only [st, conclQ, List.mem_cons, List.not_mem_nil, or_false] at hl
              rw [hp0] at heq
              rcases hl with rfl | rfl
              · have hv0 := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hv0; omega
              · have hv0 := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hv0; omega
      have hst_nc : VarNotInClause st.pivot st.conclusion := fun l hl heq => by
        simp only [st, pvQ, conclQ, List.mem_cons, List.not_mem_nil, or_false] at hl heq
        rcases hl with rfl | rfl <;> have hv0 := congrArg Fin.val (h_wVarExt_inj_q heq) <;>
        · dsimp [q] at hv0; omega
      refine ⟨ss' ++ [st], hv_app, by simp [hlen'], hfin_app,
        hsr_step hsr' hpivs' hconcls' hst_nc, fun s hs => ?_, fun s hs l hl => ?_⟩
      · rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨q0, h1, h2, h3⟩ := hpivs' s h1; exact ⟨q0, h1, by omega, h3⟩
        · obtain rfl := List.mem_singleton.mp h2
          exact ⟨q, by dsimp [q]; omega, by dsimp [q]; omega, rfl⟩
      · rcases List.mem_append.mp hs with h1 | h2
        · rcases hconcls' s h1 l hl with h | ⟨q0, hq1, hq2, hq3⟩
          · exact Or.inl h
          · exact Or.inr ⟨q0, hq1, by omega, hq3⟩
        · obtain rfl := List.mem_singleton.mp h2
          simp only [st, conclQ, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨qStart + (t' + 1), by omega, by omega, rfl⟩

private theorem ext_xGuardElimBlocks {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (hnq : extraMinQ ≤ n) (hk2 : 2 ≤ m * k) (r : Fin (m * k))
    (db : List (Clause (extNumVars k m n false extra)))
    (hF : ∀ c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false, c ∈ db)
    (hW : ∀ (j : Fin k) (b : Bool),
      ([⟨wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
          j ⟨0, by omega⟩, b⟩,
        ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (extNumVars k m n false extra)) ∈ db) :
    ∃ ι1 ι2 ι3 : InputDeriv (extNumVars k m n false extra),
      ι1.ValidFrom db ∧ ι1.IsStronglyRegular ∧ ι1.LastIsMerge ∧ ι1.len = 1 ∧
      ι2.ValidFrom (db ++ [ι1.final]) ∧ ι2.IsStronglyRegular ∧ ι2.LastIsMerge ∧ ι2.len = 1 ∧
      ι3.ValidFrom ((db ++ [ι1.final]) ++ [ι2.final]) ∧ ι3.IsStronglyRegular ∧
      ι3.LastIsMerge ∧ ι3.len = 1 ∧
      ι3.final = aXStepLitsExt k m n false extra r := by
  let j : Fin k := ⟨r.1 % k, Nat.mod_lt _ hk⟩
  let w0 : Fin (extNumVars k m n false extra) := wVarExtIdx j ⟨0, by omega⟩
  let wn1 : Fin (extNumVars k m n false extra) := wVarExtIdx j ⟨n - 1, by omega⟩
  have hw0_ne_wn1 : w0 ≠ wn1 := fun h => by
    have := congrArg Fin.val (h_wVarExt_inj_q h); dsimp at this; omega
  have hw_ne_ax : ∀ (lt : Lit (extNumVars k m n false extra)),
      lt ∈ aXStepLitsExt k m n false extra r → lt.var ≠ w0 ∧ lt.var ≠ wn1 := fun lt hlt => by
    unfold aXStepLitsExt at hlt
    rcases List.mem_append.mp hlt with h1 | h2
    · by_cases hp : 0 < r.1
      · simp only [hp, ↓reduceDIte, List.mem_singleton] at h1
        have hix : r.1 - 1 < xVarCount k m false := by unfold xVarCount; simp; omega
        have h1v : lt.var = xVarExtIdx (r.1 - 1) hix := congrArg Lit.var h1
        rw [h1v]
        exact ⟨(h_wVarExtIdx_ne_xVar hix j ⟨0, by omega⟩).symm,
          (h_wVarExtIdx_ne_xVar hix j ⟨n - 1, by omega⟩).symm⟩
      · simp only [hp, ↓reduceDIte, List.not_mem_nil] at h1
    · by_cases hnx : r.1 < xVarCount k m false
      · simp only [hnx, ↓reduceDIte, List.mem_singleton] at h2
        have h2v : lt.var = xVarExtIdx r.1 hnx := congrArg Lit.var h2
        rw [h2v]
        exact ⟨(h_wVarExtIdx_ne_xVar hnx j ⟨0, by omega⟩).symm,
          (h_wVarExtIdx_ne_xVar hnx j ⟨n - 1, by omega⟩).symm⟩
      · simp only [hnx, ↓reduceDIte, List.not_mem_nil] at h2
  have hax_nonempty : ∃ lt, lt ∈ aXStepLitsExt k m n false extra r := by
    by_cases hnx : r.1 < xVarCount k m false
    · exact ⟨⟨xVarExtIdx r.1 hnx, true⟩, List.mem_append_right _ (by simp [hnx])⟩
    · have h0 : 0 < r.1 := by unfold xVarCount at hnx; simp at hnx; have := r.2; omega
      have h1 : r.1 - 1 < xVarCount k m false := by
        unfold xVarCount at hnx ⊢; simp at hnx ⊢; have := r.2; omega
      exact ⟨⟨xVarExtIdx (r.1 - 1) h1, false⟩, List.mem_append_left _ (by simp [h0])⟩
  have haxT_F : xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
      hk (by omega) r true ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r, List.mem_finRange r, by simp⟩))
  have haxF_F : xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
      hk (by omega) r false ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r, List.mem_finRange r, by simp⟩))
  have hax_nt : IsNonTaut (aXStepLitsExt k m n false extra r) := by
    have hxc := extChainCNF_isNonTaut spec k m n hk hm (by omega) hnq false haxT_F
    exact fun ⟨lt, h1, h2⟩ => hxc ⟨lt, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  have hnt_guard : ∀ sg : Bool,
      IsNonTaut ([⟨wn1, sg⟩] ++ aXStepLitsExt k m n false extra r) := fun sg ⟨lt, h1, h2⟩ => by
    simp only [List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · cases sg <;> cases congrArg Lit.sign h2
    · exact (hw_ne_ax _ h2).2 rfl
    · have hv := congrArg Lit.var h2; dsimp [litNeg] at hv; exact (hw_ne_ax _ h1).2 hv
    · exact hax_nt ⟨lt, h1, h2⟩
  have hnt_w01 : ∀ (a : Bool),
      IsNonTaut ([⟨w0, a⟩, ⟨wn1, !a⟩] : Clause (extNumVars k m n false extra)) := fun a =>
    h_isNonTaut_wBridge j 0 (n - 1) (by omega) (by omega) (by omega) a (!a)
  have hres_elim0 : ∀ b : Bool,
      IsExactResolveEither (xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false)
          (extra := extra) hk (by omega) r b)
        [⟨w0, b⟩, ⟨wn1, !b⟩] w0 ([⟨wn1, !b⟩] ++ aXStepLitsExt k m n false extra r) ∧
      IsMergePremises (xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false)
          (extra := extra) hk (by omega) r b)
        [⟨w0, b⟩, ⟨wn1, !b⟩] w0 := fun b => by
    have hL : ∀ {A B C D : Clause (extNumVars k m n false extra)} {p : Fin _},
        IsExactResolve A B p C → (∀ lt ∈ D, lt.var ≠ p) →
        IsExactResolve (A ++ D) B p (C ++ D) := fun {A B C D p} hAB hD => by
      refine ⟨List.mem_append_left _ hAB.1, hAB.2.1, fun lt => ?_⟩
      simp only [List.mem_append]
      constructor
      · rintro (hc | hd)
        · rcases (hAB.2.2 lt).mp hc with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨Or.inl h1, hne⟩
          · exact Or.inr ⟨h2, hne⟩
        · exact Or.inl ⟨Or.inr hd, fun h => hD lt hd (congrArg Lit.var h)⟩
      · rintro (⟨ha | hd, hne⟩ | ⟨hb, hne⟩)
        · exact Or.inl ((hAB.2.2 lt).mpr (Or.inl ⟨ha, hne⟩))
        · exact Or.inr hd
        · exact Or.inl ((hAB.2.2 lt).mpr (Or.inr ⟨hb, hne⟩))
    have hR : ∀ {A B C D : Clause (extNumVars k m n false extra)} {p : Fin _},
        IsExactResolve B A p C → (∀ lt ∈ D, lt.var ≠ p) →
        IsExactResolve B (A ++ D) p (C ++ D) := fun {A B C D p} hBA hD => by
      refine ⟨hBA.1, List.mem_append_left _ hBA.2.1, fun lt => ?_⟩
      simp only [List.mem_append]
      constructor
      · rintro (hc | hd)
        · rcases (hBA.2.2 lt).mp hc with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨h1, hne⟩
          · exact Or.inr ⟨Or.inl h2, hne⟩
        · exact Or.inr ⟨Or.inr hd, fun h => hD lt hd (congrArg Lit.var h)⟩
      · rintro (⟨hb, hne⟩ | ⟨ha | hd, hne⟩)
        · exact Or.inl ((hBA.2.2 lt).mpr (Or.inl ⟨hb, hne⟩))
        · exact Or.inl ((hBA.2.2 lt).mpr (Or.inr ⟨ha, hne⟩))
        · exact Or.inr hd
    have hmg : IsMergePremises (xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false)
          (extra := extra) hk (by omega) r b) [⟨w0, b⟩, ⟨wn1, !b⟩] w0 :=
      ⟨⟨wn1, !b⟩, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
        List.mem_cons_of_mem _ List.mem_cons_self,
        fun h => hw0_ne_wn1 (congrArg Lit.var h).symm,
        fun h => hw0_ne_wn1 (congrArg Lit.var h).symm⟩
    refine ⟨?_, hmg⟩
    cases b with
    | false =>
        have hstepF : IsExactResolve [⟨w0, true⟩, ⟨wn1, true⟩] [⟨w0, false⟩, ⟨wn1, true⟩]
            w0 [⟨wn1, true⟩] := by
          refine ⟨List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro h; subst h; exact Or.inl ⟨Or.inr rfl, fun h2 => hw0_ne_wn1 (congrArg Lit.var h2).symm⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact rfl
        exact Or.inl (hL hstepF fun lt hlt => (hw_ne_ax lt hlt).1)
    | true =>
        have hstepT : IsExactResolve [⟨w0, true⟩, ⟨wn1, false⟩] [⟨w0, false⟩, ⟨wn1, false⟩]
            w0 [⟨wn1, false⟩] := by
          refine ⟨List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro h; subst h; exact Or.inl ⟨Or.inr rfl, fun h2 => hw0_ne_wn1 (congrArg Lit.var h2).symm⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact rfl
        exact Or.inr (hR hstepT fun lt hlt => (hw_ne_ax lt hlt).1)
  have hres_merge :
      IsExactResolveEither ([⟨wn1, false⟩] ++ aXStepLitsExt k m n false extra r)
        ([⟨wn1, true⟩] ++ aXStepLitsExt k m n false extra r) wn1
        (aXStepLitsExt k m n false extra r) ∧
      IsMergePremises ([⟨wn1, false⟩] ++ aXStepLitsExt k m n false extra r)
        ([⟨wn1, true⟩] ++ aXStepLitsExt k m n false extra r) wn1 := by
    obtain ⟨lt_m, hlt_m⟩ := hax_nonempty
    refine ⟨Or.inr ⟨List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩,
      ⟨lt_m, List.mem_cons_of_mem _ hlt_m, List.mem_cons_of_mem _ hlt_m,
        fun h => (hw_ne_ax lt_m hlt_m).2 (congrArg Lit.var h),
        fun h => (hw_ne_ax lt_m hlt_m).2 (congrArg Lit.var h)⟩⟩
    simp only [List.cons_append, List.mem_cons]
    constructor
    · intro h
      exact Or.inl ⟨Or.inr h, fun heq => (hw_ne_ax lt h).2 (congrArg Lit.var heq)⟩
    · rintro (⟨rfl | h, hne⟩ | ⟨rfl | h, hne⟩) <;> first | exact absurd rfl hne | exact h
  let cT := xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
    hk (by omega) r true
  let cF := xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
    hk (by omega) r false
  let sT : Clause (extNumVars k m n false extra) := [⟨w0, true⟩, ⟨wn1, false⟩]
  let sF : Clause (extNumVars k m n false extra) := [⟨w0, false⟩, ⟨wn1, true⟩]
  let outT := [⟨wn1, false⟩] ++ aXStepLitsExt k m n false extra r
  let outF := [⟨wn1, true⟩] ++ aXStepLitsExt k m n false extra r
  let outFin := aXStepLitsExt k m n false extra r
  let ι1 : InputDeriv (extNumVars k m n false extra) := ⟨cT, [⟨sT, w0, outT⟩]⟩
  let ι2 : InputDeriv (extNumVars k m n false extra) := ⟨cF, [⟨sF, w0, outF⟩]⟩
  let ι3 : InputDeriv (extNumVars k m n false extra) := ⟨outT, [⟨outF, wn1, outFin⟩]⟩
  have hv1 : ι1.ValidFrom db :=
    ⟨hF _ haxT_F, extChainCNF_isNonTaut spec k m n hk hm (by omega) hnq false haxT_F,
      ext_inputStepsValid_push (hW j true) (hnt_w01 true) (hres_elim0 true).1
        (hnt_guard false)⟩
  have hv2 : ι2.ValidFrom (db ++ [ι1.final]) :=
    ⟨List.mem_append_left _ (hF _ haxF_F),
      extChainCNF_isNonTaut spec k m n hk hm (by omega) hnq false haxF_F,
      ext_inputStepsValid_push (List.mem_append_left _ (hW j false))
        (hnt_w01 false) (hres_elim0 false).1 (hnt_guard true)⟩
  have hv3 : ι3.ValidFrom ((db ++ [ι1.final]) ++ [ι2.final]) :=
    ⟨List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
      hnt_guard false,
      ext_inputStepsValid_push (List.mem_append_right _ List.mem_cons_self)
        (hnt_guard true) hres_merge.1 hax_nt⟩
  have hsr1 : ι1.IsStronglyRegular := ⟨fun l hl heq => by
    simp only [outT, List.cons_append, List.nil_append, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hw0_ne_wn1.symm heq
    · exact (hw_ne_ax l hl).1 heq, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hsr2 : ι2.IsStronglyRegular := ⟨fun l hl heq => by
    simp only [outF, List.cons_append, List.nil_append, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hw0_ne_wn1.symm heq
    · exact (hw_ne_ax l hl).1 heq, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hsr3 : ι3.IsStronglyRegular := ⟨fun l hl heq => (hw_ne_ax l hl).2 heq,
    fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  exact ⟨ι1, ι2, ι3, hv1, hsr1, (hres_elim0 true).2, rfl,
    hv2, hsr2, (hres_elim0 false).2, rfl,
    hv3, hsr3, hres_merge.2, rfl, rfl⟩

private theorem ext_xChainFinalBlock {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (hk2 : 2 ≤ m * k)
    (db : List (Clause (extNumVars k m n false extra)))
    (hX : ∀ r : Fin (m * k), aXStepLitsExt k m n false extra r ∈ db) :
    ∃ ι : InputDeriv (extNumVars k m n false extra),
      ι.ValidFrom db ∧ ι.IsStronglyRegular ∧ ι.len = m * k - 1 ∧ ι.final = [] := by
  let xSuf (t : Nat) (ht : t < m * k) : Clause (extNumVars k m n false extra) :=
    if hnx : t < xVarCount k m false then [⟨xVarExtIdx t hnx, true⟩] else []
  have hx0_eq : aXStepLitsExt k m n false extra ⟨0, by omega⟩ = xSuf 0 (by omega) := by
    unfold aXStepLitsExt xSuf; simp
  have hnt_ax : ∀ r : Fin (m * k), IsNonTaut (aXStepLitsExt k m n false extra r) := fun r => by
    have hxT : xChainClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
        hk (by omega) r true ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨r, List.mem_finRange r, by simp⟩))
    have hxc := extChainCNF_isNonTaut spec k m n hk hm hn hnq false hxT
    exact fun ⟨lt, h1, h2⟩ => hxc ⟨lt, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  have hx_step : ∀ (t : Nat) (ht : t + 1 < m * k),
      let r1 : Fin (m * k) := ⟨t + 1, ht⟩
      IsExactResolve (xSuf t (by omega)) (aXStepLitsExt k m n false extra r1)
        (xVarExtIdx t (by unfold xVarCount; simp; omega)) (xSuf (t + 1) ht) := by
    intro t ht r1
    have hxt : t < xVarCount k m false := by unfold xVarCount; simp; omega
    dsimp only [r1]
    simp only [xSuf, hxt, ↓reduceDIte, aXStepLitsExt, Nat.succ_pos, Nat.add_sub_cancel]
    by_cases hnx : t + 1 < xVarCount k m false
    · have hne_t : (⟨xVarExtIdx (t + 1) hnx, true⟩ : Lit (extNumVars k m n false extra)) ≠
          ⟨xVarExtIdx t hxt, false⟩ := fun h => Bool.noConfusion (congrArg Lit.sign h)
      simp only [hnx, ↓reduceDIte, List.cons_append, List.nil_append]
      refine ⟨List.mem_singleton.mpr rfl, List.mem_cons_self, fun lt => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; subst h; exact Or.inr ⟨Or.inr rfl, hne_t⟩
      · rintro (⟨h1, hne⟩ | ⟨h1 | h1, hne⟩)
        · exact absurd h1 hne
        · exact absurd h1 hne
        · exact h1
    · simp only [hnx, ↓reduceDIte, List.append_nil]
      refine ⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl, fun lt => ?_⟩
      simp only [List.mem_singleton, List.not_mem_nil, false_iff]
      rintro (⟨h1, hne⟩ | ⟨h1, hne⟩) <;> exact absurd h1 hne
  have hnt_xSuf : ∀ t (ht : t < m * k), IsNonTaut (xSuf t ht) := fun t ht ⟨lt, h1, h2⟩ => by
    dsimp only [xSuf] at h1 h2
    by_cases hnx : t < xVarCount k m false
    · simp only [hnx, ↓reduceDIte, List.mem_singleton] at h1 h2
      have hsign := congrArg Lit.sign h2
      simp [litNeg, h1] at hsign
    · simp only [hnx, ↓reduceDIte, List.not_mem_nil] at h1
  have hbuild : ∀ t (ht : t + 1 < m * k),
      ∃ ss : List (InputStep (extNumVars k m n false extra)),
        inputStepsValid db (xSuf 0 (by omega)) ss ∧
        ss.length = t + 1 ∧
        (ss.getLast?.map InputStep.conclusion).getD (xSuf 0 (by omega)) = xSuf (t + 1) ht ∧
        inputStepsStronglyRegular ss ∧
        (∀ s ∈ ss, ∃ r0, ∃ _ : r0 ≤ t,
          s.pivot = xVarExtIdx r0 (by unfold xVarCount; simp; omega)) := by
    intro t
    induction t with
    | zero =>
        intro ht
        let r1 : Fin (m * k) := ⟨1, ht⟩
        let side1 := aXStepLitsExt k m n false extra r1
        let h0x : 0 < xVarCount k m false := by unfold xVarCount; simp; omega
        let pv1 : Fin (extNumVars k m n false extra) := xVarExtIdx 0 h0x
        let concl1 := xSuf 1 ht
        have hv1 := ext_inputStepsValid_push (hX r1) (hnt_ax r1) (Or.inl (hx_step 0 ht))
          (hnt_xSuf 1 ht)
        have hnc1 : VarNotInClause pv1 concl1 := fun l hl heq => by
          dsimp only [concl1, xSuf] at hl
          by_cases h1x : 1 < xVarCount k m false
          · simp only [h1x, ↓reduceDIte, List.mem_singleton] at hl
            rw [hl] at heq; have hv := congrArg Fin.val heq
            dsimp only [pv1, xVarExtIdx] at hv; omega
          · simp only [h1x, ↓reduceDIte, List.not_mem_nil] at hl
        refine ⟨[⟨side1, pv1, concl1⟩], hv1, rfl, rfl,
          ⟨hnc1, fun _ h => False.elim (List.not_mem_nil h), trivial⟩, fun s hs => ?_⟩
        obtain rfl := List.mem_singleton.mp hs; exact ⟨0, Nat.le_refl _, rfl⟩
    | succ t' ih =>
        intro ht
        obtain ⟨ss', hv', hlen', hfin', hsr', hpivs'⟩ := ih (by omega)
        let rN : Fin (m * k) := ⟨t' + 2, ht⟩
        let sideN := aXStepLitsExt k m n false extra rN
        let htx : t' + 1 < xVarCount k m false := by unfold xVarCount; simp; omega
        let pvN : Fin (extNumVars k m n false extra) := xVarExtIdx (t' + 1) htx
        let conclN := xSuf (t' + 2) ht
        let st : InputStep (extNumVars k m n false extra) := ⟨sideN, pvN, conclN⟩
        have hv_app : inputStepsValid db (xSuf 0 (by omega)) (ss' ++ [st]) := by
          refine inputStepsValid_append hv' ?_
          rw [hfin']
          exact ext_inputStepsValid_push (hX rN) (hnt_ax rN) (Or.inl (hx_step (t' + 1) ht))
            (hnt_xSuf (t' + 2) ht)
        have hfin_app : ((ss' ++ [st]).getLast?.map InputStep.conclusion).getD
            (xSuf 0 (by omega)) = conclN := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        have hncN : VarNotInClause st.pivot st.conclusion := fun l hl heq => by
          dsimp only [st, conclN, xSuf] at hl
          by_cases hnx : t' + 2 < xVarCount k m false
          · simp only [hnx, ↓reduceDIte, List.mem_singleton] at hl
            rw [hl] at heq; have hv := congrArg Fin.val heq
            dsimp only [st, pvN, xVarExtIdx] at hv; omega
          · simp only [hnx, ↓reduceDIte, List.not_mem_nil] at hl
        have hsr_step : ∀ {us : List (InputStep (extNumVars k m n false extra))},
            inputStepsStronglyRegular us →
            (∀ s ∈ us, ∃ r0, ∃ _ : r0 ≤ t',
              s.pivot = xVarExtIdx r0 (by unfold xVarCount; simp; omega)) →
            inputStepsStronglyRegular (us ++ [st]) := by
          intro us hsr_u hp_u
          induction us with
          | nil => exact ⟨hncN, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
          | cons u us' ihu =>
              simp only [List.cons_append, inputStepsStronglyRegular] at hsr_u ⊢
              refine ⟨hsr_u.1, fun s' hs' => ?_,
                ihu hsr_u.2.2 (fun s1 hs1 => hp_u s1 (List.mem_cons_of_mem _ hs1))⟩
              rcases List.mem_append.mp hs' with h1 | h2
              · exact hsr_u.2.1 s' h1
              · obtain rfl := List.mem_singleton.mp h2
                obtain ⟨r0, hr0, hp0⟩ := hp_u u List.mem_cons_self
                intro l hl heq
                dsimp only [st, conclN, xSuf] at hl
                by_cases hnx : t' + 2 < xVarCount k m false
                · simp only [hnx, ↓reduceDIte, List.mem_singleton] at hl
                  rw [hl, hp0] at heq; have hv := congrArg Fin.val heq
                  dsimp only [xVarExtIdx] at hv; omega
                · simp only [hnx, ↓reduceDIte, List.not_mem_nil] at hl
        refine ⟨ss' ++ [st], hv_app, by simp [hlen'], hfin_app,
          hsr_step hsr' hpivs', fun s hs => ?_⟩
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨r0, hr0, h3⟩ := hpivs' s h1; exact ⟨r0, by omega, h3⟩
        · obtain rfl := List.mem_singleton.mp h2; exact ⟨t' + 1, Nat.le_refl _, rfl⟩
  have hmkt : m * k - 2 + 1 < m * k := by omega
  obtain ⟨ss, hv, hlen, hfin, hsr, _⟩ := hbuild (m * k - 2) hmkt
  have htop_db : xSuf 0 (by omega) ∈ db := by rw [← hx0_eq]; exact hX ⟨0, by omega⟩
  have hfin_nil : xSuf (m * k - 2 + 1) hmkt = [] := by
    dsimp [xSuf]; unfold xVarCount; simp [show ¬ (m * k - 2 + 1 < m * k - 1) by omega]
  have hfin_eq : (⟨xSuf 0 (by omega), ss⟩ : InputDeriv (extNumVars k m n false extra)).final =
      (ss.getLast?.map InputStep.conclusion).getD (xSuf 0 (by omega)) := by
    dsimp only [InputDeriv.final]; cases ss.getLast? <;> rfl
  refine ⟨⟨xSuf 0 (by omega), ss⟩, ⟨htop_db, hnt_xSuf 0 (by omega), hv⟩, hsr, ?_, ?_⟩
  · dsimp only [InputDeriv.len]; omega
  · rw [hfin_eq, hfin, hfin_nil]

private theorem ext_blocksValid_true_append_last {N : Nat}
    {P : List (Clause N) → InputDeriv N → Prop}
    (hP : ∀ db ι, LRMLAdmissible db ι → P db ι)
    (ιLast : InputDeriv N) :
    ∀ (bs : List (InputDeriv N)) (db : List (Clause N)),
      inputStructBlocksValid (fun _ _ => True) db bs →
      (∀ ι ∈ bs, ι.IsStronglyRegular ∧ ι.LastIsMerge) →
      ιLast.ValidFrom (execBlocksDB db bs) →
      inputStructBlocksValid P db (bs ++ [ιLast])
  | [], _, _, _, hvLast => hvLast
  | b :: bs, db, hv, hadm, hvLast => by
      cases bs with
      | nil =>
          exact ⟨hv, hP db b (hadm b List.mem_cons_self), hvLast⟩
      | cons b' bs' =>
          have hadm' : ∀ ι ∈ b' :: bs', ι.IsStronglyRegular ∧ ι.LastIsMerge :=
            fun ι hi => hadm ι (List.mem_cons_of_mem _ hi)
          exact ⟨hv.1, hP db b (hadm b List.mem_cons_self),
            ext_blocksValid_true_append_last hP ιLast (b' :: bs') (db ++ [b.final])
              hv.2.2 hadm' hvLast⟩

private theorem ext_blocksValid_append {N : Nat} {P : List (Clause N) → InputDeriv N → Prop} :
    ∀ (bs₁ bs₂ : List (InputDeriv N)) (db : List (Clause N)),
      (∀ ι ∈ bs₁, ∀ db', ι.ValidFrom db' → P db' ι) →
      inputStructBlocksValid (fun _ _ => True) db bs₁ →
      inputStructBlocksValid P (execBlocksDB db bs₁) bs₂ →
      bs₂ ≠ [] →
      inputStructBlocksValid P db (bs₁ ++ bs₂) := by
  intro bs₁
  induction bs₁ with
  | nil => intro bs₂ db _ _ hb2 _; exact hb2
  | cons b bs1 ih =>
      intro bs₂ db hp hv1 hv2 hne2
      cases bs1 with
      | nil =>
          cases bs₂ with
          | nil => exact absurd rfl hne2
          | cons b2 bs2' =>
              exact ⟨hv1, hp b List.mem_cons_self db hv1, hv2⟩
      | cons b' bs1' =>
          exact ⟨hv1.1, hp b List.mem_cons_self db hv1.1,
            ih bs₂ (db ++ [b.final]) (fun ι hi => hp ι (List.mem_cons_of_mem _ hi))
              hv1.2.2 hv2 hne2⟩

private theorem ext_execBlocksDB_append {N : Nat} :
    ∀ (bs₁ bs₂ : List (InputDeriv N)) (db : List (Clause N)),
      execBlocksDB db (bs₁ ++ bs₂) = execBlocksDB (execBlocksDB db bs₁) bs₂
  | [], _, _ => rfl
  | b :: bs₁, bs₂, db => ext_execBlocksDB_append bs₁ bs₂ (db ++ [b.final])

/-- Completes any valid `W`-bridge block prefix `bsW` into a full `O(n log n)` refutation of
`ExtChainCNF spec` via `X`-guard elimination and the final `X`-chain block. -/
theorem finishExtChainFromWBridges {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (hnq : extraMinQ ≤ n) (hk2 : 2 ≤ m * k)
    (P : List (Clause (extNumVars k m n false extra)) →
      InputDeriv (extNumVars k m n false extra) → Prop)
    (hP : ∀ db ι, LRMLAdmissible db ι → P db ι)
    (bsW : List (InputDeriv (extNumVars k m n false extra)))
    (hW_val : inputStructBlocksValid (fun _ _ => True)
      (ExtChainCNF spec k m n hk hm (by omega) hnq false) bsW)
    (hW_adm : ∀ db0 ι, ι ∈ bsW → ι.ValidFrom db0 → P db0 ι)
    (hW_cov : ∀ j : Fin k, ∀ b : Bool,
      ([⟨wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
          j ⟨0, by omega⟩, b⟩,
        ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (extNumVars k m n false extra)) ∈
        execBlocksDB (ExtChainCNF spec k m n hk hm (by omega) hnq false) bsW) :
    ∃ (bsAll : List (InputDeriv (extNumVars k m n false extra))) (hne : bsAll ≠ []),
      inputStructBlocksValid P (ExtChainCNF spec k m n hk hm (by omega) hnq false) bsAll ∧
      (∀ ι ∈ bsAll, ι ∉ bsW → ι.IsStronglyRegular) ∧
      (bsAll.getLast hne).final = [] ∧
      (bsAll.map InputDeriv.len).sum = (bsW.map InputDeriv.len).sum + 4 * m * k - 1 := by
  let F := ExtChainCNF spec k m n hk hm (by omega) hnq false
  let dbW := execBlocksDB F bsW
  have hF_W : ∀ c ∈ F, c ∈ dbW := fun c hc => mem_execBlocksDB_of_mem bsW hc
  have hX_acc : ∀ (rs : List (Fin (m * k)))
      (db0 : List (Clause (extNumVars k m n false extra))),
      (∀ c ∈ F, c ∈ db0) →
      (∀ (j : Fin k) (b : Bool),
        ([⟨wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := extra)
            j ⟨0, by omega⟩, b⟩,
          ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (extNumVars k m n false extra)) ∈ db0) →
      ∃ bsG : List (InputDeriv (extNumVars k m n false extra)),
        inputStructBlocksValid (fun _ _ => True) db0 bsG ∧
        (∀ ι ∈ bsG, ι.IsStronglyRegular ∧ ι.LastIsMerge) ∧
        (bsG.map InputDeriv.len).sum = 3 * rs.length ∧
        ∀ r ∈ rs, aXStepLitsExt k m n false extra r ∈ execBlocksDB db0 bsG := by
    intro rs
    induction rs with
    | nil =>
        intro db0 _ _
        exact ⟨[], trivial, fun _ h => False.elim (List.not_mem_nil h),
          rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons r rs ih =>
        intro db0 hF0 hW0
        obtain ⟨ι1, ι2, ι3, hv1, hsr1, hm1, hl1, hv2, hsr2, hm2, hl2, hv3, hsr3, hm3, hl3, hf3⟩ :=
          ext_xGuardElimBlocks spec hk hm hn hnq hk2 r db0 hF0 hW0
        let db3 := ((db0 ++ [ι1.final]) ++ [ι2.final]) ++ [ι3.final]
        have hF3 : ∀ c ∈ F, c ∈ db3 := fun c hc =>
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hF0 c hc)))
        have hW3 : ∀ j b, ([⟨wVarExtIdx j ⟨0, by omega⟩, b⟩,
            ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause _) ∈ db3 := fun j b =>
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hW0 j b)))
        obtain ⟨bs, hbs_v, hbs_adm, hbs_len, hbs_mem⟩ := ih db3 hF3 hW3
        have hv123 : inputStructBlocksValid (fun _ _ => True) db0 ([ι1, ι2, ι3] ++ bs) := by
          cases bs with
          | nil => exact ⟨hv1, trivial, hv2, trivial, hv3⟩
          | cons b0 bs0 => exact ⟨hv1, trivial, hv2, trivial, hv3, trivial, hbs_v⟩
        refine ⟨[ι1, ι2, ι3] ++ bs, hv123, fun ι hi => ?_, ?_, fun r' hr' => ?_⟩
        · rcases List.mem_append.mp hi with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl
            · exact ⟨hsr1, hm1⟩
            · exact ⟨hsr2, hm2⟩
            · exact ⟨hsr3, hm3⟩
          · exact hbs_adm ι h2
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, List.length_cons, hl1, hl2, hl3, hbs_len]
          rw [Nat.mul_add]; omega
        · rw [ext_execBlocksDB_append [ι1, ι2, ι3] bs db0]
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact mem_execBlocksDB_of_mem bs (by
              dsimp [execBlocksDB]; rw [hf3]; exact List.mem_append_right _ List.mem_cons_self)
          · exact hbs_mem r' hr''
  obtain ⟨bsG, hbsG_v, hbsG_adm, hbsG_len, hbsG_mem⟩ :=
    hX_acc (List.finRange (m * k)) dbW hF_W hW_cov
  let dbG := execBlocksDB dbW bsG
  have hX_all : ∀ r : Fin (m * k), aXStepLitsExt k m n false extra r ∈ dbG :=
    fun r => hbsG_mem r (List.mem_finRange r)
  obtain ⟨ιX, hvX, hsrX, hlX, hfX⟩ :=
    ext_xChainFinalBlock spec hk hm (by omega) hnq hk2 dbG hX_all
  have hbsG_fin_v : inputStructBlocksValid P dbW (bsG ++ [ιX]) :=
    ext_blocksValid_true_append_last hP ιX bsG dbW hbsG_v hbsG_adm hvX
  let bsAll := bsW ++ (bsG ++ [ιX])
  have hne_GX : bsG ++ [ιX] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hne_All : bsAll ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_GX
  have hv_All : inputStructBlocksValid P F bsAll :=
    ext_blocksValid_append bsW (bsG ++ [ιX]) F
      (fun ι hi db' hv => hW_adm db' ι hi hv) hW_val hbsG_fin_v hne_GX
  refine ⟨bsAll, hne_All, hv_All, fun ι hi hni => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hi with hW | hGX
    · exact absurd hW hni
    · rcases List.mem_append.mp hGX with hG | hX
      · exact (hbsG_adm ι hG).1
      · obtain rfl := List.mem_singleton.mp hX
        exact hsrX
  · dsimp only [bsAll]
    rw [List.getLast_append_of_ne_nil _ hne_GX, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hfX
  · simp only [bsAll, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, hbsG_len, hlX, List.length_finRange]
    rw [show 4 * m * k = 4 * (m * k) from Nat.mul_assoc 4 m k]
    omega

/-! ### Shared Single-Block `W`-Axiom Characterization, Lemma 6.3, Unique-Clause, & `AtMostOneWPol` -/

private theorem ext_wClauseBool_mem_W {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (hmkt : 2 ≤ m * k)
    {c : Clause (extNumVars k m n false extra)}
    (hc : c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false)
    (hw : isWClauseBool isWExtVar c = true) :
    c ∈ chainWClausesExt k m n false extra ++ allExtraWClauses spec k m n false hnq := by
  rcases List.mem_append.mp hc with hW | hX
  · exact hW
  · unfold chainXClausesExt xTailClausesExt at hX
    simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil] at hX
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hX
    have hx_nonempty : ∃ lt ∈ aXStepLitsExt k m n false extra r, isWExtVar lt.var = false := by
      by_cases hnx : r.1 < xVarCount k m false
      · refine ⟨⟨xVarExtIdx r.1 hnx, true⟩,
          List.mem_append_right _ (by simp [hnx]), ?_⟩
        dsimp [isWExtVar, xVarExtIdx]; exact decide_eq_false (by omega)
      · have h0 : 0 < r.1 := by unfold xVarCount at hnx; simp at hnx; have := r.2; omega
        have h1 : r.1 - 1 < xVarCount k m false := by
          unfold xVarCount at hnx ⊢; simp at hnx ⊢; have := r.2; omega
        refine ⟨⟨xVarExtIdx (r.1 - 1) h1, false⟩,
          List.mem_append_left _ (by simp [h0]), ?_⟩
        dsimp [isWExtVar, xVarExtIdx]; exact decide_eq_false (by omega)
    obtain ⟨lt, hlt_m, hlt_f⟩ := hx_nonempty
    have hlt_c : lt ∈ c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact List.mem_append_right _ hlt_m
    have htrue := List.all_eq_true.mp hw lt hlt_c
    rw [htrue] at hlt_f
    cases hlt_f

/-- Predicate checking that a literal belongs to extended `W`-block `j`. -/
def InBlockExt {k m n extra : Nat} (j : Fin k)
    (lt : Lit (extNumVars k m n false extra)) : Prop :=
  (∃ q : Fin n, lt.var = wVarExtIdx j q) ∨ (∃ e : Fin extra, lt.var = extraVarExtIdx j e)

private theorem inBlockExt_inj_j {k m n extra : Nat} {j₁ j₂ : Fin k}
    {l₁ l₂ : Lit (extNumVars k m n false extra)}
    (h1 : InBlockExt j₁ l₁) (h2 : InBlockExt j₂ l₂) (heq : l₁.var = l₂.var) :
    j₁ = j₂ := by
  rcases h1 with ⟨q₁, hq₁⟩ | ⟨e₁, he₁⟩ <;> rcases h2 with ⟨q₂, hq₂⟩ | ⟨e₂, he₂⟩
  · exact (h_wVarExtIdx_inj_pair (hq₁.symm.trans (heq.trans hq₂))).1
  · exact False.elim (h_wVarExtIdx_ne_extra j₁ j₂ q₁ e₂ (hq₁.symm.trans (heq.trans he₂)))
  · exact False.elim (h_wVarExtIdx_ne_extra j₂ j₁ q₂ e₁ (hq₂.symm.trans (heq.symm.trans he₁)))
  · exact (h_extraVarExtIdx_inj_pair (he₁.symm.trans (heq.trans he₂))).1

/-- Characterization of `W`-axioms belonging to block `j` of `ExtChainCNF spec`. -/
def IsBlockWAxiom {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hnq : extraMinQ ≤ n) (j : Fin k)
    (c : Clause (extNumVars k m n false extra)) : Prop :=
  (∃ q : Nat, ∃ hq : q + 1 < n, ∃ b : Bool, c = wEqClauseExt j q hq b) ∨
  (∃ c_s ∈ spec.clauses, c = c_s.map (instExtLit hnq j))

private theorem ext_wAxiom_singleBlock {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (hmkt : 2 ≤ m * k)
    {c : Clause (extNumVars k m n false extra)}
    (hc : c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false)
    (hw : isWClauseBool isWExtVar c = true) :
    ∃ j : Fin k, IsBlockWAxiom spec hnq j c ∧ (∀ lt ∈ c, InBlockExt j lt) ∧ c ≠ [] := by
  have hmemW := ext_wClauseBool_mem_W spec hk hm hn hnq hmkt hc hw
  rcases List.mem_append.mp hmemW with hE | hEx
  · obtain ⟨j, _, hj_m⟩ := List.mem_flatMap.mp hE
    obtain ⟨q, _, hb⟩ := List.mem_flatMap.mp hj_m
    rcases (by simpa [wEqClauseExt] using hb :
        c = wEqClauseExt j q.1 (Nat.add_lt_of_lt_sub q.2) true ∨
        c = wEqClauseExt j q.1 (Nat.add_lt_of_lt_sub q.2) false) with rfl | rfl
    · refine ⟨j, Or.inl ⟨q.1, Nat.add_lt_of_lt_sub q.2, true, rfl⟩, fun lt hlt => ?_, by simp [wEqClauseExt]⟩
      simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hlt
      rcases hlt with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
    · refine ⟨j, Or.inl ⟨q.1, Nat.add_lt_of_lt_sub q.2, false, rfl⟩, fun lt hlt => ?_, by simp [wEqClauseExt]⟩
      simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hlt
      rcases hlt with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  · unfold allExtraWClauses extraBlockClauses at hEx
    obtain ⟨j, _, hc_sub⟩ := List.mem_flatMap.mp hEx
    obtain ⟨c_s, hcs_m, rfl⟩ := List.mem_map.mp hc_sub
    have hne_s : c_s ≠ [] := by
      have hall := List.all_eq_true.mp spec.nonempty c_s hcs_m
      intro heq; rw [heq] at hall; cases hall
    refine ⟨j, Or.inr ⟨c_s, hcs_m, rfl⟩, fun lt hlt => ?_, by simp [hne_s]⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
    dsimp only [instExtLit]
    cases p.1 with
    | inl q => exact Or.inl ⟨_, rfl⟩
    | inr e => exact Or.inr ⟨_, rfl⟩

private theorem ext_resolve_inBlock {k m n extra : Nat} {j : Fin k}
    {c₁ c₂ concl : Clause (extNumVars k m n false extra)} {pv : Fin _}
    (hres : IsExactResolveEither c₁ c₂ pv concl)
    (h1 : ∀ lt ∈ c₁, InBlockExt j lt) (h2 : ∀ lt ∈ c₂, InBlockExt j lt) :
    ∀ lt ∈ concl, InBlockExt j lt := fun lt hlt => by
  rcases hres with h | h
  · rcases (h.2.2 lt).mp hlt with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact h1 lt hl
    · exact h2 lt hl
  · rcases (h.2.2 lt).mp hlt with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact h2 lt hl
    · exact h1 lt hl

/-- Every `W`-only `InputDeriv` from `ExtChainCNF spec` uses axioms from a single block `j`. -/
theorem ext_wDeriv_singleBlock {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (hmkt : 2 ≤ m * k)
    {db : List (Clause (extNumVars k m n false extra))}
    {ι : InputDeriv (extNumVars k m n false extra)}
    (hv : ι.ValidFrom db)
    (hall : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false ∧ isWClauseBool isWExtVar c = true) :
    ∃ j : Fin k,
      IsBlockWAxiom spec hnq j ι.top ∧
      (∀ s ∈ ι.steps, IsBlockWAxiom spec hnq j s.side) ∧
      (∀ lt ∈ ι.final, InBlockExt j lt) := by
  obtain ⟨htop_c, htop_w⟩ := hall ι.top List.mem_cons_self
  obtain ⟨j, htop_ax, htop_blk, _⟩ := ext_wAxiom_singleBlock spec hk hm hn hnq hmkt htop_c htop_w
  suffices hsteps : ∀ (cur : Clause (extNumVars k m n false extra))
      (ss : List (InputStep (extNumVars k m n false extra))),
      inputStepsValid db cur ss →
      (∀ s ∈ ss, s.side ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false ∧
        isWClauseBool isWExtVar s.side = true) →
      (∀ lt ∈ cur, InBlockExt j lt) →
      (∀ s ∈ ss, IsBlockWAxiom spec hnq j s.side) ∧
      (∀ lt ∈ (ss.getLast?.map InputStep.conclusion).getD cur, InBlockExt j lt) by
    have hs_mem : ∀ s ∈ ι.steps,
        s.side ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false ∧
        isWClauseBool isWExtVar s.side = true := fun s hs =>
      hall s.side (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
    obtain ⟨hs_ax, hfin⟩ := hsteps ι.top ι.steps hv.2.2 hs_mem htop_blk
    have hfin_eq : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
      dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
    rw [hfin_eq] at hfin
    exact ⟨j, htop_ax, hs_ax, hfin⟩
  intro cur ss
  induction ss generalizing cur with
  | nil => intro _ _ hcur; exact ⟨fun _ h => False.elim (List.not_mem_nil h), hcur⟩
  | cons s ss ih =>
      intro hv_s hs_w hcur
      obtain ⟨hs_m, _, hres, _, hv_tl⟩ := hv_s
      obtain ⟨hs_c, hs_bw⟩ := hs_w s List.mem_cons_self
      obtain ⟨j', hs_ax', hs_blk', _⟩ := ext_wAxiom_singleBlock spec hk hm hn hnq hmkt hs_c hs_bw
      have hj_eq : j' = j := by
        rcases hres with h | h
        · exact inBlockExt_inj_j (hs_blk' _ h.2.1) (hcur _ h.1) rfl
        · exact inBlockExt_inj_j (hs_blk' _ h.1) (hcur _ h.2.1) rfl
      subst hj_eq
      have hconcl_blk : ∀ lt ∈ s.conclusion, InBlockExt j' lt :=
        ext_resolve_inBlock hres hcur hs_blk'
      obtain ⟨htl_ax, htl_fin⟩ :=
        ih s.conclusion hv_tl (fun s1 hs1 => hs_w s1 (List.mem_cons_of_mem _ hs1)) hconcl_blk
      refine ⟨fun s1 hs1 => ?_, ?_⟩
      · rcases List.mem_cons.mp hs1 with rfl | hs1'
        · exact hs_ax'
        · exact htl_ax s1 hs1'
      · cases ss with
        | nil => exact htl_fin
        | cons s2 ss2 => exact htl_fin

private theorem exactResolveEither_mem_concl_of_ne {N : Nat} {c₁ c₂ concl : Clause N} {pv : Fin N}
    (hres : IsExactResolveEither c₁ c₂ pv concl) {l : Lit N} (hne : l.var ≠ pv) :
    l ∈ c₁ ∨ l ∈ c₂ → l ∈ concl := fun h => by
  rcases hres with h12 | h21
  · exact (h12.2.2 l).mpr (h.elim (fun ha => Or.inl ⟨ha, fun heq => hne (congrArg Lit.var heq)⟩)
      (fun hb => Or.inr ⟨hb, fun heq => hne (congrArg Lit.var heq)⟩))
  · exact (h21.2.2 l).mpr (h.elim (fun ha => Or.inr ⟨ha, fun heq => hne (congrArg Lit.var heq)⟩)
      (fun hb => Or.inl ⟨hb, fun heq => hne (congrArg Lit.var heq)⟩))

/-- **`Lemma 6.3` (`[VLFK23]`):** In a valid strongly regular derivation, if `l₁, l₂ ∈ cur`
with distinct variables, no step `s ∈ ss` has both `litNeg l₁` and `litNeg l₂` in `s.side`. -/
theorem lemma_6_3_cur_vs_later {N : Nat} {db : List (Clause N)} :
    ∀ {cur : Clause N} {ss : List (InputStep N)} {l₁ l₂ : Lit N},
      inputStepsValid db cur ss → inputStepsStronglyRegular ss →
      l₁ ∈ cur → l₂ ∈ cur → l₁.var ≠ l₂.var →
      ∀ s ∈ ss, ¬ (litNeg l₁ ∈ s.side ∧ litNeg l₂ ∈ s.side)
  | _, [], _, _, _, _, _, _, _, s, hs => False.elim (List.not_mem_nil hs)
  | cur, u :: us, l₁, l₂, hv, hsr, h1, h2, hne, s, hs => by
      have hres := hv.2.2.1
      have hnt_c := hv.2.2.2.1
      have hv_tl := hv.2.2.2.2
      rcases List.mem_cons.mp hs with rfl | hs_tl
      · rintro ⟨hn1, hn2⟩
        by_cases hp1 : l₁.var = s.pivot
        · have hp2 : l₂.var ≠ s.pivot := fun heq => hne (hp1.trans heq.symm)
          have hl2c : l₂ ∈ s.conclusion := exactResolveEither_mem_concl_of_ne hres hp2 (Or.inl h2)
          have hn2c : litNeg l₂ ∈ s.conclusion := exactResolveEither_mem_concl_of_ne hres
            (by simpa [litNeg] using hp2) (Or.inr hn2)
          exact hnt_c ⟨l₂, hl2c, hn2c⟩
        · have hl1c : l₁ ∈ s.conclusion := exactResolveEither_mem_concl_of_ne hres hp1 (Or.inl h1)
          have hn1c : litNeg l₁ ∈ s.conclusion := exactResolveEither_mem_concl_of_ne hres
            (by simpa [litNeg] using hp1) (Or.inr hn1)
          exact hnt_c ⟨l₁, hl1c, hn1c⟩
      · rintro ⟨hn1, hn2⟩
        obtain ⟨k, hk, hsk⟩ := List.mem_iff_getElem.mp hs_tl
        have hnv := stronglyRegular_pivot_not_in_later_side hv hsr 0 (k + 1)
          (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ _)
        have hnv' : VarNotInClause u.pivot s.side := by
          simpa [hsk] using hnv
        have hp1 : l₁.var ≠ u.pivot := fun heq =>
          hnv' (litNeg l₁) hn1 (by simpa [litNeg] using heq)
        have hp2 : l₂.var ≠ u.pivot := fun heq =>
          hnv' (litNeg l₂) hn2 (by simpa [litNeg] using heq)
        have hl1c : l₁ ∈ u.conclusion := exactResolveEither_mem_concl_of_ne hres hp1 (Or.inl h1)
        have hl2c : l₂ ∈ u.conclusion := exactResolveEither_mem_concl_of_ne hres hp2 (Or.inl h2)
        exact lemma_6_3_cur_vs_later hv_tl hsr.2.2 hl1c hl2c hne s hs_tl ⟨hn1, hn2⟩

private theorem lemma_6_3_side_before {N : Nat} {db : List (Clause N)}
    {l₁ l₂ : Lit N} {A B : Clause N} (h1A : l₁ ∈ A) (h2A : l₂ ∈ A) (hne : l₁.var ≠ l₂.var)
    (h1B : litNeg l₁ ∈ B) (h2B : litNeg l₂ ∈ B) :
    ∀ {cur : Clause N} {ss : List (InputStep N)},
      inputStepsValid db cur ss → inputStepsStronglyRegular ss →
      ∀ i j, (hi : i < ss.length) → (hj : j < ss.length) → i < j →
        ss[i].side = A → ss[j].side = B → False
  | _, [], _, _, i, _, hi, _, _, _, _ => by cases hi
  | cur, u :: us, hv, hsr, i, j, hi, hj, hij, hsi, hsj => by
      have hres := hv.2.2.1
      have hv_tl := hv.2.2.2.2
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have huA : u.side = A := by simpa using hsi
              have hsj_mem : us[j']'(Nat.lt_of_succ_lt_succ hj) ∈ us := List.getElem_mem _
              have hB_side : (us[j']'(Nat.lt_of_succ_lt_succ hj)).side = B := by simpa using hsj
              have hnv := stronglyRegular_pivot_not_in_later_side hv hsr 0 (j' + 1)
                (Nat.zero_lt_succ _) hj (Nat.zero_lt_succ _)
              have hnv' : VarNotInClause u.pivot B := hB_side ▸ (by simpa using hnv)
              have hp1 : l₁.var ≠ u.pivot := fun heq =>
                hnv' (litNeg l₁) h1B (by simpa [litNeg] using heq)
              have hp2 : l₂.var ≠ u.pivot := fun heq =>
                hnv' (litNeg l₂) h2B (by simpa [litNeg] using heq)
              have hl1c : l₁ ∈ u.conclusion :=
                exactResolveEither_mem_concl_of_ne hres hp1 (Or.inr (huA ▸ h1A))
              have hl2c : l₂ ∈ u.conclusion :=
                exactResolveEither_mem_concl_of_ne hres hp2 (Or.inr (huA ▸ h2A))
              exact lemma_6_3_cur_vs_later hv_tl hsr.2.2 hl1c hl2c hne _ hsj_mem
                ⟨hB_side ▸ h1B, hB_side ▸ h2B⟩
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact lemma_6_3_side_before h1A h2A hne h1B h2B hv_tl hsr.2.2
                i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                (Nat.lt_of_succ_lt_succ hij) (by simpa using hsi) (by simpa using hsj)

private theorem litNeg_involutive {N : Nat} (l : Lit N) : litNeg (litNeg l) = l := by
  rcases l with ⟨v, s⟩; cases s <;> rfl

/-- **`Lemma 6.3` (`[VLFK23]`):** Two clauses `A` and `B` containing two pairs of complementary
literals `(l₁, litNeg l₁)` and `(l₂, litNeg l₂)` with distinct variables cannot both occur among
`ι.top :: ι.steps.map InputStep.side` in a valid strongly regular input derivation `ι`. -/
theorem lemma_6_3_no_opposite_clauses {N : Nat} {db : List (Clause N)}
    {ι : InputDeriv N} (hv : ι.ValidFrom db) (hsr : ι.IsStronglyRegular)
    {l₁ l₂ : Lit N} {A B : Clause N} (h1A : l₁ ∈ A) (h2A : l₂ ∈ A) (hne : l₁.var ≠ l₂.var)
    (h1B : litNeg l₁ ∈ B) (h2B : litNeg l₂ ∈ B) :
    ¬ (A ∈ ι.top :: ι.steps.map InputStep.side ∧ B ∈ ι.top :: ι.steps.map InputStep.side) := by
  rintro ⟨hAm, hBm⟩
  rcases List.mem_cons.mp hAm with rfl | hAs
  · rcases List.mem_cons.mp hBm with hEq | hBs
    · exact hv.2.1 ⟨l₁, h1A, hEq ▸ h1B⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hBs
      exact lemma_6_3_cur_vs_later hv.2.2 hsr h1A h2A hne s hs ⟨h1B, h2B⟩
  · obtain ⟨s₁, hs₁, hAeq⟩ := List.mem_map.mp hAs
    rcases List.mem_cons.mp hBm with rfl | hBs
    · exact lemma_6_3_cur_vs_later hv.2.2 hsr h1B h2B (by simpa [litNeg] using hne) s₁ hs₁
        ⟨by rw [litNeg_involutive, hAeq]; exact h1A, by rw [litNeg_involutive, hAeq]; exact h2A⟩
    · obtain ⟨s₂, hs₂, hBeq⟩ := List.mem_map.mp hBs
      obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hs₁
      obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hs₂
      have hnt_step : ∀ (cur' : Clause N) (ss' : List (InputStep N)) (t : Nat)
          (ht : t < ss'.length), inputStepsValid db cur' ss' → IsNonTaut ss'[t].side := by
        intro cur' ss' t ht hvs
        induction t generalizing cur' ss' with
        | zero =>
            cases ss' with
            | nil => cases ht
            | cons a as => exact hvs.2.1
        | succ t' iht =>
            cases ss' with
            | nil => cases ht
            | cons a as => exact iht a.conclusion as (Nat.lt_of_succ_lt_succ ht) hvs.2.2.2.2
      by_cases hij : i < j
      · exact lemma_6_3_side_before h1A h2A hne h1B h2B hv.2.2 hsr i j hi hj hij
          (his ▸ hAeq) (hjs ▸ hBeq)
      · by_cases hji : j < i
        · exact lemma_6_3_side_before h1B h2B (by simpa [litNeg] using hne)
            (by rw [litNeg_involutive]; exact h1A) (by rw [litNeg_involutive]; exact h2A)
            hv.2.2 hsr j i hj hi hji (hjs ▸ hBeq) (his ▸ hAeq)
        · have heq_ij : i = j := by omega
          subst heq_ij
          have hnt := hnt_step ι.top ι.steps i hi hv.2.2
          have hAB : A = B := hAeq.symm.trans ((congrArg InputStep.side (his.symm.trans hjs)).trans hBeq)
          rw [his, hAeq] at hnt
          exact hnt ⟨l₁, h1A, hAB ▸ h1B⟩

private theorem inputSteps_pivot_requires_both_signs_aux {N : Nat} {db : List (Clause N)} :
    ∀ {cur : Clause N} {ss : List (InputStep N)} (v : Fin N),
      inputStepsValid db cur ss →
      (∃ s ∈ ss, s.pivot = v) →
      (∃ b : Bool, ⟨v, b⟩ ∈ cur ∧ ∃ s ∈ ss, ⟨v, !b⟩ ∈ s.side) ∨
      (∃ s₁ ∈ ss, ∃ s₂ ∈ ss, ⟨v, true⟩ ∈ s₁.side ∧ ⟨v, false⟩ ∈ s₂.side) := by
  intro cur ss v hv hex
  induction ss generalizing cur with
  | nil => rcases hex with ⟨s0, hs0, _⟩; cases hs0
  | cons u us ih =>
      obtain ⟨_, _, hres, _, hv_tl⟩ := hv
      obtain ⟨s0, hs0, hp0⟩ := hex
      rcases List.mem_cons.mp hs0 with rfl | hs0'
      · rw [hp0] at hres
        rcases hres with hL | hR
        · left; exact ⟨true, hL.1, s0, List.mem_cons_self, hL.2.1⟩
        · left; exact ⟨false, hR.2.1, s0, List.mem_cons_self, hR.1⟩
      · rcases ih hv_tl ⟨s0, hs0', hp0⟩ with ⟨b, hb_u, s', hs', hsb⟩ | ⟨s₁, hs₁, s₂, hs₂, h1, h2⟩
        · have hb_src : ⟨v, b⟩ ∈ cur ∨ ⟨v, b⟩ ∈ u.side := by
            rcases hres with hL | hR
            · rcases (hL.2.2 ⟨v, b⟩).mp hb_u with ⟨hc, _⟩ | ⟨hs, _⟩
              · exact Or.inl hc
              · exact Or.inr hs
            · rcases (hR.2.2 ⟨v, b⟩).mp hb_u with ⟨hs, _⟩ | ⟨hc, _⟩
              · exact Or.inr hs
              · exact Or.inl hc
          rcases hb_src with hc | hu
          · left; exact ⟨b, hc, s', List.mem_cons_of_mem _ hs', hsb⟩
          · right
            cases b
            · exact ⟨s', List.mem_cons_of_mem _ hs', u, List.mem_cons_self, hsb, hu⟩
            · exact ⟨u, List.mem_cons_self, s', List.mem_cons_of_mem _ hs', hu, hsb⟩
        · right; exact ⟨s₁, List.mem_cons_of_mem _ hs₁, s₂, List.mem_cons_of_mem _ hs₂, h1, h2⟩

private theorem inputDeriv_pivot_requires_both_signs {N : Nat} {db : List (Clause N)}
    {ι : InputDeriv N} (hv : ι.ValidFrom db) {s : InputStep N} (hs : s ∈ ι.steps) :
    (∃ c₁ ∈ ι.top :: ι.steps.map InputStep.side, ⟨s.pivot, true⟩ ∈ c₁) ∧
    (∃ c₂ ∈ ι.top :: ι.steps.map InputStep.side, ⟨s.pivot, false⟩ ∈ c₂) := by
  rcases inputSteps_pivot_requires_both_signs_aux s.pivot hv.2.2 ⟨s, hs, rfl⟩ with
    ⟨b, htop, s', hs', hs'_m⟩ | ⟨s₁, hs₁, s₂, hs₂, h1, h2⟩
  · cases b
    · exact ⟨⟨s'.side, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s', hs', rfl⟩), hs'_m⟩,
        ⟨ι.top, List.mem_cons_self, htop⟩⟩
    · exact ⟨⟨ι.top, List.mem_cons_self, htop⟩,
        ⟨s'.side, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s', hs', rfl⟩), hs'_m⟩⟩
  · exact ⟨⟨s₁.side, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s₁, hs₁, rfl⟩), h1⟩,
      ⟨s₂.side, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s₂, hs₂, rfl⟩), h2⟩⟩

/-- A literal `m` occurring in a unique axiom `A` among `ι.top :: ι.steps.map InputStep.side`
cannot appear simultaneously in `cur` and `ι.steps[i].side` in a strongly regular derivation. -/
theorem no_merge_on_unique_lit {N : Nat} {db : List (Clause N)}
    {ι : InputDeriv N} (hv : ι.ValidFrom db) (hsr : ι.IsStronglyRegular)
    (A : Clause N) (m : Lit N)
    (huniq : ∀ c ∈ ι.top :: ι.steps.map InputStep.side, m ∈ c → c = A) :
    ∀ (i : Nat) (hi : i < ι.steps.length),
      let cur := if _h0 : i = 0 then ι.top else (ι.steps[i - 1]'(by omega)).conclusion
      ¬ (m ∈ cur ∧ m ∈ ι.steps[i].side) := by
  suffices h : ∀ (ss : List (InputStep N)) (prevPivs : List (Fin N)) (cur : Clause N),
      IsNonTaut cur →
      inputStepsValid db cur ss →
      inputStepsStronglyRegular ss →
      (∀ p ∈ prevPivs, ∀ s ∈ ss, VarNotInClause p s.side) →
      (∀ s ∈ ss, m ∈ s.side → s.side = A) →
      (m ∈ cur → ∀ p ∈ A, p ∈ cur ∨ p.var ∈ prevPivs) →
      ∀ (i : Nat) (hi : i < ss.length),
        ¬ (m ∈ (if _h0 : i = 0 then cur else (ss[i - 1]'(by omega)).conclusion) ∧
          m ∈ ss[i].side) by
    refine h ι.steps [] ι.top hv.2.1 hv.2.2 hsr
      (fun _ hp => False.elim (List.not_mem_nil hp))
      (fun s hs hm => huniq s.side (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩)) hm)
      (fun hm p hp => Or.inl ((huniq ι.top List.mem_cons_self hm) ▸ hp))
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _ _ _ _ hi; cases hi
  | cons u us ih =>
      intro prevPivs cur hnt_cur hv_s hsr_s hprev_no hs_uniq hinv i hi
      have hnt_u := hv_s.2.1
      have hres_u := hv_s.2.2.1
      have hnt_c := hv_s.2.2.2.1
      have hv_tl := hv_s.2.2.2.2
      have hu_cur : ¬ (m ∈ cur ∧ m ∈ u.side) := by
        rintro ⟨hm_c, hm_u⟩
        have huA : u.side = A := hs_uniq u List.mem_cons_self hm_u
        have hp_piv : ∃ p ∈ u.side, litNeg p ∈ cur := by
          rcases hres_u with hL | hR
          · exact ⟨⟨u.pivot, false⟩, hL.2.1, hL.1⟩
          · exact ⟨⟨u.pivot, true⟩, hR.1, hR.2.1⟩
        obtain ⟨p, hp_u, hp_neg⟩ := hp_piv
        rcases hinv hm_c p (huA ▸ hp_u) with hp_c | hp_p
        · exact hnt_cur ⟨p, hp_c, hp_neg⟩
        · exact hprev_no p.var hp_p u List.mem_cons_self p hp_u rfl
      cases i with
      | zero => exact hu_cur
      | succ i' =>
          have hprev_tl : ∀ p ∈ u.pivot :: prevPivs, ∀ s ∈ us, VarNotInClause p s.side := by
            intro p hp s hs
            rcases List.mem_cons.mp hp with hpu | hp'
            · rw [hpu]
              obtain ⟨k, hk, hsk⟩ := List.mem_iff_getElem.mp hs
              have hnv := stronglyRegular_pivot_not_in_later_side hv_s hsr_s 0 (k + 1)
                (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ _)
              simpa [List.getElem_cons_succ, hsk] using hnv
            · exact hprev_no p hp' s (List.mem_cons_of_mem _ hs)
          have hinv_tl : m ∈ u.conclusion → ∀ p ∈ A,
              p ∈ u.conclusion ∨ p.var ∈ u.pivot :: prevPivs := by
            intro hm_uc p hp
            have hm_src : m ∈ cur ∨ m ∈ u.side := by
              rcases hres_u with hL | hR
              · rcases (hL.2.2 m).mp hm_uc with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact Or.inl h1
                · exact Or.inr h2
              · rcases (hR.2.2 m).mp hm_uc with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact Or.inr h1
                · exact Or.inl h2
            rcases hm_src with hmc | hmu
            · rcases hinv hmc p hp with hpc | hpp
              · by_cases hpv : p.var = u.pivot
                · exact Or.inr (List.mem_cons.mpr (Or.inl hpv))
                · exact Or.inl (exactResolveEither_mem_concl_of_ne hres_u hpv (Or.inl hpc))
              · exact Or.inr (List.mem_cons.mpr (Or.inr hpp))
            · have huA : u.side = A := hs_uniq u List.mem_cons_self hmu
              by_cases hpv : p.var = u.pivot
              · exact Or.inr (List.mem_cons.mpr (Or.inl hpv))
              · exact Or.inl (exactResolveEither_mem_concl_of_ne hres_u hpv (Or.inr (huA ▸ hp)))
          have hih := ih (u.pivot :: prevPivs) u.conclusion hnt_c hv_tl hsr_s.2.2
            hprev_tl (fun s hs => hs_uniq s (List.mem_cons_of_mem _ hs))
            hinv_tl i' (Nat.lt_of_succ_lt_succ hi)
          cases i' with
          | zero => exact hih
          | succ _ => exact hih

/-- Extracts an explicit step index from `inputStepsHasMerge`. -/
theorem inputStepsHasMerge_exists_idx {N : Nat} :
    ∀ (cur : Clause N) (ss : List (InputStep N)),
      inputStepsHasMerge cur ss →
      ∃ (i : Nat) (hi : i < ss.length),
        IsMergePremises
          (if _h0 : i = 0 then cur else (ss[i - 1]'(by omega)).conclusion)
          ss[i].side ss[i].pivot
  | _, [], h => False.elim h
  | cur, s :: ss, h => by
      rcases h with h0 | htl
      · exact ⟨0, Nat.zero_lt_succ _, h0⟩
      · obtain ⟨i, hi, hm⟩ := inputStepsHasMerge_exists_idx s.conclusion ss htl
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        cases i with
        | zero => exact hm
        | succ i' => exact hm

/-- Polarity invariant asserting at most one `W`-literal of sign `sg` in block `j`. -/
def AtMostOneWPol {k m n extra : Nat} (sg : Bool) (j : Fin k)
    (c : Clause (extNumVars k m n false extra)) : Prop :=
  ∀ l₁ ∈ c, ∀ l₂ ∈ c,
    (∃ q₁ : Fin n, l₁.var = wVarExtIdx j q₁) →
    (∃ q₂ : Fin n, l₂.var = wVarExtIdx j q₂) →
    l₁.sign = sg → l₂.sign = sg → l₁ = l₂

/-- Every `wEqClauseExt` chain axiom satisfies `AtMostOneWPol` for both polarities. -/
theorem atMostOneWPol_wEqClause {k m n extra : Nat} (j : Fin k) (q : Nat) (hq : q + 1 < n)
    (b sg : Bool) : AtMostOneWPol (k := k) (m := m) (n := n) (extra := extra) sg j
      (wEqClauseExt j q hq b) := by
  intro l₁ h1 l₂ h2 _ _ hs1 hs2
  cases b <;> cases sg <;>
  · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    · simp at hs1 hs2; try rfl

/-- Resolving two `AtMostOneWPol` clauses over a block-`j` `W`-pivot preserves `AtMostOneWPol`
and precludes merging on any block-`j` `W`-literal. -/
theorem atMostOneWPol_resolve_w {k m n extra : Nat} {j : Fin k}
    {c₁ c₂ concl : Clause (extNumVars k m n false extra)} {qw : Fin n}
    (hres : IsExactResolveEither c₁ c₂ (wVarExtIdx j qw) concl)
    (h1T : AtMostOneWPol true j c₁) (h1F : AtMostOneWPol false j c₁)
    (h2T : AtMostOneWPol true j c₂) (h2F : AtMostOneWPol false j c₂) :
    AtMostOneWPol true j concl ∧ AtMostOneWPol false j concl ∧
    (∀ l ∈ c₁, l ∈ c₂ → (∃ q : Fin n, l.var = wVarExtIdx j q) →
      l ≠ ⟨wVarExtIdx j qw, true⟩ → l ≠ ⟨wVarExtIdx j qw, false⟩ → False) := by
  let pv := wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false) (extra := extra) j qw
  have hordered : ∀ (a b : Clause (extNumVars k m n false extra)),
      IsExactResolve a b pv concl →
      AtMostOneWPol true j a → AtMostOneWPol false j a →
      AtMostOneWPol true j b → AtMostOneWPol false j b →
      AtMostOneWPol true j concl ∧ AtMostOneWPol false j concl ∧
      (∀ l ∈ a, l ∈ b → (∃ q : Fin n, l.var = wVarExtIdx j q) →
        l ≠ ⟨pv, true⟩ → l ≠ ⟨pv, false⟩ → False) := by
    intro a b hab haT haF hbT hbF
    have noT : ∀ l ∈ concl, (∃ q : Fin n, l.var = wVarExtIdx j q) → l.sign = true →
        l ∈ b ∧ l ≠ ⟨pv, false⟩ := fun l hl hqw hsg => by
      rcases (hab.2.2 l).mp hl with ⟨hla, hnea⟩ | ⟨hlb, hneb⟩
      · exact False.elim (hnea (haT l hla ⟨pv, true⟩ hab.1 hqw ⟨qw, rfl⟩ hsg rfl))
      · exact ⟨hlb, hneb⟩
    have noF : ∀ l ∈ concl, (∃ q : Fin n, l.var = wVarExtIdx j q) → l.sign = false →
        l ∈ a ∧ l ≠ ⟨pv, true⟩ := fun l hl hqw hsg => by
      rcases (hab.2.2 l).mp hl with ⟨hla, hnea⟩ | ⟨hlb, hneb⟩
      · exact ⟨hla, hnea⟩
      · exact False.elim (hneb (hbF l hlb ⟨pv, false⟩ hab.2.1 hqw ⟨qw, rfl⟩ hsg rfl))
    refine ⟨fun l₁ h1 l₂ h2 hq1 hq2 hs1 hs2 =>
        hbT l₁ (noT l₁ h1 hq1 hs1).1 l₂ (noT l₂ h2 hq2 hs2).1 hq1 hq2 hs1 hs2,
      fun l₁ h1 l₂ h2 hq1 hq2 hs1 hs2 =>
        haF l₁ (noF l₁ h1 hq1 hs1).1 l₂ (noF l₂ h2 hq2 hs2).1 hq1 hq2 hs1 hs2,
      fun l hla hlb hql hnt hnf => by
        cases hsg : l.sign
        · exact hnf (hbF l hlb ⟨pv, false⟩ hab.2.1 hql ⟨qw, rfl⟩ hsg rfl)
        · exact hnt (haT l hla ⟨pv, true⟩ hab.1 hql ⟨qw, rfl⟩ hsg rfl)⟩
  rcases hres with h12 | h21
  · exact hordered c₁ c₂ h12 h1T h1F h2T h2F
  · obtain ⟨hcT, hcF, hnom⟩ := hordered c₂ c₁ h21 h2T h2F h1T h1F
    exact ⟨hcT, hcF, fun l hl1 hl2 => hnom l hl2 hl1⟩

/-- Extends a short prefix deriving `[±w_{j, 0}, ∓w_{j, 1}]` along `wEqClauseExt` to the full
block-`j` bridge `[±w_{j, 0}, ∓w_{j, n-1}]`. -/
theorem ext_wBridge_from_w01 {k m n extra : Nat} {spec : ExtSpec extra 2}
    (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n) (hnq : 2 ≤ n)
    (db : List (Clause (extNumVars k m n false extra)))
    (hF : ∀ c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false, c ∈ db)
    (j : Fin k) (b : Bool)
    (topC : Clause (extNumVars k m n false extra))
    (ss0 : List (InputStep (extNumVars k m n false extra)))
    (hv0 : inputStepsValid db topC ss0)
    (hfin0 : (ss0.getLast?.map InputStep.conclusion).getD topC =
      [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨1, by omega⟩, !b⟩]) :
    ∃ ss : List (InputStep (extNumVars k m n false extra)),
      inputStepsValid db topC ss ∧
      ss.length = ss0.length + (n - 2) ∧
      (ss.getLast?.map InputStep.conclusion).getD topC =
        [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] ∧
      (inputStepsHasMerge topC ss0 → inputStepsHasMerge topC ss) ∧
      (inputStepsStronglyRegular ss0 →
        (∀ s ∈ ss0, ∀ l ∈ s.conclusion, l.var = wVarExtIdx j ⟨0, by omega⟩ ∨
          l.var = wVarExtIdx j ⟨1, by omega⟩ ∨ ∃ e : Fin extra, l.var = extraVarExtIdx j e) →
        (∀ s ∈ ss0, ∃ e : Fin extra, s.pivot = extraVarExtIdx j e) →
        inputStepsStronglyRegular ss) := by
  obtain ⟨ssT, hvT, hlenT, hfinT, hsrT, hpivT, hconT⟩ :=
    ext_wChainSteps_build spec hk hm (by omega) hnq db hF j b 0 1 (by omega) (by omega)
      (n - 2) (by omega)
  have hv_all : inputStepsValid db topC (ss0 ++ ssT) := by
    refine inputStepsValid_append hv0 ?_
    rw [hfin0]; exact hvT
  have hfin_all : ((ss0 ++ ssT).getLast?.map InputStep.conclusion).getD topC =
      [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] := by
    have hlen_ne : ssT ≠ [] := fun hnil => by rw [hnil] at hlenT; simp at hlenT; omega
    have hq_val : 1 + (n - 2) = n - 1 := by omega
    have hq_eq : (⟨1 + (n - 2), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hq_val
    have hget : ∀ (d₁ d₂ : Clause (extNumVars k m n false extra))
        {xs : List (InputStep (extNumVars k m n false extra))},
        xs ≠ [] → (xs.getLast?.map InputStep.conclusion).getD d₁ =
          (xs.getLast?.map InputStep.conclusion).getD d₂ := by
      intro d₁ d₂ xs hxs
      cases xs with
      | nil => exact absurd rfl hxs
      | cons x xs' => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs')]
    rw [List.getLast?_append_of_ne_nil _ hlen_ne]
    rw [hget topC [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨1, by omega⟩, !b⟩] hlen_ne]
    rw [hfinT, hq_eq]
  have hm_pres : ∀ (cur : Clause (extNumVars k m n false extra))
      (us vt : List (InputStep (extNumVars k m n false extra))),
      inputStepsHasMerge cur us → inputStepsHasMerge cur (us ++ vt) := by
    intro cur us vt hm_u
    induction us generalizing cur with
    | nil => cases hm_u
    | cons u us' ihu =>
        rcases hm_u with h0 | htl
        · exact Or.inl h0
        · exact Or.inr (ihu u.conclusion htl)
  have hsr_pres : ∀ (us vt : List (InputStep (extNumVars k m n false extra))),
      inputStepsStronglyRegular us → inputStepsStronglyRegular vt →
      (∀ u ∈ us, ∀ s ∈ vt, VarNotInClause u.pivot s.conclusion) →
      inputStepsStronglyRegular (us ++ vt) := by
    intro us vt hsr_u hsr_v hcross
    induction us with
    | nil => exact hsr_v
    | cons u us' ihu =>
        refine ⟨hsr_u.1, fun s hs => ?_,
          ihu hsr_u.2.2 (fun u' hu' => hcross u' (List.mem_cons_of_mem _ hu'))⟩
        rcases List.mem_append.mp hs with h1 | h2
        · exact hsr_u.2.1 s h1
        · exact hcross u List.mem_cons_self s h2
  refine ⟨ss0 ++ ssT, hv_all, by simp [hlenT], hfin_all, hm_pres topC ss0 ssT,
    fun hsr0 _ hpiv0 => hsr_pres ss0 ssT hsr0 hsrT fun u hu s hs l hl heq => ?_⟩
  obtain ⟨e, he⟩ := hpiv0 u hu
  rcases hconT s hs l hl with h0 | ⟨q, hq1, _, hq3⟩
  · exact h_wVarExtIdx_ne_extra j j ⟨0, by omega⟩ e (h0.symm.trans (heq.trans he))
  · exact h_wVarExtIdx_ne_extra j j ⟨q, by omega⟩ e (hq3.symm.trans (heq.trans he))

/-! ## Section 2: `Proposition 6.1` (`RMA` `O(n log n)` vs `LRMA` `Ω(n^2 log n)`) -/

/-- Extra `W`-clause specification for **`FormulaF1`** (`[VLFK23, Section 6.1]`):
`(C1) = [¬w0, +w1, ¬z]`, `(C2) = [¬w1, +z]`, `(C3) = [+w0, ¬w1, +y]`, `(C4) = [+w1, ¬y]`. -/
def specF1 : ExtSpec 2 2 where
  clauses :=
    [[(.inl 0, false), (.inl 1, true), (.inr 0, false)],
     [(.inl 1, false), (.inr 0, true)],
     [(.inl 0, true), (.inl 1, false), (.inr 1, true)],
     [(.inl 1, true), (.inr 1, false)]]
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

/-- Separating formula family **`FormulaF1`** (`[VLFK23, Section 6.1]`) separating `RMA`
(`O(n log n)`) from `LRMA` (`Ω(n^2 log n)`). -/
abbrev FormulaF1 (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n) :
    CNF (extNumVars k m n false 2) :=
  ExtChainCNF specF1 k m n hk hm (by omega) (by omega) false

private theorem ext_wAxiom_atMostOneWPol_f1 {k m n : Nat} (hn : 4 ≤ n)
    {j : Fin k} {c : Clause (extNumVars k m n false 2)}
    (hax : IsBlockWAxiom specF1 (by omega : 2 ≤ n) j c) :
    AtMostOneWPol true j c ∧ AtMostOneWPol false j c := by
  rcases hax with ⟨q, hq, b, rfl⟩ | ⟨c_s, hcs, rfl⟩
  · exact ⟨atMostOneWPol_wEqClause j q hq b true, atMostOneWPol_wEqClause j q hq b false⟩
  · have hspec : specF1.clauses.all (fun c_s =>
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

/-- **`Lemma 6.2` (`[VLFK23]`):** From `FormulaF1`, `RMA` derives the `2 * k` cross-block bridge
clauses `[±w_{j, 0}, ∓w_{j, n-1}]` in `2 * k * n` resolution steps, completing to an `RMA`
refutation of size `2 * k * n + 4 * m * k - 1`. -/
theorem lemma_6_2_f1_rma {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n)
    (hmkt : 2 ≤ m * k) :
    ∃ π : RMARefutation (FormulaF1 k m n hk hm hn),
      π.deriv.size = 2 * k * n + 4 * m * k - 1 := by
  let F := FormulaF1 k m n hk hm hn
  let mkBridge : ∀ (j : Fin k) (b : Bool)
      (db0 : List (Clause (extNumVars k m n false 2))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ ι : InputDeriv (extNumVars k m n false 2),
        ι.ValidFrom db0 ∧ ι.HasMerge ∧ ι.len = n ∧
        ι.final = [⟨wVarExtIdx j ⟨0, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩] := by
    intro j b db0 hF0
    let w0 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨0, by omega⟩
    let w1 : Fin (extNumVars k m n false 2) := wVarExtIdx j ⟨1, by omega⟩
    let zV : Fin (extNumVars k m n false 2) := extraVarExtIdx j ⟨0, by omega⟩
    let yV : Fin (extNumVars k m n false 2) := extraVarExtIdx j ⟨1, by omega⟩
    have hw01 : w0 ≠ w1 := fun h => by
      have := congrArg Fin.val (h_wVarExt_inj_q h); dsimp at this; omega
    have hw0z : w0 ≠ zV := h_wVarExtIdx_ne_extra j j ⟨0, by omega⟩ ⟨0, by omega⟩
    have hw1z : w1 ≠ zV := h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ ⟨0, by omega⟩
    have hw0y : w0 ≠ yV := h_wVarExtIdx_ne_extra j j ⟨0, by omega⟩ ⟨1, by omega⟩
    have hw1y : w1 ≠ yV := h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ ⟨1, by omega⟩
    cases b with
    | false =>
        let topC := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 2)
          j 0 (by omega) false
        let c1S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inl 0, false), (.inl 1, true), (.inr 0, false)]
        let c2S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inl 1, false), (.inr 0, true)]
        let C1 := c1S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        let C2 := c2S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        have htop_F : topC ∈ F := ext_wEqClause_mem specF1 hk hm (by omega) (by omega) j 0 (by omega) false
        have hC1_F : C1 ∈ F := ext_extraClause_mem specF1 hk hm (by omega) (by omega) j
          (by simp [specF1, c1S])
        have hC2_F : C2 ∈ F := ext_extraClause_mem specF1 hk hm (by omega) (by omega) j
          (by simp [specF1, c2S])
        let midC : Clause (extNumVars k m n false 2) := [⟨w0, false⟩, ⟨zV, true⟩]
        let out01 : Clause (extNumVars k m n false 2) := [⟨w0, false⟩, ⟨w1, true⟩]
        have hnt_top : IsNonTaut topC :=
          extChainCNF_isNonTaut specF1 k m n hk hm (by omega) (by omega) false htop_F
        have hnt_C1 : IsNonTaut C1 :=
          extChainCNF_isNonTaut specF1 k m n hk hm (by omega) (by omega) false hC1_F
        have hnt_C2 : IsNonTaut C2 :=
          extChainCNF_isNonTaut specF1 k m n hk hm (by omega) (by omega) false hC2_F
        have hnt_mid : IsNonTaut midC := fun ⟨lt, h1, h2⟩ => by
          simp only [midC, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
          · cases congrArg Lit.sign h2
          · exact hw0z (congrArg Lit.var h2)
          · exact hw0z (congrArg Lit.var h2).symm
          · cases congrArg Lit.sign h2
        have hres1 : IsExactResolveEither topC C2 w1 midC := by
          refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
          simp only [midC, topC, C2, c2S, instExtLit, wEqClauseExt, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨Or.inl rfl, fun h => hw01 (congrArg Lit.var h)⟩
            · exact Or.inr ⟨Or.inr rfl, fun h => hw1z (congrArg Lit.var h).symm⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
        have hres2 : IsExactResolveEither midC C1 zV out01 := by
          refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun lt => ?_⟩
          simp only [out01, midC, C1, c1S, instExtLit, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨Or.inl rfl, fun h => hw0z (congrArg Lit.var h)⟩
            · exact Or.inr ⟨Or.inr (Or.inl rfl), fun h => hw1z (congrArg Lit.var h)⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
        have hmg2 : IsMergePremises midC C1 zV :=
          ⟨⟨w0, false⟩, List.mem_cons_self, List.mem_cons_self,
            fun h => hw0z (congrArg Lit.var h), fun h => hw0z (congrArg Lit.var h)⟩
        let ss0 : List (InputStep (extNumVars k m n false 2)) :=
          [⟨C2, w1, midC⟩, ⟨C1, zV, out01⟩]
        have hv0 : inputStepsValid db0 topC ss0 :=
          ⟨hF0 _ hC2_F, hnt_C2, hres1, hnt_mid, hF0 _ hC1_F, hnt_C1, hres2, hnt_top, trivial⟩
        obtain ⟨ss, hv_ss, hlen_ss, hfin_ss, hmg_ss, _⟩ :=
          ext_wBridge_from_w01 hk hm hn (by omega) db0 hF0 j false topC ss0 hv0 rfl
        have hm0 : inputStepsHasMerge topC ss0 := Or.inr (Or.inl hmg2)
        refine ⟨⟨topC, ss⟩, ⟨hF0 _ htop_F, hnt_top, hv_ss⟩, hmg_ss hm0,
          by dsimp only [InputDeriv.len]; rw [hlen_ss]; simp [ss0]; omega, ?_⟩
        dsimp only [InputDeriv.final]; rw [← hfin_ss]; cases ss.getLast? <;> rfl
    | true =>
        let topC := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false) (extra := 2)
          j 0 (by omega) true
        let c3S : List (Sum (Fin 2) (Fin 2) × Bool) :=
          [(.inl 0, true), (.inl 1, false), (.inr 1, true)]
        let c4S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inl 1, true), (.inr 1, false)]
        let C3 := c3S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        let C4 := c4S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
        have htop_F : topC ∈ F := ext_wEqClause_mem specF1 hk hm (by omega) (by omega) j 0 (by omega) true
        have hC3_F : C3 ∈ F := ext_extraClause_mem specF1 hk hm (by omega) (by omega) j
          (by simp [specF1, c3S])
        have hC4_F : C4 ∈ F := ext_extraClause_mem specF1 hk hm (by omega) (by omega) j
          (by simp [specF1, c4S])
        let midC : Clause (extNumVars k m n false 2) := [⟨w0, true⟩, ⟨yV, false⟩]
        let out01 : Clause (extNumVars k m n false 2) := [⟨w0, true⟩, ⟨w1, false⟩]
        have hnt_top : IsNonTaut topC :=
          extChainCNF_isNonTaut specF1 k m n hk hm (by omega) (by omega) false htop_F
        have hnt_C3 : IsNonTaut C3 :=
          extChainCNF_isNonTaut specF1 k m n hk hm (by omega) (by omega) false hC3_F
        have hnt_C4 : IsNonTaut C4 :=
          extChainCNF_isNonTaut specF1 k m n hk hm (by omega) (by omega) false hC4_F
        have hnt_mid : IsNonTaut midC := fun ⟨lt, h1, h2⟩ => by
          simp only [midC, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
          · cases congrArg Lit.sign h2
          · exact hw0y (congrArg Lit.var h2)
          · exact hw0y (congrArg Lit.var h2).symm
          · cases congrArg Lit.sign h2
        have hres1 : IsExactResolveEither topC C4 w1 midC := by
          refine Or.inr ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun lt => ?_⟩
          simp only [midC, topC, C4, c4S, instExtLit, wEqClauseExt, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inr ⟨Or.inl rfl, fun h => hw01 (congrArg Lit.var h)⟩
            · exact Or.inl ⟨Or.inr rfl, fun h => hw1y (congrArg Lit.var h).symm⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
        have hres2 : IsExactResolveEither midC C3 yV out01 := by
          refine Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            List.mem_cons_of_mem _ List.mem_cons_self, fun lt => ?_⟩
          simp only [out01, midC, C3, c3S, instExtLit, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inr ⟨Or.inl rfl, fun h => hw0y (congrArg Lit.var h)⟩
            · exact Or.inl ⟨Or.inr (Or.inl rfl), fun h => hw1y (congrArg Lit.var h)⟩
          · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl
        have hmg2 : IsMergePremises midC C3 yV :=
          ⟨⟨w0, true⟩, List.mem_cons_self, List.mem_cons_self,
            fun h => hw0y (congrArg Lit.var h), fun h => hw0y (congrArg Lit.var h)⟩
        let ss0 : List (InputStep (extNumVars k m n false 2)) :=
          [⟨C4, w1, midC⟩, ⟨C3, yV, out01⟩]
        have hv0 : inputStepsValid db0 topC ss0 :=
          ⟨hF0 _ hC4_F, hnt_C4, hres1, hnt_mid, hF0 _ hC3_F, hnt_C3, hres2, hnt_top, trivial⟩
        obtain ⟨ss, hv_ss, hlen_ss, hfin_ss, hmg_ss, _⟩ :=
          ext_wBridge_from_w01 hk hm hn (by omega) db0 hF0 j true topC ss0 hv0 rfl
        have hm0 : inputStepsHasMerge topC ss0 := Or.inr (Or.inl hmg2)
        refine ⟨⟨topC, ss⟩, ⟨hF0 _ htop_F, hnt_top, hv_ss⟩, hmg_ss hm0,
          by dsimp only [InputDeriv.len]; rw [hlen_ss]; simp [ss0]; omega, ?_⟩
        dsimp only [InputDeriv.final]; rw [← hfin_ss]; cases ss.getLast? <;> rfl
  have hacc : ∀ (ps : List (Fin k × Bool)) (db0 : List (Clause (extNumVars k m n false 2))),
      (∀ c ∈ F, c ∈ db0) →
      ∃ bsW : List (InputDeriv (extNumVars k m n false 2)),
        inputStructBlocksValid (fun _ _ => True) db0 bsW ∧
        (∀ db' ι, ι ∈ bsW → ι.ValidFrom db' → RMAAdmissible db' ι) ∧
        (bsW.map InputDeriv.len).sum = ps.length * n ∧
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
          rw [Nat.succ_mul, Nat.add_comm]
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
    finishExtChainFromWBridges specF1 hk hm (by omega) (by omega) hmkt RMAAdmissible
      (fun _ _ h => inputDeriv_hasMerge_of_lastIsMerge h.2) bsW hW_val hW_adm hcov_all
  refine ⟨⟨⟨bsAll⟩, hne, hvAll, hnilAll⟩, ?_⟩
  have hplen : pairs.length = 2 * k := by
    dsimp [pairs]; simp [List.length_flatMap, List.length_finRange, Nat.mul_comm]
  dsimp only [InputStructDeriv.size]
  rw [hsumAll, hW_len, hplen]

/-- **`Lemma 6.4` (`[VLFK23]`):** Any valid strongly regular `W`-only derivation from `FormulaF1`
contains no merge step (`¬ ι.HasMerge`), hence fails `LRMAAdmissible`. -/
theorem lemma_6_4_f1_lrma_noWBlock {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 4 ≤ n)
    (hmkt : 2 ≤ m * k) {db : List (Clause (extNumVars k m n false 2))}
    {ι : InputDeriv (extNumVars k m n false 2)}
    (hv : ι.ValidFrom db) (hsr : ι.IsStronglyRegular)
    (hall : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      c ∈ FormulaF1 k m n hk hm hn ∧ isWClauseBool isWExtVar c = true) :
    ¬ ι.HasMerge := by
  obtain ⟨j, htop_ax, hs_ax, _⟩ :=
    ext_wDeriv_singleBlock specF1 hk hm (by omega) (by omega) hmkt hv hall
  have hax_all : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      IsBlockWAxiom specF1 (by omega : 2 ≤ n) j c := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hs
    · exact htop_ax
    · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hs; exact hs_ax s hsm
  let c1S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inl 0, false), (.inl 1, true), (.inr 0, false)]
  let c2S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inl 1, false), (.inr 0, true)]
  let c3S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inl 0, true), (.inl 1, false), (.inr 1, true)]
  let c4S : List (Sum (Fin 2) (Fin 2) × Bool) := [(.inl 1, true), (.inr 1, false)]
  let C1 := c1S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  let C2 := c2S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  let C3 := c3S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  let C4 := c4S.map (instExtLit (k := k) (m := m) (n := n) (hasTail := false) (by omega) j)
  have hC12 :
      ¬ (C1 ∈ ι.top :: ι.steps.map InputStep.side ∧ C2 ∈ ι.top :: ι.steps.map InputStep.side) :=
    lemma_6_3_no_opposite_clauses hv hsr
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ ⟨0, by omega⟩)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have hC34 :
      ¬ (C3 ∈ ι.top :: ι.steps.map InputStep.side ∧ C4 ∈ ι.top :: ι.steps.map InputStep.side) :=
    lemma_6_3_no_opposite_clauses hv hsr
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (h_wVarExtIdx_ne_extra j j ⟨1, by omega⟩ ⟨1, by omega⟩)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_extra_uniq : ∀ (c : Clause (extNumVars k m n false 2)) (e : Fin 2) (b : Bool),
      IsBlockWAxiom specF1 (by omega : 2 ≤ n) j c →
      ⟨extraVarExtIdx j e, b⟩ ∈ c →
      c = if e.1 == 0 then (if b then C2 else C1) else (if b then C3 else C4) := by
    intro c e b hax hm
    rcases hax with ⟨q, hq, b', rfl⟩ | ⟨c_s, hcs, rfl⟩
    · cases b' <;>
      · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm <;>
          exact False.elim (h_wVarExtIdx_ne_extra j j _ e (congrArg Lit.var hm).symm)
    · obtain ⟨p, hpm, hp_eq⟩ := List.mem_map.mp hm
      have hdec : (List.finRange 2).all (fun e0 : Fin 2 =>
          [false, true].all (fun b0 =>
            specF1.clauses.all (fun cs =>
              !(cs.any (fun r => decide (r = (.inr e0, b0)))) ||
              decide (cs = if e0.1 == 0 then (if b0 then c2S else c1S)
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
  have hno_extra_piv : ∀ s ∈ ι.steps, ∀ e : Fin 2, s.pivot ≠ extraVarExtIdx j e := by
    intro s hs e heq
    obtain ⟨⟨c₁, hc1m, hc1l⟩, ⟨c₂, hc2m, hc2l⟩⟩ := inputDeriv_pivot_requires_both_signs hv hs
    rw [heq] at hc1l hc2l
    have h1 := h_extra_uniq c₁ e true (hax_all c₁ hc1m) hc1l
    have h2 := h_extra_uniq c₂ e false (hax_all c₂ hc2m) hc2l
    rcases e with ⟨_ | _ | _, he⟩
    · simp only [BEq.rfl, ↓reduceIte, Bool.false_eq_true] at h1 h2
      rw [h2] at hc2m; rw [h1] at hc1m; exact hC12 ⟨hc2m, hc1m⟩
    · simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Bool.false_eq_true] at h1 h2
      rw [h1] at hc1m; rw [h2] at hc2m; exact hC34 ⟨hc1m, hc2m⟩
    · omega
  have h_w_piv : ∀ s ∈ ι.steps, ∃ qw : Fin n, s.pivot = wVarExtIdx j qw := by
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
      | inr e => exact False.elim (hno_extra_piv s hs e hlv.symm)
  intro hm
  obtain ⟨i, hi, hm_i⟩ := inputStepsHasMerge_exists_idx ι.top ι.steps hm
  obtain ⟨lt, hlt_c, hlt_s, hnt, hnf⟩ := hm_i
  have hlt_blk : InBlockExt j lt := by
    rcases hax_all ι.steps[i].side
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)) with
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
        (∀ s ∈ ss, IsBlockWAxiom specF1 (by omega : 2 ≤ n) j s.side) →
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
          have ⟨hsT, hsF⟩ := ext_wAxiom_atMostOneWPol_f1 hn (hss u List.mem_cons_self)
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
    obtain ⟨htT, htF⟩ := ext_wAxiom_atMostOneWPol_f1 hn htop_ax
    exact h_step_pol ι.steps ι.top hv.2.2 (fun s hs => hs_ax s hs) h_w_piv htT htF i hi
      lt hlt_c hlt_s ⟨qw, hqw⟩ hnt hnf
  · have hlt_eq : lt = ⟨extraVarExtIdx j e, lt.sign⟩ := by rcases lt with ⟨v, sg⟩; cases he; rfl
    let A := if e.1 == 0 then (if lt.sign then C2 else C1) else (if lt.sign then C3 else C4)
    have huniq : ∀ c ∈ ι.top :: ι.steps.map InputStep.side, lt ∈ c → c = A := fun c hc hm => by
      rw [hlt_eq] at hm
      exact h_extra_uniq c e lt.sign (hax_all c hc) hm
    exact no_merge_on_unique_lit hv hsr A lt huniq i hi ⟨hlt_c, hlt_s⟩

/-- **`Proposition 6.1` (`[VLFK23]`):** On `FormulaF1 (60 * ceilLog2Exact n) n n` (`4 ≤ n`),
`RMA` admits an `O(n log n)` refutation while every `LRMA` refutation requires `Ω(n^2 log n)`
steps. -/
theorem proposition_6_1_rma_vs_lrma (n : Nat) (hn : 4 ≤ n) :
    let l := 60 * ceilLog2Exact n
    let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
    let F := FormulaF1 l n n hl (by omega) hn
    (∃ π_rma : RMARefutation F, π_rma.deriv.size = 2 * l * n + 4 * n * l - 1) ∧
    (∀ π_lrma : LRMAStrongRefutation F,
      15 * n * (n - 3) * ceilLog2Exact n ≤ 16 * π_lrma.deriv.size) := by
  intro l hl F
  have hle : 1 ≤ ceilLog2Exact n := one_le_ceilLog2Exact (by omega : 2 ≤ n)
  have hmkt : 2 ≤ n * l := by
    have h60 : 60 ≤ l := by omega
    calc 2 ≤ 4 * 60 := by omega
      _ ≤ n * l := Nat.mul_le_mul hn h60
  refine ⟨lemma_6_2_f1_rma hl (by omega) hn hmkt, fun π_lrma => ?_⟩
  obtain ⟨π', hcnt, hnoW⟩ := inputStructRefutation_to_exactGeneralRMADAG_noWReuse isWExtVar
    (fun _ _ _ h => h.2)
    (fun db ι _ hv hadm _ hall => False.elim (lemma_6_4_f1_lrma_noWBlock hl (by omega) hn hmkt
      hv hadm.1 (fun c hc => ⟨(hall c hc).1, (hall c hc).2⟩) hadm.2))
    ⟨π_lrma.deriv, π_lrma.nonempty, π_lrma.valid, π_lrma.refuted⟩
  have hlow := theorem_6_ext_exactGeneralRMADAG_lower_bound specF1 (by omega) (by omega)
    (by omega : 1 ≤ 2) (by omega : 2 ≤ n) (le_pow_ceilLog2Exact n) π' hnoW
  have hsub : (n - 1 - 2) = n - 3 := by omega
  rw [hsub] at hlow
  exact Nat.le_trans hlow (Nat.mul_le_mul_left 16 hcnt)

/-! ## Section 3: `Proposition 6.5` (`RML` & `LRMA` `O(n log n)` vs `LRML` `Ω(n^2 log n)`) -/

/-- Literal-membership equivalence between clauses (`ClauseSetEq`). -/
def ClauseSetEq {N : Nat} (c₁ c₂ : Clause N) : Prop :=
  ∀ l : Lit N, l ∈ c₁ ↔ l ∈ c₂

private theorem isExactResolve_of_setEq {N : Nat} {a₁ a₂ b₁ b₂ concl : Clause N} {pv : Fin N}
    (heq1 : ClauseSetEq a₁ a₂) (heq2 : ClauseSetEq b₁ b₂)
    (hres : IsExactResolveEither a₁ b₁ pv concl) :
    IsExactResolveEither a₂ b₂ pv concl := by
  have h1 : ∀ {x₁ x₂ y₁ y₂ : Clause N}, ClauseSetEq x₁ x₂ → ClauseSetEq y₁ y₂ →
      IsExactResolve x₁ y₁ pv concl → IsExactResolve x₂ y₂ pv concl :=
    fun hx hy hr => ⟨(hx _).mp hr.1, (hy _).mp hr.2.1, fun lt =>
      (hr.2.2 lt).trans ⟨fun h => h.elim (fun ⟨hm, hn⟩ => Or.inl ⟨(hx _).mp hm, hn⟩)
        (fun ⟨hm, hn⟩ => Or.inr ⟨(hy _).mp hm, hn⟩),
        fun h => h.elim (fun ⟨hm, hn⟩ => Or.inl ⟨(hx _).mpr hm, hn⟩)
        (fun ⟨hm, hn⟩ => Or.inr ⟨(hy _).mpr hm, hn⟩)⟩⟩
  rcases hres with h | h
  · exact Or.inl (h1 heq1 heq2 h)
  · exact Or.inr (h1 heq2 heq1 h)

private theorem isMergePremises_of_setEq {N : Nat} {a₁ a₂ b₁ b₂ : Clause N} {pv : Fin N}
    (heq1 : ClauseSetEq a₁ a₂) (heq2 : ClauseSetEq b₁ b₂)
    (hm : IsMergePremises a₁ b₁ pv) : IsMergePremises a₂ b₂ pv :=
  let ⟨l, h1, h2, hnt, hnf⟩ := hm
  ⟨l, (heq1 l).mp h1, (heq2 l).mp h2, hnt, hnf⟩

private theorem isNonTaut_of_setEq {N : Nat} {a b : Clause N} (heq : ClauseSetEq a b)
    (hnt : IsNonTaut a) : IsNonTaut b := fun ⟨l, h1, h2⟩ =>
  hnt ⟨l, (heq _).mpr h1, (heq _).mpr h2⟩

private theorem varNotInClause_of_setEq {N : Nat} {a b : Clause N} {v : Fin N}
    (heq : ClauseSetEq a b) (hnv : VarNotInClause v a) : VarNotInClause v b := fun l hl he =>
  hnv l ((heq l).mpr hl) he

private def substClause {N : Nat} (old new c : Clause N) : Clause N :=
  if c == old then new else c

private theorem substClause_setEq {N : Nat} {old new : Clause N} (heq : ClauseSetEq old new)
    (c : Clause N) : ClauseSetEq c (substClause old new c) := by
  intro l
  dsimp only [substClause]
  by_cases hc : (c == old)
  · simp only [hc, ↓reduceIte]
    have hce : c = old := beq_iff_eq.mp hc
    rw [hce]; exact heq l
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem substClause_mem_db {N : Nat} {db : List (Clause N)} {old new : Clause N}
    (hnew : new ∈ db) : ∀ {c : Clause N}, c ∈ db ++ [old] → substClause old new c ∈ db := by
  intro c hc
  dsimp only [substClause]
  by_cases hco : (c == old)
  · simp only [hco, ↓reduceIte]; exact hnew
  · simp only [hco, Bool.false_eq_true, ↓reduceIte]
    rcases List.mem_append.mp hc with h1 | h2
    · exact h1
    · rw [List.mem_singleton.mp h2] at hco; simp at hco

private def substInputStep {N : Nat} (old new : Clause N) (s : InputStep N) : InputStep N :=
  ⟨substClause old new s.side, s.pivot, s.conclusion⟩

private def substInputDeriv {N : Nat} (old new : Clause N) (ι : InputDeriv N) : InputDeriv N :=
  ⟨substClause old new ι.top, ι.steps.map (substInputStep old new)⟩

private theorem substInputDeriv_valid {N : Nat} {db : List (Clause N)} {old new : Clause N}
    (heq : ClauseSetEq old new) (hnew : new ∈ db)
    {ι : InputDeriv N} (hv : ι.ValidFrom (db ++ [old])) :
    (substInputDeriv old new ι).ValidFrom db := by
  refine ⟨substClause_mem_db hnew hv.1,
    isNonTaut_of_setEq (substClause_setEq heq ι.top) hv.2.1, ?_⟩
  suffices h : ∀ (ss : List (InputStep N)) (cur cur' : Clause N),
      ClauseSetEq cur cur' →
      inputStepsValid (db ++ [old]) cur ss →
      inputStepsValid db cur' (ss.map (substInputStep old new)) from
    h ι.steps ι.top (substClause old new ι.top) (substClause_setEq heq ι.top) hv.2.2
  intro ss
  induction ss with
  | nil => intro _ _ _ _; trivial
  | cons u us ih =>
      intro cur cur' hce hvs
      refine ⟨substClause_mem_db hnew hvs.1,
        isNonTaut_of_setEq (substClause_setEq heq u.side) hvs.2.1,
        isExactResolve_of_setEq hce (substClause_setEq heq u.side) hvs.2.2.1,
        hvs.2.2.2.1, ih u.conclusion u.conclusion (fun _ => Iff.rfl) hvs.2.2.2.2⟩

private theorem substInputDeriv_sr {N : Nat} {old new : Clause N} (heq : ClauseSetEq old new) :
    ∀ {ss : List (InputStep N)}, inputStepsStronglyRegular ss →
      inputStepsStronglyRegular (ss.map (substInputStep old new))
  | [], h => h
  | u :: us, h => ⟨h.1, fun s' hs' => by
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs'
      exact h.2.1 s0 hs0,
    substInputDeriv_sr heq h.2.2⟩

private theorem substInputDeriv_lastIsMerge {N : Nat} {old new : Clause N}
    (heq : ClauseSetEq old new) :
    ∀ (ss : List (InputStep N)) {cur cur' : Clause N},
      ClauseSetEq cur cur' →
      inputStepsLastIsMerge cur ss →
      inputStepsLastIsMerge cur' (ss.map (substInputStep old new))
  | [], _, _, _, h => h
  | u :: us, cur, cur', hce, h => by
      cases us with
      | nil => exact isMergePremises_of_setEq hce (substClause_setEq heq u.side) h
      | cons u' us' => exact substInputDeriv_lastIsMerge heq (u' :: us') (fun _ => Iff.rfl) h

private theorem substInputDeriv_final_nil {N : Nat} {old new : Clause N} (hne : old ≠ [])
    {ι : InputDeriv N} (hfin : ι.final = []) : (substInputDeriv old new ι).final = [] := by
  dsimp only [InputDeriv.final, substInputDeriv] at hfin ⊢
  cases hss : ι.steps with
  | nil =>
      have htop_eq : ι.top = [] := by
        rw [hss] at hfin; exact hfin
      have hne_eq : (ι.top == old) = false := Bool.eq_false_iff.mpr fun h =>
        hne (htop_eq.symm.trans (beq_iff_eq.mp h)).symm
      simp only [substClause, hne_eq]
      exact htop_eq
  | cons u us =>
      rw [hss] at hfin
      have hne' : (u :: us).map (substInputStep old new) ≠ [] := List.cons_ne_nil _ _
      obtain ⟨s_last, hs_last⟩ :=
        Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.cons_ne_nil u us))
      have hm_last : ((u :: us).map (substInputStep old new)).getLast? =
          some (substInputStep old new s_last) := by
        rw [List.getLast?_eq_some_getLast hne']
        have hs_eq : s_last = (u :: us).getLast (List.cons_ne_nil u us) := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u us)] at hs_last
          exact (Option.some.inj hs_last).symm
        congr 1
        rw [List.getLast_map, hs_eq]
      rw [hs_last] at hfin
      rw [hm_last]
      exact hfin

private theorem substInputDeriv_final_of_steps_ne {N : Nat} {old new : Clause N}
    {x : InputDeriv N} (hne : x.steps ≠ []) : (substInputDeriv old new x).final = x.final := by
  dsimp only [InputDeriv.final, substInputDeriv]
  have hne' : x.steps.map (substInputStep old new) ≠ [] := fun h =>
    hne (List.map_eq_nil_iff.mp h)
  rw [List.getLast?_eq_some_getLast hne', List.getLast?_eq_some_getLast hne]
  simp [List.getLast_map, substInputStep]

private theorem inputStepsValid_mono_db {N : Nat} {db₁ db₂ : List (Clause N)}
    (hsub : ∀ c ∈ db₁, c ∈ db₂) :
    ∀ {cur : Clause N} {ss : List (InputStep N)},
      inputStepsValid db₁ cur ss → inputStepsValid db₂ cur ss
  | _, [], h => h
  | _, _ :: _, h => ⟨hsub _ h.1, h.2.1, h.2.2.1, h.2.2.2.1, inputStepsValid_mono_db hsub h.2.2.2.2⟩

private theorem inputStructBlocksValid_mono_db {N : Nat} {P : List (Clause N) → InputDeriv N → Prop}
    (hP_indep : ∀ {d₁ d₂ : List (Clause N)} {ι : InputDeriv N}, P d₁ ι → P d₂ ι) :
    ∀ {db₁ db₂ : List (Clause N)}, (∀ c ∈ db₁, c ∈ db₂) →
      ∀ {bs : List (InputDeriv N)},
        inputStructBlocksValid P db₁ bs → inputStructBlocksValid P db₂ bs
  | _, _, _, [], h => h
  | _, _, hsub, [_ι], h => ⟨hsub _ h.1, h.2.1, inputStepsValid_mono_db hsub h.2.2⟩
  | _db₁, db₂, hsub, ι :: _ι' :: _rest, h =>
      ⟨⟨hsub _ h.1.1, h.1.2.1, inputStepsValid_mono_db hsub h.1.2.2⟩,
       hP_indep h.2.1,
       inputStructBlocksValid_mono_db (P := P) hP_indep
         (fun _c hc => (List.mem_append.mp hc).elim
           (fun h1 => List.mem_append_left [ι.final] (hsub _ h1))
           (fun h2 => List.mem_append_right db₂ h2))
         h.2.2⟩

/-- Preprocessing elimination of `W`-only `LRML` blocks whose final clause is `ClauseSetEq`
to an initial axiom `a ∈ cnf`. -/
theorem elimSetEqWBlocks_lrml {N : Nat} {cnf : CNF N} (isW : Fin N → Bool)
    (hne_cnf : ∀ a ∈ cnf, a ≠ [])
    (hno_w_nil : ∀ (db : List (Clause N)) (ι : InputDeriv N),
      ι.ValidFrom db →
      (∀ c ∈ ι.top :: ι.steps.map InputStep.side, c ∈ cnf ∧ isWClauseBool isW c = true) →
      ι.final = [] → False)
    (hnoWSetEq : ∀ (db : List (Clause N)) (ι : InputDeriv N),
      (∀ c ∈ cnf, IsNonTaut c → c ∈ db) →
      ι.ValidFrom db → ι.IsStronglyRegular → ι.LastIsMerge →
      isWClauseBool isW ι.top = true →
      (∀ c ∈ ι.top :: ι.steps.map InputStep.side, c ∈ cnf ∧ isWClauseBool isW c = true) →
      ∃ a ∈ cnf, IsNonTaut a ∧ ClauseSetEq ι.final a) :
    ∀ (bs : List (InputDeriv N)) (db : List (Clause N)),
      (hne : bs ≠ []) →
      (∀ c ∈ cnf, IsNonTaut c → c ∈ db) →
      inputStructBlocksValid LRMLAdmissible db bs →
      (bs.getLast hne).final = [] →
      ∃ (bs' : List (InputDeriv N)) (hne' : bs' ≠ []),
        inputStructBlocksValid LRMLAdmissible db bs' ∧
        (bs'.getLast hne').final = [] ∧
        (bs'.map InputDeriv.len).sum ≤ (bs.map InputDeriv.len).sum ∧
        ∀ db0 ι, ι ∈ bs' → ι.ValidFrom db0 → LRMLAdmissible db0 ι →
          isWClauseBool isW ι.top = true →
          (∀ c ∈ ι.top :: ι.steps.map InputStep.side, c ∈ cnf ∧ isWClauseBool isW c = true) →
          False := by
  have hstrong : ∀ k (bs : List (InputDeriv N)) (db : List (Clause N)),
      bs.length ≤ k →
      (hne : bs ≠ []) →
      (∀ c ∈ cnf, IsNonTaut c → c ∈ db) →
      inputStructBlocksValid LRMLAdmissible db bs →
      (bs.getLast hne).final = [] →
      ∃ (bs' : List (InputDeriv N)) (hne' : bs' ≠ []),
        inputStructBlocksValid LRMLAdmissible db bs' ∧
        (bs'.getLast hne').final = [] ∧
        (bs'.map InputDeriv.len).sum ≤ (bs.map InputDeriv.len).sum ∧
        ∀ db0 ι, ι ∈ bs' → ι.ValidFrom db0 → LRMLAdmissible db0 ι →
          isWClauseBool isW ι.top = true →
          (∀ c ∈ ι.top :: ι.steps.map InputStep.side, c ∈ cnf ∧ isWClauseBool isW c = true) →
          False := by
    intro k
    induction k with
    | zero =>
        intro bs _ hlen hne
        cases bs with
        | nil => exact absurd rfl hne
        | cons _ _ => simp at hlen
    | succ k' ih =>
        intro bs db hlen hne hsub hv hnil
        cases bs with
        | nil => exact absurd rfl hne
        | cons ι rest =>
            cases rest with
            | nil =>
                refine ⟨[ι], hne, hv, hnil, Nat.le_refl _, fun db0 ι0 hm hv0 _ _ hall0 => ?_⟩
                obtain rfl := List.mem_singleton.mp hm
                have hfin : ι0.final = [] := by simpa using hnil
                exact hno_w_nil db0 ι0 hv0 hall0 hfin
            | cons ι' rest' =>
                dsimp only [inputStructBlocksValid] at hv
                obtain ⟨hval, ⟨hsr, hlm⟩, hv_rest⟩ := hv
                have hnil_rest : ((ι' :: rest').getLast (List.cons_ne_nil _ _)).final = [] := by
                  simpa [List.getLast_cons] using hnil
                by_cases hall : (∀ c ∈ ι.top :: ι.steps.map InputStep.side,
                    c ∈ cnf ∧ isWClauseBool isW c = true)
                · obtain ⟨a, ha_cnf, ha_nt, hEq⟩ :=
                    hnoWSetEq db ι hsub hval hsr hlm (hall ι.top List.mem_cons_self).2 hall
                  have ha_ne : a ≠ [] := hne_cnf a ha_cnf
                  have hold_ne : ι.final ≠ [] := fun h => ha_ne
                    (List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
                      have := (hEq x).mpr hx; rw [h] at this; cases this)
                  have ha_db : a ∈ db := hsub a ha_cnf ha_nt
                  let f := substInputDeriv ι.final a
                  let sRest := (ι' :: rest').map f
                  have hsRest_ne : sRest ≠ [] := List.cons_ne_nil _ _
                  have hsRest_len : sRest.length ≤ k' := by
                    dsimp [sRest]; simp at hlen ⊢; omega
                  have hsRest_v : inputStructBlocksValid LRMLAdmissible db sRest := by
                    have hgen : ∀ (xs : List (InputDeriv N)) (d0 : List (Clause N)),
                        inputStructBlocksValid LRMLAdmissible (d0 ++ [ι.final]) xs →
                        a ∈ d0 →
                        inputStructBlocksValid LRMLAdmissible d0 (xs.map f) := by
                      intro xs
                      induction xs with
                      | nil => intro _ _ _; trivial
                      | cons x xs' ihx =>
                          intro d0 hx ha_d0
                          cases xs' with
                          | nil => exact substInputDeriv_valid hEq ha_d0 hx
                          | cons x2 xs2 =>
                              refine ⟨substInputDeriv_valid hEq ha_d0 hx.1,
                                ⟨substInputDeriv_sr hEq hx.2.1.1,
                                  substInputDeriv_lastIsMerge hEq x.steps (substClause_setEq hEq x.top)
                                    hx.2.1.2⟩, ?_⟩
                              have hsub_app : ∀ c ∈ (d0 ++ [ι.final]) ++ [x.final],
                                  c ∈ (d0 ++ [x.final]) ++ [ι.final] := fun c hc => by
                                rcases List.mem_append.mp hc with h1 | h2
                                · rcases List.mem_append.mp h1 with h11 | h12
                                  · exact List.mem_append_left _ (List.mem_append_left _ h11)
                                  · exact List.mem_append_right _ h12
                                · exact List.mem_append_left _ (List.mem_append_right _ h2)
                              have hx_steps_ne : x.steps ≠ [] := by
                                cases hx_s : x.steps with
                                | nil =>
                                    have hl_m := hx.2.1.2
                                    dsimp [InputDeriv.LastIsMerge] at hl_m
                                    rw [hx_s] at hl_m; exact False.elim hl_m
                                | cons _ _ => exact List.cons_ne_nil _ _
                              rw [substInputDeriv_final_of_steps_ne hx_steps_ne]
                              have hx2' : inputStructBlocksValid LRMLAdmissible
                                  ((d0 ++ [x.final]) ++ [ι.final]) (x2 :: xs2) :=
                                inputStructBlocksValid_mono_db (P := LRMLAdmissible)
                                  (fun h => h) hsub_app hx.2.2
                              exact ihx (d0 ++ [x.final]) hx2' (List.mem_append_left _ ha_d0)
                    exact hgen (ι' :: rest') db hv_rest ha_db
                  have hsRest_nil : (sRest.getLast hsRest_ne).final = [] := by
                    dsimp only [sRest]
                    rw [List.getLast_map]
                    exact substInputDeriv_final_nil hold_ne hnil_rest
                  obtain ⟨bs', hne', hv', hnil', hsum', hno_w'⟩ :=
                    ih sRest db hsRest_len hsRest_ne hsub hsRest_v hsRest_nil
                  have hsum_map : (sRest.map InputDeriv.len).sum =
                      ((ι' :: rest').map InputDeriv.len).sum := by
                    have hlen_f : ∀ d, (f d).len = d.len := fun d => by
                      simp only [f, substInputDeriv, InputDeriv.len, List.length_map]
                    have hmap_len : sRest.map InputDeriv.len =
                        (ι' :: rest').map InputDeriv.len := by
                      simp only [sRest, List.map_map]
                      exact List.map_congr_left fun d _ => hlen_f d
                    rw [hmap_len]
                  refine ⟨bs', hne', hv', hnil', ?_, hno_w'⟩
                  calc (bs'.map InputDeriv.len).sum
                      ≤ (sRest.map InputDeriv.len).sum := hsum'
                    _ = ((ι' :: rest').map InputDeriv.len).sum := hsum_map
                    _ ≤ ((ι :: ι' :: rest').map InputDeriv.len).sum := by
                        simp only [List.map_cons, List.sum_cons]; omega
                · have hsub2 : ∀ c ∈ cnf, IsNonTaut c → c ∈ db ++ [ι.final] := fun c hc hnt =>
                    List.mem_append_left _ (hsub c hc hnt)
                  obtain ⟨bs_tl, hne_tl, hv_tl, hnil_tl, hsum_tl, hno_tl⟩ :=
                    ih (ι' :: rest') (db ++ [ι.final]) (by simp at hlen ⊢; omega)
                      (List.cons_ne_nil _ _) hsub2 hv_rest hnil_rest
                  cases bs_tl with
                  | nil => exact absurd rfl hne_tl
                  | cons b0 bs0 =>
                      have hv_all : inputStructBlocksValid LRMLAdmissible db (ι :: b0 :: bs0) :=
                        ⟨hval, ⟨hsr, hlm⟩, hv_tl⟩
                      refine ⟨ι :: b0 :: bs0, List.cons_ne_nil _ _, hv_all, ?_, ?_,
                          fun db0 ι0 hm0 => ?_⟩
                      · simpa [List.getLast_cons] using hnil_tl
                      · simp only [List.map_cons, List.sum_cons] at hsum_tl ⊢; omega
                      · rcases List.mem_cons.mp hm0 with rfl | hm0'
                        · intro _ _ _ hall0; exact hall hall0
                        · exact hno_tl db0 ι0 hm0'
  intro bs db hne hsub hv hnil
  exact hstrong bs.length bs db (Nat.le_refl _) hne hsub hv hnil

private theorem ext_exactResolve_eval {N : Nat} {c₁ c₂ c : Clause N} {v : Fin N}
    (hres : IsExactResolveEither c₁ c₂ v c) (a : Fin N → Bool)
    (h1 : Clause.eval c₁ a = true) (h2 : Clause.eval c₂ a = true) :
    Clause.eval c a = true := by
  have hord : ∀ {x y : Clause N}, IsExactResolve x y v c →
      Clause.eval x a = true → Clause.eval y a = true → Clause.eval c a = true :=
    fun {x y} hxy hx hy => by
      rw [Clause.eval_eq_true_iff] at hx hy ⊢
      cases hva : a v with
      | true =>
          obtain ⟨lt, hlt, hlt_t⟩ := hy
          have hne : lt ≠ ⟨v, false⟩ := fun heq => by
            rw [heq] at hlt_t; simp [Lit.eval, hva] at hlt_t
          exact ⟨lt, (hxy.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hlt_t⟩
      | false =>
          obtain ⟨lt, hlt, hlt_t⟩ := hx
          have hne : lt ≠ ⟨v, true⟩ := fun heq => by
            rw [heq] at hlt_t; simp [Lit.eval, hva] at hlt_t
          exact ⟨lt, (hxy.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hlt_t⟩
  rcases hres with h12 | h21
  · exact hord h12 h1 h2
  · exact hord h21 h2 h1

/-- Uniform constant-`W` assignment satisfies every `W`-only `InputDeriv` from
`ExtChainCNF spec`. -/
theorem ext_wDeriv_eval_const {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (hmkt : 2 ≤ m * k) (wBool : Bool)
    {db : List (Clause (extNumVars k m n false extra))}
    {ι : InputDeriv (extNumVars k m n false extra)}
    (hv : ι.ValidFrom db)
    (hall : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
      c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false ∧ isWClauseBool isWExtVar c = true) :
    Clause.eval ι.final (fun v =>
      let off := (v.1 - xVarCount k m false) % (n + extra)
      if _h : off < n then wBool
      else if h2 : off - n < extra then
        if wBool then spec.trueAssign ⟨off - n, h2⟩ else spec.falseAssign ⟨off - n, h2⟩
      else false) = true := by
  let a : Fin (extNumVars k m n false extra) → Bool := fun v =>
    let off := (v.1 - xVarCount k m false) % (n + extra)
    if _h : off < n then wBool
    else if h2 : off - n < extra then
      if wBool then spec.trueAssign ⟨off - n, h2⟩ else spec.falseAssign ⟨off - n, h2⟩
    else false
  have ha_w : ∀ (j : Fin k) (q : Fin n), a (wVarExtIdx j q) = wBool := fun j q => by
    dsimp only [a, wVarExtIdx]
    have h1 : xVarCount k m false + j.1 * (n + extra) + q.1 - xVarCount k m false =
        q.1 + j.1 * (n + extra) := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q.1 < n + extra)]
    simp [q.2]
  have ha_ex : ∀ (j : Fin k) (e : Fin extra),
      a (extraVarExtIdx j e) = if wBool then spec.trueAssign e else spec.falseAssign e :=
    fun j e => by
      dsimp only [a, extraVarExtIdx]
      have h1 : xVarCount k m false + j.1 * (n + extra) + n + e.1 - xVarCount k m false =
          (n + e.1) + j.1 * (n + extra) := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : n + e.1 < n + extra)]
      have hnot : ¬ n + e.1 < n := by omega
      simp [hnot]
  have ha_ax : ∀ c ∈ ι.top :: ι.steps.map InputStep.side, Clause.eval c a = true := by
    intro c hc
    obtain ⟨hcF, hcw⟩ := hall c hc
    obtain ⟨j, hax, _, _⟩ := ext_wAxiom_singleBlock spec hk hm hn hnq hmkt hcF hcw
    rw [Clause.eval_eq_true_iff]
    rcases hax with ⟨q, hq, b, rfl⟩ | ⟨c_s, hcs, rfl⟩
    · cases b <;> cases hw : wBool
      · refine ⟨⟨wVarExtIdx j ⟨q, by omega⟩, false⟩, List.mem_cons_self, ?_⟩
        simp [Lit.eval, ha_w, hw]
      · refine ⟨⟨wVarExtIdx j ⟨q + 1, hq⟩, true⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp [Lit.eval, ha_w, hw]
      · refine ⟨⟨wVarExtIdx j ⟨q + 1, hq⟩, false⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp [Lit.eval, ha_w, hw]
      · refine ⟨⟨wVarExtIdx j ⟨q, by omega⟩, true⟩, List.mem_cons_self, ?_⟩
        simp [Lit.eval, ha_w, hw]
    · cases hw : wBool
      · obtain ⟨p, hpm, hps⟩ := List.any_eq_true.mp (List.all_eq_true.mp spec.falseSat c_s hcs)
        refine ⟨instExtLit hnq j p, List.mem_map.mpr ⟨p, hpm, rfl⟩, ?_⟩
        rcases p with ⟨pe, s'⟩; cases pe with
        | inl q =>
            simp only [beq_iff_eq] at hps
            simp [instExtLit, Lit.eval, ha_w, hw, hps]
        | inr e =>
            simp only [beq_iff_eq] at hps
            simp [instExtLit, Lit.eval, ha_ex, hw, hps]
      · obtain ⟨p, hpm, hps⟩ := List.any_eq_true.mp (List.all_eq_true.mp spec.trueSat c_s hcs)
        refine ⟨instExtLit hnq j p, List.mem_map.mpr ⟨p, hpm, rfl⟩, ?_⟩
        rcases p with ⟨pe, s'⟩; cases pe with
        | inl q =>
            simp only [beq_iff_eq] at hps
            simp [instExtLit, Lit.eval, ha_w, hw, hps]
        | inr e =>
            simp only [beq_iff_eq] at hps
            simp [instExtLit, Lit.eval, ha_ex, hw, hps]
  suffices hst : ∀ (cur : Clause (extNumVars k m n false extra))
      (ss : List (InputStep (extNumVars k m n false extra))),
      inputStepsValid db cur ss →
      Clause.eval cur a = true →
      (∀ s ∈ ss, Clause.eval s.side a = true) →
      Clause.eval ((ss.getLast?.map InputStep.conclusion).getD cur) a = true by
    have hfin := hst ι.top ι.steps hv.2.2 (ha_ax _ List.mem_cons_self)
      (fun s hs => ha_ax _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))
    have hfe : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
      dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
    rwa [hfe] at hfin
  intro cur ss
  induction ss generalizing cur with
  | nil => intro _ hc _; exact hc
  | cons u us ih =>
      intro hv_s hca hss_a
      have huc := ext_exactResolve_eval hv_s.2.2.1 a hca (hss_a u List.mem_cons_self)
      have hres := ih u.conclusion hv_s.2.2.2.2 huc (fun s hs => hss_a s (List.mem_cons_of_mem _ hs))
      cases us with
      | nil => exact hres
      | cons _ _ => exact hres

/-- Every clause in `ExtChainCNF spec` (`hasTail = false`) is nonempty. -/
theorem ext_wAxiom_nonempty_f {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) {c : Clause (extNumVars k m n false extra)}
    (hc : c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false) : c ≠ [] := by
  intro heq; subst heq
  rcases List.mem_append.mp hc with hW | hX
  · rcases List.mem_append.mp hW with hE | hEx
    · obtain ⟨j, _, hj_m⟩ := List.mem_flatMap.mp hE
      obtain ⟨q, _, hb⟩ := List.mem_flatMap.mp hj_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h <;> simp [wEqClauseExt] at h
    · obtain ⟨j, _, hsub⟩ := List.mem_flatMap.mp hEx
      obtain ⟨c_s, hcs, he⟩ := List.mem_map.mp hsub
      have hne := List.all_eq_true.mp spec.nonempty c_s hcs
      have he2 : c_s = [] := List.map_eq_nil_iff.mp he
      rw [he2] at hne; cases hne
  · unfold chainXClausesExt xTailClausesExt at hX
    simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil] at hX
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;>
    · have h0 := congrArg List.length h.symm
      simp [xChainClauseExt, aGuardLitsExt] at h0

/-- Strongly regular forward chain `G ++ [w_{j, qStart}^{!b}] → G ++ [w_{j, qStart + t}^{!b}]`
along `wEqClauseExt` preserving a disjoint guard clause `G`. -/
theorem ext_wChainSteps_prepend {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n) (db : List (Clause (extNumVars k m n false extra)))
    (hF : ∀ c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq false, c ∈ db)
    (j : Fin k) (b : Bool) (G : Clause (extNumVars k m n false extra))
    (hG_nt : IsNonTaut G) (qStart t : Nat) (hqn : qStart < n) (ht : qStart + t < n)
    (hG_disj : ∀ lt ∈ G, ∀ q : Nat, ∀ hq : q < n, qStart ≤ q → q ≤ qStart + t →
      lt.var ≠ wVarExtIdx j ⟨q, hq⟩) :
    let wIn : Clause (extNumVars k m n false extra) :=
      G ++ [⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩]
    let wOut : Clause (extNumVars k m n false extra) :=
      G ++ [⟨wVarExtIdx j ⟨qStart + t, ht⟩, !b⟩]
    ∃ ss : List (InputStep (extNumVars k m n false extra)),
      inputStepsValid db wIn ss ∧
      ss.length = t ∧
      (ss.getLast?.map InputStep.conclusion).getD wIn = wOut ∧
      inputStepsStronglyRegular ss ∧
      (∀ s ∈ ss, ∃ q, ∃ _ : qStart ≤ q, ∃ _ : q < qStart + t,
        s.pivot = wVarExtIdx j ⟨q, by omega⟩) := by
  have hbuild : ∀ u (hu : u ≤ t),
      ∃ ss : List (InputStep (extNumVars k m n false extra)),
        inputStepsValid db (G ++ [⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩]) ss ∧
        ss.length = u ∧
        (ss.getLast?.map InputStep.conclusion).getD
          (G ++ [⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩]) =
          G ++ [⟨wVarExtIdx j ⟨qStart + u, by omega⟩, !b⟩] ∧
        inputStepsStronglyRegular ss ∧
        (∀ s ∈ ss, ∃ q, ∃ _ : qStart ≤ q, ∃ _ : q < qStart + u,
          s.pivot = wVarExtIdx j ⟨q, by omega⟩) := by
    intro u
    induction u with
    | zero =>
        intro _
        exact ⟨[], trivial, rfl, rfl, trivial, fun _ h => False.elim (List.not_mem_nil h)⟩
    | succ u' ih =>
        intro hu
        obtain ⟨ss', hv', hlen', hfin', hsr', hpivs'⟩ := ih (by omega)
        let q := qStart + u'
        have hq1 : q + 1 < n := by dsimp [q]; omega
        let sideQ := wEqClauseExt (k := k) (m := m) (n := n) (hasTail := false)
          (extra := extra) j q hq1 b
        have hside_F := ext_wEqClause_mem spec hk hm hn hnq j q hq1 b
        have hside_nt : IsNonTaut sideQ :=
          extChainCNF_isNonTaut spec k m n hk hm hn hnq false hside_F
        let pvQ : Fin (extNumVars k m n false extra) := wVarExtIdx j ⟨q, by omega⟩
        let conclQ : Clause (extNumVars k m n false extra) :=
          G ++ [⟨wVarExtIdx j ⟨qStart + (u' + 1), by omega⟩, !b⟩]
        have hG_q : ∀ lt ∈ G, lt.var ≠ pvQ := fun lt hlt =>
          hG_disj lt hlt q (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
        have hG_q1 : ∀ lt ∈ G, lt.var ≠ wVarExtIdx j ⟨qStart + (u' + 1), by omega⟩ :=
          fun lt hlt => hG_disj lt hlt (qStart + (u' + 1)) (by omega) (by omega) (by omega)
        have hq_ne_q1 : pvQ ≠ wVarExtIdx j ⟨qStart + (u' + 1), by omega⟩ := fun h => by
          have hv := congrArg Fin.val (h_wVarExt_inj_q h); dsimp [q] at hv; omega
        have hresQ : IsExactResolveEither
            (G ++ [⟨wVarExtIdx j ⟨q, by omega⟩, !b⟩]) sideQ pvQ conclQ := by
          have hq_eq : (⟨q + 1, hq1⟩ : Fin n) = ⟨qStart + (u' + 1), by omega⟩ :=
            Fin.ext (by dsimp [q]; omega)
          have hq_w_eq : wVarExtIdx (k := k) (m := m) (n := n) (hasTail := false)
              (extra := extra) j ⟨q + 1, hq1⟩ =
              wVarExtIdx j ⟨qStart + (u' + 1), by omega⟩ := congrArg (wVarExtIdx j) hq_eq
          have hord : ∀ {c₁ c₂ : Clause (extNumVars k m n false extra)},
              (∀ l ∈ G, l.var ≠ pvQ) →
              c₁ = G ++ [⟨pvQ, !b⟩] →
              c₂ = wEqClauseExt j q hq1 b →
              IsExactResolveEither c₁ c₂ pvQ (G ++ [⟨wVarExtIdx j ⟨q + 1, hq1⟩, !b⟩]) := by
            intro c₁ c₂ hG_pv rfl rfl
            cases b with
            | false =>
                refine Or.inl ⟨List.mem_append_right _ List.mem_cons_self,
                  List.mem_cons_self, fun lt => ?_⟩
                simp only [wEqClauseExt, Bool.not_false, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false]
                constructor
                · rintro (hg | rfl)
                  · exact Or.inl ⟨Or.inl hg, fun heq => hG_pv lt hg (congrArg Lit.var heq)⟩
                  · exact Or.inr ⟨Or.inr rfl, fun heq =>
                      hq_ne_q1 (hq_w_eq.symm.trans (congrArg Lit.var heq)).symm⟩
                · rintro (⟨hg | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
                    first | exact Or.inl hg | exact Or.inr rfl | exact absurd rfl hne
            | true =>
                refine Or.inr ⟨List.mem_cons_self,
                  List.mem_append_right _ List.mem_cons_self, fun lt => ?_⟩
                simp only [wEqClauseExt, Bool.not_true, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false]
                constructor
                · rintro (hg | rfl)
                  · exact Or.inr ⟨Or.inl hg, fun heq => hG_pv lt hg (congrArg Lit.var heq)⟩
                  · exact Or.inl ⟨Or.inr rfl, fun heq =>
                      hq_ne_q1 (hq_w_eq.symm.trans (congrArg Lit.var heq)).symm⟩
                · rintro (⟨rfl | rfl, hne⟩ | ⟨hg | rfl, hne⟩) <;>
                    first | exact Or.inl hg | exact Or.inr rfl | exact absurd rfl hne
          simpa [hq_eq] using hord hG_q rfl rfl
        have hnt_c : IsNonTaut conclQ := fun ⟨lt, h1, h2⟩ => by
          simp only [conclQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with h1 | rfl <;> rcases h2 with h2 | h2
          · exact hG_nt ⟨lt, h1, h2⟩
          · exact hG_q1 lt h1 (congrArg Lit.var h2)
          · exact hG_q1 _ h2 rfl
          · have hsign := congrArg Lit.sign h2; cases b <;> cases hsign
        let st : InputStep (extNumVars k m n false extra) := ⟨sideQ, pvQ, conclQ⟩
        have hv_app : inputStepsValid db (G ++ [⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩])
            (ss' ++ [st]) := by
          refine inputStepsValid_append hv' ?_
          rw [hfin']; exact ext_inputStepsValid_push (hF _ hside_F) hside_nt hresQ hnt_c
        have hfin_app : ((ss' ++ [st]).getLast?.map InputStep.conclusion).getD
            (G ++ [⟨wVarExtIdx j ⟨qStart, hqn⟩, !b⟩]) = conclQ := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        have hst_nc : VarNotInClause st.pivot st.conclusion := fun l hl heq => by
          simp only [st, conclQ, List.mem_append, List.mem_singleton] at hl
          rcases hl with hl | rfl
          · exact hG_q l hl heq
          · exact hq_ne_q1 heq.symm
        have hsr_step : ∀ {us : List (InputStep (extNumVars k m n false extra))},
            inputStepsStronglyRegular us →
            (∀ s ∈ us, ∃ q0, ∃ _ : qStart ≤ q0, ∃ _ : q0 < qStart + u',
              s.pivot = wVarExtIdx j ⟨q0, by omega⟩) →
            inputStepsStronglyRegular (us ++ [st]) := by
          intro us hsr_u hp_u
          induction us with
          | nil => exact ⟨hst_nc, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
          | cons v vs ihv =>
              simp only [List.cons_append, inputStepsStronglyRegular] at hsr_u ⊢
              refine ⟨hsr_u.1, fun s' hs' => ?_,
                ihv hsr_u.2.2 (fun s1 hs1 => hp_u s1 (List.mem_cons_of_mem _ hs1))⟩
              rcases List.mem_append.mp hs' with h1 | h2
              · exact hsr_u.2.1 s' h1
              · obtain rfl := List.mem_singleton.mp h2
                obtain ⟨q0, hq0a, hq0b, hp0⟩ := hp_u v List.mem_cons_self
                intro l hl heq
                simp only [st, conclQ, List.mem_append, List.mem_singleton] at hl
                rw [hp0] at heq
                rcases hl with hl | rfl
                · exact hG_disj l hl q0 (by omega) hq0a (by omega) heq
                · have hv0 := congrArg Fin.val (h_wVarExt_inj_q heq); dsimp at hv0; omega
        refine ⟨ss' ++ [st], hv_app, by simp [hlen'], hfin_app,
          hsr_step hsr' hpivs', fun s hs => ?_⟩
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨q0, h1, h2, h3⟩ := hpivs' s h1; exact ⟨q0, h1, by omega, h3⟩
        · obtain rfl := List.mem_singleton.mp h2
          exact ⟨q, by dsimp [q]; omega, by dsimp [q]; omega, rfl⟩
  exact hbuild t (Nat.le_refl t)


end PNP.MergeResolutionHierarchyF1
